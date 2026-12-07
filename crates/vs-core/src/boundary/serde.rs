//! Layer 4 quarantined `serde` integration and streaming boundary adapters
//! (`ARC-L4-01`, `VS-CORE-06`, `VS-CORE-07`, `VS-TCB-01`, `VS-TCB-02`).
//!
//! Every deserialization path in this module converges on Verus-verified
//! Layer 0–2 constructors ([`Refined::try_new`], [`And::refine_after_first`],
//! [`All::refine_after_first`], [`LiftErr::from_inner_refined`],
//! [`AndLift::refine_after_first`], [`AllLift::refine_after_first`],
//! [`AllMap::refine_after_len`], [`parse_closed_set`], and
//! [`TotalMap::try_new`]). Bounded sequence and map adapters
//! ([`LenItems`], [`LenEntries`]) drive Layer 1's verified
//! [`StreamingSeqBound`] and [`StreamingMapBound`] state machines so hostile
//! payloads abort at `MAX + 1` without unbounded buffering.
//!
//! Transport-level byte caps and nesting depth limits remain the caller's
//! codec responsibility (`VS-TCB-02`).

use crate::algebra::closed_set_error::{fmt_expected_members, parse_closed_set};
use crate::algebra::total_map::TotalMap;
use crate::composition::{
    All, AllLift, And, AndLift, Any, ErrorLift, IdLift, LiftErr, MapErr, Or, OrCompatible,
    PipelineCompatible,
};
use crate::kernel::carrier::Refined;
use crate::kernel::laws::{PureFilter, VerifiedErrorMapper};
use crate::kernel::traits::{
    Check, Filter, Model, Opaque, Rule, SpecRule, StableModel, VerifiedClone, VerifiedEq,
    VerifiedOrd,
};
use crate::primitive::closed_set_core::ClosedSet;
use crate::primitive::collection::{
    AllItems, AnyOf, CollectionError, Distinct, ItemPredicate, KeyFn, LenItems, NoneOf, Sorted,
    UniqueByKey,
};
use crate::primitive::duration::{DurationAtLeast, DurationAtMost, DurationInRange};
use crate::primitive::index::IndexBelow;
use crate::primitive::map::{
    AllKeys, AllMap, AllValues, LenEntries, MapError, MapLenLift, VerifiedBTreeKey,
};
use crate::primitive::net::{HostPort, NonLoopback, NonMulticast, NonUnspecified};
use crate::primitive::numeric::{
    AtLeast, AtMost, EqualTo, GreaterThan, LessThan, Not, Numeric, NumericError, Within, Xor,
};
use crate::primitive::path::{NormalRelativePath, RelativePath};
use crate::primitive::pure_engines::{
    MapStreamStep, SeqStreamStep, StreamBoundError, StreamingMapBound, StreamingSeqBound,
    max_map_wire_entries, saturating_inc_usize,
};
use crate::primitive::string::{
    CharPredicate, EachChar, FirstChar, LenBytes, LenChars, LenGate, NonEmpty, StrCarrier,
    StringError,
};
#[cfg(feature = "hex")]
use crate::primitive::string::{EvenHexLenGate, HexFixedAny, HexFixedLower};
use crate::transform::{AsciiLowercase, AsciiUppercase, Trim};
use crate::trusted_std::force_gate;
use alloc::collections::BTreeMap;
use alloc::vec::Vec;
use core::convert::Infallible;
use core::fmt::{self, Display, Formatter};
use core::marker::PhantomData;
use core::net::{IpAddr, SocketAddr};
use core::time::Duration;

// ─── Core `DeserializeRule` trait & `parse_then_refine` helper ───────────────

/// Wire-level streaming cardinality or byte-length cap enforced during
/// deserialization (`VS-CORE-07`, `VS-TCB-02`).
///
/// Carrying the cap unit (`Seq` vs `Map` vs `StrBytes`) ensures disjunction
/// combinators ([`Or`], [`Any`]) only compare and merge caps that count the
/// same wire unit.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum StreamingCap {
    /// Sequence element count cap (`LenItems`).
    Seq(usize),
    /// Map distinct-key count cap (`LenEntries` / `LenEntries`-leading `AllMap`).
    Map(usize),
    /// UTF-8 string byte-length cap (`LenBytes`, `LenChars`, `HexFixedLower`,
    /// `HexFixedAny`, `HttpUrl`).
    StrBytes(usize),
}

/// Per-rule deserialization hook for [`Refined<T, R>`] (`ARC-L4-01`,
/// `VS-CORE-06`).
///
/// [`Refined<T, R>`]'s `serde::Deserialize` implementation delegates to this
/// trait so each rule chooses how wire input is consumed:
///
/// - Most rules use [`parse_then_refine`]: decode the raw carrier `T`, then
///   narrow it via [`Refined::try_new`].
/// - Cardinality-bounded container rules ([`LenItems`], [`LenEntries`]) drive
///   Layer 1's verified [`StreamingSeqBound`] and [`StreamingMapBound`] state
///   machines to enforce upper bounds while streaming from the wire and abort
///   immediately at `MAX + 1` (`VS-CORE-07`, `VS-TCB-02`).
/// - Byte-bounded string rules ([`LenBytes`], [`LenChars`], `HexFixedLower`,
///   `HexFixedAny`, and `HttpUrl`) enforce [`StreamingCap::StrBytes`] inside
///   `visit_str` / `visit_borrowed_str` / `visit_string` before allocating an
///   owned carrier or invoking downstream rules (`VS-CORE-07`, `VS-TCB-02`).
/// - Sequential conjunctions ([`And`], [`All`], [`LiftErr`], [`AndLift`],
///   [`AllLift`], [`MapErr`], and `LenEntries`-leading [`AllMap`]) preserve
///   streaming `DoS` caps regardless of operand order whenever every preceding
///   stage preserves wire streaming bounds, while still running the full
///   declared rule pipeline through Verus-verified constructors.
/// - Disjunctions ([`Or`], [`Any`]) enforce the loosest same-unit streaming
///   cap whenever every branch carries a finite same-unit [`StreamingCap`],
///   aborting unbounded wire payloads at `max(MAX_i) + 1` while surfacing
///   genuine `[E; N]` rejections.
///
/// Carries no `T: 'static` bound (`VS-CORE-04`), so borrowed carriers such as
/// `Refined<&'de str, NonEmpty>` deserialize zero-copy directly from `'de`.
pub trait DeserializeRule<'de, T: StableModel>: Rule<T> {
    /// `true` when this rule enforces a wire-level streaming upper-bound cap
    /// during deserialization (`LenItems`, `LenEntries`, `LenEntries`-leading
    /// `AllMap`, `LenBytes`, `LenChars`, `HexFixedLower`, `HexFixedAny`,
    /// `HttpUrl`, or a combinator/wrapper that can enforce one without crossing
    /// a non-bound-preserving transformer; `VS-CORE-07`, `VS-TCB-02`).
    const HAS_STREAMING_CAP: bool = false;

    /// Concrete unit-tagged wire-level streaming upper-bound cap enforced by
    /// this rule, when finite (`VS-CORE-07`, `VS-TCB-02`).
    const STREAMING_CAP: Option<StreamingCap> = None;

    /// `true` when this rule preserves the wire cardinality / streaming bound
    /// checked by streaming caps on `T` (every pure filter plus
    /// cardinality-preserving element/value mappers such as [`AllItems`] and
    /// [`AllValues`]).
    ///
    /// Defaults to `false` so custom non-pure rules that could shrink a
    /// collection are never bypassed by a trailing streaming cap.
    const PRESERVES_STREAMING_BOUND: bool = false;

    /// Deserialize a [`Refined<T, Self>`] from `deserializer`.
    ///
    /// # Errors
    ///
    /// Returns `D::Error` when wire decoding fails or when `Self::refine`
    /// rejects the decoded value (rendered via `serde::de::Error::custom`).
    fn deserialize_refined<D>(deserializer: D) -> Result<Refined<T, Self>, D::Error>
    where
        D: serde::Deserializer<'de>;

    /// Deserialize a [`Refined<T, Self>`] from `deserializer`, passing every
    /// rule rejection through `map_err` before rendering via
    /// `serde::de::Error::custom` (`ARC-L4-01`, `VS-CORE-06`, `VS-CORE-07`).
    ///
    /// Streaming rules ([`LenItems`], [`LenEntries`], [`LenBytes`],
    /// [`LenChars`], `HexFixedLower`, `HexFixedAny`, and `HttpUrl`)
    /// and streaming-forwarding combinators ([`And`], [`All`], [`LiftErr`],
    /// [`AndLift`], [`AllLift`], [`MapErr`], [`Or`], [`Any`], and
    /// `LenEntries`-leading [`AllMap`]) override this hook so error-mapping
    /// domain wrappers (such as `refinement!` with an `error` block) retain
    /// full streaming denial-of-service protection while surfacing mapped
    /// domain errors.
    ///
    /// # Errors
    ///
    /// Returns `D::Error` when wire decoding fails or when rule rejection
    /// occurs (rendered via `serde::de::Error::custom(map_err(err))`).
    #[inline]
    fn deserialize_refined_with_err<D, E, F>(
        deserializer: D,
        map_err: F,
    ) -> Result<Refined<T, Self>, D::Error>
    where
        T: serde::Deserialize<'de>,
        D: serde::Deserializer<'de>,
        E: Display,
        F: FnMut(Self::Error) -> E,
    {
        parse_then_refine_with_err(deserializer, map_err)
    }

    /// Decode raw `T` while enforcing ONLY this rule's wire-level streaming
    /// upper-bound cap (aborting immediately at `MAX + 1`), without checking
    /// lower bounds or running non-streaming predicates (`VS-CORE-07`,
    /// `VS-TCB-02`).
    ///
    /// Used when a streaming cap appears in a non-leading position of a
    /// conjunction (`And`, `AndLift`, `All`, `AllLift`), inside `MapErr`, or
    /// across disjunctions (`Or`, `Any`) so overflow aborts in bounded work
    /// while non-overflow payloads still run the entire rule pipeline in exact
    /// declared order.
    ///
    /// # Errors
    ///
    /// Returns `D::Error` when wire decoding fails or when the streaming upper
    /// bound overflows (rendered via `serde::de::Error::custom(map_err(err))`).
    #[inline]
    fn deserialize_capped_raw<D, E, F>(deserializer: D, _map_err: F) -> Result<T, D::Error>
    where
        T: serde::Deserialize<'de>,
        D: serde::Deserializer<'de>,
        E: Display,
        F: FnMut(Self::Error) -> E,
    {
        T::deserialize(deserializer)
    }

    /// Decode raw `T` while enforcing this rule's wire-level streaming
    /// upper-bound cap; upon overflow at `MAX + 1`, invoke `on_overflow` with
    /// a genuine `(MAX + 1)`-sized carrier witness inside the active visitor
    /// so combinators such as [`MapErr`], [`Or`], and [`Any`] can run
    /// [`Rule::refine`] and surface mapped domain errors via genuine
    /// Verus-verified rejections without reading unbounded wire tails
    /// (`VS-CORE-07`, `VS-TCB-02`).
    ///
    /// # Errors
    ///
    /// Returns `D::Error` when wire decoding fails or when `on_overflow`
    /// returns `Err(err)` (rendered via `serde::de::Error::custom`).
    #[inline]
    fn deserialize_capped_with_witness<D, E, F>(
        deserializer: D,
        _on_overflow: F,
    ) -> Result<T, D::Error>
    where
        T: serde::Deserialize<'de>,
        D: serde::Deserializer<'de>,
        E: Display,
        F: FnOnce(T) -> Result<T, E>,
    {
        T::deserialize(deserializer)
    }
}

/// Deserialize raw `T`, narrow via [`Refined::try_new`], and map rejections
/// through `map_err` (`ARC-L4-01`, `VS-CORE-06`).
///
/// # Errors
///
/// Returns `D::Error` when `T::deserialize` fails, or renders `map_err(err)`
/// through `serde::de::Error::custom` when `R::refine` rejects the value.
#[inline]
pub fn parse_then_refine_with_err<'de, T, R, D, E, F>(
    deserializer: D,
    mut map_err: F,
) -> Result<Refined<T, R>, D::Error>
where
    T: StableModel + serde::Deserialize<'de>,
    R: Rule<T>,
    D: serde::Deserializer<'de>,
    E: Display,
    F: FnMut(R::Error) -> E,
{
    let raw = T::deserialize(deserializer)?;
    Refined::<T, R>::try_new(raw).map_err(|err| serde::de::Error::custom(map_err(err)))
}

/// Default [`DeserializeRule`] body: deserialize raw `T`, then narrow via
/// [`Refined::try_new`] (`ARC-L4-01`, `VS-CORE-06`).
///
/// # Errors
///
/// Returns `D::Error` when `T::deserialize` fails, or renders `R::Error`
/// through `serde::de::Error::custom` when `R::refine` rejects the value.
#[inline]
pub fn parse_then_refine<'de, T, R, D>(deserializer: D) -> Result<Refined<T, R>, D::Error>
where
    T: StableModel + serde::Deserialize<'de>,
    R: Rule<T>,
    R::Error: Display,
    D: serde::Deserializer<'de>,
{
    parse_then_refine_with_err(deserializer, core::convert::identity)
}

/// Display adapter choosing between a mapped flat domain error and the
/// underlying rule error on wire-only rejections (`ARC-L4-01`, `VS-VERUS-05`).
///
/// Used by `refinement!` partial `error` blocks so pre-parse wire rejections
/// that `Rule::refine` over an already-parsed carrier can never produce (for
/// example, `HttpUrlError::Parse` when marked `unreachable` on `HttpUrl`)
/// surface the underlying source error instead of panicking.
pub enum MappedWireError<E, S> {
    /// Rejection mapped cleanly into the flat domain error enum.
    Mapped(E),
    /// Wire-only pre-parse rejection falling outside `Rule::refine`'s
    /// reachable variants.
    Source(S),
}

impl<E: Display, S: Display> Display for MappedWireError<E, S> {
    #[inline]
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        match self {
            Self::Mapped(err) => Display::fmt(err, f),
            Self::Source(err) => Display::fmt(err, f),
        }
    }
}

/// Autoref-dispatch wrapper for `refinement!` partial wire error formatting
/// (`ARC-L4-01`, `VS-VERUS-05`).
///
/// Formats a residual wire-only error as human-readable text whether the
/// source error is a single [`Display`] type or a disjunction array `[E; N]`.
pub struct WireErrorRef<'err, T>(pub &'err T);

/// Primary autoref target: formats any `T: Display` residual error via
/// [`Display::fmt`].
pub trait FormatDisplayWireError {
    /// Render the wrapped source error via [`Display`].
    fn format_wire_error(&self) -> alloc::string::String;
}

impl<T: Display> FormatDisplayWireError for &WireErrorRef<'_, T> {
    #[inline]
    fn format_wire_error(&self) -> alloc::string::String {
        alloc::format!("{}", self.0)
    }
}

/// Secondary autoref target: formats a disjunction error array `[E; N]` (from
/// [`Or`] or [`Any`]) via `DisjunctionErrors`.
pub trait FormatArrayWireError {
    /// Render the wrapped disjunction error array via `DisjunctionErrors`.
    fn format_wire_error(&self) -> alloc::string::String;
}

impl<E: Display, const N: usize> FormatArrayWireError for WireErrorRef<'_, [E; N]> {
    #[inline]
    fn format_wire_error(&self) -> alloc::string::String {
        alloc::format!("{}", DisjunctionErrors(self.0))
    }
}

// ─── Transparent `Refined<T, R>` & `Opaque<T>` serde impls ───────────────────

impl<T, R> serde::Serialize for Refined<T, R>
where
    T: StableModel + serde::Serialize,
    R: SpecRule<T>,
{
    #[inline]
    fn serialize<S>(&self, serializer: S) -> Result<S::Ok, S::Error>
    where
        S: serde::Serializer,
    {
        self.as_inner().serialize(serializer)
    }
}

impl<'de, T, R> serde::Deserialize<'de> for Refined<T, R>
where
    T: StableModel,
    R: DeserializeRule<'de, T>,
{
    #[inline]
    fn deserialize<D>(deserializer: D) -> Result<Self, D::Error>
    where
        D: serde::Deserializer<'de>,
    {
        R::deserialize_refined(deserializer)
    }
}

impl<T: serde::Serialize> serde::Serialize for Opaque<T> {
    #[inline]
    fn serialize<S>(&self, serializer: S) -> Result<S::Ok, S::Error>
    where
        S: serde::Serializer,
    {
        self.0.serialize(serializer)
    }
}

impl<'de, T: serde::Deserialize<'de>> serde::Deserialize<'de> for Opaque<T> {
    #[inline]
    fn deserialize<D>(deserializer: D) -> Result<Self, D::Error>
    where
        D: serde::Deserializer<'de>,
    {
        T::deserialize(deserializer).map(Self)
    }
}

// ─── Layer 0 `Filter<P>` ─────────────────────────────────────────────────────

impl<'de, T, P> DeserializeRule<'de, T> for Filter<P>
where
    T: StableModel + serde::Deserialize<'de>,
    P: Check<T>,
    P::Error: Display,
{
    const PRESERVES_STREAMING_BOUND: bool = true;

    #[inline]
    fn deserialize_refined<D>(deserializer: D) -> Result<Refined<T, Self>, D::Error>
    where
        D: serde::Deserializer<'de>,
    {
        parse_then_refine(deserializer)
    }
}

// ─── Layer 1 numeric rules ───────────────────────────────────────────────────

impl<'de, T, const MIN: i128> DeserializeRule<'de, T> for AtLeast<MIN>
where
    T: Numeric + serde::Deserialize<'de>,
{
    #[inline]
    fn deserialize_refined<D>(deserializer: D) -> Result<Refined<T, Self>, D::Error>
    where
        D: serde::Deserializer<'de>,
    {
        parse_then_refine(deserializer)
    }
}

impl<'de, T, const MAX: i128> DeserializeRule<'de, T> for AtMost<MAX>
where
    T: Numeric + serde::Deserialize<'de>,
{
    #[inline]
    fn deserialize_refined<D>(deserializer: D) -> Result<Refined<T, Self>, D::Error>
    where
        D: serde::Deserializer<'de>,
    {
        parse_then_refine(deserializer)
    }
}

impl<'de, T, const MIN: i128, const MAX: i128> DeserializeRule<'de, T> for Within<MIN, MAX>
where
    T: Numeric + serde::Deserialize<'de>,
{
    #[inline]
    fn deserialize_refined<D>(deserializer: D) -> Result<Refined<T, Self>, D::Error>
    where
        D: serde::Deserializer<'de>,
    {
        parse_then_refine(deserializer)
    }
}

impl<'de, T, const MIN: i128> DeserializeRule<'de, T> for GreaterThan<MIN>
where
    T: Numeric + serde::Deserialize<'de>,
{
    #[inline]
    fn deserialize_refined<D>(deserializer: D) -> Result<Refined<T, Self>, D::Error>
    where
        D: serde::Deserializer<'de>,
    {
        parse_then_refine(deserializer)
    }
}

impl<'de, T, const MAX: i128> DeserializeRule<'de, T> for LessThan<MAX>
where
    T: Numeric + serde::Deserialize<'de>,
{
    #[inline]
    fn deserialize_refined<D>(deserializer: D) -> Result<Refined<T, Self>, D::Error>
    where
        D: serde::Deserializer<'de>,
    {
        parse_then_refine(deserializer)
    }
}

impl<'de, T, const N: i128> DeserializeRule<'de, T> for EqualTo<N>
where
    T: Numeric + serde::Deserialize<'de>,
{
    #[inline]
    fn deserialize_refined<D>(deserializer: D) -> Result<Refined<T, Self>, D::Error>
    where
        D: serde::Deserializer<'de>,
    {
        parse_then_refine(deserializer)
    }
}

impl<'de, T, R> DeserializeRule<'de, T> for Not<R>
where
    T: Numeric + Copy + serde::Deserialize<'de>,
    R: Rule<T, Error = NumericError>,
{
    #[inline]
    fn deserialize_refined<D>(deserializer: D) -> Result<Refined<T, Self>, D::Error>
    where
        D: serde::Deserializer<'de>,
    {
        parse_then_refine(deserializer)
    }
}

impl<'de, T, A, B> DeserializeRule<'de, T> for Xor<A, B>
where
    T: Numeric + Copy + serde::Deserialize<'de>,
    A: Rule<T, Error = NumericError>,
    B: Rule<T, Error = NumericError>,
{
    #[inline]
    fn deserialize_refined<D>(deserializer: D) -> Result<Refined<T, Self>, D::Error>
    where
        D: serde::Deserializer<'de>,
    {
        parse_then_refine(deserializer)
    }
}

// ─── Layer 1 finite index ────────────────────────────────────────────────────

impl<'de, const N: usize> DeserializeRule<'de, usize> for IndexBelow<N> {
    #[inline]
    fn deserialize_refined<D>(deserializer: D) -> Result<Refined<usize, Self>, D::Error>
    where
        D: serde::Deserializer<'de>,
    {
        parse_then_refine(deserializer)
    }
}

// ─── Layer 1 string rules & transformers ─────────────────────────────────────

enum StrCapOverflow {
    ByteLen,
    CharCount {
        reported_actual: usize,
    },
    #[cfg(feature = "hex")]
    HexLen,
}

impl StrCapOverflow {
    #[inline]
    const fn into_error(self, actual_bytes: usize) -> StringError {
        match self {
            Self::ByteLen => StringError::ByteLenOutOfRange {
                actual: actual_bytes,
            },
            Self::CharCount { reported_actual } => StringError::CharCountOutOfRange {
                actual: reported_actual,
            },
            #[cfg(feature = "hex")]
            Self::HexLen => StringError::BadHexLength {
                actual: actual_bytes,
            },
        }
    }
}

#[inline]
const fn max_utf8_bytes_for_chars(max_chars: usize) -> usize {
    match max_chars.checked_mul(4) {
        Some(bytes) => bytes,
        None => usize::MAX,
    }
}

#[inline]
const fn overflow_str_prefix_len(value: &str, max_bytes: usize) -> usize {
    value.ceil_char_boundary(saturating_inc_usize(max_bytes))
}

#[inline]
const fn overflow_str_prefix(value: &str, max_bytes: usize) -> &str {
    value.split_at(overflow_str_prefix_len(value, max_bytes)).0
}

struct StrByteCapVisitor<S, F, G, Out> {
    max_bytes: usize,
    overflow: StrCapOverflow,
    map_err: F,
    finish: G,
    _marker: PhantomData<fn() -> (S, Out)>,
}

impl<'de, S, E, F, G, Out> StrByteCapVisitor<S, F, G, Out>
where
    S: StrCarrier + serde::Deserialize<'de>,
    E: Display,
    F: FnMut(StringError) -> E,
    G: FnOnce(S) -> Result<Out, StringError>,
{
    #[inline]
    fn accept_str<De, DeErr>(mut self, len: usize, de: De) -> Result<Out, DeErr>
    where
        De: serde::Deserializer<'de, Error = DeErr>,
        DeErr: serde::de::Error,
    {
        if len > self.max_bytes {
            let err = self.overflow.into_error(len);
            return Err(DeErr::custom((self.map_err)(err)));
        }
        #[expect(
            clippy::return_and_then,
            reason = "no single monomorphization of S::deserialize(de) hits both Ok and Err; and_then preserves 100% single-monomorphization region coverage"
        )]
        S::deserialize(de)
            .and_then(|raw| (self.finish)(raw).map_err(|err| DeErr::custom((self.map_err)(err))))
    }
}

impl<'de, S, E, F, G, Out> serde::de::Visitor<'de> for StrByteCapVisitor<S, F, G, Out>
where
    S: StrCarrier + serde::Deserialize<'de>,
    E: Display,
    F: FnMut(StringError) -> E,
    G: FnOnce(S) -> Result<Out, StringError>,
{
    type Value = Out;

    fn expecting(&self, formatter: &mut Formatter<'_>) -> fmt::Result {
        formatter.write_str("a string")
    }

    fn visit_str<DeErr>(self, value: &str) -> Result<Self::Value, DeErr>
    where
        DeErr: serde::de::Error,
    {
        self.accept_str(
            value.len(),
            serde::de::value::StrDeserializer::<DeErr>::new(value),
        )
    }

    fn visit_borrowed_str<DeErr>(self, value: &'de str) -> Result<Self::Value, DeErr>
    where
        DeErr: serde::de::Error,
    {
        self.accept_str(
            value.len(),
            serde::de::value::BorrowedStrDeserializer::<DeErr>::new(value),
        )
    }

    fn visit_string<DeErr>(self, value: alloc::string::String) -> Result<Self::Value, DeErr>
    where
        DeErr: serde::de::Error,
    {
        self.accept_str(
            value.len(),
            serde::de::value::StringDeserializer::<DeErr>::new(value),
        )
    }
}

struct StrByteCapWitnessVisitor<S, F> {
    max_bytes: usize,
    on_overflow: F,
    _marker: PhantomData<fn() -> S>,
}

impl<'de, S, E, F> StrByteCapWitnessVisitor<S, F>
where
    S: StrCarrier + serde::Deserialize<'de>,
    E: Display,
    F: FnOnce(S) -> Result<S, E>,
{
    #[inline]
    fn finish_witness<De, DeErr>(self, overflowed: bool, de: De) -> Result<S, DeErr>
    where
        De: serde::Deserializer<'de, Error = DeErr>,
        DeErr: serde::de::Error,
    {
        #[expect(
            clippy::return_and_then,
            reason = "no single monomorphization of S::deserialize(de) hits both Ok and Err; and_then preserves 100% single-monomorphization region coverage"
        )]
        S::deserialize(de).and_then(|raw| {
            if overflowed {
                (self.on_overflow)(raw).map_err(DeErr::custom)
            } else {
                Ok(raw)
            }
        })
    }
}

impl<'de, S, E, F> serde::de::Visitor<'de> for StrByteCapWitnessVisitor<S, F>
where
    S: StrCarrier + serde::Deserialize<'de>,
    E: Display,
    F: FnOnce(S) -> Result<S, E>,
{
    type Value = S;

    fn expecting(&self, formatter: &mut Formatter<'_>) -> fmt::Result {
        formatter.write_str("a string")
    }

    fn visit_str<DeErr>(self, value: &str) -> Result<Self::Value, DeErr>
    where
        DeErr: serde::de::Error,
    {
        let overflowed = value.len() > self.max_bytes;
        let slice = if overflowed {
            overflow_str_prefix(value, self.max_bytes)
        } else {
            value
        };
        self.finish_witness(
            overflowed,
            serde::de::value::StrDeserializer::<DeErr>::new(slice),
        )
    }

    fn visit_borrowed_str<DeErr>(self, value: &'de str) -> Result<Self::Value, DeErr>
    where
        DeErr: serde::de::Error,
    {
        let overflowed = value.len() > self.max_bytes;
        let slice = if overflowed {
            overflow_str_prefix(value, self.max_bytes)
        } else {
            value
        };
        self.finish_witness(
            overflowed,
            serde::de::value::BorrowedStrDeserializer::<DeErr>::new(slice),
        )
    }

    fn visit_string<DeErr>(self, mut value: alloc::string::String) -> Result<Self::Value, DeErr>
    where
        DeErr: serde::de::Error,
    {
        let overflowed = value.len() > self.max_bytes;
        if overflowed {
            let cut = overflow_str_prefix_len(&value, self.max_bytes);
            value.truncate(cut);
        }
        self.finish_witness(
            overflowed,
            serde::de::value::StringDeserializer::<DeErr>::new(value),
        )
    }
}

#[inline]
fn deserialize_capped_str_refined_with_err<'de, S, R, D, E, F>(
    deserializer: D,
    max_bytes: usize,
    overflow: StrCapOverflow,
    map_err: F,
) -> Result<Refined<S, R>, D::Error>
where
    S: StrCarrier + serde::Deserialize<'de>,
    R: Rule<S, Error = StringError>,
    D: serde::Deserializer<'de>,
    E: Display,
    F: FnMut(StringError) -> E,
{
    deserializer.deserialize_str(StrByteCapVisitor::<S, F, _, _> {
        max_bytes,
        overflow,
        map_err,
        finish: Refined::<S, R>::try_new,
        _marker: PhantomData,
    })
}

#[inline]
fn deserialize_capped_str_raw<'de, S, D, E, F>(
    deserializer: D,
    max_bytes: usize,
    overflow: StrCapOverflow,
    map_err: F,
) -> Result<S, D::Error>
where
    S: StrCarrier + serde::Deserialize<'de>,
    D: serde::Deserializer<'de>,
    E: Display,
    F: FnMut(StringError) -> E,
{
    deserializer.deserialize_str(StrByteCapVisitor::<S, F, _, _> {
        max_bytes,
        overflow,
        map_err,
        finish: Ok,
        _marker: PhantomData,
    })
}

#[inline]
fn deserialize_capped_str_with_witness<'de, S, D, E, F>(
    deserializer: D,
    max_bytes: usize,
    on_overflow: F,
) -> Result<S, D::Error>
where
    S: StrCarrier + serde::Deserialize<'de>,
    D: serde::Deserializer<'de>,
    E: Display,
    F: FnOnce(S) -> Result<S, E>,
{
    deserializer.deserialize_str(StrByteCapWitnessVisitor::<S, F> {
        max_bytes,
        on_overflow,
        _marker: PhantomData,
    })
}

impl<'de, S, const MIN: usize, const MAX: usize> DeserializeRule<'de, S> for LenChars<MIN, MAX>
where
    S: StrCarrier + serde::Deserialize<'de>,
{
    const HAS_STREAMING_CAP: bool = true;
    const STREAMING_CAP: Option<StreamingCap> =
        Some(StreamingCap::StrBytes(max_utf8_bytes_for_chars(MAX)));
    const PRESERVES_STREAMING_BOUND: bool = true;

    #[inline]
    fn deserialize_refined<D>(deserializer: D) -> Result<Refined<S, Self>, D::Error>
    where
        D: serde::Deserializer<'de>,
    {
        Self::deserialize_refined_with_err(deserializer, core::convert::identity)
    }

    #[inline]
    fn deserialize_refined_with_err<D, E, F>(
        deserializer: D,
        map_err: F,
    ) -> Result<Refined<S, Self>, D::Error>
    where
        S: serde::Deserialize<'de>,
        D: serde::Deserializer<'de>,
        E: Display,
        F: FnMut(Self::Error) -> E,
    {
        force_gate::<LenGate<MIN, MAX>>();
        deserialize_capped_str_refined_with_err::<S, Self, _, _, _>(
            deserializer,
            max_utf8_bytes_for_chars(MAX),
            StrCapOverflow::CharCount {
                reported_actual: saturating_inc_usize(MAX),
            },
            map_err,
        )
    }

    #[inline]
    fn deserialize_capped_raw<D, E, F>(deserializer: D, map_err: F) -> Result<S, D::Error>
    where
        S: serde::Deserialize<'de>,
        D: serde::Deserializer<'de>,
        E: Display,
        F: FnMut(Self::Error) -> E,
    {
        force_gate::<LenGate<MIN, MAX>>();
        deserialize_capped_str_raw(
            deserializer,
            max_utf8_bytes_for_chars(MAX),
            StrCapOverflow::CharCount {
                reported_actual: saturating_inc_usize(MAX),
            },
            map_err,
        )
    }

    #[inline]
    fn deserialize_capped_with_witness<D, E, F>(
        deserializer: D,
        on_overflow: F,
    ) -> Result<S, D::Error>
    where
        S: serde::Deserialize<'de>,
        D: serde::Deserializer<'de>,
        E: Display,
        F: FnOnce(S) -> Result<S, E>,
    {
        force_gate::<LenGate<MIN, MAX>>();
        deserialize_capped_str_with_witness(
            deserializer,
            max_utf8_bytes_for_chars(MAX),
            on_overflow,
        )
    }
}

impl<'de, S, const MIN: usize, const MAX: usize> DeserializeRule<'de, S> for LenBytes<MIN, MAX>
where
    S: StrCarrier + serde::Deserialize<'de>,
{
    const HAS_STREAMING_CAP: bool = true;
    const STREAMING_CAP: Option<StreamingCap> = Some(StreamingCap::StrBytes(MAX));
    const PRESERVES_STREAMING_BOUND: bool = true;

    #[inline]
    fn deserialize_refined<D>(deserializer: D) -> Result<Refined<S, Self>, D::Error>
    where
        D: serde::Deserializer<'de>,
    {
        Self::deserialize_refined_with_err(deserializer, core::convert::identity)
    }

    #[inline]
    fn deserialize_refined_with_err<D, E, F>(
        deserializer: D,
        map_err: F,
    ) -> Result<Refined<S, Self>, D::Error>
    where
        S: serde::Deserialize<'de>,
        D: serde::Deserializer<'de>,
        E: Display,
        F: FnMut(Self::Error) -> E,
    {
        force_gate::<LenGate<MIN, MAX>>();
        deserialize_capped_str_refined_with_err::<S, Self, _, _, _>(
            deserializer,
            MAX,
            StrCapOverflow::ByteLen,
            map_err,
        )
    }

    #[inline]
    fn deserialize_capped_raw<D, E, F>(deserializer: D, map_err: F) -> Result<S, D::Error>
    where
        S: serde::Deserialize<'de>,
        D: serde::Deserializer<'de>,
        E: Display,
        F: FnMut(Self::Error) -> E,
    {
        force_gate::<LenGate<MIN, MAX>>();
        deserialize_capped_str_raw(deserializer, MAX, StrCapOverflow::ByteLen, map_err)
    }

    #[inline]
    fn deserialize_capped_with_witness<D, E, F>(
        deserializer: D,
        on_overflow: F,
    ) -> Result<S, D::Error>
    where
        S: serde::Deserialize<'de>,
        D: serde::Deserializer<'de>,
        E: Display,
        F: FnOnce(S) -> Result<S, E>,
    {
        force_gate::<LenGate<MIN, MAX>>();
        deserialize_capped_str_with_witness(deserializer, MAX, on_overflow)
    }
}

impl<'de, S> DeserializeRule<'de, S> for NonEmpty
where
    S: StrCarrier + serde::Deserialize<'de>,
{
    const PRESERVES_STREAMING_BOUND: bool = true;

    #[inline]
    fn deserialize_refined<D>(deserializer: D) -> Result<Refined<S, Self>, D::Error>
    where
        D: serde::Deserializer<'de>,
    {
        parse_then_refine(deserializer)
    }
}

impl<'de, S, P> DeserializeRule<'de, S> for EachChar<P>
where
    S: StrCarrier + serde::Deserialize<'de>,
    P: CharPredicate,
{
    const PRESERVES_STREAMING_BOUND: bool = true;

    #[inline]
    fn deserialize_refined<D>(deserializer: D) -> Result<Refined<S, Self>, D::Error>
    where
        D: serde::Deserializer<'de>,
    {
        parse_then_refine(deserializer)
    }
}

impl<'de, S, P> DeserializeRule<'de, S> for FirstChar<P>
where
    S: StrCarrier + serde::Deserialize<'de>,
    P: CharPredicate,
{
    const PRESERVES_STREAMING_BOUND: bool = true;

    #[inline]
    fn deserialize_refined<D>(deserializer: D) -> Result<Refined<S, Self>, D::Error>
    where
        D: serde::Deserializer<'de>,
    {
        parse_then_refine(deserializer)
    }
}

#[cfg(feature = "hex")]
impl<'de, S, const LEN: usize> DeserializeRule<'de, S> for HexFixedLower<LEN>
where
    S: StrCarrier + serde::Deserialize<'de>,
{
    const HAS_STREAMING_CAP: bool = true;
    const STREAMING_CAP: Option<StreamingCap> = Some(StreamingCap::StrBytes(LEN));
    const PRESERVES_STREAMING_BOUND: bool = true;

    #[inline]
    fn deserialize_refined<D>(deserializer: D) -> Result<Refined<S, Self>, D::Error>
    where
        D: serde::Deserializer<'de>,
    {
        Self::deserialize_refined_with_err(deserializer, core::convert::identity)
    }

    #[inline]
    fn deserialize_refined_with_err<D, E, F>(
        deserializer: D,
        map_err: F,
    ) -> Result<Refined<S, Self>, D::Error>
    where
        S: serde::Deserialize<'de>,
        D: serde::Deserializer<'de>,
        E: Display,
        F: FnMut(Self::Error) -> E,
    {
        force_gate::<EvenHexLenGate<LEN>>();
        deserialize_capped_str_refined_with_err::<S, Self, _, _, _>(
            deserializer,
            LEN,
            StrCapOverflow::HexLen,
            map_err,
        )
    }

    #[inline]
    fn deserialize_capped_raw<D, E, F>(deserializer: D, map_err: F) -> Result<S, D::Error>
    where
        S: serde::Deserialize<'de>,
        D: serde::Deserializer<'de>,
        E: Display,
        F: FnMut(Self::Error) -> E,
    {
        force_gate::<EvenHexLenGate<LEN>>();
        deserialize_capped_str_raw(deserializer, LEN, StrCapOverflow::HexLen, map_err)
    }

    #[inline]
    fn deserialize_capped_with_witness<D, E, F>(
        deserializer: D,
        on_overflow: F,
    ) -> Result<S, D::Error>
    where
        S: serde::Deserialize<'de>,
        D: serde::Deserializer<'de>,
        E: Display,
        F: FnOnce(S) -> Result<S, E>,
    {
        force_gate::<EvenHexLenGate<LEN>>();
        deserialize_capped_str_with_witness(deserializer, LEN, on_overflow)
    }
}

#[cfg(feature = "hex")]
impl<'de, S, const LEN: usize> DeserializeRule<'de, S> for HexFixedAny<LEN>
where
    S: StrCarrier + serde::Deserialize<'de>,
{
    const HAS_STREAMING_CAP: bool = true;
    const STREAMING_CAP: Option<StreamingCap> = Some(StreamingCap::StrBytes(LEN));
    const PRESERVES_STREAMING_BOUND: bool = true;

    #[inline]
    fn deserialize_refined<D>(deserializer: D) -> Result<Refined<S, Self>, D::Error>
    where
        D: serde::Deserializer<'de>,
    {
        Self::deserialize_refined_with_err(deserializer, core::convert::identity)
    }

    #[inline]
    fn deserialize_refined_with_err<D, E, F>(
        deserializer: D,
        map_err: F,
    ) -> Result<Refined<S, Self>, D::Error>
    where
        S: serde::Deserialize<'de>,
        D: serde::Deserializer<'de>,
        E: Display,
        F: FnMut(Self::Error) -> E,
    {
        force_gate::<EvenHexLenGate<LEN>>();
        deserialize_capped_str_refined_with_err::<S, Self, _, _, _>(
            deserializer,
            LEN,
            StrCapOverflow::HexLen,
            map_err,
        )
    }

    #[inline]
    fn deserialize_capped_raw<D, E, F>(deserializer: D, map_err: F) -> Result<S, D::Error>
    where
        S: serde::Deserialize<'de>,
        D: serde::Deserializer<'de>,
        E: Display,
        F: FnMut(Self::Error) -> E,
    {
        force_gate::<EvenHexLenGate<LEN>>();
        deserialize_capped_str_raw(deserializer, LEN, StrCapOverflow::HexLen, map_err)
    }

    #[inline]
    fn deserialize_capped_with_witness<D, E, F>(
        deserializer: D,
        on_overflow: F,
    ) -> Result<S, D::Error>
    where
        S: serde::Deserialize<'de>,
        D: serde::Deserializer<'de>,
        E: Display,
        F: FnOnce(S) -> Result<S, E>,
    {
        force_gate::<EvenHexLenGate<LEN>>();
        deserialize_capped_str_with_witness(deserializer, LEN, on_overflow)
    }
}

impl<'de, S, R> DeserializeRule<'de, S> for Trim<R>
where
    S: StableModel + serde::Deserialize<'de>,
    Self: Rule<S>,
    <Self as SpecRule<S>>::Error: Display,
{
    #[inline]
    fn deserialize_refined<D>(deserializer: D) -> Result<Refined<S, Self>, D::Error>
    where
        D: serde::Deserializer<'de>,
    {
        parse_then_refine(deserializer)
    }
}

#[inline]
fn deserialize_case_fold_refined_with_err<'de, S, R, Whole, D, Out, F>(
    deserializer: D,
    mut map_err: F,
) -> Result<Refined<S, Whole>, D::Error>
where
    S: StableModel + serde::Deserialize<'de>,
    R: DeserializeRule<'de, S>,
    Whole: Rule<S, Error = R::Error>,
    D: serde::Deserializer<'de>,
    Out: Display,
    F: FnMut(R::Error) -> Out,
{
    let raw = R::deserialize_capped_raw(deserializer, &mut map_err)?;
    Refined::<S, Whole>::try_new(raw).map_err(|err| serde::de::Error::custom(map_err(err)))
}

impl<'de, S, R> DeserializeRule<'de, S> for AsciiLowercase<R>
where
    S: StableModel + serde::Deserialize<'de>,
    R: DeserializeRule<'de, S>,
    Self: Rule<S, Error = R::Error>,
    <Self as SpecRule<S>>::Error: Display,
{
    const STREAMING_CAP: Option<StreamingCap> = R::STREAMING_CAP;
    const HAS_STREAMING_CAP: bool = Self::STREAMING_CAP.is_some();
    const PRESERVES_STREAMING_BOUND: bool = R::PRESERVES_STREAMING_BOUND;

    #[inline]
    fn deserialize_refined<D>(deserializer: D) -> Result<Refined<S, Self>, D::Error>
    where
        D: serde::Deserializer<'de>,
    {
        Self::deserialize_refined_with_err(deserializer, core::convert::identity)
    }

    #[inline]
    fn deserialize_refined_with_err<D, Out, F>(
        deserializer: D,
        map_err: F,
    ) -> Result<Refined<S, Self>, D::Error>
    where
        S: serde::Deserialize<'de>,
        D: serde::Deserializer<'de>,
        Out: Display,
        F: FnMut(Self::Error) -> Out,
    {
        deserialize_case_fold_refined_with_err::<S, R, Self, _, _, _>(deserializer, map_err)
    }

    #[inline]
    fn deserialize_capped_raw<D, Out, F>(deserializer: D, map_err: F) -> Result<S, D::Error>
    where
        S: serde::Deserialize<'de>,
        D: serde::Deserializer<'de>,
        Out: Display,
        F: FnMut(Self::Error) -> Out,
    {
        R::deserialize_capped_raw(deserializer, map_err)
    }

    #[inline]
    fn deserialize_capped_with_witness<D, Out, F>(
        deserializer: D,
        on_overflow: F,
    ) -> Result<S, D::Error>
    where
        S: serde::Deserialize<'de>,
        D: serde::Deserializer<'de>,
        Out: Display,
        F: FnOnce(S) -> Result<S, Out>,
    {
        R::deserialize_capped_with_witness(deserializer, on_overflow)
    }
}

impl<'de, S, R> DeserializeRule<'de, S> for AsciiUppercase<R>
where
    S: StableModel + serde::Deserialize<'de>,
    R: DeserializeRule<'de, S>,
    Self: Rule<S, Error = R::Error>,
    <Self as SpecRule<S>>::Error: Display,
{
    const STREAMING_CAP: Option<StreamingCap> = R::STREAMING_CAP;
    const HAS_STREAMING_CAP: bool = Self::STREAMING_CAP.is_some();
    const PRESERVES_STREAMING_BOUND: bool = R::PRESERVES_STREAMING_BOUND;

    #[inline]
    fn deserialize_refined<D>(deserializer: D) -> Result<Refined<S, Self>, D::Error>
    where
        D: serde::Deserializer<'de>,
    {
        Self::deserialize_refined_with_err(deserializer, core::convert::identity)
    }

    #[inline]
    fn deserialize_refined_with_err<D, Out, F>(
        deserializer: D,
        map_err: F,
    ) -> Result<Refined<S, Self>, D::Error>
    where
        S: serde::Deserialize<'de>,
        D: serde::Deserializer<'de>,
        Out: Display,
        F: FnMut(Self::Error) -> Out,
    {
        deserialize_case_fold_refined_with_err::<S, R, Self, _, _, _>(deserializer, map_err)
    }

    #[inline]
    fn deserialize_capped_raw<D, Out, F>(deserializer: D, map_err: F) -> Result<S, D::Error>
    where
        S: serde::Deserialize<'de>,
        D: serde::Deserializer<'de>,
        Out: Display,
        F: FnMut(Self::Error) -> Out,
    {
        R::deserialize_capped_raw(deserializer, map_err)
    }

    #[inline]
    fn deserialize_capped_with_witness<D, Out, F>(
        deserializer: D,
        on_overflow: F,
    ) -> Result<S, D::Error>
    where
        S: serde::Deserialize<'de>,
        D: serde::Deserializer<'de>,
        Out: Display,
        F: FnOnce(S) -> Result<S, Out>,
    {
        R::deserialize_capped_with_witness(deserializer, on_overflow)
    }
}

// ─── Layer 1 collection rules (streaming `LenItems` via `StreamingSeqBound`) ─

/// Upper byte budget (`1 MiB`) for speculative `Vec::with_capacity`
/// pre-allocation from wire `SeqAccess::size_hint` (`VS-TCB-02`), matching
/// `serde::de::size_hint::cautious` so a forged hint with a large `MAX` or
/// wide element type cannot panic with capacity overflow or trigger multi-GB
/// allocations on an empty sequence.
const MAX_PREALLOC_BYTES: usize = 0x0010_0000;

/// Compute a cautious initial `Vec<T>` capacity bounded by both `max_items`
/// and [`MAX_PREALLOC_BYTES`] (`VS-TCB-02`).
#[inline]
fn cautious_vec_capacity<T>(hint: Option<usize>, max_items: usize) -> usize {
    let elem_bytes = size_of::<T>().max(1);
    #[expect(
        clippy::arithmetic_side_effects,
        clippy::integer_division,
        clippy::integer_division_remainder_used,
        reason = "elem_bytes >= 1 precludes division by zero; floor division conservatively bounds pre-allocation bytes"
    )]
    let max_by_bytes = MAX_PREALLOC_BYTES / elem_bytes;
    hint.unwrap_or(0).min(max_items).min(max_by_bytes)
}

struct LenItemsSeqVisitor<T, F, G, Out, const MIN: usize, const MAX: usize> {
    map_err: F,
    finish: G,
    _marker: PhantomData<fn() -> (T, Out)>,
}

impl<'de, T, E, F, G, Out, const MIN: usize, const MAX: usize> serde::de::Visitor<'de>
    for LenItemsSeqVisitor<T, F, G, Out, MIN, MAX>
where
    T: StableModel + serde::Deserialize<'de>,
    E: Display,
    F: FnMut(CollectionError<Infallible>) -> E,
    G: FnOnce(Vec<T>) -> Result<Out, CollectionError<Infallible>>,
{
    type Value = Out;

    fn expecting(&self, formatter: &mut Formatter<'_>) -> fmt::Result {
        formatter.write_str("a sequence")
    }

    fn visit_seq<A>(mut self, mut seq: A) -> Result<Self::Value, A::Error>
    where
        A: serde::de::SeqAccess<'de>,
    {
        let mut bound = StreamingSeqBound::<MIN, MAX>::new();
        // Clamp attacker-supplied `size_hint` to both `MAX` and the cautious
        // 1 MiB byte budget so a forged hint cannot trigger capacity overflow
        // or multi-GB pre-allocation (`VS-TCB-02`).
        let mut items: Vec<T> =
            Vec::with_capacity(cautious_vec_capacity::<T>(seq.size_hint(), MAX));

        loop {
            match bound.step_item() {
                SeqStreamStep::Accept => match seq.next_element::<T>()? {
                    Some(item) => items.push(item),
                    None => break,
                },
                SeqStreamStep::Drain => {
                    if seq.next_element::<serde::de::IgnoredAny>()?.is_some() {
                        // Overflow at `MAX + 1`: abort immediately without
                        // decoding `T` or scanning any remaining elements.
                        let err: CollectionError<Infallible> = CollectionError::LenOutOfRange {
                            actual: saturating_inc_usize(MAX),
                        };
                        return Err(serde::de::Error::custom((self.map_err)(err)));
                    }
                    break;
                }
            }
        }

        (self.finish)(items).map_err(|err| serde::de::Error::custom((self.map_err)(err)))
    }
}

struct LenItemsWitnessVisitor<T, F, const MIN: usize, const MAX: usize> {
    on_overflow: F,
    _marker: PhantomData<fn() -> T>,
}

impl<'de, T, E, F, const MIN: usize, const MAX: usize> serde::de::Visitor<'de>
    for LenItemsWitnessVisitor<T, F, MIN, MAX>
where
    T: StableModel + serde::Deserialize<'de>,
    E: Display,
    F: FnOnce(Vec<T>) -> Result<Vec<T>, E>,
{
    type Value = Vec<T>;

    fn expecting(&self, formatter: &mut Formatter<'_>) -> fmt::Result {
        formatter.write_str("a sequence")
    }

    fn visit_seq<A>(self, mut seq: A) -> Result<Self::Value, A::Error>
    where
        A: serde::de::SeqAccess<'de>,
    {
        let mut bound = StreamingSeqBound::<MIN, MAX>::new();
        let mut items: Vec<T> =
            Vec::with_capacity(cautious_vec_capacity::<T>(seq.size_hint(), MAX));

        loop {
            match bound.step_item() {
                SeqStreamStep::Accept => match seq.next_element::<T>()? {
                    Some(item) => items.push(item),
                    None => return Ok(items),
                },
                SeqStreamStep::Drain => {
                    if let Some(item) = seq.next_element::<T>()? {
                        items.push(item);
                        return (self.on_overflow)(items).map_err(serde::de::Error::custom);
                    }
                    return Ok(items);
                }
            }
        }
    }
}

impl<'de, T, const MIN: usize, const MAX: usize> DeserializeRule<'de, Vec<T>> for LenItems<MIN, MAX>
where
    T: StableModel + serde::Deserialize<'de>,
{
    const HAS_STREAMING_CAP: bool = true;
    const STREAMING_CAP: Option<StreamingCap> = Some(StreamingCap::Seq(MAX));
    const PRESERVES_STREAMING_BOUND: bool = true;

    #[inline]
    fn deserialize_refined<D>(deserializer: D) -> Result<Refined<Vec<T>, Self>, D::Error>
    where
        D: serde::Deserializer<'de>,
    {
        Self::deserialize_refined_with_err(deserializer, core::convert::identity)
    }

    #[inline]
    fn deserialize_refined_with_err<D, E, F>(
        deserializer: D,
        map_err: F,
    ) -> Result<Refined<Vec<T>, Self>, D::Error>
    where
        Vec<T>: serde::Deserialize<'de>,
        D: serde::Deserializer<'de>,
        E: Display,
        F: FnMut(Self::Error) -> E,
    {
        // Force `BoundOrderGate<MIN, MAX>` before reading any wire tokens.
        let _gate = StreamingSeqBound::<MIN, MAX>::new();
        deserializer.deserialize_seq(LenItemsSeqVisitor::<T, F, _, _, MIN, MAX> {
            map_err,
            finish: Refined::<Vec<T>, Self>::try_new,
            _marker: PhantomData,
        })
    }

    #[inline]
    fn deserialize_capped_raw<D, E, F>(deserializer: D, map_err: F) -> Result<Vec<T>, D::Error>
    where
        Vec<T>: serde::Deserialize<'de>,
        D: serde::Deserializer<'de>,
        E: Display,
        F: FnMut(Self::Error) -> E,
    {
        // Force `BoundOrderGate<MIN, MAX>` before reading any wire tokens.
        let _gate = StreamingSeqBound::<MIN, MAX>::new();
        deserializer.deserialize_seq(LenItemsSeqVisitor::<T, F, _, _, MIN, MAX> {
            map_err,
            finish: Ok,
            _marker: PhantomData,
        })
    }

    #[inline]
    fn deserialize_capped_with_witness<D, E, F>(
        deserializer: D,
        on_overflow: F,
    ) -> Result<Vec<T>, D::Error>
    where
        Vec<T>: serde::Deserialize<'de>,
        D: serde::Deserializer<'de>,
        E: Display,
        F: FnOnce(Vec<T>) -> Result<Vec<T>, E>,
    {
        // Force `BoundOrderGate<MIN, MAX>` before reading any wire tokens.
        let _gate = StreamingSeqBound::<MIN, MAX>::new();
        deserializer.deserialize_seq(LenItemsWitnessVisitor::<T, F, MIN, MAX> {
            on_overflow,
            _marker: PhantomData,
        })
    }
}

impl<'de, T, R> DeserializeRule<'de, Vec<T>> for AllItems<R>
where
    T: StableModel + serde::Deserialize<'de>,
    R: Rule<T>,
    R::Error: Display,
{
    const PRESERVES_STREAMING_BOUND: bool = true;

    #[inline]
    fn deserialize_refined<D>(deserializer: D) -> Result<Refined<Vec<T>, Self>, D::Error>
    where
        D: serde::Deserializer<'de>,
    {
        parse_then_refine(deserializer)
    }
}

impl<'de, T, K> DeserializeRule<'de, Vec<T>> for UniqueByKey<K>
where
    T: StableModel + serde::Deserialize<'de>,
    K: KeyFn<T>,
    K::Key: VerifiedEq,
{
    const PRESERVES_STREAMING_BOUND: bool = true;

    #[inline]
    fn deserialize_refined<D>(deserializer: D) -> Result<Refined<Vec<T>, Self>, D::Error>
    where
        D: serde::Deserializer<'de>,
    {
        parse_then_refine(deserializer)
    }
}

impl<'de, T> DeserializeRule<'de, Vec<T>> for Distinct
where
    T: StableModel + VerifiedEq + serde::Deserialize<'de>,
{
    const PRESERVES_STREAMING_BOUND: bool = true;

    #[inline]
    fn deserialize_refined<D>(deserializer: D) -> Result<Refined<Vec<T>, Self>, D::Error>
    where
        D: serde::Deserializer<'de>,
    {
        parse_then_refine(deserializer)
    }
}

impl<'de, T, K> DeserializeRule<'de, Vec<T>> for Sorted<K>
where
    T: StableModel + serde::Deserialize<'de>,
    K: KeyFn<T>,
    K::Key: VerifiedOrd,
{
    const PRESERVES_STREAMING_BOUND: bool = true;

    #[inline]
    fn deserialize_refined<D>(deserializer: D) -> Result<Refined<Vec<T>, Self>, D::Error>
    where
        D: serde::Deserializer<'de>,
    {
        parse_then_refine(deserializer)
    }
}

impl<'de, T, P> DeserializeRule<'de, Vec<T>> for NoneOf<P>
where
    T: StableModel + serde::Deserialize<'de>,
    P: ItemPredicate<T>,
{
    const PRESERVES_STREAMING_BOUND: bool = true;

    #[inline]
    fn deserialize_refined<D>(deserializer: D) -> Result<Refined<Vec<T>, Self>, D::Error>
    where
        D: serde::Deserializer<'de>,
    {
        parse_then_refine(deserializer)
    }
}

impl<'de, T, P> DeserializeRule<'de, Vec<T>> for AnyOf<P>
where
    T: StableModel + serde::Deserialize<'de>,
    P: ItemPredicate<T>,
{
    const PRESERVES_STREAMING_BOUND: bool = true;

    #[inline]
    fn deserialize_refined<D>(deserializer: D) -> Result<Refined<Vec<T>, Self>, D::Error>
    where
        D: serde::Deserializer<'de>,
    {
        parse_then_refine(deserializer)
    }
}

// ─── Layer 1 map rules (streaming `LenEntries` via `StreamingMapBound`) ──────

type MapVisitorMarker<K, V, Out> = PhantomData<fn() -> (K, V, Out)>;

struct LenEntriesMapVisitor<K, V, F, G, Out, const MIN: usize, const MAX: usize> {
    map_err: F,
    finish: G,
    _marker: MapVisitorMarker<K, V, Out>,
}

impl<'de, K, V, E, F, G, Out, const MIN: usize, const MAX: usize> serde::de::Visitor<'de>
    for LenEntriesMapVisitor<K, V, F, G, Out, MIN, MAX>
where
    K: VerifiedBTreeKey + VerifiedClone + serde::Deserialize<'de>,
    V: StableModel + serde::Deserialize<'de>,
    E: Display,
    F: FnMut(MapError<Infallible, Infallible>) -> E,
    G: FnOnce(BTreeMap<K, V>) -> Result<Out, MapError<Infallible, Infallible>>,
{
    type Value = Out;

    fn expecting(&self, formatter: &mut Formatter<'_>) -> fmt::Result {
        formatter.write_str("a map")
    }

    fn visit_map<A>(mut self, mut access: A) -> Result<Self::Value, A::Error>
    where
        A: serde::de::MapAccess<'de>,
    {
        let mut bound = StreamingMapBound::<K, MIN, MAX>::new();
        let mut entries: BTreeMap<K, V> = BTreeMap::new();

        while let Some(key) = access.next_key::<K>()? {
            match bound.step_key(key.verified_clone()) {
                MapStreamStep::Insert | MapStreamStep::Overwrite => {
                    let value = access.next_value::<V>()?;
                    let _prev = entries.insert(key, value);
                }
                MapStreamStep::Drain => {
                    // Distinct-key count just exceeded `MAX`: abort immediately
                    // without decoding the `(MAX + 1)`-th value or any tail
                    // entries (`VS-CORE-07`, `VS-TCB-02`).
                    let err: MapError<Infallible, Infallible> = MapError::LenOutOfRange {
                        actual: saturating_inc_usize(MAX),
                    };
                    return Err(serde::de::Error::custom((self.map_err)(err)));
                }
                MapStreamStep::WireCapExceeded => {
                    // Total wire entries exceeded `max_map_wire_entries(MAX)`
                    // via duplicate-key flooding: abort immediately without
                    // decoding the overflowing value or any tail entries, and
                    // without forging `MapError::LenOutOfRange`.
                    return Err(serde::de::Error::custom(
                        StreamBoundError::WireCapExceeded {
                            max_wire_entries: max_map_wire_entries(MAX),
                        },
                    ));
                }
            }
        }

        (self.finish)(entries).map_err(|err| serde::de::Error::custom((self.map_err)(err)))
    }
}

struct LenEntriesWitnessVisitor<K, V, F, const MIN: usize, const MAX: usize> {
    on_overflow: F,
    _marker: PhantomData<fn() -> (K, V)>,
}

impl<'de, K, V, E, F, const MIN: usize, const MAX: usize> serde::de::Visitor<'de>
    for LenEntriesWitnessVisitor<K, V, F, MIN, MAX>
where
    K: VerifiedBTreeKey + VerifiedClone + serde::Deserialize<'de>,
    V: StableModel + serde::Deserialize<'de>,
    E: Display,
    F: FnOnce(BTreeMap<K, V>) -> Result<BTreeMap<K, V>, E>,
{
    type Value = BTreeMap<K, V>;

    fn expecting(&self, formatter: &mut Formatter<'_>) -> fmt::Result {
        formatter.write_str("a map")
    }

    fn visit_map<A>(self, mut access: A) -> Result<Self::Value, A::Error>
    where
        A: serde::de::MapAccess<'de>,
    {
        let mut bound = StreamingMapBound::<K, MIN, MAX>::new();
        let mut entries: BTreeMap<K, V> = BTreeMap::new();

        while let Some(key) = access.next_key::<K>()? {
            match bound.step_key(key.verified_clone()) {
                MapStreamStep::Insert | MapStreamStep::Overwrite => {
                    let value = access.next_value::<V>()?;
                    let _prev = entries.insert(key, value);
                }
                MapStreamStep::Drain => {
                    let value = access.next_value::<V>()?;
                    let _prev = entries.insert(key, value);
                    return (self.on_overflow)(entries).map_err(serde::de::Error::custom);
                }
                MapStreamStep::WireCapExceeded => {
                    return Err(serde::de::Error::custom(
                        StreamBoundError::WireCapExceeded {
                            max_wire_entries: max_map_wire_entries(MAX),
                        },
                    ));
                }
            }
        }

        Ok(entries)
    }
}

impl<'de, K, V, const MIN: usize, const MAX: usize> DeserializeRule<'de, BTreeMap<K, V>>
    for LenEntries<MIN, MAX>
where
    K: VerifiedBTreeKey + VerifiedClone + serde::Deserialize<'de>,
    V: StableModel + serde::Deserialize<'de>,
{
    const HAS_STREAMING_CAP: bool = true;
    const STREAMING_CAP: Option<StreamingCap> = Some(StreamingCap::Map(MAX));
    const PRESERVES_STREAMING_BOUND: bool = true;

    #[inline]
    fn deserialize_refined<D>(deserializer: D) -> Result<Refined<BTreeMap<K, V>, Self>, D::Error>
    where
        D: serde::Deserializer<'de>,
    {
        Self::deserialize_refined_with_err(deserializer, core::convert::identity)
    }

    #[inline]
    fn deserialize_refined_with_err<D, E, F>(
        deserializer: D,
        map_err: F,
    ) -> Result<Refined<BTreeMap<K, V>, Self>, D::Error>
    where
        BTreeMap<K, V>: serde::Deserialize<'de>,
        D: serde::Deserializer<'de>,
        E: Display,
        F: FnMut(Self::Error) -> E,
    {
        // Force `BoundOrderGate<MIN, MAX>` before reading any wire tokens.
        let _gate = StreamingMapBound::<K, MIN, MAX>::new();
        deserializer.deserialize_map(LenEntriesMapVisitor::<K, V, F, _, _, MIN, MAX> {
            map_err,
            finish: Refined::<BTreeMap<K, V>, Self>::try_new,
            _marker: PhantomData,
        })
    }

    #[inline]
    fn deserialize_capped_raw<D, E, F>(
        deserializer: D,
        map_err: F,
    ) -> Result<BTreeMap<K, V>, D::Error>
    where
        BTreeMap<K, V>: serde::Deserialize<'de>,
        D: serde::Deserializer<'de>,
        E: Display,
        F: FnMut(Self::Error) -> E,
    {
        // Force `BoundOrderGate<MIN, MAX>` before reading any wire tokens.
        let _gate = StreamingMapBound::<K, MIN, MAX>::new();
        deserializer.deserialize_map(LenEntriesMapVisitor::<K, V, F, _, _, MIN, MAX> {
            map_err,
            finish: Ok,
            _marker: PhantomData,
        })
    }

    #[inline]
    fn deserialize_capped_with_witness<D, E, F>(
        deserializer: D,
        on_overflow: F,
    ) -> Result<BTreeMap<K, V>, D::Error>
    where
        BTreeMap<K, V>: serde::Deserialize<'de>,
        D: serde::Deserializer<'de>,
        E: Display,
        F: FnOnce(BTreeMap<K, V>) -> Result<BTreeMap<K, V>, E>,
    {
        // Force `BoundOrderGate<MIN, MAX>` before reading any wire tokens.
        let _gate = StreamingMapBound::<K, MIN, MAX>::new();
        deserializer.deserialize_map(LenEntriesWitnessVisitor::<K, V, F, MIN, MAX> {
            on_overflow,
            _marker: PhantomData,
        })
    }
}

impl<'de, K, V, R> DeserializeRule<'de, BTreeMap<K, V>> for AllKeys<R>
where
    K: VerifiedBTreeKey + serde::Deserialize<'de>,
    V: StableModel + serde::Deserialize<'de>,
    R: PureFilter<K>,
    R::Error: Display,
{
    const PRESERVES_STREAMING_BOUND: bool = true;

    #[inline]
    fn deserialize_refined<D>(deserializer: D) -> Result<Refined<BTreeMap<K, V>, Self>, D::Error>
    where
        D: serde::Deserializer<'de>,
    {
        parse_then_refine(deserializer)
    }
}

impl<'de, K, V, R> DeserializeRule<'de, BTreeMap<K, V>> for AllValues<R>
where
    K: VerifiedBTreeKey + serde::Deserialize<'de>,
    V: StableModel + serde::Deserialize<'de>,
    R: Rule<V>,
    R::Error: Display,
{
    const PRESERVES_STREAMING_BOUND: bool = true;

    #[inline]
    fn deserialize_refined<D>(deserializer: D) -> Result<Refined<BTreeMap<K, V>, Self>, D::Error>
    where
        D: serde::Deserializer<'de>,
    {
        parse_then_refine(deserializer)
    }
}

impl<'de, const MIN: usize, const MAX: usize, K, V, KR, VR> DeserializeRule<'de, BTreeMap<K, V>>
    for AllMap<(LenEntries<MIN, MAX>, AllKeys<KR>, AllValues<VR>)>
where
    K: VerifiedBTreeKey + VerifiedClone + serde::Deserialize<'de>,
    V: StableModel + serde::Deserialize<'de>,
    KR: PureFilter<K>,
    KR::Error: Display,
    VR: Rule<V>,
    VR::Error: Display,
{
    const HAS_STREAMING_CAP: bool = true;
    const STREAMING_CAP: Option<StreamingCap> = Some(StreamingCap::Map(MAX));
    const PRESERVES_STREAMING_BOUND: bool = true;

    #[inline]
    fn deserialize_refined<D>(deserializer: D) -> Result<Refined<BTreeMap<K, V>, Self>, D::Error>
    where
        D: serde::Deserializer<'de>,
    {
        Self::deserialize_refined_with_err(deserializer, core::convert::identity)
    }

    #[inline]
    fn deserialize_refined_with_err<D, E, F>(
        deserializer: D,
        mut map_err: F,
    ) -> Result<Refined<BTreeMap<K, V>, Self>, D::Error>
    where
        BTreeMap<K, V>: serde::Deserialize<'de>,
        D: serde::Deserializer<'de>,
        E: Display,
        F: FnMut(Self::Error) -> E,
    {
        let left = LenEntries::<MIN, MAX>::deserialize_refined_with_err(deserializer, |err| {
            map_err(MapLenLift::lift(err))
        })?;
        Self::refine_after_len(left).map_err(|err| serde::de::Error::custom(map_err(err)))
    }

    #[inline]
    fn deserialize_capped_raw<D, E, F>(
        deserializer: D,
        mut map_err: F,
    ) -> Result<BTreeMap<K, V>, D::Error>
    where
        BTreeMap<K, V>: serde::Deserialize<'de>,
        D: serde::Deserializer<'de>,
        E: Display,
        F: FnMut(Self::Error) -> E,
    {
        LenEntries::<MIN, MAX>::deserialize_capped_raw(deserializer, |err| {
            map_err(MapLenLift::lift(err))
        })
    }

    #[inline]
    fn deserialize_capped_with_witness<D, E, F>(
        deserializer: D,
        on_overflow: F,
    ) -> Result<BTreeMap<K, V>, D::Error>
    where
        BTreeMap<K, V>: serde::Deserialize<'de>,
        D: serde::Deserializer<'de>,
        E: Display,
        F: FnOnce(BTreeMap<K, V>) -> Result<BTreeMap<K, V>, E>,
    {
        LenEntries::<MIN, MAX>::deserialize_capped_with_witness(deserializer, on_overflow)
    }
}

impl<'de, const MIN: usize, const MAX: usize, K, V, KR> DeserializeRule<'de, BTreeMap<K, V>>
    for AllMap<(LenEntries<MIN, MAX>, AllKeys<KR>)>
where
    K: VerifiedBTreeKey + VerifiedClone + serde::Deserialize<'de>,
    V: StableModel + serde::Deserialize<'de>,
    KR: PureFilter<K>,
    KR::Error: Display,
{
    const HAS_STREAMING_CAP: bool = true;
    const STREAMING_CAP: Option<StreamingCap> = Some(StreamingCap::Map(MAX));
    const PRESERVES_STREAMING_BOUND: bool = true;

    #[inline]
    fn deserialize_refined<D>(deserializer: D) -> Result<Refined<BTreeMap<K, V>, Self>, D::Error>
    where
        D: serde::Deserializer<'de>,
    {
        Self::deserialize_refined_with_err(deserializer, core::convert::identity)
    }

    #[inline]
    fn deserialize_refined_with_err<D, E, F>(
        deserializer: D,
        mut map_err: F,
    ) -> Result<Refined<BTreeMap<K, V>, Self>, D::Error>
    where
        BTreeMap<K, V>: serde::Deserialize<'de>,
        D: serde::Deserializer<'de>,
        E: Display,
        F: FnMut(Self::Error) -> E,
    {
        let left = LenEntries::<MIN, MAX>::deserialize_refined_with_err(deserializer, |err| {
            map_err(MapLenLift::lift(err))
        })?;
        Self::refine_after_len(left).map_err(|err| serde::de::Error::custom(map_err(err)))
    }

    #[inline]
    fn deserialize_capped_raw<D, E, F>(
        deserializer: D,
        mut map_err: F,
    ) -> Result<BTreeMap<K, V>, D::Error>
    where
        BTreeMap<K, V>: serde::Deserialize<'de>,
        D: serde::Deserializer<'de>,
        E: Display,
        F: FnMut(Self::Error) -> E,
    {
        LenEntries::<MIN, MAX>::deserialize_capped_raw(deserializer, |err| {
            map_err(MapLenLift::lift(err))
        })
    }

    #[inline]
    fn deserialize_capped_with_witness<D, E, F>(
        deserializer: D,
        on_overflow: F,
    ) -> Result<BTreeMap<K, V>, D::Error>
    where
        BTreeMap<K, V>: serde::Deserialize<'de>,
        D: serde::Deserializer<'de>,
        E: Display,
        F: FnOnce(BTreeMap<K, V>) -> Result<BTreeMap<K, V>, E>,
    {
        LenEntries::<MIN, MAX>::deserialize_capped_with_witness(deserializer, on_overflow)
    }
}

impl<'de, const MIN: usize, const MAX: usize, K, V, VR> DeserializeRule<'de, BTreeMap<K, V>>
    for AllMap<(LenEntries<MIN, MAX>, AllValues<VR>)>
where
    K: VerifiedBTreeKey + VerifiedClone + serde::Deserialize<'de>,
    V: StableModel + serde::Deserialize<'de>,
    VR: Rule<V>,
    VR::Error: Display,
{
    const HAS_STREAMING_CAP: bool = true;
    const STREAMING_CAP: Option<StreamingCap> = Some(StreamingCap::Map(MAX));
    const PRESERVES_STREAMING_BOUND: bool = true;

    #[inline]
    fn deserialize_refined<D>(deserializer: D) -> Result<Refined<BTreeMap<K, V>, Self>, D::Error>
    where
        D: serde::Deserializer<'de>,
    {
        Self::deserialize_refined_with_err(deserializer, core::convert::identity)
    }

    #[inline]
    fn deserialize_refined_with_err<D, E, F>(
        deserializer: D,
        mut map_err: F,
    ) -> Result<Refined<BTreeMap<K, V>, Self>, D::Error>
    where
        BTreeMap<K, V>: serde::Deserialize<'de>,
        D: serde::Deserializer<'de>,
        E: Display,
        F: FnMut(Self::Error) -> E,
    {
        let left = LenEntries::<MIN, MAX>::deserialize_refined_with_err(deserializer, |err| {
            map_err(MapLenLift::lift(err))
        })?;
        Self::refine_after_len(left).map_err(|err| serde::de::Error::custom(map_err(err)))
    }

    #[inline]
    fn deserialize_capped_raw<D, E, F>(
        deserializer: D,
        mut map_err: F,
    ) -> Result<BTreeMap<K, V>, D::Error>
    where
        BTreeMap<K, V>: serde::Deserialize<'de>,
        D: serde::Deserializer<'de>,
        E: Display,
        F: FnMut(Self::Error) -> E,
    {
        LenEntries::<MIN, MAX>::deserialize_capped_raw(deserializer, |err| {
            map_err(MapLenLift::lift(err))
        })
    }

    #[inline]
    fn deserialize_capped_with_witness<D, E, F>(
        deserializer: D,
        on_overflow: F,
    ) -> Result<BTreeMap<K, V>, D::Error>
    where
        BTreeMap<K, V>: serde::Deserialize<'de>,
        D: serde::Deserializer<'de>,
        E: Display,
        F: FnOnce(BTreeMap<K, V>) -> Result<BTreeMap<K, V>, E>,
    {
        LenEntries::<MIN, MAX>::deserialize_capped_with_witness(deserializer, on_overflow)
    }
}

impl<'de, K, V, KR, VR> DeserializeRule<'de, BTreeMap<K, V>>
    for AllMap<(AllKeys<KR>, AllValues<VR>)>
where
    K: VerifiedBTreeKey + serde::Deserialize<'de>,
    V: StableModel + serde::Deserialize<'de>,
    KR: PureFilter<K>,
    KR::Error: Display,
    VR: Rule<V>,
    VR::Error: Display,
{
    const PRESERVES_STREAMING_BOUND: bool = true;

    #[inline]
    fn deserialize_refined<D>(deserializer: D) -> Result<Refined<BTreeMap<K, V>, Self>, D::Error>
    where
        D: serde::Deserializer<'de>,
    {
        parse_then_refine(deserializer)
    }
}

// ─── Layer 1 duration, net, and path rules ───────────────────────────────────

impl<'de, const MIN_NANOS: u128> DeserializeRule<'de, Duration> for DurationAtLeast<MIN_NANOS> {
    #[inline]
    fn deserialize_refined<D>(deserializer: D) -> Result<Refined<Duration, Self>, D::Error>
    where
        D: serde::Deserializer<'de>,
    {
        parse_then_refine(deserializer)
    }
}

impl<'de, const MAX_NANOS: u128> DeserializeRule<'de, Duration> for DurationAtMost<MAX_NANOS> {
    #[inline]
    fn deserialize_refined<D>(deserializer: D) -> Result<Refined<Duration, Self>, D::Error>
    where
        D: serde::Deserializer<'de>,
    {
        parse_then_refine(deserializer)
    }
}

impl<'de, const MIN_NANOS: u128, const MAX_NANOS: u128> DeserializeRule<'de, Duration>
    for DurationInRange<MIN_NANOS, MAX_NANOS>
{
    #[inline]
    fn deserialize_refined<D>(deserializer: D) -> Result<Refined<Duration, Self>, D::Error>
    where
        D: serde::Deserializer<'de>,
    {
        parse_then_refine(deserializer)
    }
}

impl<'de> DeserializeRule<'de, IpAddr> for NonLoopback {
    #[inline]
    fn deserialize_refined<D>(deserializer: D) -> Result<Refined<IpAddr, Self>, D::Error>
    where
        D: serde::Deserializer<'de>,
    {
        parse_then_refine(deserializer)
    }
}

impl<'de> DeserializeRule<'de, IpAddr> for NonUnspecified {
    #[inline]
    fn deserialize_refined<D>(deserializer: D) -> Result<Refined<IpAddr, Self>, D::Error>
    where
        D: serde::Deserializer<'de>,
    {
        parse_then_refine(deserializer)
    }
}

impl<'de> DeserializeRule<'de, IpAddr> for NonMulticast {
    #[inline]
    fn deserialize_refined<D>(deserializer: D) -> Result<Refined<IpAddr, Self>, D::Error>
    where
        D: serde::Deserializer<'de>,
    {
        parse_then_refine(deserializer)
    }
}

impl<'de, R> DeserializeRule<'de, SocketAddr> for HostPort<R>
where
    R: PureFilter<IpAddr>,
    R::Error: Display,
{
    #[inline]
    fn deserialize_refined<D>(deserializer: D) -> Result<Refined<SocketAddr, Self>, D::Error>
    where
        D: serde::Deserializer<'de>,
    {
        parse_then_refine(deserializer)
    }
}

impl<'de, S> DeserializeRule<'de, S> for RelativePath
where
    S: StableModel + serde::Deserialize<'de>,
    Self: Rule<S>,
    <Self as SpecRule<S>>::Error: Display,
{
    const PRESERVES_STREAMING_BOUND: bool = true;

    #[inline]
    fn deserialize_refined<D>(deserializer: D) -> Result<Refined<S, Self>, D::Error>
    where
        D: serde::Deserializer<'de>,
    {
        parse_then_refine(deserializer)
    }
}

impl<'de, S> DeserializeRule<'de, S> for NormalRelativePath
where
    S: StableModel + serde::Deserialize<'de>,
    Self: Rule<S>,
    <Self as SpecRule<S>>::Error: Display,
{
    const PRESERVES_STREAMING_BOUND: bool = true;

    #[inline]
    fn deserialize_refined<D>(deserializer: D) -> Result<Refined<S, Self>, D::Error>
    where
        D: serde::Deserializer<'de>,
    {
        parse_then_refine(deserializer)
    }
}

// ─── Layer 1 composition operators (order-independent streaming forwarding) ──

#[derive(Clone, Copy)]
enum ConjunctionDispatch {
    TrailingStreamingCap,
    LeadingRule,
}

#[inline]
const fn select_conjunction_dispatch(
    first_has_cap: bool,
    whole_has_cap: bool,
) -> ConjunctionDispatch {
    if !first_has_cap && whole_has_cap {
        ConjunctionDispatch::TrailingStreamingCap
    } else {
        ConjunctionDispatch::LeadingRule
    }
}

#[derive(Clone, Copy)]
enum PairCapDispatch {
    Left,
    Right,
    Uncapped,
}

#[inline]
const fn select_pair_cap_dispatch(
    left_has_cap: bool,
    left_preserves_bound: bool,
    right_has_cap: bool,
) -> PairCapDispatch {
    if left_has_cap {
        PairCapDispatch::Left
    } else if left_preserves_bound && right_has_cap {
        PairCapDispatch::Right
    } else {
        PairCapDispatch::Uncapped
    }
}

#[inline]
const fn conjunction_streaming_cap(
    left_cap: Option<StreamingCap>,
    left_preserves_bound: bool,
    right_cap: Option<StreamingCap>,
) -> Option<StreamingCap> {
    match left_cap {
        Some(cap) => Some(cap),
        None if left_preserves_bound => right_cap,
        None => None,
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum DisjunctionCapDispatch {
    Left,
    Right,
    Uncapped,
}

#[inline]
const fn select_disjunction_cap_dispatch(
    left_cap: Option<StreamingCap>,
    right_cap: Option<StreamingCap>,
) -> DisjunctionCapDispatch {
    match (left_cap, right_cap) {
        (Some(StreamingCap::Seq(a)), Some(StreamingCap::Seq(b)))
        | (Some(StreamingCap::Map(a)), Some(StreamingCap::Map(b)))
        | (Some(StreamingCap::StrBytes(a)), Some(StreamingCap::StrBytes(b))) => {
            if a >= b {
                DisjunctionCapDispatch::Left
            } else {
                DisjunctionCapDispatch::Right
            }
        }
        _ => DisjunctionCapDispatch::Uncapped,
    }
}

#[inline]
const fn disjunction_streaming_cap(
    left_cap: Option<StreamingCap>,
    right_cap: Option<StreamingCap>,
) -> Option<StreamingCap> {
    match select_disjunction_cap_dispatch(left_cap, right_cap) {
        DisjunctionCapDispatch::Left => left_cap,
        DisjunctionCapDispatch::Right => right_cap,
        DisjunctionCapDispatch::Uncapped => None,
    }
}

#[inline]
fn deserialize_conjunction_dispatch<'de, T, Whole, First, FirstLift, D, Out, F, Cont>(
    deserializer: D,
    mut map_err: F,
    continue_after_first: Cont,
    dispatch: ConjunctionDispatch,
) -> Result<Refined<T, Whole>, D::Error>
where
    T: StableModel + serde::Deserialize<'de>,
    Whole: DeserializeRule<'de, T>,
    First: DeserializeRule<'de, T>,
    FirstLift: ErrorLift<First::Error, Whole::Error>,
    D: serde::Deserializer<'de>,
    Out: Display,
    F: FnMut(Whole::Error) -> Out,
    Cont: FnOnce(Refined<T, First>) -> Result<Refined<T, Whole>, Whole::Error>,
{
    match dispatch {
        ConjunctionDispatch::TrailingStreamingCap => {
            let raw = Whole::deserialize_capped_raw(deserializer, &mut map_err)?;
            Refined::<T, Whole>::try_new(raw).map_err(|err| serde::de::Error::custom(map_err(err)))
        }
        ConjunctionDispatch::LeadingRule => {
            let first = First::deserialize_refined_with_err(deserializer, |err| {
                map_err(FirstLift::lift(err))
            })?;
            continue_after_first(first).map_err(|err| serde::de::Error::custom(map_err(err)))
        }
    }
}

/// Shared conjunction dispatch (`And`, `AndLift`, `All`, `AllLift`):
///
/// - When `First` does not enforce a streaming cap but `Whole` does (meaning a
///   trailing operand enforces a cap and every preceding stage preserves wire
///   streaming bounds), decode raw `T` through `Whole::deserialize_capped_raw`
///   so overflow aborts at `MAX + 1`, then run the full declared pipeline via
///   [`Refined::try_new`].
/// - Otherwise, decode through `First::deserialize_refined_with_err` and finish
///   via the Verus-verified `continue_after_first` continuation (`ARC-L4-01`,
///   `VS-CORE-07`, `VS-TCB-02`).
#[inline]
fn deserialize_conjunction_with_err<'de, T, Whole, First, FirstLift, D, Out, F, Cont>(
    deserializer: D,
    map_err: F,
    continue_after_first: Cont,
) -> Result<Refined<T, Whole>, D::Error>
where
    T: StableModel + serde::Deserialize<'de>,
    Whole: DeserializeRule<'de, T>,
    First: DeserializeRule<'de, T>,
    FirstLift: ErrorLift<First::Error, Whole::Error>,
    D: serde::Deserializer<'de>,
    Out: Display,
    F: FnMut(Whole::Error) -> Out,
    Cont: FnOnce(Refined<T, First>) -> Result<Refined<T, Whole>, Whole::Error>,
{
    deserialize_conjunction_dispatch::<T, Whole, First, FirstLift, D, Out, F, Cont>(
        deserializer,
        map_err,
        continue_after_first,
        select_conjunction_dispatch(
            First::STREAMING_CAP.is_some(),
            Whole::STREAMING_CAP.is_some(),
        ),
    )
}

#[inline]
fn deserialize_pair_capped_dispatch<'de, T, E, Left, LeftLift, Right, RightLift, D, Out, F>(
    deserializer: D,
    mut map_err: F,
    dispatch: PairCapDispatch,
) -> Result<T, D::Error>
where
    T: StableModel + serde::Deserialize<'de>,
    E: Model,
    Left: DeserializeRule<'de, T>,
    LeftLift: ErrorLift<Left::Error, E>,
    Right: DeserializeRule<'de, T>,
    RightLift: ErrorLift<Right::Error, E>,
    D: serde::Deserializer<'de>,
    Out: Display,
    F: FnMut(E) -> Out,
{
    match dispatch {
        PairCapDispatch::Left => {
            Left::deserialize_capped_raw(deserializer, |err| map_err(LeftLift::lift(err)))
        }
        PairCapDispatch::Right => {
            Right::deserialize_capped_raw(deserializer, |err| map_err(RightLift::lift(err)))
        }
        PairCapDispatch::Uncapped => T::deserialize(deserializer),
    }
}

/// Shared binary capped-raw dispatch for `(Left, Right)` conjunction steps
/// (`And`, `AndLift`, and inductive `All` / `AllLift` steps).
#[inline]
fn deserialize_pair_capped_raw<'de, T, E, Left, LeftLift, Right, RightLift, D, Out, F>(
    deserializer: D,
    map_err: F,
) -> Result<T, D::Error>
where
    T: StableModel + serde::Deserialize<'de>,
    E: Model,
    Left: DeserializeRule<'de, T>,
    LeftLift: ErrorLift<Left::Error, E>,
    Right: DeserializeRule<'de, T>,
    RightLift: ErrorLift<Right::Error, E>,
    D: serde::Deserializer<'de>,
    Out: Display,
    F: FnMut(E) -> Out,
{
    deserialize_pair_capped_dispatch::<T, E, Left, LeftLift, Right, RightLift, D, Out, F>(
        deserializer,
        map_err,
        select_pair_cap_dispatch(
            Left::STREAMING_CAP.is_some(),
            Left::PRESERVES_STREAMING_BOUND,
            Right::STREAMING_CAP.is_some(),
        ),
    )
}

#[inline]
fn deserialize_pair_capped_witness_dispatch<'de, T, Left, Right, D, Out, F>(
    deserializer: D,
    on_overflow: F,
    dispatch: PairCapDispatch,
) -> Result<T, D::Error>
where
    T: StableModel + serde::Deserialize<'de>,
    Left: DeserializeRule<'de, T>,
    Right: DeserializeRule<'de, T>,
    D: serde::Deserializer<'de>,
    Out: Display,
    F: FnOnce(T) -> Result<T, Out>,
{
    match dispatch {
        PairCapDispatch::Left => Left::deserialize_capped_with_witness(deserializer, on_overflow),
        PairCapDispatch::Right => Right::deserialize_capped_with_witness(deserializer, on_overflow),
        PairCapDispatch::Uncapped => T::deserialize(deserializer),
    }
}

/// Shared binary capped-witness dispatch for `(Left, Right)` conjunction steps
/// (`And`, `AndLift`, and inductive `All` / `AllLift` steps).
#[inline]
fn deserialize_pair_capped_witness<'de, T, Left, Right, D, Out, F>(
    deserializer: D,
    on_overflow: F,
) -> Result<T, D::Error>
where
    T: StableModel + serde::Deserialize<'de>,
    Left: DeserializeRule<'de, T>,
    Right: DeserializeRule<'de, T>,
    D: serde::Deserializer<'de>,
    Out: Display,
    F: FnOnce(T) -> Result<T, Out>,
{
    deserialize_pair_capped_witness_dispatch::<T, Left, Right, D, Out, F>(
        deserializer,
        on_overflow,
        select_pair_cap_dispatch(
            Left::STREAMING_CAP.is_some(),
            Left::PRESERVES_STREAMING_BOUND,
            Right::STREAMING_CAP.is_some(),
        ),
    )
}

#[inline]
fn deserialize_disjunction_capped_witness_dispatch<'de, T, Left, Right, D, Out, F>(
    deserializer: D,
    on_overflow: F,
    dispatch: DisjunctionCapDispatch,
) -> Result<T, D::Error>
where
    T: StableModel + serde::Deserialize<'de>,
    Left: DeserializeRule<'de, T>,
    Right: DeserializeRule<'de, T>,
    D: serde::Deserializer<'de>,
    Out: Display,
    F: FnOnce(T) -> Result<T, Out>,
{
    match dispatch {
        DisjunctionCapDispatch::Left => {
            Left::deserialize_capped_with_witness(deserializer, on_overflow)
        }
        DisjunctionCapDispatch::Right => {
            Right::deserialize_capped_with_witness(deserializer, on_overflow)
        }
        DisjunctionCapDispatch::Uncapped => T::deserialize(deserializer),
    }
}

/// Shared binary capped-witness dispatch for `(Left, Right)` disjunction steps
/// (`Or` and inductive `Any` steps).
#[inline]
fn deserialize_disjunction_capped_witness<'de, T, Left, Right, D, Out, F>(
    deserializer: D,
    on_overflow: F,
) -> Result<T, D::Error>
where
    T: StableModel + serde::Deserialize<'de>,
    Left: DeserializeRule<'de, T>,
    Right: DeserializeRule<'de, T>,
    D: serde::Deserializer<'de>,
    Out: Display,
    F: FnOnce(T) -> Result<T, Out>,
{
    deserialize_disjunction_capped_witness_dispatch::<T, Left, Right, D, Out, F>(
        deserializer,
        on_overflow,
        select_disjunction_cap_dispatch(Left::STREAMING_CAP, Right::STREAMING_CAP),
    )
}

impl<'de, T, E, A, B> DeserializeRule<'de, T> for And<A, B>
where
    T: StableModel + serde::Deserialize<'de>,
    E: Model + Display,
    A: DeserializeRule<'de, T> + Rule<T, Error = E> + PipelineCompatible<T, B>,
    B: DeserializeRule<'de, T> + Rule<T, Error = E>,
{
    const STREAMING_CAP: Option<StreamingCap> = conjunction_streaming_cap(
        A::STREAMING_CAP,
        A::PRESERVES_STREAMING_BOUND,
        B::STREAMING_CAP,
    );
    const HAS_STREAMING_CAP: bool = Self::STREAMING_CAP.is_some();
    const PRESERVES_STREAMING_BOUND: bool =
        A::PRESERVES_STREAMING_BOUND && B::PRESERVES_STREAMING_BOUND;

    #[inline]
    fn deserialize_refined<D>(deserializer: D) -> Result<Refined<T, Self>, D::Error>
    where
        D: serde::Deserializer<'de>,
    {
        Self::deserialize_refined_with_err(deserializer, core::convert::identity)
    }

    #[inline]
    fn deserialize_refined_with_err<D, Out, F>(
        deserializer: D,
        map_err: F,
    ) -> Result<Refined<T, Self>, D::Error>
    where
        T: serde::Deserialize<'de>,
        D: serde::Deserializer<'de>,
        Out: Display,
        F: FnMut(Self::Error) -> Out,
    {
        deserialize_conjunction_with_err::<T, Self, A, IdLift, _, _, _, _>(
            deserializer,
            map_err,
            Self::refine_after_first,
        )
    }

    #[inline]
    fn deserialize_capped_raw<D, Out, F>(deserializer: D, map_err: F) -> Result<T, D::Error>
    where
        T: serde::Deserialize<'de>,
        D: serde::Deserializer<'de>,
        Out: Display,
        F: FnMut(Self::Error) -> Out,
    {
        deserialize_pair_capped_raw::<T, E, A, IdLift, B, IdLift, _, _, _>(deserializer, map_err)
    }

    #[inline]
    fn deserialize_capped_with_witness<D, Out, F>(
        deserializer: D,
        on_overflow: F,
    ) -> Result<T, D::Error>
    where
        T: serde::Deserialize<'de>,
        D: serde::Deserializer<'de>,
        Out: Display,
        F: FnOnce(T) -> Result<T, Out>,
    {
        deserialize_pair_capped_witness::<T, A, B, _, _, _>(deserializer, on_overflow)
    }
}

impl<'de, T, E, R, L> DeserializeRule<'de, T> for LiftErr<R, L, E>
where
    T: StableModel + serde::Deserialize<'de>,
    E: Model + Display,
    R: DeserializeRule<'de, T>,
    L: ErrorLift<R::Error, E>,
{
    const STREAMING_CAP: Option<StreamingCap> = R::STREAMING_CAP;
    const HAS_STREAMING_CAP: bool = Self::STREAMING_CAP.is_some();
    const PRESERVES_STREAMING_BOUND: bool = R::PRESERVES_STREAMING_BOUND;

    #[inline]
    fn deserialize_refined<D>(deserializer: D) -> Result<Refined<T, Self>, D::Error>
    where
        D: serde::Deserializer<'de>,
    {
        Self::deserialize_refined_with_err(deserializer, core::convert::identity)
    }

    #[inline]
    fn deserialize_refined_with_err<D, Out, F>(
        deserializer: D,
        mut map_err: F,
    ) -> Result<Refined<T, Self>, D::Error>
    where
        T: serde::Deserialize<'de>,
        D: serde::Deserializer<'de>,
        Out: Display,
        F: FnMut(Self::Error) -> Out,
    {
        let inner = R::deserialize_refined_with_err(deserializer, |err| map_err(L::lift(err)))?;
        Ok(Self::from_inner_refined(inner))
    }

    #[inline]
    fn deserialize_capped_raw<D, Out, F>(deserializer: D, mut map_err: F) -> Result<T, D::Error>
    where
        T: serde::Deserialize<'de>,
        D: serde::Deserializer<'de>,
        Out: Display,
        F: FnMut(Self::Error) -> Out,
    {
        R::deserialize_capped_raw(deserializer, |err| map_err(L::lift(err)))
    }

    #[inline]
    fn deserialize_capped_with_witness<D, Out, F>(
        deserializer: D,
        on_overflow: F,
    ) -> Result<T, D::Error>
    where
        T: serde::Deserialize<'de>,
        D: serde::Deserializer<'de>,
        Out: Display,
        F: FnOnce(T) -> Result<T, Out>,
    {
        R::deserialize_capped_with_witness(deserializer, on_overflow)
    }
}

impl<'de, T, E, A, LA, B, LB> DeserializeRule<'de, T> for AndLift<A, LA, B, LB, E>
where
    T: StableModel + serde::Deserialize<'de>,
    E: Model + Display,
    A: DeserializeRule<'de, T> + PipelineCompatible<T, B>,
    LA: ErrorLift<A::Error, E>,
    B: DeserializeRule<'de, T>,
    LB: ErrorLift<B::Error, E>,
{
    const STREAMING_CAP: Option<StreamingCap> = conjunction_streaming_cap(
        A::STREAMING_CAP,
        A::PRESERVES_STREAMING_BOUND,
        B::STREAMING_CAP,
    );
    const HAS_STREAMING_CAP: bool = Self::STREAMING_CAP.is_some();
    const PRESERVES_STREAMING_BOUND: bool =
        A::PRESERVES_STREAMING_BOUND && B::PRESERVES_STREAMING_BOUND;

    #[inline]
    fn deserialize_refined<D>(deserializer: D) -> Result<Refined<T, Self>, D::Error>
    where
        D: serde::Deserializer<'de>,
    {
        Self::deserialize_refined_with_err(deserializer, core::convert::identity)
    }

    #[inline]
    fn deserialize_refined_with_err<D, Out, F>(
        deserializer: D,
        map_err: F,
    ) -> Result<Refined<T, Self>, D::Error>
    where
        T: serde::Deserialize<'de>,
        D: serde::Deserializer<'de>,
        Out: Display,
        F: FnMut(Self::Error) -> Out,
    {
        deserialize_conjunction_with_err::<T, Self, A, LA, _, _, _, _>(
            deserializer,
            map_err,
            Self::refine_after_first,
        )
    }

    #[inline]
    fn deserialize_capped_raw<D, Out, F>(deserializer: D, map_err: F) -> Result<T, D::Error>
    where
        T: serde::Deserialize<'de>,
        D: serde::Deserializer<'de>,
        Out: Display,
        F: FnMut(Self::Error) -> Out,
    {
        deserialize_pair_capped_raw::<T, E, A, LA, B, LB, _, _, _>(deserializer, map_err)
    }

    #[inline]
    fn deserialize_capped_with_witness<D, Out, F>(
        deserializer: D,
        on_overflow: F,
    ) -> Result<T, D::Error>
    where
        T: serde::Deserialize<'de>,
        D: serde::Deserializer<'de>,
        Out: Display,
        F: FnOnce(T) -> Result<T, Out>,
    {
        deserialize_pair_capped_witness::<T, A, B, _, _, _>(deserializer, on_overflow)
    }
}

fn fmt_disjunction_errors(
    f: &mut Formatter<'_>,
    errors: &mut dyn Iterator<Item = &dyn Display>,
) -> fmt::Result {
    f.write_str("none of the branches accepted: ")?;
    for (idx, err) in errors.enumerate() {
        if idx > 0 {
            f.write_str("; ")?;
        }
        Display::fmt(err, f)?;
    }
    Ok(())
}

struct DisjunctionErrors<'errs, E>(&'errs [E]);

impl<E: Display> Display for DisjunctionErrors<'_, E> {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        fmt_disjunction_errors(
            f,
            &mut self.0.iter().map(|err| {
                let display: &dyn Display = err;
                display
            }),
        )
    }
}

struct OwnedDisjunctionErrors<E, const N: usize>([E; N]);

impl<E: Display, const N: usize> Display for OwnedDisjunctionErrors<E, N> {
    #[inline]
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        Display::fmt(&DisjunctionErrors(&self.0), f)
    }
}

#[inline]
fn parse_disjunction_with_err<'de, T, R, E, const N: usize, D, Out, F>(
    deserializer: D,
    mut map_err: F,
) -> Result<Refined<T, R>, D::Error>
where
    T: StableModel + serde::Deserialize<'de>,
    E: Display,
    R: DeserializeRule<'de, T> + Rule<T, Error = [E; N]>,
    D: serde::Deserializer<'de>,
    Out: Display,
    F: FnMut([E; N]) -> Out,
{
    let raw = R::deserialize_capped_raw(deserializer, &mut map_err)?;
    Refined::<T, R>::try_new(raw).map_err(|errs| serde::de::Error::custom(map_err(errs)))
}

#[inline]
fn parse_disjunction<'de, T, R, E, const N: usize, D>(
    deserializer: D,
) -> Result<Refined<T, R>, D::Error>
where
    T: StableModel + serde::Deserialize<'de>,
    E: Display,
    R: DeserializeRule<'de, T> + Rule<T, Error = [E; N]>,
    D: serde::Deserializer<'de>,
{
    parse_disjunction_with_err(deserializer, OwnedDisjunctionErrors)
}

impl<'de, T, E, A, B> DeserializeRule<'de, T> for Or<A, B>
where
    T: StableModel + VerifiedClone + serde::Deserialize<'de>,
    E: Model + Display,
    A: DeserializeRule<'de, T> + Rule<T, Error = E> + OrCompatible<T, B>,
    B: DeserializeRule<'de, T> + Rule<T, Error = E>,
{
    const STREAMING_CAP: Option<StreamingCap> =
        disjunction_streaming_cap(A::STREAMING_CAP, B::STREAMING_CAP);
    const HAS_STREAMING_CAP: bool = Self::STREAMING_CAP.is_some();
    const PRESERVES_STREAMING_BOUND: bool =
        A::PRESERVES_STREAMING_BOUND && B::PRESERVES_STREAMING_BOUND;

    #[inline]
    fn deserialize_refined<D>(deserializer: D) -> Result<Refined<T, Self>, D::Error>
    where
        D: serde::Deserializer<'de>,
    {
        parse_disjunction(deserializer)
    }

    #[inline]
    fn deserialize_refined_with_err<D, Out, F>(
        deserializer: D,
        map_err: F,
    ) -> Result<Refined<T, Self>, D::Error>
    where
        T: serde::Deserialize<'de>,
        D: serde::Deserializer<'de>,
        Out: Display,
        F: FnMut(Self::Error) -> Out,
    {
        parse_disjunction_with_err(deserializer, map_err)
    }

    #[inline]
    fn deserialize_capped_raw<D, Out, F>(deserializer: D, mut map_err: F) -> Result<T, D::Error>
    where
        T: serde::Deserialize<'de>,
        D: serde::Deserializer<'de>,
        Out: Display,
        F: FnMut(Self::Error) -> Out,
    {
        Self::deserialize_capped_with_witness(deserializer, |witness| {
            Self::refine(witness).map_err(&mut map_err)
        })
    }

    #[inline]
    fn deserialize_capped_with_witness<D, Out, F>(
        deserializer: D,
        on_overflow: F,
    ) -> Result<T, D::Error>
    where
        T: serde::Deserialize<'de>,
        D: serde::Deserializer<'de>,
        Out: Display,
        F: FnOnce(T) -> Result<T, Out>,
    {
        deserialize_disjunction_capped_witness::<T, A, B, _, _, _>(deserializer, on_overflow)
    }
}

/// Preserves `R`'s streaming wire-cap `DoS` bound while routing both overflow
/// and non-overflow rejections through [`Refined::try_new`] / `Self::refine`
/// so `M::map_error` always runs on a genuine Verus-verified `Rejected`
/// witness (`ARC-L4-01`, `VS-CORE-07`, `VS-TCB-02`).
impl<'de, T, R, M> DeserializeRule<'de, T> for MapErr<R, M>
where
    T: StableModel + serde::Deserialize<'de>,
    R: DeserializeRule<'de, T>,
    M: VerifiedErrorMapper<T, R>,
    M::Error: Display,
{
    const STREAMING_CAP: Option<StreamingCap> = R::STREAMING_CAP;
    const HAS_STREAMING_CAP: bool = Self::STREAMING_CAP.is_some();
    const PRESERVES_STREAMING_BOUND: bool = R::PRESERVES_STREAMING_BOUND;

    #[inline]
    fn deserialize_refined<D>(deserializer: D) -> Result<Refined<T, Self>, D::Error>
    where
        D: serde::Deserializer<'de>,
    {
        Self::deserialize_refined_with_err(deserializer, core::convert::identity)
    }

    #[inline]
    fn deserialize_refined_with_err<D, Out, F>(
        deserializer: D,
        mut map_err: F,
    ) -> Result<Refined<T, Self>, D::Error>
    where
        T: serde::Deserialize<'de>,
        D: serde::Deserializer<'de>,
        Out: Display,
        F: FnMut(Self::Error) -> Out,
    {
        let raw = Self::deserialize_capped_raw(deserializer, &mut map_err)?;
        Refined::<T, Self>::try_new(raw).map_err(|err| serde::de::Error::custom(map_err(err)))
    }

    #[inline]
    fn deserialize_capped_raw<D, Out, F>(deserializer: D, mut map_err: F) -> Result<T, D::Error>
    where
        T: serde::Deserialize<'de>,
        D: serde::Deserializer<'de>,
        Out: Display,
        F: FnMut(Self::Error) -> Out,
    {
        R::deserialize_capped_with_witness(deserializer, |witness| {
            Self::refine(witness).map_err(&mut map_err)
        })
    }

    #[inline]
    fn deserialize_capped_with_witness<D, Out, F>(
        deserializer: D,
        on_overflow: F,
    ) -> Result<T, D::Error>
    where
        T: serde::Deserialize<'de>,
        D: serde::Deserializer<'de>,
        Out: Display,
        F: FnOnce(T) -> Result<T, Out>,
    {
        R::deserialize_capped_with_witness(deserializer, on_overflow)
    }
}

macro_rules! impl_all_deserialize {
    (
        first: $First:ident;
        rest: [$($Rest:ident),+];
        prefix: $Prefix:ty;
        last: $Last:ident;
        compat: [$(($CL:ty, $CR:ident)),+ $(,)?];
    ) => {
        impl<'de, T, E, $First, $($Rest),+> DeserializeRule<'de, T> for All<($First, $($Rest,)+)>
        where
            T: StableModel + serde::Deserialize<'de>,
            E: Model + Display,
            $First: DeserializeRule<'de, T> + Rule<T, Error = E>,
            $($Rest: DeserializeRule<'de, T> + Rule<T, Error = E>,)+
            $($CL: PipelineCompatible<T, $CR, Error = E>,)+
        {
            const STREAMING_CAP: Option<StreamingCap> = conjunction_streaming_cap(
                <$Prefix as DeserializeRule<'de, T>>::STREAMING_CAP,
                <$Prefix as DeserializeRule<'de, T>>::PRESERVES_STREAMING_BOUND,
                <$Last as DeserializeRule<'de, T>>::STREAMING_CAP,
            );

            const HAS_STREAMING_CAP: bool = Self::STREAMING_CAP.is_some();

            const PRESERVES_STREAMING_BOUND: bool =
                <$Prefix as DeserializeRule<'de, T>>::PRESERVES_STREAMING_BOUND
                    && <$Last as DeserializeRule<'de, T>>::PRESERVES_STREAMING_BOUND;

            #[inline]
            fn deserialize_refined<D>(deserializer: D) -> Result<Refined<T, Self>, D::Error>
            where
                D: serde::Deserializer<'de>,
            {
                Self::deserialize_refined_with_err(deserializer, core::convert::identity)
            }

            #[inline]
            fn deserialize_refined_with_err<D, Out, F>(
                deserializer: D,
                map_err: F,
            ) -> Result<Refined<T, Self>, D::Error>
            where
                T: serde::Deserialize<'de>,
                D: serde::Deserializer<'de>,
                Out: Display,
                F: FnMut(Self::Error) -> Out,
            {
                deserialize_conjunction_with_err::<T, Self, $First, IdLift, _, _, _, _>(
                    deserializer,
                    map_err,
                    Self::refine_after_first,
                )
            }

            #[inline]
            fn deserialize_capped_raw<D, Out, F>(
                deserializer: D,
                map_err: F,
            ) -> Result<T, D::Error>
            where
                T: serde::Deserialize<'de>,
                D: serde::Deserializer<'de>,
                Out: Display,
                F: FnMut(Self::Error) -> Out,
            {
                deserialize_pair_capped_raw::<T, E, $Prefix, IdLift, $Last, IdLift, _, _, _>(
                    deserializer,
                    map_err,
                )
            }

            #[inline]
            fn deserialize_capped_with_witness<D, Out, F>(
                deserializer: D,
                on_overflow: F,
            ) -> Result<T, D::Error>
            where
                T: serde::Deserialize<'de>,
                D: serde::Deserializer<'de>,
                Out: Display,
                F: FnOnce(T) -> Result<T, Out>,
            {
                deserialize_pair_capped_witness::<T, $Prefix, $Last, _, _, _>(
                    deserializer,
                    on_overflow,
                )
            }
        }
    };
}

impl_all_deserialize!(
    first: R1;
    rest: [R2];
    prefix: R1;
    last: R2;
    compat: [(R1, R2)];
);
impl_all_deserialize!(
    first: R1;
    rest: [R2, R3];
    prefix: All<(R1, R2)>;
    last: R3;
    compat: [(R1, R2), (All<(R1, R2)>, R3)];
);
impl_all_deserialize!(
    first: R1;
    rest: [R2, R3, R4];
    prefix: All<(R1, R2, R3)>;
    last: R4;
    compat: [(R1, R2), (All<(R1, R2)>, R3), (All<(R1, R2, R3)>, R4)];
);
impl_all_deserialize!(
    first: R1;
    rest: [R2, R3, R4, R5];
    prefix: All<(R1, R2, R3, R4)>;
    last: R5;
    compat: [
        (R1, R2),
        (All<(R1, R2)>, R3),
        (All<(R1, R2, R3)>, R4),
        (All<(R1, R2, R3, R4)>, R5),
    ];
);
impl_all_deserialize!(
    first: R1;
    rest: [R2, R3, R4, R5, R6];
    prefix: All<(R1, R2, R3, R4, R5)>;
    last: R6;
    compat: [
        (R1, R2),
        (All<(R1, R2)>, R3),
        (All<(R1, R2, R3)>, R4),
        (All<(R1, R2, R3, R4)>, R5),
        (All<(R1, R2, R3, R4, R5)>, R6),
    ];
);
impl_all_deserialize!(
    first: R1;
    rest: [R2, R3, R4, R5, R6, R7];
    prefix: All<(R1, R2, R3, R4, R5, R6)>;
    last: R7;
    compat: [
        (R1, R2),
        (All<(R1, R2)>, R3),
        (All<(R1, R2, R3)>, R4),
        (All<(R1, R2, R3, R4)>, R5),
        (All<(R1, R2, R3, R4, R5)>, R6),
        (All<(R1, R2, R3, R4, R5, R6)>, R7),
    ];
);
impl_all_deserialize!(
    first: R1;
    rest: [R2, R3, R4, R5, R6, R7, R8];
    prefix: All<(R1, R2, R3, R4, R5, R6, R7)>;
    last: R8;
    compat: [
        (R1, R2),
        (All<(R1, R2)>, R3),
        (All<(R1, R2, R3)>, R4),
        (All<(R1, R2, R3, R4)>, R5),
        (All<(R1, R2, R3, R4, R5)>, R6),
        (All<(R1, R2, R3, R4, R5, R6)>, R7),
        (All<(R1, R2, R3, R4, R5, R6, R7)>, R8),
    ];
);

macro_rules! impl_all_lift_deserialize {
    (
        first: ($First:ident, $FirstLift:ident);
        rest: [$(($Rest:ident, $RestLift:ident)),+];
        prefix: ($Prefix:ty, $PrefixLift:ty);
        last: ($Last:ident, $LastLift:ident);
        base: ($B1:ident, $B2:ident);
        steps: [$(($CL:ty, $CR:ident)),* $(,)?];
    ) => {
        impl<'de, T, E, $First, $FirstLift, $($Rest, $RestLift),+> DeserializeRule<'de, T>
            for AllLift<(($First, $FirstLift), $(($Rest, $RestLift),)+), E>
        where
            T: StableModel + serde::Deserialize<'de>,
            E: Model + Display,
            $First: DeserializeRule<'de, T>,
            $FirstLift: ErrorLift<$First::Error, E>,
            $($Rest: DeserializeRule<'de, T>, $RestLift: ErrorLift<$Rest::Error, E>,)+
            $B1: PipelineCompatible<T, $B2>,
            $($CL: PipelineCompatible<T, $CR, Error = E>,)*
        {
            const STREAMING_CAP: Option<StreamingCap> = conjunction_streaming_cap(
                <$Prefix as DeserializeRule<'de, T>>::STREAMING_CAP,
                <$Prefix as DeserializeRule<'de, T>>::PRESERVES_STREAMING_BOUND,
                <$Last as DeserializeRule<'de, T>>::STREAMING_CAP,
            );

            const HAS_STREAMING_CAP: bool = Self::STREAMING_CAP.is_some();

            const PRESERVES_STREAMING_BOUND: bool =
                <$Prefix as DeserializeRule<'de, T>>::PRESERVES_STREAMING_BOUND
                    && <$Last as DeserializeRule<'de, T>>::PRESERVES_STREAMING_BOUND;

            #[inline]
            fn deserialize_refined<D>(deserializer: D) -> Result<Refined<T, Self>, D::Error>
            where
                D: serde::Deserializer<'de>,
            {
                Self::deserialize_refined_with_err(deserializer, core::convert::identity)
            }

            #[inline]
            fn deserialize_refined_with_err<D, Out, F>(
                deserializer: D,
                map_err: F,
            ) -> Result<Refined<T, Self>, D::Error>
            where
                T: serde::Deserialize<'de>,
                D: serde::Deserializer<'de>,
                Out: Display,
                F: FnMut(Self::Error) -> Out,
            {
                deserialize_conjunction_with_err::<T, Self, $First, $FirstLift, _, _, _, _>(
                    deserializer,
                    map_err,
                    Self::refine_after_first,
                )
            }

            #[inline]
            fn deserialize_capped_raw<D, Out, F>(
                deserializer: D,
                map_err: F,
            ) -> Result<T, D::Error>
            where
                T: serde::Deserialize<'de>,
                D: serde::Deserializer<'de>,
                Out: Display,
                F: FnMut(Self::Error) -> Out,
            {
                deserialize_pair_capped_raw::<T, E, $Prefix, $PrefixLift, $Last, $LastLift, _, _, _>(
                    deserializer,
                    map_err,
                )
            }

            #[inline]
            fn deserialize_capped_with_witness<D, Out, F>(
                deserializer: D,
                on_overflow: F,
            ) -> Result<T, D::Error>
            where
                T: serde::Deserialize<'de>,
                D: serde::Deserializer<'de>,
                Out: Display,
                F: FnOnce(T) -> Result<T, Out>,
            {
                deserialize_pair_capped_witness::<T, $Prefix, $Last, _, _, _>(
                    deserializer,
                    on_overflow,
                )
            }
        }
    };
}

impl_all_lift_deserialize!(
    first: (R1, L1);
    rest: [(R2, L2)];
    prefix: (R1, L1);
    last: (R2, L2);
    base: (R1, R2);
    steps: [];
);
impl_all_lift_deserialize!(
    first: (R1, L1);
    rest: [(R2, L2), (R3, L3)];
    prefix: (AllLift<((R1, L1), (R2, L2)), E>, IdLift);
    last: (R3, L3);
    base: (R1, R2);
    steps: [(AllLift<((R1, L1), (R2, L2)), E>, R3)];
);
impl_all_lift_deserialize!(
    first: (R1, L1);
    rest: [(R2, L2), (R3, L3), (R4, L4)];
    prefix: (AllLift<((R1, L1), (R2, L2), (R3, L3)), E>, IdLift);
    last: (R4, L4);
    base: (R1, R2);
    steps: [
        (AllLift<((R1, L1), (R2, L2)), E>, R3),
        (AllLift<((R1, L1), (R2, L2), (R3, L3)), E>, R4),
    ];
);
impl_all_lift_deserialize!(
    first: (R1, L1);
    rest: [(R2, L2), (R3, L3), (R4, L4), (R5, L5)];
    prefix: (AllLift<((R1, L1), (R2, L2), (R3, L3), (R4, L4)), E>, IdLift);
    last: (R5, L5);
    base: (R1, R2);
    steps: [
        (AllLift<((R1, L1), (R2, L2)), E>, R3),
        (AllLift<((R1, L1), (R2, L2), (R3, L3)), E>, R4),
        (AllLift<((R1, L1), (R2, L2), (R3, L3), (R4, L4)), E>, R5),
    ];
);
impl_all_lift_deserialize!(
    first: (R1, L1);
    rest: [(R2, L2), (R3, L3), (R4, L4), (R5, L5), (R6, L6)];
    prefix: (AllLift<((R1, L1), (R2, L2), (R3, L3), (R4, L4), (R5, L5)), E>, IdLift);
    last: (R6, L6);
    base: (R1, R2);
    steps: [
        (AllLift<((R1, L1), (R2, L2)), E>, R3),
        (AllLift<((R1, L1), (R2, L2), (R3, L3)), E>, R4),
        (AllLift<((R1, L1), (R2, L2), (R3, L3), (R4, L4)), E>, R5),
        (AllLift<((R1, L1), (R2, L2), (R3, L3), (R4, L4), (R5, L5)), E>, R6),
    ];
);
impl_all_lift_deserialize!(
    first: (R1, L1);
    rest: [(R2, L2), (R3, L3), (R4, L4), (R5, L5), (R6, L6), (R7, L7)];
    prefix: (AllLift<((R1, L1), (R2, L2), (R3, L3), (R4, L4), (R5, L5), (R6, L6)), E>, IdLift);
    last: (R7, L7);
    base: (R1, R2);
    steps: [
        (AllLift<((R1, L1), (R2, L2)), E>, R3),
        (AllLift<((R1, L1), (R2, L2), (R3, L3)), E>, R4),
        (AllLift<((R1, L1), (R2, L2), (R3, L3), (R4, L4)), E>, R5),
        (AllLift<((R1, L1), (R2, L2), (R3, L3), (R4, L4), (R5, L5)), E>, R6),
        (AllLift<((R1, L1), (R2, L2), (R3, L3), (R4, L4), (R5, L5), (R6, L6)), E>, R7),
    ];
);
impl_all_lift_deserialize!(
    first: (R1, L1);
    rest: [(R2, L2), (R3, L3), (R4, L4), (R5, L5), (R6, L6), (R7, L7), (R8, L8)];
    prefix: (AllLift<((R1, L1), (R2, L2), (R3, L3), (R4, L4), (R5, L5), (R6, L6), (R7, L7)), E>, IdLift);
    last: (R8, L8);
    base: (R1, R2);
    steps: [
        (AllLift<((R1, L1), (R2, L2)), E>, R3),
        (AllLift<((R1, L1), (R2, L2), (R3, L3)), E>, R4),
        (AllLift<((R1, L1), (R2, L2), (R3, L3), (R4, L4)), E>, R5),
        (AllLift<((R1, L1), (R2, L2), (R3, L3), (R4, L4), (R5, L5)), E>, R6),
        (AllLift<((R1, L1), (R2, L2), (R3, L3), (R4, L4), (R5, L5), (R6, L6)), E>, R7),
        (AllLift<((R1, L1), (R2, L2), (R3, L3), (R4, L4), (R5, L5), (R6, L6), (R7, L7)), E>, R8),
    ];
);

macro_rules! impl_any_deserialize {
    (
        count: $count:literal;
        head: $Head:ident;
        rest: [$($Rest:ident),+];
        tail: $Tail:ty;
    ) => {
        impl<'de, T, E, $Head, $($Rest),+> DeserializeRule<'de, T> for Any<($Head, $($Rest,)+)>
        where
            T: StableModel + VerifiedClone + serde::Deserialize<'de>,
            E: Model + Display,
            $Head: DeserializeRule<'de, T> + Rule<T, Error = E>,
            $($Rest: DeserializeRule<'de, T> + Rule<T, Error = E>,)+
            Self: Rule<T, Error = [E; $count]>,
            $Tail: DeserializeRule<'de, T>,
        {
            const STREAMING_CAP: Option<StreamingCap> = disjunction_streaming_cap(
                <$Head as DeserializeRule<'de, T>>::STREAMING_CAP,
                <$Tail as DeserializeRule<'de, T>>::STREAMING_CAP,
            );
            const HAS_STREAMING_CAP: bool = Self::STREAMING_CAP.is_some();
            const PRESERVES_STREAMING_BOUND: bool =
                <$Head as DeserializeRule<'de, T>>::PRESERVES_STREAMING_BOUND
                    && <$Tail as DeserializeRule<'de, T>>::PRESERVES_STREAMING_BOUND;

            #[inline]
            fn deserialize_refined<D>(deserializer: D) -> Result<Refined<T, Self>, D::Error>
            where
                D: serde::Deserializer<'de>,
            {
                parse_disjunction(deserializer)
            }

            #[inline]
            fn deserialize_refined_with_err<D, Out, F>(
                deserializer: D,
                map_err: F,
            ) -> Result<Refined<T, Self>, D::Error>
            where
                T: serde::Deserialize<'de>,
                D: serde::Deserializer<'de>,
                Out: Display,
                F: FnMut(Self::Error) -> Out,
            {
                parse_disjunction_with_err(deserializer, map_err)
            }

            #[inline]
            fn deserialize_capped_raw<D, Out, F>(
                deserializer: D,
                mut map_err: F,
            ) -> Result<T, D::Error>
            where
                T: serde::Deserialize<'de>,
                D: serde::Deserializer<'de>,
                Out: Display,
                F: FnMut(Self::Error) -> Out,
            {
                Self::deserialize_capped_with_witness(deserializer, |witness| {
                    Self::refine(witness).map_err(&mut map_err)
                })
            }

            #[inline]
            fn deserialize_capped_with_witness<D, Out, F>(
                deserializer: D,
                on_overflow: F,
            ) -> Result<T, D::Error>
            where
                T: serde::Deserialize<'de>,
                D: serde::Deserializer<'de>,
                Out: Display,
                F: FnOnce(T) -> Result<T, Out>,
            {
                deserialize_disjunction_capped_witness::<T, $Head, $Tail, _, _, _>(
                    deserializer,
                    on_overflow,
                )
            }
        }
    };
}

impl_any_deserialize!(count: 2; head: R1; rest: [R2]; tail: R2;);
impl_any_deserialize!(count: 3; head: R1; rest: [R2, R3]; tail: Any<(R2, R3)>;);
impl_any_deserialize!(count: 4; head: R1; rest: [R2, R3, R4]; tail: Any<(R2, R3, R4)>;);
impl_any_deserialize!(count: 5; head: R1; rest: [R2, R3, R4, R5]; tail: Any<(R2, R3, R4, R5)>;);
impl_any_deserialize!(count: 6; head: R1; rest: [R2, R3, R4, R5, R6]; tail: Any<(R2, R3, R4, R5, R6)>;);
impl_any_deserialize!(count: 7; head: R1; rest: [R2, R3, R4, R5, R6, R7]; tail: Any<(R2, R3, R4, R5, R6, R7)>;);
impl_any_deserialize!(count: 8; head: R1; rest: [R2, R3, R4, R5, R6, R7, R8]; tail: Any<(R2, R3, R4, R5, R6, R7, R8)>;);

// ─── Layer 2 `ClosedSet` & `TotalMap` serde impls ────────────────────────────

/// Serialize a [`ClosedSet`] value as its canonical wire string (`VS-CORE-06`,
/// `VS-PRIM-06`).
///
/// # Errors
///
/// Returns `S::Error` if the serializer fails to emit the wire string.
#[inline]
pub fn serialize_closed_set<E, S>(value: &E, serializer: S) -> Result<S::Ok, S::Error>
where
    E: ClosedSet,
    S: serde::Serializer,
{
    serializer.serialize_str(value.as_str())
}

struct ClosedSetVisitor<E>(PhantomData<fn() -> E>);

fn fmt_closed_set_expecting(
    f: &mut Formatter<'_>,
    total: usize,
    names: &mut dyn Iterator<Item = &'static str>,
) -> fmt::Result {
    f.write_str("one of ")?;
    fmt_expected_members(f, total, names)
}

impl<E: ClosedSet> serde::de::Visitor<'_> for ClosedSetVisitor<E> {
    type Value = E;

    fn expecting(&self, formatter: &mut Formatter<'_>) -> fmt::Result {
        let members = E::members();
        fmt_closed_set_expecting(
            formatter,
            members.len(),
            &mut members.iter().map(|&(wire, _)| wire),
        )
    }

    fn visit_str<Err>(self, value: &str) -> Result<Self::Value, Err>
    where
        Err: serde::de::Error,
    {
        parse_closed_set::<E>(value).map_err(Err::custom)
    }
}

/// Deserialize a [`ClosedSet`] value from its wire string via
/// [`parse_closed_set`] (`VS-CORE-06`, `VS-PRIM-06`).
///
/// # Errors
///
/// Returns `D::Error` when wire input is not a string or does not match any
/// member of `E`.
#[inline]
pub fn deserialize_closed_set<'de, E, D>(deserializer: D) -> Result<E, D::Error>
where
    E: ClosedSet,
    D: serde::Deserializer<'de>,
{
    deserializer.deserialize_str(ClosedSetVisitor::<E>(PhantomData))
}

/// Serde `#[serde(with = "...")]` adapter module for hand-written
/// [`ClosedSet`] types.
pub mod closed_set {
    pub use super::{deserialize_closed_set as deserialize, serialize_closed_set as serialize};
}

impl<K, V> serde::Serialize for TotalMap<K, V>
where
    K: ClosedSet,
    V: serde::Serialize,
{
    fn serialize<S>(&self, serializer: S) -> Result<S::Ok, S::Error>
    where
        S: serde::Serializer,
    {
        use serde::ser::SerializeMap as _;

        let mut map = serializer.serialize_map(Some(self.len()))?;
        for (key, value) in self {
            map.serialize_entry(key.as_str(), value)?;
        }
        map.end()
    }
}

struct ClosedSetWireKey<K>(K);

impl<'de, K: ClosedSet> serde::Deserialize<'de> for ClosedSetWireKey<K> {
    #[inline]
    fn deserialize<D>(deserializer: D) -> Result<Self, D::Error>
    where
        D: serde::Deserializer<'de>,
    {
        deserialize_closed_set(deserializer).map(Self)
    }
}

struct TotalMapVisitor<K: ClosedSet, V>(PhantomData<fn() -> (K, V)>);

impl<'de, K, V> serde::de::Visitor<'de> for TotalMapVisitor<K, V>
where
    K: ClosedSet,
    V: serde::Deserialize<'de>,
{
    type Value = TotalMap<K, V>;

    fn expecting(&self, formatter: &mut Formatter<'_>) -> fmt::Result {
        write!(
            formatter,
            "a map with exactly one value for each of {} declared keys",
            K::members().len(),
        )
    }

    fn visit_map<A>(self, mut map: A) -> Result<Self::Value, A::Error>
    where
        A: serde::de::MapAccess<'de>,
    {
        // Stream entries directly into `TotalMap::try_new`: duplicates fail
        // immediately in `<= |K| + 1` steps without buffering unbounded wire
        // pairs, while key/value decode errors short-circuit and surface
        // verbatim (`VS-PRIM-06`, `VS-TCB-02`).
        let mut de_error: Option<A::Error> = None;
        let iter = core::iter::from_fn(|| match map.next_entry::<ClosedSetWireKey<K>, V>() {
            Ok(Some((ClosedSetWireKey(key), value))) => Some((key, value)),
            Ok(None) => None,
            Err(err) => {
                de_error = Some(err);
                None
            }
        });

        let result = TotalMap::try_new(iter);
        if let Some(err) = de_error {
            return Err(err);
        }
        result.map_err(serde::de::Error::custom)
    }
}

impl<'de, K, V> serde::Deserialize<'de> for TotalMap<K, V>
where
    K: ClosedSet,
    V: serde::Deserialize<'de>,
{
    #[inline]
    fn deserialize<D>(deserializer: D) -> Result<Self, D::Error>
    where
        D: serde::Deserializer<'de>,
    {
        deserializer.deserialize_map(TotalMapVisitor::<K, V>(PhantomData))
    }
}

#[cfg(test)]
#[path = "serde_tests.rs"]
mod tests;
