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
    All, AllLift, And, AndLift, Any, ErrorLift, LiftErr, MapErr, Or, OrCompatible,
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
use crate::primitive::path::RelativePath;
use crate::primitive::pure_engines::{
    MapStreamStep, SeqStreamStep, StreamingMapBound, StreamingSeqBound, saturating_inc_usize,
};
use crate::primitive::string::{
    CharPredicate, EachChar, FirstChar, LenBytes, LenChars, NonEmpty, StrCarrier,
};
#[cfg(feature = "hex")]
use crate::primitive::string::{HexFixedAny, HexFixedLower};
use crate::transform::{AsciiLowercase, AsciiUppercase, Trim};
use alloc::collections::BTreeMap;
use alloc::vec::Vec;
use core::convert::Infallible;
use core::fmt::{self, Display, Formatter};
use core::marker::PhantomData;
use core::net::{IpAddr, SocketAddr};
use core::time::Duration;

// ─── Core `DeserializeRule` trait & `parse_then_refine` helper ───────────────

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
/// - Sequential conjunctions ([`And`], [`All`], [`LiftErr`], [`AndLift`],
///   [`AllLift`], and `LenEntries`-leading [`AllMap`]) forward their leading
///   operand's streaming hook before running remaining operands through
///   Verus-verified continuations.
///
/// Carries no `T: 'static` bound (`VS-CORE-04`), so borrowed carriers such as
/// `Refined<&'de str, NonEmpty>` deserialize zero-copy directly from `'de`.
pub trait DeserializeRule<'de, T: StableModel>: Rule<T> {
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
    /// Streaming rules ([`LenItems`], [`LenEntries`], and `HttpUrl`)
    /// and streaming-forwarding combinators ([`And`], [`All`], [`LiftErr`],
    /// [`AndLift`], [`AllLift`], and `LenEntries`-leading [`AllMap`]) override
    /// this hook so error-mapping domain wrappers (such as `refinement!` with
    /// an `error` block) retain full streaming denial-of-service protection
    /// while surfacing mapped domain errors.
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

impl<'de, S, const MIN: usize, const MAX: usize> DeserializeRule<'de, S> for LenChars<MIN, MAX>
where
    S: StrCarrier + serde::Deserialize<'de>,
{
    #[inline]
    fn deserialize_refined<D>(deserializer: D) -> Result<Refined<S, Self>, D::Error>
    where
        D: serde::Deserializer<'de>,
    {
        parse_then_refine(deserializer)
    }
}

impl<'de, S, const MIN: usize, const MAX: usize> DeserializeRule<'de, S> for LenBytes<MIN, MAX>
where
    S: StrCarrier + serde::Deserialize<'de>,
{
    #[inline]
    fn deserialize_refined<D>(deserializer: D) -> Result<Refined<S, Self>, D::Error>
    where
        D: serde::Deserializer<'de>,
    {
        parse_then_refine(deserializer)
    }
}

impl<'de, S> DeserializeRule<'de, S> for NonEmpty
where
    S: StrCarrier + serde::Deserialize<'de>,
{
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
    #[inline]
    fn deserialize_refined<D>(deserializer: D) -> Result<Refined<S, Self>, D::Error>
    where
        D: serde::Deserializer<'de>,
    {
        parse_then_refine(deserializer)
    }
}

#[cfg(feature = "hex")]
impl<'de, S, const LEN: usize> DeserializeRule<'de, S> for HexFixedAny<LEN>
where
    S: StrCarrier + serde::Deserialize<'de>,
{
    #[inline]
    fn deserialize_refined<D>(deserializer: D) -> Result<Refined<S, Self>, D::Error>
    where
        D: serde::Deserializer<'de>,
    {
        parse_then_refine(deserializer)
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

impl<'de, S, R> DeserializeRule<'de, S> for AsciiLowercase<R>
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

impl<'de, S, R> DeserializeRule<'de, S> for AsciiUppercase<R>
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

// ─── Layer 1 collection rules (streaming `LenItems` via `StreamingSeqBound`) ─

struct LenItemsSeqVisitor<T, F, const MIN: usize, const MAX: usize> {
    map_err: F,
    _marker: PhantomData<fn() -> T>,
}

impl<'de, T, E, F, const MIN: usize, const MAX: usize> serde::de::Visitor<'de>
    for LenItemsSeqVisitor<T, F, MIN, MAX>
where
    T: StableModel + serde::Deserialize<'de>,
    E: Display,
    F: FnMut(CollectionError<Infallible>) -> E,
{
    type Value = Refined<Vec<T>, LenItems<MIN, MAX>>;

    fn expecting(&self, formatter: &mut Formatter<'_>) -> fmt::Result {
        formatter.write_str("a sequence")
    }

    fn visit_seq<A>(mut self, mut seq: A) -> Result<Self::Value, A::Error>
    where
        A: serde::de::SeqAccess<'de>,
    {
        let mut bound = StreamingSeqBound::<MIN, MAX>::new();
        // Clamp attacker-supplied `size_hint` to `MAX` so a forged hint cannot
        // trigger unbounded pre-allocation (`VS-TCB-02`).
        let mut items: Vec<T> = Vec::with_capacity(seq.size_hint().unwrap_or(0).min(MAX));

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

        Refined::<Vec<T>, LenItems<MIN, MAX>>::try_new(items)
            .map_err(|err| serde::de::Error::custom((self.map_err)(err)))
    }
}

impl<'de, T, const MIN: usize, const MAX: usize> DeserializeRule<'de, Vec<T>> for LenItems<MIN, MAX>
where
    T: StableModel + serde::Deserialize<'de>,
{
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
        deserializer.deserialize_seq(LenItemsSeqVisitor::<T, F, MIN, MAX> {
            map_err,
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
    #[inline]
    fn deserialize_refined<D>(deserializer: D) -> Result<Refined<Vec<T>, Self>, D::Error>
    where
        D: serde::Deserializer<'de>,
    {
        parse_then_refine(deserializer)
    }
}

// ─── Layer 1 map rules (streaming `LenEntries` via `StreamingMapBound`) ──────

struct LenEntriesMapVisitor<K, V, F, const MIN: usize, const MAX: usize> {
    map_err: F,
    _marker: PhantomData<fn() -> (K, V)>,
}

impl<'de, K, V, E, F, const MIN: usize, const MAX: usize> serde::de::Visitor<'de>
    for LenEntriesMapVisitor<K, V, F, MIN, MAX>
where
    K: VerifiedBTreeKey + VerifiedClone + serde::Deserialize<'de>,
    V: StableModel + serde::Deserialize<'de>,
    E: Display,
    F: FnMut(MapError<Infallible, Infallible>) -> E,
{
    type Value = Refined<BTreeMap<K, V>, LenEntries<MIN, MAX>>;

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
            }
        }

        Refined::<BTreeMap<K, V>, LenEntries<MIN, MAX>>::try_new(entries)
            .map_err(|err| serde::de::Error::custom((self.map_err)(err)))
    }
}

impl<'de, K, V, const MIN: usize, const MAX: usize> DeserializeRule<'de, BTreeMap<K, V>>
    for LenEntries<MIN, MAX>
where
    K: VerifiedBTreeKey + VerifiedClone + serde::Deserialize<'de>,
    V: StableModel + serde::Deserialize<'de>,
{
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
        deserializer.deserialize_map(LenEntriesMapVisitor::<K, V, F, MIN, MAX> {
            map_err,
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
}

impl<'de, const MIN: usize, const MAX: usize, K, V, KR> DeserializeRule<'de, BTreeMap<K, V>>
    for AllMap<(LenEntries<MIN, MAX>, AllKeys<KR>)>
where
    K: VerifiedBTreeKey + VerifiedClone + serde::Deserialize<'de>,
    V: StableModel + serde::Deserialize<'de>,
    KR: PureFilter<K>,
    KR::Error: Display,
{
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
}

impl<'de, const MIN: usize, const MAX: usize, K, V, VR> DeserializeRule<'de, BTreeMap<K, V>>
    for AllMap<(LenEntries<MIN, MAX>, AllValues<VR>)>
where
    K: VerifiedBTreeKey + VerifiedClone + serde::Deserialize<'de>,
    V: StableModel + serde::Deserialize<'de>,
    VR: Rule<V>,
    VR::Error: Display,
{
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
    #[inline]
    fn deserialize_refined<D>(deserializer: D) -> Result<Refined<S, Self>, D::Error>
    where
        D: serde::Deserializer<'de>,
    {
        parse_then_refine(deserializer)
    }
}

// ─── Layer 1 composition operators (leading-operand streaming forwarding) ────

impl<'de, T, E, A, B> DeserializeRule<'de, T> for And<A, B>
where
    T: StableModel,
    E: Model + Display,
    A: DeserializeRule<'de, T> + Rule<T, Error = E> + PipelineCompatible<T, B>,
    B: Rule<T, Error = E>,
{
    #[inline]
    fn deserialize_refined<D>(deserializer: D) -> Result<Refined<T, Self>, D::Error>
    where
        D: serde::Deserializer<'de>,
    {
        let left = A::deserialize_refined(deserializer)?;
        Self::refine_after_first(left).map_err(serde::de::Error::custom)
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
        let left = A::deserialize_refined_with_err(deserializer, &mut map_err)?;
        Self::refine_after_first(left).map_err(|err| serde::de::Error::custom(map_err(err)))
    }
}

impl<'de, T, E, R, L> DeserializeRule<'de, T> for LiftErr<R, L, E>
where
    T: StableModel,
    E: Model + Display,
    R: DeserializeRule<'de, T>,
    L: ErrorLift<R::Error, E>,
{
    #[inline]
    fn deserialize_refined<D>(deserializer: D) -> Result<Refined<T, Self>, D::Error>
    where
        D: serde::Deserializer<'de>,
    {
        let inner = R::deserialize_refined(deserializer)?;
        Ok(Self::from_inner_refined(inner))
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
}

impl<'de, T, E, A, LA, B, LB> DeserializeRule<'de, T> for AndLift<A, LA, B, LB, E>
where
    T: StableModel,
    E: Model + Display,
    A: DeserializeRule<'de, T> + PipelineCompatible<T, B>,
    LA: ErrorLift<A::Error, E>,
    B: Rule<T>,
    LB: ErrorLift<B::Error, E>,
{
    #[inline]
    fn deserialize_refined<D>(deserializer: D) -> Result<Refined<T, Self>, D::Error>
    where
        D: serde::Deserializer<'de>,
    {
        let left = A::deserialize_refined(deserializer)?;
        Self::refine_after_first(left).map_err(serde::de::Error::custom)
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
        let left = A::deserialize_refined_with_err(deserializer, |err| map_err(LA::lift(err)))?;
        Self::refine_after_first(left).map_err(|err| serde::de::Error::custom(map_err(err)))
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

fn parse_disjunction<'de, T, R, E, const N: usize, D>(
    deserializer: D,
) -> Result<Refined<T, R>, D::Error>
where
    T: StableModel + serde::Deserialize<'de>,
    E: Display,
    R: Rule<T, Error = [E; N]>,
    D: serde::Deserializer<'de>,
{
    let raw = T::deserialize(deserializer)?;
    Refined::<T, R>::try_new(raw).map_err(|errs| serde::de::Error::custom(DisjunctionErrors(&errs)))
}

impl<'de, T, E, A, B> DeserializeRule<'de, T> for Or<A, B>
where
    T: StableModel + VerifiedClone + serde::Deserialize<'de>,
    E: Model + Display,
    A: Rule<T, Error = E> + OrCompatible<T, B>,
    B: Rule<T, Error = E>,
{
    #[inline]
    fn deserialize_refined<D>(deserializer: D) -> Result<Refined<T, Self>, D::Error>
    where
        D: serde::Deserializer<'de>,
    {
        parse_disjunction(deserializer)
    }
}

/// Deliberately takes [`parse_then_refine`] rather than forwarding to `R`'s
/// streaming hook so `M`'s mapped domain error `Display` text always surfaces
/// on wire rejection (`ARC-L4-01`).
impl<'de, T, R, M> DeserializeRule<'de, T> for MapErr<R, M>
where
    T: StableModel + serde::Deserialize<'de>,
    R: Rule<T>,
    M: VerifiedErrorMapper<T, R>,
    M::Error: Display,
{
    #[inline]
    fn deserialize_refined<D>(deserializer: D) -> Result<Refined<T, Self>, D::Error>
    where
        D: serde::Deserializer<'de>,
    {
        parse_then_refine(deserializer)
    }
}

macro_rules! impl_all_deserialize {
    (
        first: $First:ident;
        rest: [$($Rest:ident),+];
        compat: [$(($CL:ty, $CR:ident)),+ $(,)?];
    ) => {
        impl<'de, T, E, $First, $($Rest),+> DeserializeRule<'de, T> for All<($First, $($Rest,)+)>
        where
            T: StableModel,
            E: Model + Display,
            $First: DeserializeRule<'de, T> + Rule<T, Error = E>,
            $($Rest: Rule<T, Error = E>,)+
            $($CL: PipelineCompatible<T, $CR, Error = E>,)+
        {
            #[inline]
            fn deserialize_refined<D>(deserializer: D) -> Result<Refined<T, Self>, D::Error>
            where
                D: serde::Deserializer<'de>,
            {
                let first = $First::deserialize_refined(deserializer)?;
                Self::refine_after_first(first).map_err(serde::de::Error::custom)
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
                let first = $First::deserialize_refined_with_err(deserializer, &mut map_err)?;
                Self::refine_after_first(first)
                    .map_err(|err| serde::de::Error::custom(map_err(err)))
            }
        }
    };
}

impl_all_deserialize!(
    first: R1;
    rest: [R2];
    compat: [(R1, R2)];
);
impl_all_deserialize!(
    first: R1;
    rest: [R2, R3];
    compat: [(R1, R2), (All<(R1, R2)>, R3)];
);
impl_all_deserialize!(
    first: R1;
    rest: [R2, R3, R4];
    compat: [(R1, R2), (All<(R1, R2)>, R3), (All<(R1, R2, R3)>, R4)];
);
impl_all_deserialize!(
    first: R1;
    rest: [R2, R3, R4, R5];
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
        base: ($B1:ident, $B2:ident);
        steps: [$(($CL:ty, $CR:ident)),* $(,)?];
    ) => {
        impl<'de, T, E, $First, $FirstLift, $($Rest, $RestLift),+> DeserializeRule<'de, T>
            for AllLift<(($First, $FirstLift), $(($Rest, $RestLift),)+), E>
        where
            T: StableModel,
            E: Model + Display,
            $First: DeserializeRule<'de, T>,
            $FirstLift: ErrorLift<$First::Error, E>,
            $($Rest: Rule<T>, $RestLift: ErrorLift<$Rest::Error, E>,)+
            $B1: PipelineCompatible<T, $B2>,
            $($CL: PipelineCompatible<T, $CR, Error = E>,)*
        {
            #[inline]
            fn deserialize_refined<D>(deserializer: D) -> Result<Refined<T, Self>, D::Error>
            where
                D: serde::Deserializer<'de>,
            {
                let first = $First::deserialize_refined(deserializer)?;
                Self::refine_after_first(first).map_err(serde::de::Error::custom)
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
                let first = $First::deserialize_refined_with_err(deserializer, |err| {
                    map_err($FirstLift::lift(err))
                })?;
                Self::refine_after_first(first)
                    .map_err(|err| serde::de::Error::custom(map_err(err)))
            }
        }
    };
}

impl_all_lift_deserialize!(
    first: (R1, L1);
    rest: [(R2, L2)];
    base: (R1, R2);
    steps: [];
);
impl_all_lift_deserialize!(
    first: (R1, L1);
    rest: [(R2, L2), (R3, L3)];
    base: (R1, R2);
    steps: [(AllLift<((R1, L1), (R2, L2)), E>, R3)];
);
impl_all_lift_deserialize!(
    first: (R1, L1);
    rest: [(R2, L2), (R3, L3), (R4, L4)];
    base: (R1, R2);
    steps: [
        (AllLift<((R1, L1), (R2, L2)), E>, R3),
        (AllLift<((R1, L1), (R2, L2), (R3, L3)), E>, R4),
    ];
);
impl_all_lift_deserialize!(
    first: (R1, L1);
    rest: [(R2, L2), (R3, L3), (R4, L4), (R5, L5)];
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
    ($count:literal; $($R:ident),+ $(,)?) => {
        impl<'de, T, E, $($R),+> DeserializeRule<'de, T> for Any<($($R,)+)>
        where
            T: StableModel + VerifiedClone + serde::Deserialize<'de>,
            E: Model + Display,
            $($R: Rule<T, Error = E>,)+
            Self: Rule<T, Error = [E; $count]>,
        {
            #[inline]
            fn deserialize_refined<D>(deserializer: D) -> Result<Refined<T, Self>, D::Error>
            where
                D: serde::Deserializer<'de>,
            {
                parse_disjunction(deserializer)
            }
        }
    };
}

impl_any_deserialize!(2; R1, R2);
impl_any_deserialize!(3; R1, R2, R3);
impl_any_deserialize!(4; R1, R2, R3, R4);
impl_any_deserialize!(5; R1, R2, R3, R4, R5);
impl_any_deserialize!(6; R1, R2, R3, R4, R5, R6);
impl_any_deserialize!(7; R1, R2, R3, R4, R5, R6, R7);
impl_any_deserialize!(8; R1, R2, R3, R4, R5, R6, R7, R8);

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
