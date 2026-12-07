//! Layer 4 quarantined `proptest` integration and constructive property
//! generators (`ARC-L4-01`, `VS-SCH-02`, `VS-TCB-01`).
//!
//! Every generated [`Refined<T, R>`] value in this module passes through
//! [`Refined::try_new`] (never `Refined::from_proven`). Any strategy emitting
//! an inadmissible value panics loudly at test time rather than silently
//! discarding samples (`VS-SCH-02`).
//!
//! - Inhabited primitives supply constructive, edge-biased strategies honoring
//!   Layer 2 [`SizeProfile`] via [`profiled_refined`] and
//!   [`ArbitraryRule::strategy_with_profile`].
//! - Consumer custom [`Check<T>`] predicates opt into generation via
//!   [`ArbitraryCheck<T>`] forwarding to [`Filter<P>`] without orphan-rule
//!   conflicts; opaque custom rules receive no default rejection-sampling impl.
//! - Conjunctions ([`And`], [`All`], [`AndLift`], [`AllLift`]) require verified
//!   [`PureFilter`] operands, fuse schemas constructively when available, and
//!   fail loudly on uninhabited intersections.
//! - [`ClosedSet`] and [`TotalMap<K, V>`] provide total admissible and
//!   guaranteed-rejecting wire generators.

use crate::algebra::char_range::CharRange;
use crate::algebra::char_set::CharSet;
use crate::algebra::closed_set_error::parse_closed_set;
use crate::algebra::len_bound::LenBound;
use crate::algebra::schema::{
    IntScalarKind, LenUnit, Morphism, ScalarInterval, Schema, SchemaChar, SchemaInterval,
    SchemaRule, SchemaValue, SchemaView,
};
use crate::algebra::size_profile::SizeProfile;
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
    AllItems, AnyOf, CollectionError, CollectionLenLift, Distinct, IdentityKey, ItemPredicate,
    KeyFn, LenItems, NoneOf, Sorted, UniqueByKey,
};
use crate::primitive::duration::{
    DURATION_MAX_NANOS, DurationAtLeast, DurationAtMost, DurationInRange,
    checked_duration_from_nanos,
};
use crate::primitive::index::IndexBelow;
use crate::primitive::map::{AllKeys, AllMap, AllValues, LenEntries, VerifiedBTreeKey};
use crate::primitive::net::{HostPort, NonLoopback, NonMulticast, NonUnspecified};
use crate::primitive::numeric::{
    AtLeast, AtMost, EqualTo, GreaterThan, LessThan, Not, Numeric, NumericError, Within, Xor,
};
use crate::primitive::path::{NormalRelativePath, RelativePath};
use crate::primitive::string::{
    Ascii, AsciiAlphabetic, AsciiAlphanumeric, AsciiDigit, AsciiGraphic,
    AsciiLowercase as AsciiLowerChar, AsciiUppercase as AsciiUpperChar, CharEither, CharExcept,
    CharLiteral, CharPredicate, EachChar, FirstChar, IdentChar, IdentDashChar, IdentStart,
    LenBytes, LenChars, NonControl, NonEmpty, PrintableLine, PrintableMultiline, StrCarrier,
};
#[cfg(feature = "hex")]
use crate::primitive::string::{HexChar, HexFixedAny, HexFixedLower, HexLowerChar};
use crate::transform::{
    AsciiLowercase, AsciiUppercase, StableUnderAsciiLowercase, StableUnderAsciiUppercase,
    StableUnderTrim, Trim,
};
use alloc::collections::BTreeMap;
use alloc::format;
use alloc::string::String;
use alloc::vec;
use alloc::vec::Vec;
use core::any::TypeId;
use core::cmp::Ordering;
use core::fmt;
use core::net::{IpAddr, Ipv4Addr, Ipv6Addr, SocketAddr};
use core::time::Duration;
use proptest::arbitrary::{Arbitrary, any};
use proptest::prop_oneof;
use proptest::strategy::{BoxedStrategy, Just, Strategy, Union};
use vstd::prelude::*;

/// Default practical length span above `lo` for unbounded string rules under
/// [`SizeProfile::FULL_BOUNDARY`].
const DEFAULT_STR_LEN_CAP: usize = 64;

/// Maximum explicit string length upper bound preserved verbatim under
/// [`SizeProfile::FULL_BOUNDARY`] (covers `BoundedLine<80>` and
/// `BoundedText<256>`).
const EXACT_STR_LEN_CAP: usize = 256;

/// Default practical length span above `lo` for unbounded collection/map rules
/// under [`SizeProfile::FULL_BOUNDARY`].
const DEFAULT_COLL_LEN_CAP: usize = 16;

/// Maximum explicit collection/map upper bound preserved verbatim under
/// [`SizeProfile::FULL_BOUNDARY`].
const EXACT_COLL_LEN_CAP: usize = 32;

/// Maximum path segments generated for [`RelativePath`] under
/// [`SizeProfile::FULL_BOUNDARY`].
const DEFAULT_PATH_SEGMENTS: usize = 6;

// ─── Core `ArbitraryRule`, `ArbitraryCheck`, `profiled_refined` ─────────────

/// Constructive property-test strategy provider for a refinement rule
/// (`ARC-L4-01`, `VS-SCH-02`).
///
/// Implementers carry a soundness obligation: every value emitted by
/// [`Self::arbitrary_strategy`] or [`Self::strategy_with_profile`] MUST be
/// admitted by [`Rule::refine`]. [`Refined<T, R>`]'s [`Arbitrary`]
/// implementation maps generated raw values through [`Refined::try_new`] and
/// panics loudly on any strategy defect rather than silently discarding
/// samples.
pub trait ArbitraryRule<T: StableModel + fmt::Debug + 'static>: Rule<T> {
    /// Strategy type producing raw admissible values of `T`.
    type Strategy: Strategy<Value = T> + 'static;

    /// Construct a strategy producing admissible values of `T` under
    /// [`SizeProfile::FULL_BOUNDARY`].
    fn arbitrary_strategy() -> Self::Strategy;

    /// Construct a strategy producing admissible values of `T` clamped to
    /// `profile` when this rule has a size dimension.
    ///
    /// For string rules, `profile` bounds Unicode scalar counts on pure
    /// `LenChars` paths and UTF-8 byte lengths on `LenBytes` and coupled
    /// `LenChars` + `LenBytes` paths (where [`SizeProfile::FULL_BOUNDARY`]
    /// scales the effective byte cap by the alphabet's maximum UTF-8 character
    /// width via `coupled_byte_caps`).
    fn strategy_with_profile(_profile: SizeProfile) -> BoxedStrategy<T> {
        Self::arbitrary_strategy().boxed()
    }

    /// Optional canonical [`Schema`] used by conjunctions (`And`, `All`,
    /// `AndLift`, `AllLift`) to fuse bounds constructively and fail immediately
    /// on empty intersections.
    #[must_use]
    fn schema_hint() -> Option<Schema> {
        None
    }

    /// Optional constructive strategy derived directly from a fused [`Schema`].
    #[must_use]
    fn strategy_from_fused_schema(
        _schema: &Schema,
        _profile: SizeProfile,
    ) -> Option<BoxedStrategy<T>> {
        None
    }

    /// Optional constructive strategy constraining `Self` by an additional
    /// external [`Schema`] when `Self` has no finite schema of its own (for
    /// example, `EachChar<PrintableChar>` composed with `LenChars` or
    /// `NonEmpty`).
    #[must_use]
    fn strategy_constrained_by_schema(
        _schema: &Schema,
        _profile: SizeProfile,
    ) -> Option<BoxedStrategy<T>> {
        None
    }
}

/// Opt-in property-test strategy provider for a consumer [`Check<T>`]
/// (`ARC-L4-01`, `VS-SCH-02`).
///
/// Implementing `ArbitraryCheck<T>` on a local `Check<T>` type automatically
/// provides [`ArbitraryRule<T>`] for [`Filter<P>`] (and therefore
/// `Arbitrary` for `Refined<T, Filter<P>>` and `refinement!` newtypes wrapping
/// `Filter<P>`) without hitting Rust's orphan rule (`E0117`).
///
/// Consumer checks that omit `ArbitraryCheck<T>` intentionally receive no
/// default rejection-sampling strategy (`VS-SCH-02`).
pub trait ArbitraryCheck<T: StableModel + fmt::Debug + 'static>: Check<T> {
    /// Strategy type producing values of `T` accepted by [`Check::check`].
    type Strategy: Strategy<Value = T> + 'static;

    /// Construct a strategy producing values accepted by [`Check::check`].
    fn arbitrary_strategy() -> Self::Strategy;

    /// Construct a strategy clamped to `profile` when the check has a size
    /// dimension.
    fn strategy_with_profile(_profile: SizeProfile) -> BoxedStrategy<T> {
        Self::arbitrary_strategy().boxed()
    }
}

impl<T, P> ArbitraryRule<T> for Filter<P>
where
    T: StableModel + fmt::Debug + 'static,
    P: ArbitraryCheck<T>,
{
    type Strategy = P::Strategy;

    fn arbitrary_strategy() -> Self::Strategy {
        P::arbitrary_strategy()
    }

    fn strategy_with_profile(profile: SizeProfile) -> BoxedStrategy<T> {
        P::strategy_with_profile(profile)
    }
}

/// Construct a [`Refined<T, R>`] strategy clamped to a verified Layer 2
/// [`SizeProfile`] (`ARC-L4-01`, `ARC-MIG-01`, `VS-SCH-02`).
///
/// Every generated value passes through [`Refined::try_new`].
///
/// # `SizeProfile` Byte vs. Char Semantics on Coupled UTF-8 Strings
///
/// Pure `LenChars` string strategies interpret `profile` as Unicode scalar
/// (`char`) counts, whereas `LenBytes` and coupled `LenChars` + `LenBytes`
/// string strategies interpret `profile` as UTF-8 byte lengths. Under
/// [`SizeProfile::FULL_BOUNDARY`], coupled UTF-8 string generation scales its
/// effective default and exact byte caps by the character alphabet's maximum
/// UTF-8 byte width (`max_width` in `1..=4` via `coupled_byte_caps`) so
/// multi-byte alphabets never suffer an artificial byte cliff when combining
/// `LenChars` and `LenBytes`. Explicit profiles (e.g.
/// [`SizeProfile::small_valid`]) clamp the coupled UTF-8 byte range directly
/// and snap to a reachable admissible byte length without producing invalid
/// samples.
///
/// # Panics
///
/// The returned strategy panics loudly if `R`'s strategy emits an inadmissible
/// value.
pub fn profiled_refined<T, R>(profile: SizeProfile) -> BoxedStrategy<Refined<T, R>>
where
    T: StableModel + fmt::Debug + 'static,
    R: ArbitraryRule<T> + 'static,
    R::Error: fmt::Debug,
{
    let raw_strategy = if profile == SizeProfile::FULL_BOUNDARY {
        R::arbitrary_strategy().boxed()
    } else {
        R::strategy_with_profile(profile)
    };
    raw_strategy
        .prop_map(|raw| {
            Refined::<T, R>::try_new(raw)
                .expect("ArbitraryRule strategy emitted an inadmissible value")
        })
        .boxed()
}

impl<T, R> Arbitrary for Refined<T, R>
where
    T: StableModel + fmt::Debug + 'static,
    R: ArbitraryRule<T> + 'static,
    R::Error: fmt::Debug,
{
    type Parameters = SizeProfile;
    type Strategy = BoxedStrategy<Self>;

    fn arbitrary_with(args: Self::Parameters) -> Self::Strategy {
        profiled_refined::<T, R>(args)
    }
}

impl<T> Arbitrary for Opaque<T>
where
    T: Arbitrary + 'static,
    T::Strategy: 'static,
{
    type Parameters = T::Parameters;
    type Strategy = BoxedStrategy<Self>;

    fn arbitrary_with(args: Self::Parameters) -> Self::Strategy {
        T::arbitrary_with(args).prop_map(Self).boxed()
    }
}

/// Cross-field filtered strategy helper used by `record!` macro expansions
/// (`ARC-L3-02`, `ARC-L4-01`, `VS-SCH-02`).
///
/// Product-record relations are the single documented cross-field exception
/// where independent field generation filtered through [`Refined::try_new`] is
/// permitted; unsatisfiable record predicates fail loudly via proptest's
/// rejection limit.
pub fn arbitrary_record<Raw, R, Out>(
    args: Raw::Parameters,
    wrap: fn(Refined<Raw, R>) -> Out,
) -> BoxedStrategy<Out>
where
    Raw: StableModel + Arbitrary + 'static,
    Raw::Strategy: 'static,
    R: Rule<Raw> + 'static,
    Out: fmt::Debug + 'static,
{
    Raw::arbitrary_with(args)
        .prop_filter_map("record cross-field invariant", move |raw| {
            Refined::<Raw, R>::try_new(raw).ok().map(wrap)
        })
        .boxed()
}

// ─── Shared Edge-Biased & SizeProfile Helpers ───────────────────────────────

fn edge_points_i128(lo: i128, hi: i128) -> Vec<i128> {
    let mut edges = vec![lo, hi];
    let lo_next = lo
        .checked_add(1)
        .expect("lo < hi guarantees lo < i128::MAX");
    if lo_next < hi {
        edges.push(lo_next);
    }
    let hi_prev = hi
        .checked_sub(1)
        .expect("lo < hi guarantees hi > i128::MIN");
    if hi_prev > lo_next {
        edges.push(hi_prev);
    }
    if lo < 0 && hi > 0 {
        edges.push(0);
    }
    edges
}

fn edge_biased_i128(lo: i128, hi: i128) -> BoxedStrategy<i128> {
    assert!(lo <= hi, "uninhabited numeric range: {lo} > {hi}");
    if lo == hi {
        return Just(lo).boxed();
    }
    let edges = edge_points_i128(lo, hi);
    prop_oneof![
        1 => proptest::sample::select(edges),
        3 => lo..=hi,
    ]
    .boxed()
}

fn edge_biased_usize(lo: usize, hi: usize) -> BoxedStrategy<usize> {
    let lo_i = i128::try_from(lo).expect("usize fits in i128");
    let hi_i = i128::try_from(hi).expect("usize fits in i128");
    edge_biased_i128(lo_i, hi_i)
        .prop_map(|v| usize::try_from(v).expect("clamped usize fits in usize"))
        .boxed()
}

fn effective_len_range(
    min: usize,
    max: usize,
    profile: SizeProfile,
    default_cap: usize,
    exact_cap: usize,
) -> (usize, usize) {
    let rule_bound =
        LenBound::try_new(min, max).expect("rule length bounds must satisfy min <= max");
    let clamped = profile.clamp_bound(rule_bound);
    let lo = *clamped.lo();
    let raw_hi = *clamped.hi();
    let hi = if profile == SizeProfile::FULL_BOUNDARY && raw_hi > exact_cap {
        lo.checked_add(default_cap)
            .map_or(raw_hi, |capped| raw_hi.min(capped))
    } else {
        raw_hi
    };
    (lo, hi)
}

fn interval_diff(a: (i128, i128), b: (i128, i128)) -> Vec<(i128, i128)> {
    if a.1 < b.0 || b.1 < a.0 {
        return vec![a];
    }
    let mut out = Vec::new();
    if a.0 < b.0 {
        let hi =
            b.0.checked_sub(1)
                .expect("a.0 < b.0 guarantees b.0 > i128::MIN");
        out.push((a.0, hi));
    }
    if b.1 < a.1 {
        let lo =
            b.1.checked_add(1)
                .expect("b.1 < a.1 guarantees b.1 < i128::MAX");
        out.push((lo, a.1));
    }
    out
}

#[expect(
    clippy::unneeded_field_pattern,
    reason = "explicit field wildcards satisfy clippy::rest_pattern_accessible_field"
)]
fn collect_int_intervals(
    schema: &Schema,
    expected_kind: IntScalarKind,
    out: &mut Vec<(i128, i128)>,
) -> bool {
    match schema.view() {
        SchemaView::Interval(ScalarInterval::Int(iv)) if iv.kind() == expected_kind => {
            out.push((iv.lo().unwrap_or(i128::MIN), iv.hi().unwrap_or(i128::MAX)));
            true
        }
        SchemaView::Union(branches) => {
            for branch in branches.as_slice() {
                if !collect_int_intervals(branch, expected_kind, out) {
                    return false;
                }
            }
            true
        }
        SchemaView::Empty
        | SchemaView::Interval(
            ScalarInterval::Int(_) | ScalarInterval::Float(_) | ScalarInterval::Decimal(_),
        )
        | SchemaView::Str {
            len: _,
            unit: _,
            alphabet: _,
            first: _,
        }
        | SchemaView::Regex(_)
        | SchemaView::Enumerated(_)
        | SchemaView::Collection {
            len: _,
            element: _,
            sorted: _,
            unique: _,
        }
        | SchemaView::Intersection(_)
        | SchemaView::Canonicalized {
            morphism: _,
            inner: _,
        } => false,
    }
}

fn strategy_from_int_pieces<T: ArbitraryNumeric>(
    pieces: &[(i128, i128)],
    empty_msg: &str,
) -> BoxedStrategy<T> {
    let strategies: Vec<BoxedStrategy<T>> = pieces
        .iter()
        .filter_map(|&(lo, hi)| {
            let eff_lo = lo.max(T::NATIVE_MIN);
            let eff_hi = hi.min(T::NATIVE_MAX);
            (eff_lo <= eff_hi).then(|| T::arbitrary_in_range(eff_lo, eff_hi))
        })
        .collect();
    assert!(!strategies.is_empty(), "{empty_msg}");
    Union::new(strategies).boxed()
}

fn strategy_from_numeric_schema<T: ArbitraryNumeric>(schema: &Schema) -> Option<BoxedStrategy<T>> {
    let mut pieces = Vec::new();
    if !collect_int_intervals(schema, IntScalarKind::Integer, &mut pieces) {
        return None;
    }
    Some(strategy_from_int_pieces(
        &pieces,
        "uninhabited numeric conjunction for carrier bounds",
    ))
}

fn strategy_from_duration_schema(schema: &Schema) -> Option<BoxedStrategy<Duration>> {
    let mut pieces = Vec::new();
    if !collect_int_intervals(schema, IntScalarKind::Duration, &mut pieces) {
        return None;
    }
    let max_i128 = i128::try_from(DURATION_MAX_NANOS).expect("DURATION_MAX_NANOS fits in i128");
    let strategies: Vec<BoxedStrategy<Duration>> = pieces
        .into_iter()
        .filter_map(|(lo, hi)| {
            let eff_lo = lo.max(0);
            let eff_hi = hi.min(max_i128);
            (eff_lo <= eff_hi).then(|| {
                let lo_u = u128::try_from(eff_lo).expect("non-negative duration bound");
                let hi_u = u128::try_from(eff_hi).expect("non-negative duration bound");
                edge_biased_duration(lo_u, hi_u)
            })
        })
        .collect();
    assert!(
        !strategies.is_empty(),
        "uninhabited duration conjunction for Duration::ZERO..=Duration::MAX",
    );
    Some(Union::new(strategies).boxed())
}

// ─── Layer 1 Numeric & Finite-Index Generators ──────────────────────────────

/// Edge-biased range strategy for any [`Numeric`] carrier (`ARC-L4-01`,
/// `VS-SCH-02`).
pub trait ArbitraryNumeric: Numeric + fmt::Debug + 'static {
    /// Construct an edge-biased strategy over the inclusive range `lo..=hi`
    /// clamped to `Self::NATIVE_MIN..=Self::NATIVE_MAX`.
    ///
    /// # Panics
    ///
    /// Panics loudly if the clamped range is empty (`lo.max(NATIVE_MIN) >
    /// hi.min(NATIVE_MAX)`).
    fn arbitrary_in_range(lo: i128, hi: i128) -> BoxedStrategy<Self>;
}

impl<T> ArbitraryNumeric for T
where
    T: Numeric + fmt::Debug + 'static,
{
    fn arbitrary_in_range(lo: i128, hi: i128) -> BoxedStrategy<Self> {
        let eff_lo = lo.max(Self::NATIVE_MIN);
        let eff_hi = hi.min(Self::NATIVE_MAX);
        assert!(
            eff_lo <= eff_hi,
            "uninhabited numeric range [{lo}, {hi}] for carrier bounds [{}, {}]",
            Self::NATIVE_MIN,
            Self::NATIVE_MAX,
        );
        edge_biased_i128(eff_lo, eff_hi)
            .prop_map(|v| Self::from_i128(v).expect("clamped numeric value must fit carrier"))
            .boxed()
    }
}

impl<T, const MIN: i128, const MAX: i128> ArbitraryRule<T> for Within<MIN, MAX>
where
    T: ArbitraryNumeric + SchemaValue,
    Self: SchemaRule<T>,
{
    type Strategy = BoxedStrategy<T>;

    fn arbitrary_strategy() -> Self::Strategy {
        T::arbitrary_in_range(MIN, MAX)
    }

    fn schema_hint() -> Option<Schema> {
        Some(Self::schema())
    }

    fn strategy_from_fused_schema(
        schema: &Schema,
        _profile: SizeProfile,
    ) -> Option<BoxedStrategy<T>> {
        strategy_from_numeric_schema(schema)
    }
}

impl<T, const MIN: i128> ArbitraryRule<T> for AtLeast<MIN>
where
    T: ArbitraryNumeric + SchemaValue,
    Self: SchemaRule<T>,
{
    type Strategy = BoxedStrategy<T>;

    fn arbitrary_strategy() -> Self::Strategy {
        T::arbitrary_in_range(MIN, T::NATIVE_MAX)
    }

    fn schema_hint() -> Option<Schema> {
        Some(Self::schema())
    }

    fn strategy_from_fused_schema(
        schema: &Schema,
        _profile: SizeProfile,
    ) -> Option<BoxedStrategy<T>> {
        strategy_from_numeric_schema(schema)
    }
}

impl<T, const MAX: i128> ArbitraryRule<T> for AtMost<MAX>
where
    T: ArbitraryNumeric + SchemaValue,
    Self: SchemaRule<T>,
{
    type Strategy = BoxedStrategy<T>;

    fn arbitrary_strategy() -> Self::Strategy {
        T::arbitrary_in_range(T::NATIVE_MIN, MAX)
    }

    fn schema_hint() -> Option<Schema> {
        Some(Self::schema())
    }

    fn strategy_from_fused_schema(
        schema: &Schema,
        _profile: SizeProfile,
    ) -> Option<BoxedStrategy<T>> {
        strategy_from_numeric_schema(schema)
    }
}

impl<T, const MIN: i128> ArbitraryRule<T> for GreaterThan<MIN>
where
    T: ArbitraryNumeric + SchemaValue,
    Self: SchemaRule<T>,
{
    type Strategy = BoxedStrategy<T>;

    fn arbitrary_strategy() -> Self::Strategy {
        let lo = MIN
            .checked_add(1)
            .expect("GreaterThan<i128::MAX> is uninhabited");
        T::arbitrary_in_range(lo, T::NATIVE_MAX)
    }

    fn schema_hint() -> Option<Schema> {
        Some(Self::schema())
    }

    fn strategy_from_fused_schema(
        schema: &Schema,
        _profile: SizeProfile,
    ) -> Option<BoxedStrategy<T>> {
        strategy_from_numeric_schema(schema)
    }
}

impl<T, const MAX: i128> ArbitraryRule<T> for LessThan<MAX>
where
    T: ArbitraryNumeric + SchemaValue,
    Self: SchemaRule<T>,
{
    type Strategy = BoxedStrategy<T>;

    fn arbitrary_strategy() -> Self::Strategy {
        let hi = MAX
            .checked_sub(1)
            .expect("LessThan<i128::MIN> is uninhabited");
        T::arbitrary_in_range(T::NATIVE_MIN, hi)
    }

    fn schema_hint() -> Option<Schema> {
        Some(Self::schema())
    }

    fn strategy_from_fused_schema(
        schema: &Schema,
        _profile: SizeProfile,
    ) -> Option<BoxedStrategy<T>> {
        strategy_from_numeric_schema(schema)
    }
}

impl<T, const N: i128> ArbitraryRule<T> for EqualTo<N>
where
    T: ArbitraryNumeric + SchemaValue,
    Self: SchemaRule<T>,
{
    type Strategy = BoxedStrategy<T>;

    fn arbitrary_strategy() -> Self::Strategy {
        T::arbitrary_in_range(N, N)
    }

    fn schema_hint() -> Option<Schema> {
        Some(Self::schema())
    }

    fn strategy_from_fused_schema(
        schema: &Schema,
        _profile: SizeProfile,
    ) -> Option<BoxedStrategy<T>> {
        strategy_from_numeric_schema(schema)
    }
}

impl<T, R> ArbitraryRule<T> for Not<R>
where
    T: ArbitraryNumeric + Copy + SchemaValue,
    R: Rule<T, Error = NumericError> + SchemaInterval<T>,
    Self: SchemaRule<T>,
{
    type Strategy = BoxedStrategy<T>;

    fn arbitrary_strategy() -> Self::Strategy {
        let (opt_lo, opt_hi) = R::interval_bounds();
        let excluded = (
            opt_lo.unwrap_or(T::NATIVE_MIN),
            opt_hi.unwrap_or(T::NATIVE_MAX),
        );
        let pieces = interval_diff((T::NATIVE_MIN, T::NATIVE_MAX), excluded);
        strategy_from_int_pieces(&pieces, "uninhabited Not<R> numeric domain")
    }

    fn schema_hint() -> Option<Schema> {
        Some(Self::schema())
    }

    fn strategy_from_fused_schema(
        schema: &Schema,
        _profile: SizeProfile,
    ) -> Option<BoxedStrategy<T>> {
        strategy_from_numeric_schema(schema)
    }
}

impl<T, A, B> ArbitraryRule<T> for Xor<A, B>
where
    T: ArbitraryNumeric + Copy + SchemaValue,
    A: Rule<T, Error = NumericError> + SchemaInterval<T>,
    B: Rule<T, Error = NumericError> + SchemaInterval<T>,
    Self: SchemaRule<T>,
{
    type Strategy = BoxedStrategy<T>;

    fn arbitrary_strategy() -> Self::Strategy {
        let (a_lo, a_hi) = A::interval_bounds();
        let (b_lo, b_hi) = B::interval_bounds();
        let a_iv = (a_lo.unwrap_or(T::NATIVE_MIN), a_hi.unwrap_or(T::NATIVE_MAX));
        let b_iv = (b_lo.unwrap_or(T::NATIVE_MIN), b_hi.unwrap_or(T::NATIVE_MAX));
        let mut pieces = interval_diff(a_iv, b_iv);
        pieces.extend(interval_diff(b_iv, a_iv));
        strategy_from_int_pieces(&pieces, "uninhabited Xor<A, B> numeric domain")
    }

    fn schema_hint() -> Option<Schema> {
        Some(Self::schema())
    }

    fn strategy_from_fused_schema(
        schema: &Schema,
        _profile: SizeProfile,
    ) -> Option<BoxedStrategy<T>> {
        strategy_from_numeric_schema(schema)
    }
}

impl<const N: usize> ArbitraryRule<usize> for IndexBelow<N> {
    type Strategy = BoxedStrategy<usize>;

    fn arbitrary_strategy() -> Self::Strategy {
        let max_idx = N.checked_sub(1).expect("IndexBelow<0> is uninhabited");
        edge_biased_usize(0, max_idx)
    }
}

// ─── Layer 1 Character & String Generators ──────────────────────────────────

/// Build an edge-biased `char` strategy directly from a verified Layer 2
/// non-empty [`CharSet`] (`ARC-L4-01`, `VS-SCH-02`).
///
/// # Panics
///
/// Never panics on valid Layer 2 [`CharSet`] values (which enforce `len >= 1`).
pub fn strategy_from_char_set(set: &CharSet) -> BoxedStrategy<char> {
    let ranges = set.as_ranges();
    let first = ranges.first().expect("CharSet is guaranteed non-empty");
    let last = ranges.last().expect("CharSet is guaranteed non-empty");
    if ranges.len() == 1 && first.lo() == first.hi() {
        return Just(*first.lo()).boxed();
    }
    let edges = vec![*first.lo(), *first.hi(), *last.lo(), *last.hi()];
    let range_strats: Vec<BoxedStrategy<char>> = ranges
        .iter()
        .map(|range| proptest::char::range(*range.lo(), *range.hi()).boxed())
        .collect();
    prop_oneof![
        1 => proptest::sample::select(edges),
        3 => Union::new(range_strats),
    ]
    .boxed()
}

/// Character generator for a [`CharPredicate`] (`ARC-L4-01`, `VS-SCH-02`).
pub trait ArbitraryChar: CharPredicate {
    /// Construct a `char` strategy if at least one Unicode scalar matches
    /// this predicate, or `None` when the predicate is uninhabited (empty
    /// [`CharSet`]).
    #[must_use]
    fn try_char_strategy() -> Option<BoxedStrategy<char>>;

    /// Optional canonical [`CharSet`] hint for schema-fused conjunction
    /// strategies (`And`, `All`, `AndLift`, `AllLift`).
    ///
    /// Predicates backed by [`SchemaChar`] return `Some(Self::char_set())`
    /// (`Some(None)` denotes an empty character set); opaque Layer 4 TCB
    /// predicates (such as `PrintableChar`) omit [`SchemaChar`] and return
    /// `None`.
    #[must_use]
    fn char_set_hint() -> Option<Option<CharSet>> {
        None
    }

    /// Construct a `char` strategy matching this predicate.
    ///
    /// # Panics
    ///
    /// Panics loudly if the predicate admits no Unicode scalar (empty
    /// [`CharSet`]).
    fn char_strategy() -> BoxedStrategy<char> {
        Self::try_char_strategy()
            .expect("ArbitraryChar predicate admits no Unicode scalar (empty CharSet)")
    }
}

macro_rules! impl_arbitrary_char_from_schema {
    ($($pred:ty),+ $(,)?) => {
        $(
            impl ArbitraryChar for $pred {
                fn try_char_strategy() -> Option<BoxedStrategy<char>> {
                    Self::char_set().as_ref().map(strategy_from_char_set)
                }

                fn char_set_hint() -> Option<Option<CharSet>> {
                    Some(Self::char_set())
                }
            }
        )+
    };
}

impl_arbitrary_char_from_schema!(
    Ascii,
    AsciiGraphic,
    AsciiAlphabetic,
    AsciiAlphanumeric,
    AsciiUpperChar,
    AsciiLowerChar,
    AsciiDigit,
    IdentChar,
    IdentStart,
    IdentDashChar,
    NonControl,
    PrintableLine,
    PrintableMultiline,
);

#[cfg(feature = "hex")]
impl_arbitrary_char_from_schema!(HexChar, HexLowerChar);

impl<const CODE: u32> ArbitraryChar for CharLiteral<CODE> {
    fn try_char_strategy() -> Option<BoxedStrategy<char>> {
        Self::char_set().as_ref().map(strategy_from_char_set)
    }

    fn char_set_hint() -> Option<Option<CharSet>> {
        Some(Self::char_set())
    }
}

impl<A, B> ArbitraryChar for CharEither<A, B>
where
    A: SchemaChar,
    B: SchemaChar,
{
    fn try_char_strategy() -> Option<BoxedStrategy<char>> {
        Self::char_set().as_ref().map(strategy_from_char_set)
    }

    fn char_set_hint() -> Option<Option<CharSet>> {
        Some(Self::char_set())
    }
}

impl<A, B> ArbitraryChar for CharExcept<A, B>
where
    A: SchemaChar,
    B: SchemaChar,
{
    fn try_char_strategy() -> Option<BoxedStrategy<char>> {
        Self::char_set().as_ref().map(strategy_from_char_set)
    }

    fn char_set_hint() -> Option<Option<CharSet>> {
        Some(Self::char_set())
    }
}

fn str_chars_strategy(
    lo: usize,
    hi: usize,
    alphabet: &CharSet,
    first: Option<&CharSet>,
) -> BoxedStrategy<String> {
    let body = strategy_from_char_set(alphabet);
    if let Some(first_cs) = first {
        let head = strategy_from_char_set(first_cs);
        edge_biased_usize(lo, hi)
            .prop_flat_map(move |n| {
                if n == 0 {
                    Just(String::new()).boxed()
                } else {
                    let tail_len = n.checked_sub(1).expect("n > 0");
                    (
                        head.clone(),
                        proptest::collection::vec(body.clone(), tail_len),
                    )
                        .prop_map(move |(h, tail)| {
                            let mut out = String::with_capacity(n);
                            out.push(h);
                            out.extend(tail);
                            out
                        })
                        .boxed()
                }
            })
            .boxed()
    } else {
        edge_biased_usize(lo, hi)
            .prop_flat_map(move |n| {
                proptest::collection::vec(body.clone(), n)
                    .prop_map(|cs| cs.into_iter().collect::<String>())
            })
            .boxed()
    }
}

const UTF8_WIDTH_BOUNDS: [(char, char); 4] = [
    ('\0', '\u{7F}'),
    ('\u{80}', '\u{7FF}'),
    ('\u{800}', '\u{FFFF}'),
    ('\u{10000}', '\u{10FFFF}'),
];

struct Utf8WidthBuckets {
    buckets: [Option<CharSet>; 4],
    mask: u8,
}

impl Utf8WidthBuckets {
    fn from_char_set(set: &CharSet) -> Self {
        let mut mask = 0_u8;
        let buckets = core::array::from_fn(|idx| {
            let &(lo, hi) = UTF8_WIDTH_BOUNDS
                .get(idx)
                .expect("UTF-8 width index in 0..4");
            let range_set =
                CharSet::from_range(CharRange::try_new(lo, hi).expect("valid UTF-8 width range"));
            let inter = set.intersection(&range_set);
            if inter.is_some() {
                let bit = 1_u8
                    .checked_shl(u32::try_from(idx).expect("idx < 4"))
                    .expect("idx < 4");
                mask |= bit;
            }
            inter
        });
        Self { buckets, mask }
    }
}

verus! {

/// Whether 4-bit UTF-8 width mask `mask` includes scalar byte-width `w` (`1..=4`).
pub open spec fn spec_mask_has_width(mask: u8, w: nat) -> bool {
    1 <= w <= 4 && ((mask >> ((w - 1) as u8)) & 1u8) != 0
}

/// Minimum UTF-8 byte-width (`1..=4`) present in non-zero 4-bit mask `mask`.
pub open spec fn spec_mask_min_width(mask: u8) -> nat {
    if (mask & 1u8) != 0 {
        1
    } else if (mask & 2u8) != 0 {
        2
    } else if (mask & 4u8) != 0 {
        3
    } else {
        4
    }
}

/// Maximum UTF-8 byte-width (`1..=4`) present in non-zero 4-bit mask `mask`.
pub open spec fn spec_mask_max_width(mask: u8) -> nat {
    if (mask & 8u8) != 0 {
        4
    } else if (mask & 4u8) != 0 {
        3
    } else if (mask & 2u8) != 0 {
        2
    } else {
        1
    }
}

/// Number of widths (`1..=4`) enabled in 4-bit mask `mask`.
pub open spec fn spec_mask_count(mask: u8) -> nat {
    (if (mask & 1u8) != 0 {
        1nat
    } else {
        0nat
    }) + (if (mask & 2u8) != 0 {
        1nat
    } else {
        0nat
    }) + (if (mask & 4u8) != 0 {
        1nat
    } else {
        0nat
    }) + (if (mask & 8u8) != 0 {
        1nat
    } else {
        0nat
    })
}

/// Exact validity predicate for a 4-width UTF-8 count decomposition `[c0, c1, c2, c3]`.
pub open spec fn spec_valid_utf8_width_decomp(
    mask: u8,
    m: nat,
    rem: nat,
    counts: [usize; 4],
) -> bool {
    &&& (counts[0] as nat) + (counts[1] as nat) + (counts[2] as nat) + (counts[3] as nat) == m
    &&& (counts[0] as nat) + 2 * (counts[1] as nat) + 3 * (counts[2] as nat) + 4 * (
    counts[3] as nat) == rem
    &&& (counts[0] > 0 ==> (mask & 1u8) != 0)
    &&& (counts[1] > 0 ==> (mask & 2u8) != 0)
    &&& (counts[2] > 0 ==> (mask & 4u8) != 0)
    &&& (counts[3] > 0 ==> (mask & 8u8) != 0)
    &&& forall|i: int| 0 <= i < 4 && (#[trigger] counts[i]) > 0 ==> ((mask >> (i as u8)) & 1u8) != 0
}

/// Exact reachability predicate: `(m, rem)` is realizable by `mask` iff there
/// exists a valid `[usize; 4]` width decomposition.
pub open spec fn spec_tail_widths_reachable(mask: u8, m: nat, rem: nat) -> bool {
    exists|counts: [usize; 4]| #[trigger] spec_valid_utf8_width_decomp(mask, m, rem, counts)
}

/// Closed-form arithmetic criterion proved equivalent to [`spec_tail_widths_reachable`].
#[verifier::opaque]
pub open spec fn spec_tail_widths_reachable_formula(mask: u8, m: nat, rem: nat) -> bool {
    let t_min = spec_mask_min_width(mask);
    let t_max = spec_mask_max_width(mask);
    let min_b = m * t_min;
    let max_b = m * t_max;
    min_b <= rem <= max_b && {
        let d = (rem - min_b) as nat;
        let span = (max_b - min_b) as nat;
        match mask {
            0b0101u8 | 0b1010u8 => d % 2 == 0,
            0b1001u8 => d % 3 == 0,
            0b1011u8 => d + 1 != span,
            0b1101u8 => d != 1,
            _ => true,
        }
    }
}

/// Exact deterministic peel count computed by [`peel_width_count`].
#[verifier::opaque]
pub open spec fn spec_peel_width_count(
    w: nat,
    r_min: nat,
    r_max: nat,
    m: nat,
    rem: nat,
    seed: nat,
) -> nat {
    let (c_lo, c_hi) = if w == 1 {
        let m_min = m * r_min;
        let lo_num: nat = if m_min > rem {
            (m_min - rem) as nat
        } else {
            0
        };
        let lo_den: nat = (r_min - w) as nat;
        let hi_num: nat = (m * r_max - rem) as nat;
        let hi_den: nat = (r_max - w) as nat;
        (((lo_num + lo_den - 1) as nat) / lo_den, hi_num / hi_den)
    } else {
        let m_max = m * r_max;
        let lo_num: nat = if rem > m_max {
            (rem - m_max) as nat
        } else {
            0
        };
        let lo_den: nat = (w - r_max) as nat;
        let hi_num: nat = (rem - m * r_min) as nat;
        let hi_den: nat = (w - r_min) as nat;
        (((lo_num + lo_den - 1) as nat) / lo_den, hi_num / hi_den)
    };
    let len: nat = (c_hi - c_lo + 1) as nat;
    c_lo + (seed % len)
}

/// Functional specification of [`decompose_tail_widths`] starting from accumulator `(c0, c1, c2, c3)`.
#[verifier::opaque]
pub open spec fn spec_decompose_tail_widths_acc(
    mask: u8,
    m: nat,
    rem: nat,
    seeds: [usize; 2],
    seed_idx: nat,
    c0: usize,
    c1: usize,
    c2: usize,
    c3: usize,
) -> (usize, usize, usize, usize)
    decreases
            if seed_idx <= 2 {
                (2 - seed_idx) as nat
            } else {
                0nat
            },
{
    if 1 <= mask <= 15 && spec_mask_count(mask) >= 3 && seed_idx < 2 {
        let w: nat = if mask == 0b1101u8 {
            1
        } else {
            spec_mask_max_width(mask)
        };
        let w_idx: int = (w - 1) as int;
        let bit: u8 = 1u8 << (w_idx as u8);
        let rest: u8 = mask & !bit;
        let r_min = spec_mask_min_width(rest);
        let r_max = spec_mask_max_width(rest);
        let c = #[verifier::truncate]
        (spec_peel_width_count(w, r_min, r_max, m, rem, seeds[seed_idx as int] as nat) as usize);
        spec_decompose_tail_widths_acc(
            rest,
            (m - (c as nat)) as nat,
            (rem - (c as nat) * w) as nat,
            seeds,
            seed_idx + 1,
            if w_idx == 0 {
                c
            } else {
                c0
            },
            if w_idx == 1 {
                c
            } else {
                c1
            },
            if w_idx == 2 {
                c
            } else {
                c2
            },
            if w_idx == 3 {
                c
            } else {
                c3
            },
        )
    } else if 1 <= mask <= 15 {
        let lo_w = spec_mask_min_width(mask);
        let hi_w = spec_mask_max_width(mask);
        let lo_idx: int = (lo_w - 1) as int;
        let hi_idx: int = (hi_w - 1) as int;
        if lo_w == hi_w {
            let m_u = #[verifier::truncate]
            (m as usize);
            (
                if lo_idx == 0 {
                    m_u
                } else {
                    c0
                },
                if lo_idx == 1 {
                    m_u
                } else {
                    c1
                },
                if lo_idx == 2 {
                    m_u
                } else {
                    c2
                },
                if lo_idx == 3 {
                    m_u
                } else {
                    c3
                },
            )
        } else {
            let diff = (hi_w - lo_w) as nat;
            let c_hi = #[verifier::truncate]
            ((((rem - m * lo_w) as nat) / diff) as usize);
            let c_lo = #[verifier::truncate]
            (((m - (c_hi as nat)) as nat) as usize);
            (
                if lo_idx == 0 {
                    c_lo
                } else if hi_idx == 0 {
                    c_hi
                } else {
                    c0
                },
                if lo_idx == 1 {
                    c_lo
                } else if hi_idx == 1 {
                    c_hi
                } else {
                    c1
                },
                if lo_idx == 2 {
                    c_lo
                } else if hi_idx == 2 {
                    c_hi
                } else {
                    c2
                },
                if lo_idx == 3 {
                    c_lo
                } else if hi_idx == 3 {
                    c_hi
                } else {
                    c3
                },
            )
        }
    } else {
        (c0, c1, c2, c3)
    }
}

/// Functional specification of [`decompose_tail_widths`].
pub open spec fn spec_decompose_tail_widths(mask: u8, m: nat, rem: nat, seeds: [usize; 2]) -> (
    usize,
    usize,
    usize,
    usize,
) {
    spec_decompose_tail_widths_acc(mask, m, rem, seeds, 0, 0usize, 0usize, 0usize, 0usize)
}

proof fn lemma_mask_bits_props(mask: u8)
    requires
        1 <= mask <= 15,
    ensures
        ((mask >> 0u8) & 1u8 != 0) <==> ((mask & 1u8) != 0),
        ((mask >> 1u8) & 1u8 != 0) <==> ((mask & 2u8) != 0),
        ((mask >> 2u8) & 1u8 != 0) <==> ((mask & 4u8) != 0),
        ((mask >> 3u8) & 1u8 != 0) <==> ((mask & 8u8) != 0),
        ((mask & 1u8) != 0) || ((mask & 2u8) != 0) || ((mask & 4u8) != 0) || ((mask & 8u8) != 0),
        (mask & 1u8 != 0) <==> (mask == 1 || mask == 3 || mask == 5 || mask == 7 || mask == 9
            || mask == 11 || mask == 13 || mask == 15),
        (mask & 2u8 != 0) <==> (mask == 2 || mask == 3 || mask == 6 || mask == 7 || mask == 10
            || mask == 11 || mask == 14 || mask == 15),
        (mask & 4u8 != 0) <==> (mask == 4 || mask == 5 || mask == 6 || mask == 7 || mask == 12
            || mask == 13 || mask == 14 || mask == 15),
        (mask & 8u8 != 0) <==> (mask == 8 || mask == 9 || mask == 10 || mask == 11 || mask == 12
            || mask == 13 || mask == 14 || mask == 15),
{
    assert((((mask >> 0u8) & 1u8 != 0) <==> ((mask & 1u8) != 0)) && (((mask >> 1u8) & 1u8 != 0)
        <==> ((mask & 2u8) != 0)) && (((mask >> 2u8) & 1u8 != 0) <==> ((mask & 4u8) != 0)) && (((
    mask >> 3u8) & 1u8 != 0) <==> ((mask & 8u8) != 0)) && (((mask & 1u8) != 0) || ((mask & 2u8)
        != 0) || ((mask & 4u8) != 0) || ((mask & 8u8) != 0)) && (((mask & 1u8) != 0) <==> (mask
        == 1u8 || mask == 3u8 || mask == 5u8 || mask == 7u8 || mask == 9u8 || mask == 11u8 || mask
        == 13u8 || mask == 15u8)) && (((mask & 2u8) != 0) <==> (mask == 2u8 || mask == 3u8 || mask
        == 6u8 || mask == 7u8 || mask == 10u8 || mask == 11u8 || mask == 14u8 || mask == 15u8)) && (
    ((mask & 4u8) != 0) <==> (mask == 4u8 || mask == 5u8 || mask == 6u8 || mask == 7u8 || mask
        == 12u8 || mask == 13u8 || mask == 14u8 || mask == 15u8)) && (((mask & 8u8) != 0) <==> (mask
        == 8u8 || mask == 9u8 || mask == 10u8 || mask == 11u8 || mask == 12u8 || mask == 13u8
        || mask == 14u8 || mask == 15u8))) by (bit_vector)
        requires
            1 <= mask <= 15,
    ;
}

proof fn lemma_ceil_div3_le_floor_div2(r: int)
    requires
        r >= 0,
        r != 1,
    ensures
        (r + 2) / 3 <= r / 2,
{
    let q = r / 6;
    let rem = r % 6;
    assert(r == 6 * q + rem && 0 <= rem < 6);
    if q == 0 {
        assert(rem == 0 || rem == 2 || rem == 3 || rem == 4 || rem == 5);
    } else {
        assert(q >= 1);
    }
}

proof fn lemma_tail_widths_reachable_sound(mask: u8, m: usize, rem: usize)
    requires
        1 <= mask <= 15,
        spec_tail_widths_reachable(mask, m as nat, rem as nat),
    ensures
        spec_tail_widths_reachable_formula(mask, m as nat, rem as nat),
{
    reveal(spec_tail_widths_reachable_formula);
    lemma_mask_bits_props(mask);
    let counts: [usize; 4] = choose|counts: [usize; 4]| #[trigger]
        spec_valid_utf8_width_decomp(mask, m as nat, rem as nat, counts);
    let c0 = counts[0];
    let c1 = counts[1];
    let c2 = counts[2];
    let c3 = counts[3];
    assert((c0 as nat) + (c1 as nat) + (c2 as nat) + (c3 as nat) == m as nat);
    assert((c0 as nat) + 2 * (c1 as nat) + 3 * (c2 as nat) + 4 * (c3 as nat) == rem as nat);
    let t_min = spec_mask_min_width(mask);
    let t_max = spec_mask_max_width(mask);
    lemma_mul_small_u128(m as u128, t_min as u128);
    lemma_mul_small_u128(m as u128, t_max as u128);
    assert((m as nat) * t_min <= (rem as nat) && (rem as nat) <= (m as nat) * t_max);
    let d = ((rem as nat) - (m as nat) * t_min) as nat;
    let span = ((m as nat) * t_max - (m as nat) * t_min) as nat;
    if mask == 0b0101u8 {
        assert(c1 == 0 && c3 == 0 && t_min == 1);
        assert(d == 2 * (c2 as nat));
    } else if mask == 0b1010u8 {
        assert(c0 == 0 && c2 == 0 && t_min == 2);
        assert(d == 2 * (c3 as nat));
    } else if mask == 0b1001u8 {
        assert(c1 == 0 && c2 == 0 && t_min == 1);
        assert(d == 3 * (c3 as nat));
    } else if mask == 0b1011u8 {
        assert(c2 == 0 && t_min == 1 && t_max == 4);
        assert(span - d == 3 * (c0 as nat) + 2 * (c1 as nat));
    } else if mask == 0b1101u8 {
        assert(c1 == 0 && t_min == 1 && t_max == 4);
        assert(d == 2 * (c2 as nat) + 3 * (c3 as nat));
    }
}

proof fn lemma_array4_valid(mask: u8, m: nat, rem: nat, counts: [usize; 4])
    requires
        1 <= mask <= 15,
        (counts[0] as nat) + (counts[1] as nat) + (counts[2] as nat) + (counts[3] as nat) == m,
        (counts[0] as nat) + 2 * (counts[1] as nat) + 3 * (counts[2] as nat) + 4 * (
        counts[3] as nat) == rem,
        counts[0] > 0 ==> (mask & 1u8) != 0,
        counts[1] > 0 ==> (mask & 2u8) != 0,
        counts[2] > 0 ==> (mask & 4u8) != 0,
        counts[3] > 0 ==> (mask & 8u8) != 0,
    ensures
        spec_valid_utf8_width_decomp(mask, m, rem, counts),
{
    lemma_mask_bits_props(mask);
    assert forall|i: int| 0 <= i < 4 && (#[trigger] counts[i]) > 0 implies ((mask >> (i as u8))
        & 1u8) != 0 by {
        if i == 0 {
            assert(counts[0] > 0);
        } else if i == 1 {
            assert(counts[1] > 0);
        } else if i == 2 {
            assert(counts[2] > 0);
        } else {
            assert(i == 3 && counts[3] > 0);
        }
    };
}

proof fn lemma_witness_valid(
    mask: u8,
    m: usize,
    rem: usize,
    c0: usize,
    c1: usize,
    c2: usize,
    c3: usize,
)
    requires
        1 <= mask <= 15,
        (c0 as nat) + (c1 as nat) + (c2 as nat) + (c3 as nat) == m as nat,
        (c0 as nat) + 2 * (c1 as nat) + 3 * (c2 as nat) + 4 * (c3 as nat) == rem as nat,
        c0 > 0 ==> (mask & 1u8) != 0,
        c1 > 0 ==> (mask & 2u8) != 0,
        c2 > 0 ==> (mask & 4u8) != 0,
        c3 > 0 ==> (mask & 8u8) != 0,
    ensures
        spec_valid_utf8_width_decomp(mask, m as nat, rem as nat, [c0, c1, c2, c3]),
        spec_tail_widths_reachable(mask, m as nat, rem as nat),
{
    lemma_mask_bits_props(mask);
    let counts = [c0, c1, c2, c3];
    assert forall|i: int| 0 <= i < 4 && (#[trigger] counts[i]) > 0 implies ((mask >> (i as u8))
        & 1u8) != 0 by {
        if i == 0 {
            assert(counts[0] == c0);
        } else if i == 1 {
            assert(counts[1] == c1);
        } else if i == 2 {
            assert(counts[2] == c2);
        } else {
            assert(i == 3 && counts[3] == c3);
        }
    };
    assert(spec_valid_utf8_width_decomp(mask, m as nat, rem as nat, [c0, c1, c2, c3]));
}

proof fn lemma_tail_widths_reachable_complete_ge3(mask: u8, m: usize, rem: usize)
    requires
        mask == 0b0111u8 || mask == 0b1011u8 || mask == 0b1101u8 || mask == 0b1110u8 || mask
            == 0b1111u8,
        spec_tail_widths_reachable_formula(mask, m as nat, rem as nat),
    ensures
        spec_tail_widths_reachable(mask, m as nat, rem as nat),
{
    reveal(spec_tail_widths_reachable_formula);
    lemma_mask_bits_props(mask);
    let t_min = spec_mask_min_width(mask);
    let t_max = spec_mask_max_width(mask);
    let min_b = (m as nat) * t_min;
    let max_b = (m as nat) * t_max;
    let d = ((rem as nat) - min_b) as nat;
    if mask == 0b0111u8 {
        assert(d <= 2 * (m as nat));
        if d <= m as nat {
            lemma_witness_valid(
                mask,
                m,
                rem,
                ((m as nat) - d) as usize,
                d as usize,
                0usize,
                0usize,
            );
        } else {
            lemma_witness_valid(
                mask,
                m,
                rem,
                0usize,
                (2 * (m as nat) - d) as usize,
                (d - (m as nat)) as usize,
                0usize,
            );
        }
    } else if mask == 0b1110u8 {
        assert(d <= 2 * (m as nat));
        if d <= m as nat {
            lemma_witness_valid(
                mask,
                m,
                rem,
                0usize,
                ((m as nat) - d) as usize,
                d as usize,
                0usize,
            );
        } else {
            lemma_witness_valid(
                mask,
                m,
                rem,
                0usize,
                0usize,
                (2 * (m as nat) - d) as usize,
                (d - (m as nat)) as usize,
            );
        }
    } else if mask == 0b1011u8 {
        let r = (max_b - (rem as nat)) as nat;
        assert(r != 1 && r <= 3 * (m as nat));
        if r % 3 == 0 {
            let c0 = (r / 3) as usize;
            let c3 = ((m as nat) - (c0 as nat)) as usize;
            lemma_witness_valid(mask, m, rem, c0, 0usize, 0usize, c3);
        } else if r % 3 == 2 {
            let c0 = ((r - 2) / 3) as usize;
            let c3 = ((m as nat) - (c0 as nat) - 1) as usize;
            lemma_witness_valid(mask, m, rem, c0, 1usize, 0usize, c3);
        } else {
            assert(r >= 4);
            let c0 = ((r - 4) / 3) as usize;
            let c3 = ((m as nat) - (c0 as nat) - 2) as usize;
            lemma_witness_valid(mask, m, rem, c0, 2usize, 0usize, c3);
        }
    } else if mask == 0b1101u8 {
        assert(d != 1 && d <= 3 * (m as nat));
        if d % 3 == 0 {
            let c3 = (d / 3) as usize;
            let c0 = ((m as nat) - (c3 as nat)) as usize;
            lemma_witness_valid(mask, m, rem, c0, 0usize, 0usize, c3);
        } else if d % 3 == 2 {
            let c3 = ((d - 2) / 3) as usize;
            let c0 = ((m as nat) - (c3 as nat) - 1) as usize;
            lemma_witness_valid(mask, m, rem, c0, 0usize, 1usize, c3);
        } else {
            assert(d >= 4);
            let c3 = ((d - 4) / 3) as usize;
            let c0 = ((m as nat) - (c3 as nat) - 2) as usize;
            lemma_witness_valid(mask, m, rem, c0, 0usize, 2usize, c3);
        }
    } else {
        assert(mask == 0b1111u8);
        assert(d <= 3 * (m as nat));
        if d <= m as nat {
            lemma_witness_valid(
                mask,
                m,
                rem,
                ((m as nat) - d) as usize,
                d as usize,
                0usize,
                0usize,
            );
        } else if d <= 2 * (m as nat) {
            lemma_witness_valid(
                mask,
                m,
                rem,
                0usize,
                (2 * (m as nat) - d) as usize,
                (d - (m as nat)) as usize,
                0usize,
            );
        } else {
            lemma_witness_valid(
                mask,
                m,
                rem,
                0usize,
                0usize,
                (3 * (m as nat) - d) as usize,
                (d - 2 * (m as nat)) as usize,
            );
        }
    }
}

proof fn lemma_tail_widths_reachable_complete(mask: u8, m: usize, rem: usize)
    requires
        1 <= mask <= 15,
        spec_tail_widths_reachable_formula(mask, m as nat, rem as nat),
    ensures
        spec_tail_widths_reachable(mask, m as nat, rem as nat),
{
    if mask == 0b0111u8 || mask == 0b1011u8 || mask == 0b1101u8 || mask == 0b1110u8 || mask
        == 0b1111u8 {
        lemma_tail_widths_reachable_complete_ge3(mask, m, rem);
        return;
    }
    reveal(spec_tail_widths_reachable_formula);
    lemma_mask_bits_props(mask);
    let t_min = spec_mask_min_width(mask);
    let min_b = (m as nat) * t_min;
    let d = ((rem as nat) - min_b) as nat;
    if mask == 0b0001u8 {
        lemma_witness_valid(mask, m, rem, m, 0usize, 0usize, 0usize);
    } else if mask == 0b0010u8 {
        lemma_witness_valid(mask, m, rem, 0usize, m, 0usize, 0usize);
    } else if mask == 0b0100u8 {
        lemma_witness_valid(mask, m, rem, 0usize, 0usize, m, 0usize);
    } else if mask == 0b1000u8 {
        lemma_witness_valid(mask, m, rem, 0usize, 0usize, 0usize, m);
    } else if mask == 0b0011u8 {
        assert(d <= m as nat);
        lemma_witness_valid(mask, m, rem, ((m as nat) - d) as usize, d as usize, 0usize, 0usize);
    } else if mask == 0b0110u8 {
        assert(d <= m as nat);
        lemma_witness_valid(mask, m, rem, 0usize, ((m as nat) - d) as usize, d as usize, 0usize);
    } else if mask == 0b1100u8 {
        assert(d <= m as nat);
        lemma_witness_valid(mask, m, rem, 0usize, 0usize, ((m as nat) - d) as usize, d as usize);
    } else if mask == 0b0101u8 {
        assert(d <= 2 * (m as nat) && d % 2 == 0);
        lemma_witness_valid(
            mask,
            m,
            rem,
            ((m as nat) - (d / 2)) as usize,
            0usize,
            (d / 2) as usize,
            0usize,
        );
    } else if mask == 0b1010u8 {
        assert(d <= 2 * (m as nat) && d % 2 == 0);
        lemma_witness_valid(
            mask,
            m,
            rem,
            0usize,
            ((m as nat) - (d / 2)) as usize,
            0usize,
            (d / 2) as usize,
        );
    } else {
        assert(mask == 0b1001u8);
        assert(d <= 3 * (m as nat) && d % 3 == 0);
        lemma_witness_valid(
            mask,
            m,
            rem,
            ((m as nat) - (d / 3)) as usize,
            0usize,
            0usize,
            (d / 3) as usize,
        );
    }
}

const fn mask_min_width(mask: u8) -> (w: usize)
    requires
        1 <= mask <= 15,
    ensures
        w as nat == spec_mask_min_width(mask),
        1 <= w <= 4,
{
    if (mask & 1) != 0 {
        1
    } else if (mask & 2) != 0 {
        2
    } else if (mask & 4) != 0 {
        3
    } else {
        4
    }
}

const fn mask_max_width(mask: u8) -> (w: usize)
    requires
        1 <= mask <= 15,
    ensures
        w as nat == spec_mask_max_width(mask),
        1 <= w <= 4,
{
    if (mask & 8) != 0 {
        4
    } else if (mask & 4) != 0 {
        3
    } else if (mask & 2) != 0 {
        2
    } else {
        1
    }
}

#[expect(
    clippy::arithmetic_side_effects,
    reason = "Verus proves 4-bit popcount sum is bounded by 4 <= u8::MAX"
)]
const fn mask_popcount(mask: u8) -> (count: u8)
    requires
        1 <= mask <= 15,
    ensures
        count as nat == spec_mask_count(mask),
        1 <= count <= 4,
{
    proof {
        lemma_mask_bits_props(mask);
        assert(((mask & 1u8) <= 1u8) && (((mask >> 1u8) & 1u8) <= 1u8) && (((mask >> 2u8) & 1u8)
            <= 1u8) && (((mask >> 3u8) & 1u8) <= 1u8)) by (bit_vector);
    }
    (mask & 1) + ((mask >> 1) & 1) + ((mask >> 2) & 1) + ((mask >> 3) & 1)
}

proof fn lemma_mul_small_u128(x: u128, k: u128)
    requires
        x <= usize::MAX as u128,
        1 <= k <= 4,
    ensures
        (x as int) * (k as int) <= u128::MAX as int,
        k == 1 ==> (x as int) * (k as int) == x as int,
        k == 2 ==> (x as int) * (k as int) == 2 * (x as int),
        k == 3 ==> (x as int) * (k as int) == 3 * (x as int),
        k == 4 ==> (x as int) * (k as int) == 4 * (x as int),
{
    assert((usize::MAX as int) <= (u64::MAX as int));
    assert((x as int) * (k as int) <= 4 * (u64::MAX as int)) by (nonlinear_arith)
        requires
            0 <= x <= u64::MAX,
            1 <= k <= 4,
    ;
    if k == 1 {
        assert((x as int) * 1 == x as int) by (nonlinear_arith);
    } else if k == 2 {
        assert((x as int) * 2 == 2 * (x as int)) by (nonlinear_arith);
    } else if k == 3 {
        assert((x as int) * 3 == 3 * (x as int)) by (nonlinear_arith);
    } else {
        assert((x as int) * 4 == 4 * (x as int)) by (nonlinear_arith);
    }
}

#[expect(
    clippy::arithmetic_side_effects,
    clippy::as_conversions,
    clippy::integer_division_remainder_used,
    clippy::manual_is_multiple_of,
    reason = "Verus proves all u128 widening and arithmetic overflow-free for all m, rem: usize"
)]
const fn tail_widths_reachable(tail_mask: u8, m: usize, rem: usize) -> (ok: bool)
    requires
        1 <= tail_mask <= 15,
    ensures
        ok <==> spec_tail_widths_reachable(tail_mask, m as nat, rem as nat),
{
    let t_min = mask_min_width(tail_mask) as u128;
    let t_max = mask_max_width(tail_mask) as u128;
    let m_u = m as u128;
    let rem_u = rem as u128;
    proof {
        lemma_mul_small_u128(m_u, t_min);
        lemma_mul_small_u128(m_u, t_max);
    }
    let min_b = m_u * t_min;
    let max_b = m_u * t_max;
    if rem_u < min_b || rem_u > max_b {
        proof {
            if spec_tail_widths_reachable(tail_mask, m as nat, rem as nat) {
                lemma_tail_widths_reachable_sound(tail_mask, m, rem);
                reveal(spec_tail_widths_reachable_formula);
            }
        }
        return false;
    }
    let d = rem_u - min_b;
    let span = max_b - min_b;
    let ok = match tail_mask {
        0b0101 | 0b1010 => (d % 2) == 0,
        0b1001 => (d % 3) == 0,
        0b1011 => d + 1 != span,
        0b1101 => d != 1,
        _ => true,
    };
    proof {
        reveal(spec_tail_widths_reachable_formula);
        if ok {
            lemma_tail_widths_reachable_complete(tail_mask, m, rem);
        } else if spec_tail_widths_reachable(tail_mask, m as nat, rem as nat) {
            lemma_tail_widths_reachable_sound(tail_mask, m, rem);
        }
    }
    ok
}

proof fn lemma_div_by_1(n: int, d: int)
    requires
        d == 1,
    ensures
        n / d == n,
{
    assert(n / d == n) by (nonlinear_arith)
        requires
            d == 1,
    ;
}

proof fn lemma_div_by_2(n: int, d: int)
    requires
        d == 2,
    ensures
        n / d == n / 2,
{
    assert(n / d == n / 2) by (nonlinear_arith)
        requires
            d == 2,
    ;
}

proof fn lemma_div_by_3(n: int, d: int)
    requires
        d == 3,
    ensures
        n / d == n / 3,
{
    assert(n / d == n / 3) by (nonlinear_arith)
        requires
            d == 3,
    ;
}

#[expect(
    clippy::arithmetic_side_effects,
    clippy::integer_division,
    clippy::integer_division_remainder_used,
    reason = "Verus proves b > 0 before division"
)]
const fn div_u128(a: u128, b: u128) -> (q: u128)
    requires
        b > 0,
    ensures
        q as int == (a as int) / (b as int),
{
    a / b
}

#[expect(
    clippy::arithmetic_side_effects,
    clippy::integer_division,
    clippy::integer_division_remainder_used,
    reason = "Verus proves b > 0 before division"
)]
const fn div_usize(a: usize, b: usize) -> (q: usize)
    requires
        b > 0,
    ensures
        q as int == (a as int) / (b as int),
{
    a / b
}

#[expect(
    clippy::arithmetic_side_effects,
    clippy::integer_division_remainder_used,
    reason = "Verus proves b > 0 before remainder"
)]
const fn rem_usize(a: usize, b: usize) -> (r: usize)
    requires
        b > 0,
    ensures
        r < b,
        r as nat == (a as nat) % (b as nat),
{
    a % b
}

/// Valid `(w, r_min, r_max, m, rem)` precondition for the 5 peel configurations
/// reached by [`decompose_tail_widths`].
#[verifier::opaque]
pub open spec fn spec_peel_precond(w: nat, r_min: nat, r_max: nat, m: nat, rem: nat) -> bool {
    (w == 4 && r_min == 1 && r_max == 3 && m <= rem && rem <= 4 * m) || (w == 3 && r_min == 1
        && r_max == 2 && m <= rem && rem <= 3 * m) || (w == 4 && r_min == 2 && r_max == 3 && 2 * m
        <= rem && rem <= 4 * m) || (w == 4 && r_min == 1 && r_max == 2 && m <= rem && rem <= 4 * m
        && rem + 1 != 4 * m) || (w == 1 && r_min == 3 && r_max == 4 && m <= rem && rem <= 4 * m
        && rem != m + 1)
}

proof fn lemma_peel_precond_basic(w: usize, r_min: usize, r_max: usize, m: usize, rem: usize)
    requires
        spec_peel_precond(w as nat, r_min as nat, r_max as nat, m as nat, rem as nat),
    ensures
        1 <= w <= 4,
        1 <= r_min < r_max <= 4,
        (w == 1) ==> (r_min == 3 && r_max == 4 && (m as nat) <= (rem as nat) && (rem as nat) <= 4
            * (m as nat)),
        (w != 1) ==> (r_max < w && (m as nat) * (r_min as nat) <= (rem as nat)),
        (m as int) * (r_min as int) <= u128::MAX as int,
        (m as int) * (r_max as int) <= u128::MAX as int,
{
    reveal(spec_peel_precond);
    lemma_mul_small_u128(m as u128, r_min as u128);
    lemma_mul_small_u128(m as u128, r_max as u128);
}

proof fn lemma_peel_bounds_w1(m: usize, rem: usize, c_lo_u: u128, c_hi_u: u128)
    requires
        spec_peel_precond(1, 3, 4, m as nat, rem as nat),
        c_lo_u as int == (if 3 * (m as int) > (rem as int) {
            (3 * (m as int) - (rem as int) + 1) / 2
        } else {
            0
        }),
        c_hi_u as int == (4 * (m as int) - (rem as int)) / 3,
    ensures
        c_lo_u <= c_hi_u,
        c_hi_u <= m as u128,
        c_hi_u - c_lo_u < usize::MAX as u128,
{
    reveal(spec_peel_precond);
    if 3 * (m as int) > (rem as int) {
        let d = (rem as int) - (m as int);
        lemma_ceil_div3_le_floor_div2(d);
        assert(c_lo_u as int == (m as int) - d / 2) by (nonlinear_arith)
            requires
                d == (rem as int) - (m as int),
                3 * (m as int) > (rem as int),
                c_lo_u as int == (3 * (m as int) - (rem as int) + 1) / 2,
        ;
        assert(c_hi_u as int == (m as int) - (d + 2) / 3) by (nonlinear_arith)
            requires
                d == (rem as int) - (m as int),
                c_hi_u as int == (4 * (m as int) - (rem as int)) / 3,
        ;
    }
    assert(c_lo_u <= c_hi_u && c_hi_u <= m as u128);
    assert(c_hi_u - c_lo_u < usize::MAX as u128);
}

proof fn lemma_peel_bounds_hi(
    w: usize,
    r_min: usize,
    r_max: usize,
    m: usize,
    rem: usize,
    c_lo_u: u128,
    c_hi_u: u128,
)
    requires
        w != 1,
        spec_peel_precond(w as nat, r_min as nat, r_max as nat, m as nat, rem as nat),
        c_lo_u as int == (if (rem as int) > (m as int) * (r_max as int) {
            ((rem as int) - (m as int) * (r_max as int) + ((w - r_max) as int) - 1) / ((w
                - r_max) as int)
        } else {
            0
        }),
        c_hi_u as int == ((rem as int) - (m as int) * (r_min as int)) / ((w - r_min) as int),
    ensures
        c_lo_u <= c_hi_u,
        c_hi_u <= m as u128,
        c_hi_u - c_lo_u < usize::MAX as u128,
{
    reveal(spec_peel_precond);
    if w == 4 && r_min == 1 && r_max == 2 {
        assert(c_hi_u as int == ((rem as int) - (m as int)) / 3) by (nonlinear_arith)
            requires
                w == 4 && r_min == 1 && r_max == 2,
                c_hi_u as int == ((rem as int) - (m as int) * (r_min as int)) / ((w
                    - r_min) as int),
        ;
        if (rem as int) > 2 * (m as int) {
            let r = 4 * (m as int) - (rem as int);
            lemma_ceil_div3_le_floor_div2(r);
            assert(c_lo_u as int == (m as int) - r / 2) by (nonlinear_arith)
                requires
                    w == 4 && r_min == 1 && r_max == 2,
                    r == 4 * (m as int) - (rem as int),
                    (rem as int) > 2 * (m as int),
                    c_lo_u as int == ((rem as int) - (m as int) * (r_max as int) + ((w
                        - r_max) as int) - 1) / ((w - r_max) as int),
            ;
            assert(c_hi_u as int == (m as int) - (r + 2) / 3) by (nonlinear_arith)
                requires
                    r == 4 * (m as int) - (rem as int),
                    c_hi_u as int == ((rem as int) - (m as int)) / 3,
            ;
        }
    } else if w == 4 && r_min == 1 && r_max == 3 {
        assert(c_lo_u <= c_hi_u && c_hi_u <= m as u128) by (nonlinear_arith)
            requires
                w == 4 && r_min == 1 && r_max == 3,
                (m as int) <= (rem as int) <= 4 * (m as int),
                c_lo_u as int == (if (rem as int) > (m as int) * (r_max as int) {
                    ((rem as int) - (m as int) * (r_max as int) + ((w - r_max) as int) - 1) / ((w
                        - r_max) as int)
                } else {
                    0
                }),
                c_hi_u as int == ((rem as int) - (m as int) * (r_min as int)) / ((w
                    - r_min) as int),
        ;
    } else if w == 3 && r_min == 1 && r_max == 2 {
        assert(c_lo_u <= c_hi_u && c_hi_u <= m as u128) by (nonlinear_arith)
            requires
                w == 3 && r_min == 1 && r_max == 2,
                (m as int) <= (rem as int) <= 3 * (m as int),
                c_lo_u as int == (if (rem as int) > (m as int) * (r_max as int) {
                    ((rem as int) - (m as int) * (r_max as int) + ((w - r_max) as int) - 1) / ((w
                        - r_max) as int)
                } else {
                    0
                }),
                c_hi_u as int == ((rem as int) - (m as int) * (r_min as int)) / ((w
                    - r_min) as int),
        ;
    } else {
        assert(c_lo_u <= c_hi_u && c_hi_u <= m as u128) by (nonlinear_arith)
            requires
                w == 4 && r_min == 2 && r_max == 3,
                2 * (m as int) <= (rem as int) <= 4 * (m as int),
                c_lo_u as int == (if (rem as int) > (m as int) * (r_max as int) {
                    ((rem as int) - (m as int) * (r_max as int) + ((w - r_max) as int) - 1) / ((w
                        - r_max) as int)
                } else {
                    0
                }),
                c_hi_u as int == ((rem as int) - (m as int) * (r_min as int)) / ((w
                    - r_min) as int),
        ;
    }
    assert(c_lo_u <= c_hi_u && c_hi_u <= m as u128);
    assert(c_hi_u - c_lo_u < usize::MAX as u128);
}

proof fn lemma_peel_res_valid(
    w: usize,
    r_min: usize,
    r_max: usize,
    m: usize,
    rem: usize,
    c_lo_u: u128,
    c_hi_u: u128,
    res: usize,
)
    requires
        spec_peel_precond(w as nat, r_min as nat, r_max as nat, m as nat, rem as nat),
        w == 1 ==> (c_lo_u as int == (if 3 * (m as int) > (rem as int) {
            (3 * (m as int) - (rem as int) + 1) / 2
        } else {
            0
        }) && c_hi_u as int == (4 * (m as int) - (rem as int)) / 3),
        w != 1 ==> (c_lo_u as int == (if (rem as int) > (m as int) * (r_max as int) {
            ((rem as int) - (m as int) * (r_max as int) + ((w - r_max) as int) - 1) / ((w
                - r_max) as int)
        } else {
            0
        }) && c_hi_u as int == ((rem as int) - (m as int) * (r_min as int)) / ((w - r_min) as int)),
        c_lo_u <= res as u128 <= c_hi_u <= m as u128,
    ensures
        res <= m,
        (res as nat) * (w as nat) <= rem as nat,
        ((m - res) as nat) * (r_min as nat) <= ((rem as nat) - (res as nat) * (w as nat)),
        ((rem as nat) - (res as nat) * (w as nat)) <= ((m - res) as nat) * (r_max as nat),
{
    reveal(spec_peel_precond);
    if w == 1 {
        assert((res as int) * (w as int) <= (rem as int) && ((m - res) as int) * (r_min as int) <= (
        (rem as int) - (res as int) * (w as int)) && ((rem as int) - (res as int) * (w as int)) <= (
        (m - res) as int) * (r_max as int)) by (nonlinear_arith)
            requires
                w == 1 && r_min == 3 && r_max == 4,
                (m as int) <= (rem as int) <= 4 * (m as int),
                c_lo_u as int == (if 3 * (m as int) > (rem as int) {
                    (3 * (m as int) - (rem as int) + 1) / 2
                } else {
                    0
                }),
                c_hi_u as int == (4 * (m as int) - (rem as int)) / 3,
                c_lo_u <= res as u128 <= c_hi_u <= m as u128,
        ;
    } else {
        assert((res as int) * (w as int) <= (rem as int) && ((m - res) as int) * (r_min as int) <= (
        (rem as int) - (res as int) * (w as int)) && ((rem as int) - (res as int) * (w as int)) <= (
        (m - res) as int) * (r_max as int)) by (nonlinear_arith)
            requires
                1 <= r_min < r_max < w <= 4,
                (m as int) * (r_min as int) <= (rem as int) <= (m as int) * (w as int),
                c_lo_u as int == (if (rem as int) > (m as int) * (r_max as int) {
                    ((rem as int) - (m as int) * (r_max as int) + ((w - r_max) as int) - 1) / ((w
                        - r_max) as int)
                } else {
                    0
                }),
                c_hi_u as int == ((rem as int) - (m as int) * (r_min as int)) / ((w
                    - r_min) as int),
                c_lo_u <= res as u128 <= c_hi_u <= m as u128,
        ;
    }
}

proof fn lemma_peel_matches_spec(
    w: usize,
    r_min: usize,
    r_max: usize,
    m: usize,
    rem: usize,
    seed: usize,
    c_lo: usize,
    c_hi: usize,
    res: usize,
)
    requires
        spec_peel_precond(w as nat, r_min as nat, r_max as nat, m as nat, rem as nat),
        w == 1 ==> (c_lo as int == (if 3 * (m as int) > (rem as int) {
            (3 * (m as int) - (rem as int) + 1) / 2
        } else {
            0
        }) && c_hi as int == (4 * (m as int) - (rem as int)) / 3),
        w != 1 ==> (c_lo as int == (if (rem as int) > (m as int) * (r_max as int) {
            ((rem as int) - (m as int) * (r_max as int) + ((w - r_max) as int) - 1) / ((w
                - r_max) as int)
        } else {
            0
        }) && c_hi as int == ((rem as int) - (m as int) * (r_min as int)) / ((w - r_min) as int)),
        c_lo <= c_hi,
        c_hi - c_lo < usize::MAX,
        res as nat == (c_lo as nat) + ((seed as nat) % (((c_hi - c_lo) + 1) as nat)),
    ensures
        res as nat == spec_peel_width_count(
            w as nat,
            r_min as nat,
            r_max as nat,
            m as nat,
            rem as nat,
            seed as nat,
        ),
{
    reveal(spec_peel_precond);
    reveal(spec_peel_width_count);
    if w == 1 {
        let m_min = (m as nat) * (r_min as nat);
        let lo_num: nat = if m_min > (rem as nat) {
            (m_min - (rem as nat)) as nat
        } else {
            0
        };
        let lo_den: nat = (r_min - w) as nat;
        let hi_num: nat = ((m as nat) * (r_max as nat) - (rem as nat)) as nat;
        let hi_den: nat = (r_max - w) as nat;
        assert((((lo_num + lo_den - 1) as nat) / lo_den) == c_lo as nat) by (nonlinear_arith)
            requires
                w == 1 && r_min == 3 && r_max == 4,
                m_min == (m as nat) * (r_min as nat),
                lo_num == if m_min > (rem as nat) {
                    (m_min - (rem as nat)) as nat
                } else {
                    0
                },
                lo_den == (r_min - w) as nat,
                c_lo as int == (if 3 * (m as int) > (rem as int) {
                    (3 * (m as int) - (rem as int) + 1) / 2
                } else {
                    0
                }),
        ;
        assert((hi_num / hi_den) == c_hi as nat) by (nonlinear_arith)
            requires
                w == 1 && r_min == 3 && r_max == 4,
                hi_num == ((m as nat) * (r_max as nat) - (rem as nat)) as nat,
                hi_den == (r_max - w) as nat,
                c_hi as int == (4 * (m as int) - (rem as int)) / 3,
        ;
    } else {
        let m_max = (m as nat) * (r_max as nat);
        let lo_num: nat = if (rem as nat) > m_max {
            ((rem as nat) - m_max) as nat
        } else {
            0
        };
        let lo_den: nat = (w - r_max) as nat;
        assert((((lo_num + lo_den - 1) as nat) / lo_den) == c_lo as nat) by (nonlinear_arith)
            requires
                1 <= r_min < r_max < w <= 4,
                m_max == (m as nat) * (r_max as nat),
                lo_num == if (rem as nat) > m_max {
                    ((rem as nat) - m_max) as nat
                } else {
                    0
                },
                lo_den == (w - r_max) as nat,
                c_lo as int == (if (rem as int) > (m as int) * (r_max as int) {
                    ((rem as int) - (m as int) * (r_max as int) + ((w - r_max) as int) - 1) / ((w
                        - r_max) as int)
                } else {
                    0
                }),
        ;
    }
}

#[expect(
    clippy::arithmetic_side_effects,
    clippy::as_conversions,
    reason = "Verus proves all u128/usize arithmetic and casts overflow-free and exact"
)]
const fn peel_width_count(
    w: usize,
    r_min: usize,
    r_max: usize,
    m: usize,
    rem: usize,
    seed: usize,
) -> (c: usize)
    requires
        spec_peel_precond(w as nat, r_min as nat, r_max as nat, m as nat, rem as nat),
    ensures
        c as nat == spec_peel_width_count(
            w as nat,
            r_min as nat,
            r_max as nat,
            m as nat,
            rem as nat,
            seed as nat,
        ),
        c <= m,
        (c as nat) * (w as nat) <= rem as nat,
        ((m - c) as nat) * (r_min as nat) <= ((rem as nat) - (c as nat) * (w as nat)),
        ((rem as nat) - (c as nat) * (w as nat)) <= ((m - c) as nat) * (r_max as nat),
{
    proof {
        lemma_peel_precond_basic(w, r_min, r_max, m, rem);
    }
    let w_u = w as u128;
    let r_min_u = r_min as u128;
    let r_max_u = r_max as u128;
    let m_u = m as u128;
    let rem_u = rem as u128;
    let (c_lo_u, c_hi_u) = if w == 1 {
        let m_min = m_u * r_min_u;
        let lo_den = r_min_u - w_u;
        let hi_num = m_u * r_max_u - rem_u;
        let hi_den = r_max_u - w_u;
        let lo_v = if m_min > rem_u {
            div_u128((m_min - rem_u) - 1, lo_den) + 1
        } else {
            0
        };
        let hi_v = div_u128(hi_num, hi_den);
        proof {
            if m_min > rem_u {
                lemma_div_by_2((m_min as int) - (rem_u as int) - 1, lo_den as int);
                assert(((m_min as int) - (rem_u as int) - 1) / 2 + 1 == ((m_min as int) - (
                rem_u as int) + 1) / 2) by (nonlinear_arith)
                    requires
                        m_min > rem_u,
                ;
            }
            lemma_div_by_3(hi_num as int, hi_den as int);
            lemma_peel_bounds_w1(m, rem, lo_v, hi_v);
        }
        (lo_v, hi_v)
    } else {
        let m_max = m_u * r_max_u;
        let lo_den = w_u - r_max_u;
        let hi_num = rem_u - m_u * r_min_u;
        let hi_den = w_u - r_min_u;
        let lo_v = if rem_u > m_max {
            div_u128((rem_u - m_max) - 1, lo_den) + 1
        } else {
            0
        };
        let hi_v = div_u128(hi_num, hi_den);
        proof {
            if rem_u > m_max {
                if lo_den == 1 {
                    lemma_div_by_1((rem_u as int) - (m_max as int) - 1, lo_den as int);
                } else {
                    lemma_div_by_2((rem_u as int) - (m_max as int) - 1, lo_den as int);
                }
                assert(((rem_u as int) - (m_max as int) - 1) / (lo_den as int) + 1 == ((
                rem_u as int) - (m_max as int) + (lo_den as int) - 1) / (lo_den as int))
                    by (nonlinear_arith)
                    requires
                        rem_u > m_max,
                        lo_den == 1 || lo_den == 2,
                ;
            }
            lemma_peel_bounds_hi(w, r_min, r_max, m, rem, lo_v, hi_v);
        }
        (lo_v, hi_v)
    };
    let c_lo = c_lo_u as usize;
    let c_hi = c_hi_u as usize;
    let len = (c_hi - c_lo) + 1;
    let offset = rem_usize(seed, len);
    let res = c_lo + offset;
    proof {
        assert(c_lo <= res && res <= c_hi);
        lemma_peel_res_valid(w, r_min, r_max, m, rem, c_lo_u, c_hi_u, res);
        lemma_peel_matches_spec(w, r_min, r_max, m, rem, seed, c_lo, c_hi, res);
    }
    res
}

proof fn lemma_peel_mask_step(
    orig_mask: u8,
    mask: u8,
    w_idx: usize,
    bit: u8,
    rest: u8,
    m: usize,
    rem: usize,
)
    requires
        1 <= orig_mask <= 15,
        1 <= mask <= 15,
        (mask & !orig_mask) == 0u8,
        spec_mask_count(mask) >= 3,
        spec_tail_widths_reachable_formula(mask, m as nat, rem as nat),
        w_idx as nat == (if mask == 0b1101u8 {
            1nat
        } else {
            spec_mask_max_width(mask)
        }) - 1,
        bit == (1u8 << (w_idx as u8)),
        rest == (mask & !bit),
    ensures
        1 <= rest <= 15,
        spec_mask_count(rest) + 1 == spec_mask_count(mask),
        (rest & !orig_mask) == 0u8,
        spec_peel_precond(
            (w_idx + 1) as nat,
            spec_mask_min_width(rest),
            spec_mask_max_width(rest),
            m as nat,
            rem as nat,
        ),
        rest == 0b0011u8 || rest == 0b0110u8 || rest == 0b1100u8 || rest == 0b0111u8,
        ((mask & 1u8) == 0 ==> (rest & 1u8) == 0),
        ((mask & 2u8) == 0 ==> (rest & 2u8) == 0),
        ((mask & 4u8) == 0 ==> (rest & 4u8) == 0),
        ((mask & 8u8) == 0 ==> (rest & 8u8) == 0),
        w_idx == 0 ==> ((orig_mask & 1u8) != 0 && (mask & 1u8) != 0 && (rest & 1u8) == 0),
        w_idx == 1 ==> ((orig_mask & 2u8) != 0 && (mask & 2u8) != 0 && (rest & 2u8) == 0),
        w_idx == 2 ==> ((orig_mask & 4u8) != 0 && (mask & 4u8) != 0 && (rest & 4u8) == 0),
        w_idx == 3 ==> ((orig_mask & 8u8) != 0 && (mask & 8u8) != 0 && (rest & 8u8) == 0),
{
    reveal(spec_peel_precond);
    reveal(spec_tail_widths_reachable_formula);
    lemma_mask_bits_props(mask);
    assert(mask == 0b0111u8 || mask == 0b1011u8 || mask == 0b1101u8 || mask == 0b1110u8 || mask
        == 0b1111u8);
    let wu = w_idx as u8;
    assert((mask == 0b0111u8 ==> wu == 2u8 && bit == 4u8 && rest == 0b0011u8) && (mask == 0b1011u8
        ==> wu == 3u8 && bit == 8u8 && rest == 0b0011u8) && (mask == 0b1101u8 ==> wu == 0u8 && bit
        == 1u8 && rest == 0b1100u8) && (mask == 0b1110u8 ==> wu == 3u8 && bit == 8u8 && rest
        == 0b0110u8) && (mask == 0b1111u8 ==> wu == 3u8 && bit == 8u8 && rest == 0b0111u8))
        by (bit_vector)
        requires
            (mask == 0b0111u8 && wu == 2u8) || (mask == 0b1011u8 && wu == 3u8) || (mask == 0b1101u8
                && wu == 0u8) || (mask == 0b1110u8 && wu == 3u8) || (mask == 0b1111u8 && wu == 3u8),
            bit == (1u8 << wu),
            rest == (mask & !bit),
    ;
    lemma_mask_bits_props(rest);
    assert(((rest & !orig_mask) == 0u8) && ((mask & 1u8) == 0 ==> (rest & 1u8) == 0) && ((mask
        & 2u8) == 0 ==> (rest & 2u8) == 0) && ((mask & 4u8) == 0 ==> (rest & 4u8) == 0) && ((mask
        & 8u8) == 0 ==> (rest & 8u8) == 0) && ((orig_mask & 1u8) == 0 ==> (mask & 1u8) == 0) && ((
    orig_mask & 2u8) == 0 ==> (mask & 2u8) == 0) && ((orig_mask & 4u8) == 0 ==> (mask & 4u8) == 0)
        && ((orig_mask & 8u8) == 0 ==> (mask & 8u8) == 0)) by (bit_vector)
        requires
            (mask & !orig_mask) == 0u8,
            rest == (mask & !bit),
    ;
}

proof fn lemma_mask_subset_bits(orig_mask: u8, mask: u8)
    requires
        1 <= orig_mask <= 15,
        1 <= mask <= 15,
        (mask & !orig_mask) == 0u8,
    ensures
        spec_mask_min_width(mask) <= spec_mask_max_width(mask),
        ((orig_mask & 1u8) == 0 ==> (mask & 1u8) == 0),
        ((orig_mask & 2u8) == 0 ==> (mask & 2u8) == 0),
        ((orig_mask & 4u8) == 0 ==> (mask & 4u8) == 0),
        ((orig_mask & 8u8) == 0 ==> (mask & 8u8) == 0),
        spec_mask_min_width(mask) == 1 ==> (mask & 1u8) != 0 && (orig_mask & 1u8) != 0,
        spec_mask_min_width(mask) == 2 ==> (mask & 2u8) != 0 && (orig_mask & 2u8) != 0,
        spec_mask_min_width(mask) == 3 ==> (mask & 4u8) != 0 && (orig_mask & 4u8) != 0,
        spec_mask_min_width(mask) == 4 ==> (mask & 8u8) != 0 && (orig_mask & 8u8) != 0,
        spec_mask_max_width(mask) == 1 ==> (mask & 1u8) != 0 && (orig_mask & 1u8) != 0,
        spec_mask_max_width(mask) == 2 ==> (mask & 2u8) != 0 && (orig_mask & 2u8) != 0,
        spec_mask_max_width(mask) == 3 ==> (mask & 4u8) != 0 && (orig_mask & 4u8) != 0,
        spec_mask_max_width(mask) == 4 ==> (mask & 8u8) != 0 && (orig_mask & 8u8) != 0,
{
    lemma_mask_bits_props(mask);
    assert(((orig_mask & 1u8) == 0 ==> (mask & 1u8) == 0) && ((orig_mask & 2u8) == 0 ==> (mask
        & 2u8) == 0) && ((orig_mask & 4u8) == 0 ==> (mask & 4u8) == 0) && ((orig_mask & 8u8) == 0
        ==> (mask & 8u8) == 0)) by (bit_vector)
        requires
            (mask & !orig_mask) == 0u8,
    ;
}

proof fn lemma_peel_rest_formula(rest: u8, next_m: usize, next_rem: usize)
    requires
        rest == 0b0011u8 || rest == 0b0110u8 || rest == 0b1100u8 || rest == 0b0111u8,
        (next_m as nat) * spec_mask_min_width(rest) <= next_rem as nat,
        (next_rem as nat) <= (next_m as nat) * spec_mask_max_width(rest),
    ensures
        spec_tail_widths_reachable_formula(rest, next_m as nat, next_rem as nat),
{
    reveal(spec_tail_widths_reachable_formula);
}

proof fn lemma_single_width_exact(mask: u8, m: usize, rem: usize, lo_w: usize)
    requires
        1 <= mask <= 15,
        lo_w as nat == spec_mask_min_width(mask),
        lo_w as nat == spec_mask_max_width(mask),
        spec_tail_widths_reachable_formula(mask, m as nat, rem as nat),
    ensures
        (rem as nat) == (m as nat) * (lo_w as nat),
{
    reveal(spec_tail_widths_reachable_formula);
}

proof fn lemma_two_width_exact(mask: u8, m: usize, rem: usize, lo_w: usize, hi_w: usize)
    requires
        1 <= mask <= 15,
        spec_mask_count(mask) < 3,
        lo_w as nat == spec_mask_min_width(mask),
        hi_w as nat == spec_mask_max_width(mask),
        lo_w < hi_w,
        spec_tail_widths_reachable_formula(mask, m as nat, rem as nat),
    ensures
        (m as nat) * (lo_w as nat) <= rem as nat,
        (rem as nat) <= (m as nat) * (hi_w as nat),
        ({
            let diff = (hi_w - lo_w) as nat;
            let c_hi = (((rem as nat) - (m as nat) * (lo_w as nat)) as nat) / diff;
            c_hi <= m as nat && ((m as nat) - c_hi) * (lo_w as nat) + c_hi * (hi_w as nat)
                == rem as nat
        }),
{
    reveal(spec_tail_widths_reachable_formula);
    lemma_mask_bits_props(mask);
    assert(mask == 0b0011u8 || mask == 0b0101u8 || mask == 0b0110u8 || mask == 0b1001u8 || mask
        == 0b1010u8 || mask == 0b1100u8);
    let diff = (hi_w - lo_w) as nat;
    let d = ((rem as nat) - (m as nat) * (lo_w as nat)) as nat;
    assert(d % diff == 0);
    assert(d / diff <= m as nat && ((m as nat) - (d / diff)) * (lo_w as nat) + (d / diff) * (
    hi_w as nat) == rem as nat) by (nonlinear_arith)
        requires
            1 <= lo_w < hi_w <= 4,
            diff == (hi_w - lo_w) as nat,
            (m as nat) * (lo_w as nat) <= rem as nat,
            (rem as nat) <= (m as nat) * (hi_w as nat),
            d == ((rem as nat) - (m as nat) * (lo_w as nat)) as nat,
            d % diff == 0,
    ;
}

proof fn lemma_decompose_acc_step(
    mask: u8,
    m: nat,
    rem: nat,
    seeds: [usize; 2],
    seed_idx: nat,
    c0: usize,
    c1: usize,
    c2: usize,
    c3: usize,
    w: nat,
    rest: u8,
    c: usize,
)
    requires
        1 <= mask <= 15,
        spec_mask_count(mask) >= 3,
        seed_idx < 2,
        w == if mask == 0b1101u8 {
            1nat
        } else {
            spec_mask_max_width(mask)
        },
        rest == (mask & !(1u8 << ((w - 1) as u8))),
        c as nat == spec_peel_width_count(
            w,
            spec_mask_min_width(rest),
            spec_mask_max_width(rest),
            m,
            rem,
            seeds[seed_idx as int] as nat,
        ),
    ensures
        spec_decompose_tail_widths_acc(mask, m, rem, seeds, seed_idx, c0, c1, c2, c3)
            == spec_decompose_tail_widths_acc(
            rest,
            (m - (c as nat)) as nat,
            (rem - (c as nat) * w) as nat,
            seeds,
            seed_idx + 1,
            if w == 1 {
                c
            } else {
                c0
            },
            if w == 2 {
                c
            } else {
                c1
            },
            if w == 3 {
                c
            } else {
                c2
            },
            if w == 4 {
                c
            } else {
                c3
            },
        ),
{
    reveal_with_fuel(spec_decompose_tail_widths_acc, 1);
}

proof fn lemma_decompose_acc_base_single(
    mask: u8,
    m: usize,
    rem: nat,
    seeds: [usize; 2],
    seed_idx: nat,
    c0: usize,
    c1: usize,
    c2: usize,
    c3: usize,
)
    requires
        1 <= mask <= 15,
        spec_mask_count(mask) < 3,
        spec_mask_min_width(mask) == spec_mask_max_width(mask),
    ensures
        ({
            let lo_w = spec_mask_min_width(mask);
            spec_decompose_tail_widths_acc(mask, m as nat, rem, seeds, seed_idx, c0, c1, c2, c3)
                == (
                if lo_w == 1 {
                    m
                } else {
                    c0
                },
                if lo_w == 2 {
                    m
                } else {
                    c1
                },
                if lo_w == 3 {
                    m
                } else {
                    c2
                },
                if lo_w == 4 {
                    m
                } else {
                    c3
                },
            )
        }),
{
    reveal_with_fuel(spec_decompose_tail_widths_acc, 1);
}

proof fn lemma_decompose_acc_base_pair(
    mask: u8,
    m: usize,
    rem: usize,
    seeds: [usize; 2],
    seed_idx: nat,
    c0: usize,
    c1: usize,
    c2: usize,
    c3: usize,
    c_lo: usize,
    c_hi: usize,
)
    requires
        1 <= mask <= 15,
        spec_mask_count(mask) < 3,
        spec_mask_min_width(mask) < spec_mask_max_width(mask),
        c_hi as nat == (((rem as nat) - (m as nat) * spec_mask_min_width(mask)) as nat) / ((
        spec_mask_max_width(mask) - spec_mask_min_width(mask)) as nat),
        c_lo as nat == (m as nat) - (c_hi as nat),
    ensures
        ({
            let lo_w = spec_mask_min_width(mask);
            let hi_w = spec_mask_max_width(mask);
            spec_decompose_tail_widths_acc(
                mask,
                m as nat,
                rem as nat,
                seeds,
                seed_idx,
                c0,
                c1,
                c2,
                c3,
            ) == (
                if lo_w == 1 {
                    c_lo
                } else if hi_w == 1 {
                    c_hi
                } else {
                    c0
                },
                if lo_w == 2 {
                    c_lo
                } else if hi_w == 2 {
                    c_hi
                } else {
                    c1
                },
                if lo_w == 3 {
                    c_lo
                } else if hi_w == 3 {
                    c_hi
                } else {
                    c2
                },
                if lo_w == 4 {
                    c_lo
                } else if hi_w == 4 {
                    c_hi
                } else {
                    c3
                },
            )
        }),
{
    reveal_with_fuel(spec_decompose_tail_widths_acc, 1);
}

#[expect(
    clippy::indexing_slicing,
    reason = "Verus proves idx < 4 before indexing the 4-element width-count array"
)]
const fn set_width_count(counts: &mut [usize; 4], idx: usize, val: usize)
    requires
        idx < 4,
    ensures
        final(counts)[0] == if idx == 0 {
            val
        } else {
            old(counts)[0]
        },
        final(counts)[1] == if idx == 1 {
            val
        } else {
            old(counts)[1]
        },
        final(counts)[2] == if idx == 2 {
            val
        } else {
            old(counts)[2]
        },
        final(counts)[3] == if idx == 3 {
            val
        } else {
            old(counts)[3]
        },
{
    counts[idx] = val;
}

proof fn lemma_single_width_sums(
    orig_mask: u8,
    mask: u8,
    orig_m: nat,
    orig_rem: nat,
    m: usize,
    rem: usize,
    lo_w: usize,
    prev_c0: usize,
    prev_c1: usize,
    prev_c2: usize,
    prev_c3: usize,
    c0: usize,
    c1: usize,
    c2: usize,
    c3: usize,
)
    requires
        1 <= orig_mask <= 15,
        1 <= mask <= 15,
        (mask & !orig_mask) == 0u8,
        1 <= lo_w <= 4,
        lo_w as nat == spec_mask_min_width(mask),
        lo_w as nat == spec_mask_max_width(mask),
        (rem as nat) == (m as nat) * (lo_w as nat),
        (prev_c0 as nat) + (prev_c1 as nat) + (prev_c2 as nat) + (prev_c3 as nat) + (m as nat)
            == orig_m,
        (prev_c0 as nat) + 2 * (prev_c1 as nat) + 3 * (prev_c2 as nat) + 4 * (prev_c3 as nat) + (
        rem as nat) == orig_rem,
        prev_c0 > 0 ==> ((orig_mask & 1u8) != 0 && (mask & 1u8) == 0),
        prev_c1 > 0 ==> ((orig_mask & 2u8) != 0 && (mask & 2u8) == 0),
        prev_c2 > 0 ==> ((orig_mask & 4u8) != 0 && (mask & 4u8) == 0),
        prev_c3 > 0 ==> ((orig_mask & 8u8) != 0 && (mask & 8u8) == 0),
        c0 == if lo_w == 1 {
            m
        } else {
            prev_c0
        },
        c1 == if lo_w == 2 {
            m
        } else {
            prev_c1
        },
        c2 == if lo_w == 3 {
            m
        } else {
            prev_c2
        },
        c3 == if lo_w == 4 {
            m
        } else {
            prev_c3
        },
    ensures
        (c0 as nat) + (c1 as nat) + (c2 as nat) + (c3 as nat) == orig_m,
        (c0 as nat) + 2 * (c1 as nat) + 3 * (c2 as nat) + 4 * (c3 as nat) == orig_rem,
        c0 > 0 ==> (orig_mask & 1u8) != 0,
        c1 > 0 ==> (orig_mask & 2u8) != 0,
        c2 > 0 ==> (orig_mask & 4u8) != 0,
        c3 > 0 ==> (orig_mask & 8u8) != 0,
{
    lemma_mask_subset_bits(orig_mask, mask);
    lemma_mul_small_u128(m as u128, lo_w as u128);
}

proof fn lemma_two_width_sums(
    orig_mask: u8,
    mask: u8,
    orig_m: nat,
    orig_rem: nat,
    m: usize,
    rem: usize,
    lo_w: usize,
    hi_w: usize,
    c_lo: usize,
    c_hi: usize,
    prev_c0: usize,
    prev_c1: usize,
    prev_c2: usize,
    prev_c3: usize,
    c0: usize,
    c1: usize,
    c2: usize,
    c3: usize,
)
    requires
        1 <= orig_mask <= 15,
        1 <= mask <= 15,
        (mask & !orig_mask) == 0u8,
        1 <= lo_w < hi_w <= 4,
        lo_w as nat == spec_mask_min_width(mask),
        hi_w as nat == spec_mask_max_width(mask),
        (c_lo as nat) + (c_hi as nat) == m as nat,
        (c_lo as nat) * (lo_w as nat) + (c_hi as nat) * (hi_w as nat) == rem as nat,
        (prev_c0 as nat) + (prev_c1 as nat) + (prev_c2 as nat) + (prev_c3 as nat) + (m as nat)
            == orig_m,
        (prev_c0 as nat) + 2 * (prev_c1 as nat) + 3 * (prev_c2 as nat) + 4 * (prev_c3 as nat) + (
        rem as nat) == orig_rem,
        prev_c0 > 0 ==> ((orig_mask & 1u8) != 0 && (mask & 1u8) == 0),
        prev_c1 > 0 ==> ((orig_mask & 2u8) != 0 && (mask & 2u8) == 0),
        prev_c2 > 0 ==> ((orig_mask & 4u8) != 0 && (mask & 4u8) == 0),
        prev_c3 > 0 ==> ((orig_mask & 8u8) != 0 && (mask & 8u8) == 0),
        c0 == if hi_w == 1 {
            c_hi
        } else if lo_w == 1 {
            c_lo
        } else {
            prev_c0
        },
        c1 == if hi_w == 2 {
            c_hi
        } else if lo_w == 2 {
            c_lo
        } else {
            prev_c1
        },
        c2 == if hi_w == 3 {
            c_hi
        } else if lo_w == 3 {
            c_lo
        } else {
            prev_c2
        },
        c3 == if hi_w == 4 {
            c_hi
        } else if lo_w == 4 {
            c_lo
        } else {
            prev_c3
        },
    ensures
        (c0 as nat) + (c1 as nat) + (c2 as nat) + (c3 as nat) == orig_m,
        (c0 as nat) + 2 * (c1 as nat) + 3 * (c2 as nat) + 4 * (c3 as nat) == orig_rem,
        c0 > 0 ==> (orig_mask & 1u8) != 0,
        c1 > 0 ==> (orig_mask & 2u8) != 0,
        c2 > 0 ==> (orig_mask & 4u8) != 0,
        c3 > 0 ==> (orig_mask & 8u8) != 0,
{
    lemma_mask_subset_bits(orig_mask, mask);
    lemma_mul_small_u128(c_lo as u128, lo_w as u128);
    lemma_mul_small_u128(c_hi as u128, hi_w as u128);
}

#[expect(
    clippy::arithmetic_side_effects,
    clippy::branches_sharing_code,
    clippy::semicolon_if_nothing_returned,
    clippy::too_many_arguments,
    reason = "Verus proves arithmetic overflow-free, erases Ghost(...) parameters, and formats proof blocks without trailing semicolons"
)]
const fn finish_tail_widths(
    counts: &mut [usize; 4],
    mask: u8,
    m: usize,
    rem: usize,
    Ghost(orig_mask): Ghost<u8>,
    Ghost(orig_m): Ghost<nat>,
    Ghost(orig_rem): Ghost<nat>,
    Ghost(seeds): Ghost<[usize; 2]>,
    Ghost(seed_idx): Ghost<nat>,
)
    requires
        1 <= orig_mask <= 15,
        1 <= mask <= 15,
        (mask & !orig_mask) == 0u8,
        spec_mask_count(mask) < 3,
        spec_tail_widths_reachable_formula(mask, m as nat, rem as nat),
        (old(counts)[0] as nat) + (old(counts)[1] as nat) + (old(counts)[2] as nat) + (old(
            counts,
        )[3] as nat) + (m as nat) == orig_m,
        (old(counts)[0] as nat) + 2 * (old(counts)[1] as nat) + 3 * (old(counts)[2] as nat) + 4 * (
        old(counts)[3] as nat) + (rem as nat) == orig_rem,
        old(counts)[0] > 0 ==> ((orig_mask & 1u8) != 0 && (mask & 1u8) == 0),
        old(counts)[1] > 0 ==> ((orig_mask & 2u8) != 0 && (mask & 2u8) == 0),
        old(counts)[2] > 0 ==> ((orig_mask & 4u8) != 0 && (mask & 4u8) == 0),
        old(counts)[3] > 0 ==> ((orig_mask & 8u8) != 0 && (mask & 8u8) == 0),
        spec_decompose_tail_widths_acc(
            mask,
            m as nat,
            rem as nat,
            seeds,
            seed_idx,
            old(counts)[0],
            old(counts)[1],
            old(counts)[2],
            old(counts)[3],
        ) == spec_decompose_tail_widths(orig_mask, orig_m, orig_rem, seeds),
    ensures
        (final(counts)[0] as nat) + (final(counts)[1] as nat) + (final(counts)[2] as nat) + (
        final(counts)[3] as nat) == orig_m,
        (final(counts)[0] as nat) + 2 * (final(counts)[1] as nat) + 3 * (final(counts)[2] as nat)
            + 4 * (final(counts)[3] as nat) == orig_rem,
        final(counts)[0] > 0 ==> (orig_mask & 1u8) != 0,
        final(counts)[1] > 0 ==> (orig_mask & 2u8) != 0,
        final(counts)[2] > 0 ==> (orig_mask & 4u8) != 0,
        final(counts)[3] > 0 ==> (orig_mask & 8u8) != 0,
        (final(counts)[0], final(counts)[1], final(counts)[2], final(counts)[3])
            == spec_decompose_tail_widths(orig_mask, orig_m, orig_rem, seeds),
{
    let lo_w = mask_min_width(mask);
    let hi_w = mask_max_width(mask);
    let lo_idx = lo_w - 1;
    let hi_idx = hi_w - 1;
    let ghost prev_c0 = counts[0];
    let ghost prev_c1 = counts[1];
    let ghost prev_c2 = counts[2];
    let ghost prev_c3 = counts[3];
    proof {
        lemma_mask_subset_bits(orig_mask, mask);
    }
    if lo_w == hi_w {
        set_width_count(counts, lo_idx, m);
        proof {
            lemma_single_width_exact(mask, m, rem, lo_w);
            lemma_single_width_sums(
                orig_mask,
                mask,
                orig_m,
                orig_rem,
                m,
                rem,
                lo_w,
                prev_c0,
                prev_c1,
                prev_c2,
                prev_c3,
                counts[0],
                counts[1],
                counts[2],
                counts[3],
            );
            lemma_decompose_acc_base_single(
                mask,
                m,
                rem as nat,
                seeds,
                seed_idx,
                prev_c0,
                prev_c1,
                prev_c2,
                prev_c3,
            );
        }
    } else {
        let diff = hi_w - lo_w;
        proof {
            lemma_mul_small_u128(m as u128, lo_w as u128);
            lemma_mul_small_u128(m as u128, hi_w as u128);
            lemma_two_width_exact(mask, m, rem, lo_w, hi_w);
        }
        let c_hi = div_usize(rem - m * lo_w, diff);
        let c_lo = m - c_hi;
        set_width_count(counts, lo_idx, c_lo);
        set_width_count(counts, hi_idx, c_hi);
        proof {
            lemma_two_width_sums(
                orig_mask,
                mask,
                orig_m,
                orig_rem,
                m,
                rem,
                lo_w,
                hi_w,
                c_lo,
                c_hi,
                prev_c0,
                prev_c1,
                prev_c2,
                prev_c3,
                counts[0],
                counts[1],
                counts[2],
                counts[3],
            );
            lemma_decompose_acc_base_pair(
                mask,
                m,
                rem,
                seeds,
                seed_idx,
                prev_c0,
                prev_c1,
                prev_c2,
                prev_c3,
                c_lo,
                c_hi,
            );
        }
    }
}

#[expect(
    clippy::arithmetic_side_effects,
    clippy::as_conversions,
    clippy::cast_possible_truncation,
    clippy::indexing_slicing,
    clippy::too_many_lines,
    clippy::unreachable,
    reason = "Verus proves mask bounds, array indices (< 4, < 2), overflow freedom, adds ghost invariants, and erases Ghost(...)"
)]
fn decompose_tail_widths(mut mask: u8, mut m: usize, mut rem: usize, seeds: [usize; 2]) -> (counts:
    [usize; 4])
    requires
        1 <= mask <= 15,
        spec_tail_widths_reachable(mask, m as nat, rem as nat),
    ensures
        spec_valid_utf8_width_decomp(mask, m as nat, rem as nat, counts),
        (counts[0], counts[1], counts[2], counts[3]) == spec_decompose_tail_widths(
            mask,
            m as nat,
            rem as nat,
            seeds,
        ),
{
    let ghost orig_mask = mask;
    let ghost orig_m = m as nat;
    let ghost orig_rem = rem as nat;
    let mut counts = [0_usize;4];
    let mut seed_idx = 0_usize;
    proof {
        lemma_tail_widths_reachable_sound(mask, m, rem);
        assert(((mask & !orig_mask) == 0u8) && (((mask & 1u8) != 0) || ((mask & 2u8) != 0) || ((mask
            & 4u8) != 0) || ((mask & 8u8) != 0))) by (bit_vector)
            requires
                1 <= mask <= 15,
                mask == orig_mask,
        ;
        assert(counts[0] == 0 && counts[1] == 0 && counts[2] == 0 && counts[3] == 0);
    }
    while mask_popcount(mask) >= 3
        invariant
            1 <= orig_mask <= 15,
            1 <= mask <= 15,
            (mask & !orig_mask) == 0u8,
            spec_mask_count(mask) + (seed_idx as nat) == spec_mask_count(orig_mask),
            spec_mask_count(mask) >= 1,
            seed_idx <= 2,
            spec_tail_widths_reachable_formula(mask, m as nat, rem as nat),
            (counts[0] as nat) + (counts[1] as nat) + (counts[2] as nat) + (counts[3] as nat) + (
            m as nat) == orig_m,
            (counts[0] as nat) + 2 * (counts[1] as nat) + 3 * (counts[2] as nat) + 4 * (
            counts[3] as nat) + (rem as nat) == orig_rem,
            counts[0] > 0 ==> ((orig_mask & 1u8) != 0 && (mask & 1u8) == 0),
            counts[1] > 0 ==> ((orig_mask & 2u8) != 0 && (mask & 2u8) == 0),
            counts[2] > 0 ==> ((orig_mask & 4u8) != 0 && (mask & 4u8) == 0),
            counts[3] > 0 ==> ((orig_mask & 8u8) != 0 && (mask & 8u8) == 0),
            spec_decompose_tail_widths_acc(
                mask,
                m as nat,
                rem as nat,
                seeds,
                seed_idx as nat,
                counts[0],
                counts[1],
                counts[2],
                counts[3],
            ) == spec_decompose_tail_widths(orig_mask, orig_m, orig_rem, seeds),
        decreases spec_mask_count(mask),
    {
        let w = if mask == 0b1101 {
            1
        } else {
            mask_max_width(mask)
        };
        let w_idx = w - 1;
        let bit = 1_u8 << (w_idx as u8);
        let rest = mask & !bit;
        proof {
            lemma_peel_mask_step(orig_mask, mask, w_idx, bit, rest, m, rem);
        }
        let r_min = mask_min_width(rest);
        let r_max = mask_max_width(rest);
        let seed = seeds[seed_idx];
        let c = peel_width_count(w, r_min, r_max, m, rem, seed);
        let ghost prev_c0 = counts[0];
        let ghost prev_c1 = counts[1];
        let ghost prev_c2 = counts[2];
        let ghost prev_c3 = counts[3];
        proof {
            lemma_mul_small_u128(c as u128, w as u128);
        }
        set_width_count(&mut counts, w_idx, c);
        let next_m = m - c;
        let next_rem = rem - (c * w);
        proof {
            lemma_peel_rest_formula(rest, next_m, next_rem);
            lemma_decompose_acc_step(
                mask,
                m as nat,
                rem as nat,
                seeds,
                seed_idx as nat,
                prev_c0,
                prev_c1,
                prev_c2,
                prev_c3,
                w as nat,
                rest,
                c,
            );
        }
        m = next_m;
        rem = next_rem;
        mask = rest;
        seed_idx += 1;
    }
    finish_tail_widths(
        &mut counts,
        mask,
        m,
        rem,
        Ghost(orig_mask),
        Ghost(orig_m),
        Ghost(orig_rem),
        Ghost(seeds),
        Ghost(seed_idx as nat),
    );
    proof {
        lemma_array4_valid(orig_mask, orig_m, orig_rem, counts);
    }
    counts
}

} // verus!

const fn tail_count(char_count: usize) -> usize {
    char_count
        .checked_sub(1)
        .expect("non-empty string has char count >= 1")
}

const fn div_by_width(bytes: usize, width: usize) -> usize {
    bytes.checked_div(width).expect("UTF-8 width >= 1")
}

/// Maximum UTF-8 byte-length search window (`+3` / `-3` inclusive, 4
/// candidates): consecutive reachable byte lengths for any non-empty head/tail
/// UTF-8 width mask pair differ by at most `4` (attained by pure 4-byte
/// alphabets), so any 4 consecutive byte lengths inside
/// `[exact_min_b, exact_max_b]` contain at least one reachable byte length.
const BYTE_LEN_SNAP_WINDOW: usize = 4;

/// Maximum tail character-count search window (`+2` / `-2` inclusive, 3
/// candidates): for a fixed remaining byte count, consecutive reachable tail
/// counts differ by at most `3` (attained by `{1, 4}`-byte alphabets where four
/// 1-byte scalars swap for one 4-byte scalar), so any 3 consecutive tail counts
/// inside `[m_first, m_last]` contain at least one reachable count.
const TAIL_COUNT_SNAP_WINDOW: usize = 3;

enum SnapDir {
    Up,
    Down,
}

fn snap_in_window(
    lo: usize,
    hi: usize,
    window: usize,
    dir: &SnapDir,
    pred: &mut dyn FnMut(usize) -> bool,
) -> Option<usize> {
    match dir {
        SnapDir::Up => (lo..=hi).take(window).find(|&x| pred(x)),
        SnapDir::Down => (lo..=hi).rev().take(window).find(|&x| pred(x)),
    }
}

/// Scale the `FULL_BOUNDARY` default and exact UTF-8 byte caps by `max_width`
/// (`1..=4`) of the combined head/tail character alphabet so multi-byte
/// alphabets never suffer an artificial byte cliff under coupled `LenChars` +
/// `LenBytes` schemas (`G6`).
fn coupled_byte_caps(head_mask: u8, tail_mask: u8) -> (usize, usize) {
    let max_width = mask_max_width(head_mask).max(mask_max_width(tail_mask));
    let default_cap = DEFAULT_STR_LEN_CAP
        .checked_mul(max_width)
        .expect("DEFAULT_STR_LEN_CAP * 4 fits in usize");
    let exact_cap = EXACT_STR_LEN_CAP
        .checked_mul(max_width)
        .expect("EXACT_STR_LEN_CAP * 4 fits in usize");
    (default_cap, exact_cap)
}

fn largest_reachable_tail_count(tail_mask: u8, first: usize, hi: usize, rem: usize) -> usize {
    snap_in_window(
        first,
        hi,
        TAIL_COUNT_SNAP_WINDOW,
        &SnapDir::Down,
        &mut |m| tail_widths_reachable(tail_mask, m, rem),
    )
    .expect("first <= hi is reachable so a largest reachable tail count exists")
}

fn reachable_tail_count_bounds(
    tail_mask: u8,
    m_lo: usize,
    m_hi: usize,
    rem: usize,
) -> Option<(usize, usize)> {
    let t_min = mask_min_width(tail_mask);
    let t_max = mask_max_width(tail_mask);
    let lo = m_lo.max(rem.div_ceil(t_max));
    let hi = m_hi.min(div_by_width(rem, t_min));
    if lo > hi {
        return None;
    }
    let first = snap_in_window(lo, hi, TAIL_COUNT_SNAP_WINDOW, &SnapDir::Up, &mut |m| {
        tail_widths_reachable(tail_mask, m, rem)
    })?;
    let last = largest_reachable_tail_count(tail_mask, first, hi, rem);
    Some((first, last))
}

fn valid_head_choices(
    head_mask: u8,
    tail_mask: u8,
    m_lo: usize,
    m_hi: usize,
    target_b: usize,
) -> Vec<(usize, usize, usize)> {
    let mut choices = Vec::new();
    for idx in 0_u8..4_u8 {
        let bit = 1_u8.checked_shl(u32::from(idx)).expect("idx < 4");
        if (head_mask & bit) != 0 {
            let w_h = usize::from(idx).checked_add(1).expect("idx < 4");
            if let Some(rem) = target_b.checked_sub(w_h)
                && let Some((m_first, m_last)) =
                    reachable_tail_count_bounds(tail_mask, m_lo, m_hi, rem)
            {
                choices.push((w_h, m_first, m_last));
            }
        }
    }
    choices
}

fn coupled_byte_span_u128(head_mask: u8, tail_mask: u8, m_lo: usize, m_hi: usize) -> (u128, u128) {
    let h_min = u128::try_from(mask_min_width(head_mask)).expect("width fits in u128");
    let h_max = u128::try_from(mask_max_width(head_mask)).expect("width fits in u128");
    let t_min = u128::try_from(mask_min_width(tail_mask)).expect("width fits in u128");
    let t_max = u128::try_from(mask_max_width(tail_mask)).expect("width fits in u128");
    let min_from_c = h_min
        .checked_add(
            u128::try_from(m_lo)
                .expect("usize fits in u128")
                .checked_mul(t_min)
                .expect("4 * usize::MAX fits in u128"),
        )
        .expect("min byte bound fits in u128");
    let max_from_c = h_max
        .checked_add(
            u128::try_from(m_hi)
                .expect("usize fits in u128")
                .checked_mul(t_max)
                .expect("4 * usize::MAX fits in u128"),
        )
        .expect("max byte bound fits in u128");
    (min_from_c, max_from_c)
}

fn largest_reachable_byte_len(
    head_mask: u8,
    tail_mask: u8,
    m_lo: usize,
    m_hi: usize,
    exact_min: usize,
    coupled_hi: usize,
) -> usize {
    snap_in_window(
        exact_min,
        coupled_hi,
        BYTE_LEN_SNAP_WINDOW,
        &SnapDir::Down,
        &mut |b| !valid_head_choices(head_mask, tail_mask, m_lo, m_hi, b).is_empty(),
    )
    .expect("exact_min <= coupled_hi is reachable so a largest reachable byte length exists")
}

fn exact_nonempty_byte_bounds(
    head_mask: u8,
    tail_mask: u8,
    c_bounds: (usize, usize),
    b_bounds: (usize, usize),
) -> Option<(usize, usize)> {
    let (c_lo_eff, c_hi) = c_bounds;
    let (b_lo_eff, b_hi) = b_bounds;
    if c_lo_eff > c_hi || b_lo_eff > b_hi {
        return None;
    }
    let m_lo = tail_count(c_lo_eff);
    let m_hi = tail_count(c_hi);
    let (min_from_c, max_from_c) = coupled_byte_span_u128(head_mask, tail_mask, m_lo, m_hi);
    let coupled_lo_u = u128::try_from(b_lo_eff)
        .expect("usize fits in u128")
        .max(min_from_c);
    let coupled_hi_u = u128::try_from(b_hi)
        .expect("usize fits in u128")
        .min(max_from_c);
    if coupled_lo_u > coupled_hi_u {
        return None;
    }
    let coupled_lo = usize::try_from(coupled_lo_u).expect("coupled_lo <= b_hi fits in usize");
    let coupled_hi = usize::try_from(coupled_hi_u).expect("coupled_hi <= b_hi fits in usize");
    let exact_min = snap_in_window(
        coupled_lo,
        coupled_hi,
        BYTE_LEN_SNAP_WINDOW,
        &SnapDir::Up,
        &mut |b| !valid_head_choices(head_mask, tail_mask, m_lo, m_hi, b).is_empty(),
    )?;
    let exact_max =
        largest_reachable_byte_len(head_mask, tail_mask, m_lo, m_hi, exact_min, coupled_hi);
    Some((exact_min, exact_max))
}

fn assemble_width_partitioned_string(
    target_b: usize,
    w_h: usize,
    counts: [usize; 4],
    head_strats: &[Option<BoxedStrategy<char>>; 4],
    tail_strats: &[Option<BoxedStrategy<char>>; 4],
) -> BoxedStrategy<String> {
    let head_idx = w_h.checked_sub(1).expect("w_h >= 1");
    let head_ch = head_strats
        .get(head_idx)
        .and_then(Option::as_ref)
        .expect("valid head choice guarantees matching head bucket")
        .clone();
    let mut tail_parts: Vec<BoxedStrategy<Vec<char>>> = Vec::new();
    for (idx, &count) in counts.iter().enumerate() {
        if count > 0 {
            let ch_strat = tail_strats
                .get(idx)
                .and_then(Option::as_ref)
                .expect("non-zero width count guarantees matching tail bucket")
                .clone();
            tail_parts.push(proptest::collection::vec(ch_strat, count).boxed());
        }
    }
    let tail_vec = tail_parts
        .prop_map(|parts| parts.into_iter().flatten().collect::<Vec<char>>())
        .prop_shuffle();
    (head_ch, tail_vec)
        .prop_map(move |(h, tail)| {
            let mut out = String::with_capacity(target_b);
            out.push(h);
            out.extend(tail);
            out
        })
        .boxed()
}

fn nonempty_coupled_str_strategy(
    target_bounds: (usize, usize),
    m_bounds: (usize, usize),
    head_info: &Utf8WidthBuckets,
    tail_info: &Utf8WidthBuckets,
) -> BoxedStrategy<String> {
    let (target_lo, target_hi) = target_bounds;
    let (m_lo, m_hi) = m_bounds;
    let head_mask = head_info.mask;
    let tail_mask = tail_info.mask;
    let head_strats: [Option<BoxedStrategy<char>>; 4] = head_info
        .buckets
        .each_ref()
        .map(|b| b.as_ref().map(strategy_from_char_set));
    let tail_strats: [Option<BoxedStrategy<char>>; 4] = tail_info
        .buckets
        .each_ref()
        .map(|b| b.as_ref().map(strategy_from_char_set));

    edge_biased_usize(target_lo, target_hi)
        .prop_flat_map(move |raw_b| {
            let mut choices = Vec::new();
            let target_b = snap_in_window(
                raw_b,
                target_hi,
                BYTE_LEN_SNAP_WINDOW,
                &SnapDir::Up,
                &mut |b| {
                    let cs = valid_head_choices(head_mask, tail_mask, m_lo, m_hi, b);
                    if cs.is_empty() {
                        false
                    } else {
                        choices = cs;
                        true
                    }
                },
            )
            .expect("target_hi is reachable so a reachable byte length exists within +3");
            let head_strats = head_strats.clone();
            let tail_strats = tail_strats.clone();
            proptest::sample::select(choices).prop_flat_map(move |(w_h, m_first, m_last)| {
                let head_strats = head_strats.clone();
                let tail_strats = tail_strats.clone();
                let rem = target_b
                    .checked_sub(w_h)
                    .expect("valid head choice satisfies w_h <= target_b");
                (
                    edge_biased_usize(m_first, m_last),
                    proptest::arbitrary::any::<[usize; 2]>(),
                )
                    .prop_flat_map(move |(raw_m, seeds)| {
                        let m = snap_in_window(
                            raw_m,
                            m_last,
                            TAIL_COUNT_SNAP_WINDOW,
                            &SnapDir::Up,
                            &mut |cand| tail_widths_reachable(tail_mask, cand, rem),
                        )
                        .expect("m_last is reachable so a reachable tail count exists within +2");
                        let counts = decompose_tail_widths(tail_mask, m, rem, seeds);
                        assemble_width_partitioned_string(
                            target_b,
                            w_h,
                            counts,
                            &head_strats,
                            &tail_strats,
                        )
                    })
            })
        })
        .boxed()
}

fn str_coupled_strategy(
    c_bounds: (usize, usize),
    b_bounds: (usize, usize),
    alphabet: &CharSet,
    first: Option<&CharSet>,
    profile: SizeProfile,
) -> BoxedStrategy<String> {
    let (c_lo, c_hi) = c_bounds;
    let (b_lo, b_hi) = b_bounds;
    let allows_empty = c_lo == 0 && b_lo == 0;
    let tail_info = Utf8WidthBuckets::from_char_set(alphabet);
    let head_info = first.map(Utf8WidthBuckets::from_char_set);
    let head_ref = head_info.as_ref().unwrap_or(&tail_info);
    let head_mask = head_ref.mask;
    let tail_mask = tail_info.mask;
    let c_lo_eff = c_lo.max(1);
    let b_lo_eff = b_lo.max(1);

    let Some((exact_min_b, exact_max_b)) =
        exact_nonempty_byte_bounds(head_mask, tail_mask, (c_lo_eff, c_hi), (b_lo_eff, b_hi))
    else {
        assert!(
            allows_empty,
            "uninhabited LenBytes string schema: no UTF-8 string satisfies chars {c_lo}..={c_hi} and bytes {b_lo}..={b_hi}",
        );
        return Just(String::new()).boxed();
    };

    let raw_lo = if allows_empty { 0 } else { exact_min_b };
    let (default_byte_cap, exact_byte_cap) = coupled_byte_caps(head_mask, tail_mask);
    let (p_lo, p_hi) = effective_len_range(
        raw_lo,
        exact_max_b,
        profile,
        default_byte_cap,
        exact_byte_cap,
    );
    if p_hi < exact_min_b {
        // Only reachable when `allows_empty` is true (`raw_lo == 0`); `""` is
        // the unique valid string with byte length `<= p_hi`.
        return Just(String::new()).boxed();
    }

    let m_lo = tail_count(c_lo_eff);
    let m_hi = tail_count(c_hi);
    let clamp_lo = p_lo.max(exact_min_b);
    let target_bounds =
        exact_nonempty_byte_bounds(head_mask, tail_mask, (c_lo_eff, c_hi), (clamp_lo, p_hi))
            .unwrap_or_else(|| {
                // `exact_min_b <= p_hi <= exact_max_b` and `exact_min_b` is
                // reachable, so rounding down within the 4-byte window always
                // finds the largest reachable length in `[exact_min_b, p_hi]`
                // without exceeding `p_hi`.
                let snapped_hi =
                    largest_reachable_byte_len(head_mask, tail_mask, m_lo, m_hi, exact_min_b, p_hi);
                (snapped_hi, snapped_hi)
            });

    let nonempty = nonempty_coupled_str_strategy(target_bounds, (m_lo, m_hi), head_ref, &tail_info);
    if allows_empty && p_lo == 0 {
        prop_oneof![
            1 => Just(String::new()),
            3 => nonempty,
        ]
        .boxed()
    } else {
        nonempty
    }
}

fn str_bytes_strategy(
    lo: usize,
    hi: usize,
    alphabet: &CharSet,
    first: Option<&CharSet>,
    profile: SizeProfile,
) -> BoxedStrategy<String> {
    let all_ascii = *alphabet.last_range().hi() <= '\x7f'
        && first.is_none_or(|f| *f.last_range().hi() <= '\x7f');
    if all_ascii {
        let (eff_lo, eff_hi) =
            effective_len_range(lo, hi, profile, DEFAULT_STR_LEN_CAP, EXACT_STR_LEN_CAP);
        return str_chars_strategy(eff_lo, eff_hi, alphabet, first);
    }
    str_coupled_strategy((0, usize::MAX), (lo, hi), alphabet, first, profile)
}

fn strategy_from_mixed_str_intersection(
    c_len: &LenBound,
    b_len: &LenBound,
    a1: &CharSet,
    a2: &CharSet,
    f1: Option<&CharSet>,
    f2: Option<&CharSet>,
    profile: SizeProfile,
) -> BoxedStrategy<String> {
    let alphabet = a1
        .intersection(a2)
        .expect("canonical cross-unit Str intersection has overlapping alphabets");
    let merged_first = match (f1, f2) {
        (None, None) => None,
        (Some(f), None) | (None, Some(f)) => f.intersection(&alphabet),
        (Some(l), Some(r)) => l.intersection(r).and_then(|c| c.intersection(&alphabet)),
    };
    if (f1.is_some() || f2.is_some()) && merged_first.is_none() {
        assert!(
            *c_len.lo() == 0 && *b_len.lo() == 0,
            "uninhabited LenBytes string schema: empty first-char intersection",
        );
        return Just(String::new()).boxed();
    }
    str_coupled_strategy(
        (*c_len.lo(), *c_len.hi()),
        (*b_len.lo(), *b_len.hi()),
        &alphabet,
        merged_first.as_ref(),
        profile,
    )
}

fn strategy_from_str_schema<S>(schema: &Schema, profile: SizeProfile) -> Option<BoxedStrategy<S>>
where
    S: StrCarrier + From<String> + fmt::Debug + 'static,
{
    if let SchemaView::Str {
        len,
        unit,
        alphabet,
        first,
    } = schema.view()
    {
        let strat = match unit {
            LenUnit::Chars => {
                let (lo, hi) = effective_len_range(
                    *len.lo(),
                    *len.hi(),
                    profile,
                    DEFAULT_STR_LEN_CAP,
                    EXACT_STR_LEN_CAP,
                );
                str_chars_strategy(lo, hi, alphabet, first)
            }
            LenUnit::Bytes => str_bytes_strategy(*len.lo(), *len.hi(), alphabet, first, profile),
        };
        return Some(strat.prop_map(S::from).boxed());
    }
    if let SchemaView::Intersection(branches) = schema.view()
        && let [a, b] = branches.as_slice()
    {
        if let (
            SchemaView::Str {
                len: c_len,
                unit: LenUnit::Chars,
                alphabet: a1,
                first: f1,
            },
            SchemaView::Str {
                len: b_len,
                unit: LenUnit::Bytes,
                alphabet: a2,
                first: f2,
            },
        ) = (a.view(), b.view())
        {
            let strat =
                strategy_from_mixed_str_intersection(&c_len, &b_len, a1, a2, f1, f2, profile);
            return Some(strat.prop_map(S::from).boxed());
        }
        if let (
            SchemaView::Str {
                len: b_len,
                unit: LenUnit::Bytes,
                alphabet: a2,
                first: f2,
            },
            SchemaView::Str {
                len: c_len,
                unit: LenUnit::Chars,
                alphabet: a1,
                first: f1,
            },
        ) = (a.view(), b.view())
        {
            let strat =
                strategy_from_mixed_str_intersection(&c_len, &b_len, a1, a2, f1, f2, profile);
            return Some(strat.prop_map(S::from).boxed());
        }
    }
    None
}

impl<S, const MIN: usize, const MAX: usize> ArbitraryRule<S> for LenChars<MIN, MAX>
where
    S: StrCarrier + From<String> + fmt::Debug + 'static,
{
    type Strategy = BoxedStrategy<S>;

    fn arbitrary_strategy() -> Self::Strategy {
        Self::strategy_with_profile(SizeProfile::FULL_BOUNDARY)
    }

    fn strategy_with_profile(profile: SizeProfile) -> BoxedStrategy<S> {
        let (lo, hi) =
            effective_len_range(MIN, MAX, profile, DEFAULT_STR_LEN_CAP, EXACT_STR_LEN_CAP);
        str_chars_strategy(lo, hi, &CharSet::full(), None)
            .prop_map(S::from)
            .boxed()
    }

    fn schema_hint() -> Option<Schema> {
        Some(Schema::string(
            LenBound::try_new(MIN, MAX).expect("LenChars bounds must satisfy MIN <= MAX"),
            LenUnit::Chars,
            CharSet::full(),
            None,
        ))
    }

    fn strategy_from_fused_schema(
        schema: &Schema,
        profile: SizeProfile,
    ) -> Option<BoxedStrategy<S>> {
        strategy_from_str_schema(schema, profile)
    }
}

impl<S, const MIN: usize, const MAX: usize> ArbitraryRule<S> for LenBytes<MIN, MAX>
where
    S: StrCarrier + From<String> + fmt::Debug + 'static,
{
    type Strategy = BoxedStrategy<S>;

    fn arbitrary_strategy() -> Self::Strategy {
        Self::strategy_with_profile(SizeProfile::FULL_BOUNDARY)
    }

    fn strategy_with_profile(profile: SizeProfile) -> BoxedStrategy<S> {
        str_bytes_strategy(MIN, MAX, &CharSet::full(), None, profile)
            .prop_map(S::from)
            .boxed()
    }

    fn schema_hint() -> Option<Schema> {
        Some(Schema::string(
            LenBound::try_new(MIN, MAX).expect("LenBytes bounds must satisfy MIN <= MAX"),
            LenUnit::Bytes,
            CharSet::full(),
            None,
        ))
    }

    fn strategy_from_fused_schema(
        schema: &Schema,
        profile: SizeProfile,
    ) -> Option<BoxedStrategy<S>> {
        strategy_from_str_schema(schema, profile)
    }
}

impl<S> ArbitraryRule<S> for NonEmpty
where
    S: StrCarrier + From<String> + fmt::Debug + 'static,
{
    type Strategy = BoxedStrategy<S>;

    fn arbitrary_strategy() -> Self::Strategy {
        Self::strategy_with_profile(SizeProfile::FULL_BOUNDARY)
    }

    fn strategy_with_profile(profile: SizeProfile) -> BoxedStrategy<S> {
        LenChars::<1, { usize::MAX }>::strategy_with_profile(profile)
    }

    fn schema_hint() -> Option<Schema> {
        Some(Schema::string(
            LenBound::try_new(1, usize::MAX).expect("1 <= usize::MAX"),
            LenUnit::Chars,
            CharSet::full(),
            None,
        ))
    }

    fn strategy_from_fused_schema(
        schema: &Schema,
        profile: SizeProfile,
    ) -> Option<BoxedStrategy<S>> {
        strategy_from_str_schema(schema, profile)
    }
}

fn each_char_string_strategy(
    ch: Option<BoxedStrategy<char>>,
    min: usize,
    max: usize,
    profile: SizeProfile,
) -> BoxedStrategy<String> {
    let (lo, hi) = effective_len_range(min, max, profile, DEFAULT_STR_LEN_CAP, EXACT_STR_LEN_CAP);
    let Some(ch) = ch else {
        assert!(
            lo == 0,
            "uninhabited EachChar rule: non-zero minimum length {lo} with empty character alphabet",
        );
        return Just(String::new()).boxed();
    };
    edge_biased_usize(lo, hi)
        .prop_flat_map(move |n| {
            proptest::collection::vec(ch.clone(), n)
                .prop_map(|cs| cs.into_iter().collect::<String>())
        })
        .boxed()
}

fn each_char_len_strategy<S, P>(min: usize, max: usize, profile: SizeProfile) -> BoxedStrategy<S>
where
    S: StrCarrier + From<String> + fmt::Debug + 'static,
    P: ArbitraryChar,
{
    each_char_string_strategy(P::try_char_strategy(), min, max, profile)
        .prop_map(S::from)
        .boxed()
}

impl<S, P> ArbitraryRule<S> for EachChar<P>
where
    S: StrCarrier + From<String> + fmt::Debug + 'static,
    P: ArbitraryChar,
{
    type Strategy = BoxedStrategy<S>;

    fn arbitrary_strategy() -> Self::Strategy {
        Self::strategy_with_profile(SizeProfile::FULL_BOUNDARY)
    }

    fn strategy_with_profile(profile: SizeProfile) -> BoxedStrategy<S> {
        each_char_len_strategy::<S, P>(0, usize::MAX, profile)
    }

    fn schema_hint() -> Option<Schema> {
        P::char_set_hint().map(|opt_cs| {
            opt_cs.map_or_else(
                || Schema::string(LenBound::exact(0), LenUnit::Chars, CharSet::full(), None),
                |alphabet| Schema::string(LenBound::unbounded(), LenUnit::Chars, alphabet, None),
            )
        })
    }

    fn strategy_from_fused_schema(
        schema: &Schema,
        profile: SizeProfile,
    ) -> Option<BoxedStrategy<S>> {
        strategy_from_str_schema(schema, profile)
    }

    fn strategy_constrained_by_schema(
        schema: &Schema,
        profile: SizeProfile,
    ) -> Option<BoxedStrategy<S>> {
        let SchemaView::Str {
            len,
            unit: LenUnit::Chars,
            alphabet,
            first: None,
        } = schema.view()
        else {
            return None;
        };
        if *alphabet != CharSet::full() {
            return None;
        }
        Some(each_char_len_strategy::<S, P>(
            *len.lo(),
            *len.hi(),
            profile,
        ))
    }
}

fn first_char_string_strategy(
    head: Option<BoxedStrategy<char>>,
    profile: SizeProfile,
) -> BoxedStrategy<String> {
    let (lo, hi) = effective_len_range(
        0,
        usize::MAX,
        profile,
        DEFAULT_STR_LEN_CAP,
        EXACT_STR_LEN_CAP,
    );
    let Some(head) = head else {
        return Just(String::new()).boxed();
    };
    edge_biased_usize(lo, hi)
        .prop_flat_map(move |n| {
            if n == 0 {
                Just(String::new()).boxed()
            } else {
                let tail_len = n
                    .checked_sub(1)
                    .expect("n >= 1 in non-empty FirstChar branch");
                (
                    head.clone(),
                    proptest::collection::vec(any::<char>(), tail_len),
                )
                    .prop_map(move |(h, tail)| {
                        let mut out = String::with_capacity(n);
                        out.push(h);
                        out.extend(tail);
                        out
                    })
                    .boxed()
            }
        })
        .boxed()
}

impl<S, P> ArbitraryRule<S> for FirstChar<P>
where
    S: StrCarrier + From<String> + fmt::Debug + 'static,
    P: ArbitraryChar,
{
    type Strategy = BoxedStrategy<S>;

    fn arbitrary_strategy() -> Self::Strategy {
        Self::strategy_with_profile(SizeProfile::FULL_BOUNDARY)
    }

    fn strategy_with_profile(profile: SizeProfile) -> BoxedStrategy<S> {
        first_char_string_strategy(P::try_char_strategy(), profile)
            .prop_map(S::from)
            .boxed()
    }

    fn schema_hint() -> Option<Schema> {
        P::char_set_hint().map(|opt_cs| {
            opt_cs.map_or_else(
                || Schema::string(LenBound::exact(0), LenUnit::Chars, CharSet::full(), None),
                |first_cs| {
                    Schema::string(
                        LenBound::unbounded(),
                        LenUnit::Chars,
                        CharSet::full(),
                        Some(first_cs),
                    )
                },
            )
        })
    }

    fn strategy_from_fused_schema(
        schema: &Schema,
        profile: SizeProfile,
    ) -> Option<BoxedStrategy<S>> {
        strategy_from_str_schema(schema, profile)
    }
}

#[cfg(feature = "hex")]
impl<S, const LEN: usize> ArbitraryRule<S> for HexFixedLower<LEN>
where
    S: StrCarrier + From<String> + SchemaValue + fmt::Debug + 'static,
    Self: SchemaRule<S>,
{
    type Strategy = BoxedStrategy<S>;

    fn arbitrary_strategy() -> Self::Strategy {
        proptest::collection::vec(HexLowerChar::char_strategy(), LEN)
            .prop_map(|cs| S::from(cs.into_iter().collect::<String>()))
            .boxed()
    }

    fn schema_hint() -> Option<Schema> {
        Some(<Self as SchemaRule<S>>::schema())
    }

    fn strategy_from_fused_schema(
        schema: &Schema,
        profile: SizeProfile,
    ) -> Option<BoxedStrategy<S>> {
        strategy_from_str_schema(schema, profile)
    }
}

#[cfg(feature = "hex")]
impl<S, const LEN: usize> ArbitraryRule<S> for HexFixedAny<LEN>
where
    S: StrCarrier + From<String> + SchemaValue + fmt::Debug + 'static,
    Self: SchemaRule<S>,
{
    type Strategy = BoxedStrategy<S>;

    fn arbitrary_strategy() -> Self::Strategy {
        proptest::collection::vec(HexChar::char_strategy(), LEN)
            .prop_map(|cs| S::from(cs.into_iter().collect::<String>()))
            .boxed()
    }

    fn schema_hint() -> Option<Schema> {
        Some(<Self as SchemaRule<S>>::schema())
    }

    fn strategy_from_fused_schema(
        schema: &Schema,
        profile: SizeProfile,
    ) -> Option<BoxedStrategy<S>> {
        strategy_from_str_schema(schema, profile)
    }
}

impl<S, R> ArbitraryRule<S> for Trim<R>
where
    S: StableModel<M = vstd::seq::Seq<char>> + fmt::Debug + 'static,
    R: ArbitraryRule<S> + StableUnderTrim<S> + 'static,
    Self: Rule<S>,
    <Self as SpecRule<S>>::Error: fmt::Debug,
{
    type Strategy = BoxedStrategy<S>;

    fn arbitrary_strategy() -> Self::Strategy {
        Self::strategy_with_profile(SizeProfile::FULL_BOUNDARY)
    }

    fn strategy_with_profile(profile: SizeProfile) -> BoxedStrategy<S> {
        R::strategy_with_profile(profile)
            .prop_map(|raw| {
                Self::refine(raw)
                    .expect("StableUnderTrim guarantees Trim<R>::refine succeeds on R samples")
            })
            .boxed()
    }

    fn schema_hint() -> Option<Schema> {
        R::schema_hint().map(|inner| Schema::canonicalized(Morphism::Trim, inner))
    }
}

impl<S, R> ArbitraryRule<S> for AsciiLowercase<R>
where
    S: StableModel<M = vstd::seq::Seq<char>> + fmt::Debug + 'static,
    R: ArbitraryRule<S> + StableUnderAsciiLowercase<S> + 'static,
    Self: Rule<S>,
    <Self as SpecRule<S>>::Error: fmt::Debug,
{
    type Strategy = BoxedStrategy<S>;

    fn arbitrary_strategy() -> Self::Strategy {
        Self::strategy_with_profile(SizeProfile::FULL_BOUNDARY)
    }

    fn strategy_with_profile(profile: SizeProfile) -> BoxedStrategy<S> {
        R::strategy_with_profile(profile)
            .prop_map(|raw| {
                Self::refine(raw).expect(
                    "StableUnderAsciiLowercase guarantees AsciiLowercase<R>::refine succeeds",
                )
            })
            .boxed()
    }

    fn schema_hint() -> Option<Schema> {
        R::schema_hint().map(|inner| Schema::canonicalized(Morphism::AsciiLowercase, inner))
    }
}

impl<S, R> ArbitraryRule<S> for AsciiUppercase<R>
where
    S: StableModel<M = vstd::seq::Seq<char>> + fmt::Debug + 'static,
    R: ArbitraryRule<S> + StableUnderAsciiUppercase<S> + 'static,
    Self: Rule<S>,
    <Self as SpecRule<S>>::Error: fmt::Debug,
{
    type Strategy = BoxedStrategy<S>;

    fn arbitrary_strategy() -> Self::Strategy {
        Self::strategy_with_profile(SizeProfile::FULL_BOUNDARY)
    }

    fn strategy_with_profile(profile: SizeProfile) -> BoxedStrategy<S> {
        R::strategy_with_profile(profile)
            .prop_map(|raw| {
                Self::refine(raw).expect(
                    "StableUnderAsciiUppercase guarantees AsciiUppercase<R>::refine succeeds",
                )
            })
            .boxed()
    }

    fn schema_hint() -> Option<Schema> {
        R::schema_hint().map(|inner| Schema::canonicalized(Morphism::AsciiUppercase, inner))
    }
}

fn relative_path_segment_strategy() -> BoxedStrategy<String> {
    let seg_char = IdentDashChar::char_strategy();
    prop_oneof![
        1 => Just(String::from(".")),
        4 => proptest::collection::vec(seg_char, 1..=8)
            .prop_map(|cs| cs.into_iter().collect::<String>()),
    ]
    .boxed()
}

fn normal_path_segment_strategy() -> BoxedStrategy<String> {
    let seg_char = IdentDashChar::char_strategy();
    prop_oneof![
        1 => proptest::collection::vec(seg_char.clone(), 1..=7)
            .prop_map(|cs| core::iter::once('.').chain(cs).collect::<String>()),
        4 => proptest::collection::vec(seg_char, 1..=8)
            .prop_map(|cs| cs.into_iter().collect::<String>()),
    ]
    .boxed()
}

fn path_strategy_with_profile<S>(
    profile: SizeProfile,
    segment_strategy: fn() -> BoxedStrategy<String>,
) -> BoxedStrategy<S>
where
    S: StrCarrier + From<String> + fmt::Debug + 'static,
{
    let (lo_segs, hi_segs) = effective_len_range(
        1,
        DEFAULT_PATH_SEGMENTS,
        profile,
        DEFAULT_PATH_SEGMENTS,
        DEFAULT_PATH_SEGMENTS,
    );
    edge_biased_usize(lo_segs, hi_segs)
        .prop_flat_map(move |count| {
            proptest::collection::vec(segment_strategy(), count)
                .prop_map(|segs| S::from(segs.join("/")))
        })
        .boxed()
}

impl<S> ArbitraryRule<S> for RelativePath
where
    S: StrCarrier + From<String> + fmt::Debug + 'static,
    Self: Rule<S>,
{
    type Strategy = BoxedStrategy<S>;

    fn arbitrary_strategy() -> Self::Strategy {
        Self::strategy_with_profile(SizeProfile::FULL_BOUNDARY)
    }

    fn strategy_with_profile(profile: SizeProfile) -> BoxedStrategy<S> {
        path_strategy_with_profile(profile, relative_path_segment_strategy)
    }
}

impl<S> ArbitraryRule<S> for NormalRelativePath
where
    S: StrCarrier + From<String> + fmt::Debug + 'static,
    Self: Rule<S>,
{
    type Strategy = BoxedStrategy<S>;

    fn arbitrary_strategy() -> Self::Strategy {
        Self::strategy_with_profile(SizeProfile::FULL_BOUNDARY)
    }

    fn strategy_with_profile(profile: SizeProfile) -> BoxedStrategy<S> {
        path_strategy_with_profile(profile, normal_path_segment_strategy)
    }
}

// ─── Layer 1 Collection & Map Generators ────────────────────────────────────

/// Witness generator for an [`ItemPredicate<T>`] used by [`AnyOf<P>`]
/// (`ARC-L4-01`, `VS-SCH-02`).
///
/// Predicates with no satisfying element return `None` from
/// [`Self::try_matching_strategy`], causing [`AnyOf<P>`] to fail loudly
/// instead of spinning in an unbounded filter loop.
pub trait ArbitraryPredicate<T: StableModel + fmt::Debug + 'static>: ItemPredicate<T> {
    /// Construct a strategy emitting items `x: T` satisfying
    /// `Self::matches(&x)`, or `None` when no matching item exists.
    #[must_use]
    fn try_matching_strategy() -> Option<BoxedStrategy<T>>;

    /// Construct a strategy emitting items accepted by `Self::matches`.
    ///
    /// # Panics
    ///
    /// Panics loudly if [`Self::try_matching_strategy`] returns `None`.
    fn matching_strategy() -> BoxedStrategy<T> {
        Self::try_matching_strategy()
            .expect("ArbitraryPredicate is unsatisfiable (no matching item exists)")
    }
}

fn dedup_verified_eq<T: VerifiedEq>(items: Vec<T>) -> Vec<T> {
    let mut out: Vec<T> = Vec::with_capacity(items.len());
    for item in items {
        if !out.iter().any(|existing| existing.verified_eq(&item)) {
            out.push(item);
        }
    }
    out
}

fn dedup_by_key<T: StableModel, K: KeyFn<T>>(items: Vec<T>) -> Vec<T>
where
    K::Key: VerifiedEq,
{
    let mut out: Vec<T> = Vec::with_capacity(items.len());
    for item in items {
        if !out.iter().any(|existing| K::keys_eq(existing, &item)) {
            out.push(item);
        }
    }
    out
}

fn fused_plain_collection_len_range(
    schema: &Schema,
    profile: SizeProfile,
) -> Option<(usize, usize)> {
    let SchemaView::Collection {
        len,
        element: None,
        sorted: false,
        unique: false,
    } = schema.view()
    else {
        return None;
    };
    Some(effective_len_range(
        *len.lo(),
        *len.hi(),
        profile,
        DEFAULT_COLL_LEN_CAP,
        EXACT_COLL_LEN_CAP,
    ))
}

fn fused_element_collection_params(
    schema: &Schema,
    profile: SizeProfile,
) -> Option<(usize, usize, &Schema)> {
    let SchemaView::Collection {
        len,
        element: Some(el_schema),
        sorted: false,
        unique: false,
    } = schema.view()
    else {
        return None;
    };
    let (lo, hi) = effective_len_range(
        *len.lo(),
        *len.hi(),
        profile,
        DEFAULT_COLL_LEN_CAP,
        EXACT_COLL_LEN_CAP,
    );
    Some((lo, hi, el_schema))
}

fn fused_distinct_collection_len_range(
    schema: &Schema,
    profile: SizeProfile,
) -> Option<(usize, usize)> {
    let SchemaView::Collection {
        len,
        element: None,
        sorted: false,
        unique: true,
    } = schema.view()
    else {
        return None;
    };
    Some(effective_len_range(
        *len.lo(),
        *len.hi(),
        profile,
        DEFAULT_COLL_LEN_CAP,
        EXACT_COLL_LEN_CAP,
    ))
}

fn collection_non_empty_len_range(
    min: usize,
    max: usize,
    profile: SizeProfile,
    elem_hint: Option<&Schema>,
) -> Option<(usize, usize)> {
    let (lo, hi) = effective_len_range(min, max, profile, DEFAULT_COLL_LEN_CAP, EXACT_COLL_LEN_CAP);
    if hi == 0 {
        return None;
    }
    if elem_hint.is_some_and(Schema::is_empty) {
        assert!(
            lo == 0,
            "uninhabited collection rule: non-zero minimum length {lo} with empty element schema",
        );
        return None;
    }
    Some((lo, hi))
}

fn unique_by_key_schema_hint(key_id: TypeId) -> Option<Schema> {
    (key_id == TypeId::of::<IdentityKey>())
        .then(|| Schema::collection(LenBound::unbounded(), None, false, true))
}

fn fused_unique_by_key_collection_len_range(
    key_id: TypeId,
    schema: &Schema,
    profile: SizeProfile,
) -> Option<(usize, usize)> {
    if key_id != TypeId::of::<IdentityKey>() {
        return None;
    }
    fused_distinct_collection_len_range(schema, profile)
}

fn sorted_schema_hint(key_id: TypeId) -> Option<Schema> {
    (key_id == TypeId::of::<IdentityKey>())
        .then(|| Schema::collection(LenBound::unbounded(), None, true, false))
}

fn fused_sorted_collection_params(
    key_id: TypeId,
    schema: &Schema,
    profile: SizeProfile,
) -> Option<(usize, usize, bool)> {
    if key_id != TypeId::of::<IdentityKey>() {
        return None;
    }
    let SchemaView::Collection {
        len,
        element: None,
        sorted: true,
        unique,
    } = schema.view()
    else {
        return None;
    };
    let (lo, hi) = effective_len_range(
        *len.lo(),
        *len.hi(),
        profile,
        DEFAULT_COLL_LEN_CAP,
        EXACT_COLL_LEN_CAP,
    );
    Some((lo, hi, unique))
}

impl<T, const MIN: usize, const MAX: usize> ArbitraryRule<Vec<T>> for LenItems<MIN, MAX>
where
    T: StableModel + Arbitrary + fmt::Debug + 'static,
    T::Strategy: 'static,
{
    type Strategy = BoxedStrategy<Vec<T>>;

    fn arbitrary_strategy() -> Self::Strategy {
        Self::strategy_with_profile(SizeProfile::FULL_BOUNDARY)
    }

    fn strategy_with_profile(profile: SizeProfile) -> BoxedStrategy<Vec<T>> {
        let (lo, hi) =
            effective_len_range(MIN, MAX, profile, DEFAULT_COLL_LEN_CAP, EXACT_COLL_LEN_CAP);
        edge_biased_usize(lo, hi)
            .prop_flat_map(|n| proptest::collection::vec(any::<T>(), n))
            .boxed()
    }

    fn schema_hint() -> Option<Schema> {
        Some(Schema::collection(
            LenBound::try_new(MIN, MAX).expect("LenItems bounds must satisfy MIN <= MAX"),
            None,
            false,
            false,
        ))
    }

    fn strategy_from_fused_schema(
        schema: &Schema,
        profile: SizeProfile,
    ) -> Option<BoxedStrategy<Vec<T>>> {
        fused_plain_collection_len_range(schema, profile).map(|(lo, hi)| {
            edge_biased_usize(lo, hi)
                .prop_flat_map(|n| proptest::collection::vec(any::<T>(), n))
                .boxed()
        })
    }
}

impl<T, R> ArbitraryRule<Vec<T>> for AllItems<R>
where
    T: StableModel + fmt::Debug + 'static,
    R: ArbitraryRule<T> + 'static,
{
    type Strategy = BoxedStrategy<Vec<T>>;

    fn arbitrary_strategy() -> Self::Strategy {
        Self::strategy_with_profile(SizeProfile::FULL_BOUNDARY)
    }

    fn strategy_with_profile(profile: SizeProfile) -> BoxedStrategy<Vec<T>> {
        let elem_hint = R::schema_hint();
        collection_non_empty_len_range(0, usize::MAX, profile, elem_hint.as_ref()).map_or_else(
            || Just(()).prop_map(|()| Vec::new()).boxed(),
            |(lo, hi)| {
                let elem = R::strategy_with_profile(profile);
                edge_biased_usize(lo, hi)
                    .prop_flat_map(move |n| proptest::collection::vec(elem.clone(), n))
                    .boxed()
            },
        )
    }

    fn schema_hint() -> Option<Schema> {
        R::schema_hint().map(|el| Schema::collection(LenBound::unbounded(), Some(el), false, false))
    }

    fn strategy_from_fused_schema(
        schema: &Schema,
        profile: SizeProfile,
    ) -> Option<BoxedStrategy<Vec<T>>> {
        let (lo, hi, el_schema) = fused_element_collection_params(schema, profile)?;
        R::strategy_from_fused_schema(el_schema, profile).map(|elem| {
            edge_biased_usize(lo, hi)
                .prop_flat_map(move |n| proptest::collection::vec(elem.clone(), n))
                .boxed()
        })
    }
}

/// Constructive strategy for `AndCollection<LenItems<MIN, MAX>, AllItems<R>, R::Error>`
/// (`ARC-L4-01`, `VS-PRIM-04`, `VS-SCH-02`).
///
/// `AllItems<R>` intentionally omits [`PureFilter`] (it allocates a canonical
/// `Vec<T>` rather than returning `raw` unchanged), while Layer 1 proves
/// `LenItems<MIN, MAX>: PipelineCompatible<Vec<T>, AllItems<R>>` because
/// `AllItems<R>` preserves collection length. Generating `MIN..=MAX` elements
/// directly from `R`'s strategy is 100% constructive for both pure and
/// canonicalising element rules.
impl<T, const MIN: usize, const MAX: usize, R> ArbitraryRule<Vec<T>>
    for AndLift<
        LenItems<MIN, MAX>,
        CollectionLenLift,
        AllItems<R>,
        IdLift,
        CollectionError<R::Error>,
    >
where
    T: StableModel + fmt::Debug + 'static,
    R: ArbitraryRule<T> + 'static,
{
    type Strategy = BoxedStrategy<Vec<T>>;

    fn arbitrary_strategy() -> Self::Strategy {
        Self::strategy_with_profile(SizeProfile::FULL_BOUNDARY)
    }

    fn strategy_with_profile(profile: SizeProfile) -> BoxedStrategy<Vec<T>> {
        let elem_hint = R::schema_hint();
        collection_non_empty_len_range(MIN, MAX, profile, elem_hint.as_ref()).map_or_else(
            || Just(()).prop_map(|()| Vec::new()).boxed(),
            |(lo, hi)| {
                let elem = R::strategy_with_profile(profile);
                edge_biased_usize(lo, hi)
                    .prop_flat_map(move |n| proptest::collection::vec(elem.clone(), n))
                    .boxed()
            },
        )
    }

    fn schema_hint() -> Option<Schema> {
        let len = LenBound::try_new(MIN, MAX).expect("LenItems bounds must satisfy MIN <= MAX");
        R::schema_hint().map(|el| Schema::collection(len, Some(el), false, false))
    }
}

impl<T> ArbitraryRule<Vec<T>> for Distinct
where
    T: StableModel + VerifiedEq + Arbitrary + fmt::Debug + 'static,
    T::Strategy: 'static,
{
    type Strategy = BoxedStrategy<Vec<T>>;

    fn arbitrary_strategy() -> Self::Strategy {
        Self::strategy_with_profile(SizeProfile::FULL_BOUNDARY)
    }

    fn strategy_with_profile(profile: SizeProfile) -> BoxedStrategy<Vec<T>> {
        let (lo, hi) = effective_len_range(
            0,
            usize::MAX,
            profile,
            DEFAULT_COLL_LEN_CAP,
            EXACT_COLL_LEN_CAP,
        );
        edge_biased_usize(lo, hi)
            .prop_flat_map(|n| proptest::collection::vec(any::<T>(), n))
            .prop_map(dedup_verified_eq)
            .boxed()
    }

    fn schema_hint() -> Option<Schema> {
        Some(Schema::collection(LenBound::unbounded(), None, false, true))
    }

    fn strategy_from_fused_schema(
        schema: &Schema,
        profile: SizeProfile,
    ) -> Option<BoxedStrategy<Vec<T>>> {
        fused_distinct_collection_len_range(schema, profile).map(|(lo, hi)| {
            edge_biased_usize(lo, hi)
                .prop_flat_map(move |target| {
                    let oversample = target.checked_mul(2).unwrap_or(target);
                    proptest::collection::vec(any::<T>(), target..=oversample).prop_filter_map(
                        "distinct length bound",
                        move |raw| {
                            let mut uniq = dedup_verified_eq(raw);
                            uniq.truncate(hi);
                            (uniq.len() >= lo).then_some(uniq)
                        },
                    )
                })
                .boxed()
        })
    }
}

impl<T, K> ArbitraryRule<Vec<T>> for UniqueByKey<K>
where
    T: StableModel + Arbitrary + fmt::Debug + 'static,
    T::Strategy: 'static,
    K: KeyFn<T> + 'static,
    K::Key: VerifiedEq,
{
    type Strategy = BoxedStrategy<Vec<T>>;

    fn arbitrary_strategy() -> Self::Strategy {
        Self::strategy_with_profile(SizeProfile::FULL_BOUNDARY)
    }

    fn strategy_with_profile(profile: SizeProfile) -> BoxedStrategy<Vec<T>> {
        let (lo, hi) = effective_len_range(
            0,
            usize::MAX,
            profile,
            DEFAULT_COLL_LEN_CAP,
            EXACT_COLL_LEN_CAP,
        );
        edge_biased_usize(lo, hi)
            .prop_flat_map(|n| proptest::collection::vec(any::<T>(), n))
            .prop_map(dedup_by_key::<T, K>)
            .boxed()
    }

    fn schema_hint() -> Option<Schema> {
        unique_by_key_schema_hint(TypeId::of::<K>())
    }

    fn strategy_from_fused_schema(
        schema: &Schema,
        profile: SizeProfile,
    ) -> Option<BoxedStrategy<Vec<T>>> {
        fused_unique_by_key_collection_len_range(TypeId::of::<K>(), schema, profile).map(
            |(lo, hi)| {
                edge_biased_usize(lo, hi)
                    .prop_flat_map(move |target| {
                        let oversample = target.checked_mul(2).unwrap_or(target);
                        proptest::collection::vec(any::<T>(), target..=oversample).prop_filter_map(
                            "unique-by-key length bound",
                            move |raw| {
                                let mut uniq = dedup_by_key::<T, K>(raw);
                                uniq.truncate(hi);
                                (uniq.len() >= lo).then_some(uniq)
                            },
                        )
                    })
                    .boxed()
            },
        )
    }
}

impl<T, K> ArbitraryRule<Vec<T>> for Sorted<K>
where
    T: StableModel + Arbitrary + fmt::Debug + 'static,
    T::Strategy: 'static,
    K: KeyFn<T> + 'static,
    K::Key: VerifiedOrd,
{
    type Strategy = BoxedStrategy<Vec<T>>;

    fn arbitrary_strategy() -> Self::Strategy {
        Self::strategy_with_profile(SizeProfile::FULL_BOUNDARY)
    }

    fn strategy_with_profile(profile: SizeProfile) -> BoxedStrategy<Vec<T>> {
        let (lo, hi) = effective_len_range(
            0,
            usize::MAX,
            profile,
            DEFAULT_COLL_LEN_CAP,
            EXACT_COLL_LEN_CAP,
        );
        edge_biased_usize(lo, hi)
            .prop_flat_map(|n| proptest::collection::vec(any::<T>(), n))
            .prop_map(|mut items| {
                items.sort_by(|a, b| K::keys_cmp(a, b));
                items
            })
            .boxed()
    }

    fn schema_hint() -> Option<Schema> {
        sorted_schema_hint(TypeId::of::<K>())
    }

    fn strategy_from_fused_schema(
        schema: &Schema,
        profile: SizeProfile,
    ) -> Option<BoxedStrategy<Vec<T>>> {
        fused_sorted_collection_params(TypeId::of::<K>(), schema, profile).map(
            |(lo, hi, unique)| {
                edge_biased_usize(lo, hi)
                    .prop_flat_map(move |target| {
                        let oversample = if unique {
                            target.checked_mul(2).unwrap_or(target)
                        } else {
                            target
                        };
                        proptest::collection::vec(any::<T>(), target..=oversample).prop_filter_map(
                            "sorted/unique length bound",
                            move |mut items| {
                                items.sort_by(|a, b| K::keys_cmp(a, b));
                                if unique {
                                    items.dedup_by(|a, b| K::keys_cmp(a, b) == Ordering::Equal);
                                    items.truncate(hi);
                                }
                                (items.len() >= lo).then_some(items)
                            },
                        )
                    })
                    .boxed()
            },
        )
    }
}

impl<T, P> ArbitraryRule<Vec<T>> for NoneOf<P>
where
    T: StableModel + Arbitrary + fmt::Debug + 'static,
    T::Strategy: 'static,
    P: ItemPredicate<T>,
{
    type Strategy = BoxedStrategy<Vec<T>>;

    fn arbitrary_strategy() -> Self::Strategy {
        Self::strategy_with_profile(SizeProfile::FULL_BOUNDARY)
    }

    fn strategy_with_profile(profile: SizeProfile) -> BoxedStrategy<Vec<T>> {
        let (lo, hi) = effective_len_range(
            0,
            usize::MAX,
            profile,
            DEFAULT_COLL_LEN_CAP,
            EXACT_COLL_LEN_CAP,
        );
        edge_biased_usize(lo, hi)
            .prop_flat_map(|n| proptest::collection::vec(any::<T>(), n))
            .prop_map(|mut items| {
                items.retain(|item| !P::matches(item));
                items
            })
            .boxed()
    }
}

impl<T, P> ArbitraryRule<Vec<T>> for AnyOf<P>
where
    T: StableModel + Arbitrary + fmt::Debug + 'static,
    T::Strategy: 'static,
    P: ArbitraryPredicate<T>,
{
    type Strategy = BoxedStrategy<Vec<T>>;

    fn arbitrary_strategy() -> Self::Strategy {
        Self::strategy_with_profile(SizeProfile::FULL_BOUNDARY)
    }

    fn strategy_with_profile(profile: SizeProfile) -> BoxedStrategy<Vec<T>> {
        let witness = P::matching_strategy();
        let (lo, hi) = effective_len_range(
            1,
            usize::MAX,
            profile,
            DEFAULT_COLL_LEN_CAP,
            EXACT_COLL_LEN_CAP,
        );
        edge_biased_usize(lo, hi)
            .prop_flat_map(move |n| {
                let prefix_len = n.checked_sub(1).expect("AnyOf length >= 1");
                (
                    proptest::collection::vec(any::<T>(), prefix_len),
                    witness.clone(),
                    0..n,
                )
                    .prop_map(|(mut items, matched, pos)| {
                        items.insert(pos, matched);
                        items
                    })
            })
            .boxed()
    }
}

impl<K, V, const MIN: usize, const MAX: usize> ArbitraryRule<BTreeMap<K, V>>
    for LenEntries<MIN, MAX>
where
    K: VerifiedBTreeKey + Arbitrary + fmt::Debug + 'static,
    K::Strategy: 'static,
    V: StableModel + Arbitrary + fmt::Debug + 'static,
    V::Strategy: 'static,
{
    type Strategy = BoxedStrategy<BTreeMap<K, V>>;

    fn arbitrary_strategy() -> Self::Strategy {
        Self::strategy_with_profile(SizeProfile::FULL_BOUNDARY)
    }

    fn strategy_with_profile(profile: SizeProfile) -> BoxedStrategy<BTreeMap<K, V>> {
        let (lo, hi) =
            effective_len_range(MIN, MAX, profile, DEFAULT_COLL_LEN_CAP, EXACT_COLL_LEN_CAP);
        proptest::collection::btree_map(any::<K>(), any::<V>(), lo..=hi).boxed()
    }
}

impl<K, V, R> ArbitraryRule<BTreeMap<K, V>> for AllKeys<R>
where
    K: VerifiedBTreeKey + fmt::Debug + 'static,
    V: StableModel + Arbitrary + fmt::Debug + 'static,
    V::Strategy: 'static,
    R: PureFilter<K> + ArbitraryRule<K> + 'static,
{
    type Strategy = BoxedStrategy<BTreeMap<K, V>>;

    fn arbitrary_strategy() -> Self::Strategy {
        Self::strategy_with_profile(SizeProfile::FULL_BOUNDARY)
    }

    fn strategy_with_profile(profile: SizeProfile) -> BoxedStrategy<BTreeMap<K, V>> {
        let (lo, hi) = effective_len_range(
            0,
            usize::MAX,
            profile,
            DEFAULT_COLL_LEN_CAP,
            EXACT_COLL_LEN_CAP,
        );
        proptest::collection::btree_map(R::strategy_with_profile(profile), any::<V>(), lo..=hi)
            .boxed()
    }
}

impl<K, V, R> ArbitraryRule<BTreeMap<K, V>> for AllValues<R>
where
    K: VerifiedBTreeKey + Arbitrary + fmt::Debug + 'static,
    K::Strategy: 'static,
    V: StableModel + fmt::Debug + 'static,
    R: ArbitraryRule<V> + 'static,
{
    type Strategy = BoxedStrategy<BTreeMap<K, V>>;

    fn arbitrary_strategy() -> Self::Strategy {
        Self::strategy_with_profile(SizeProfile::FULL_BOUNDARY)
    }

    fn strategy_with_profile(profile: SizeProfile) -> BoxedStrategy<BTreeMap<K, V>> {
        let (lo, hi) = effective_len_range(
            0,
            usize::MAX,
            profile,
            DEFAULT_COLL_LEN_CAP,
            EXACT_COLL_LEN_CAP,
        );
        proptest::collection::btree_map(any::<K>(), R::strategy_with_profile(profile), lo..=hi)
            .boxed()
    }
}

impl<const MIN: usize, const MAX: usize, K, V, KR, VR> ArbitraryRule<BTreeMap<K, V>>
    for AllMap<(LenEntries<MIN, MAX>, AllKeys<KR>, AllValues<VR>)>
where
    K: VerifiedBTreeKey + fmt::Debug + 'static,
    V: StableModel + fmt::Debug + 'static,
    KR: PureFilter<K> + ArbitraryRule<K> + 'static,
    VR: ArbitraryRule<V> + 'static,
{
    type Strategy = BoxedStrategy<BTreeMap<K, V>>;

    fn arbitrary_strategy() -> Self::Strategy {
        Self::strategy_with_profile(SizeProfile::FULL_BOUNDARY)
    }

    fn strategy_with_profile(profile: SizeProfile) -> BoxedStrategy<BTreeMap<K, V>> {
        let (lo, hi) =
            effective_len_range(MIN, MAX, profile, DEFAULT_COLL_LEN_CAP, EXACT_COLL_LEN_CAP);
        proptest::collection::btree_map(
            KR::strategy_with_profile(profile),
            VR::strategy_with_profile(profile),
            lo..=hi,
        )
        .boxed()
    }
}

impl<const MIN: usize, const MAX: usize, K, V, KR> ArbitraryRule<BTreeMap<K, V>>
    for AllMap<(LenEntries<MIN, MAX>, AllKeys<KR>)>
where
    K: VerifiedBTreeKey + fmt::Debug + 'static,
    V: StableModel + Arbitrary + fmt::Debug + 'static,
    V::Strategy: 'static,
    KR: PureFilter<K> + ArbitraryRule<K> + 'static,
{
    type Strategy = BoxedStrategy<BTreeMap<K, V>>;

    fn arbitrary_strategy() -> Self::Strategy {
        Self::strategy_with_profile(SizeProfile::FULL_BOUNDARY)
    }

    fn strategy_with_profile(profile: SizeProfile) -> BoxedStrategy<BTreeMap<K, V>> {
        let (lo, hi) =
            effective_len_range(MIN, MAX, profile, DEFAULT_COLL_LEN_CAP, EXACT_COLL_LEN_CAP);
        proptest::collection::btree_map(KR::strategy_with_profile(profile), any::<V>(), lo..=hi)
            .boxed()
    }
}

impl<const MIN: usize, const MAX: usize, K, V, VR> ArbitraryRule<BTreeMap<K, V>>
    for AllMap<(LenEntries<MIN, MAX>, AllValues<VR>)>
where
    K: VerifiedBTreeKey + Arbitrary + fmt::Debug + 'static,
    K::Strategy: 'static,
    V: StableModel + fmt::Debug + 'static,
    VR: ArbitraryRule<V> + 'static,
{
    type Strategy = BoxedStrategy<BTreeMap<K, V>>;

    fn arbitrary_strategy() -> Self::Strategy {
        Self::strategy_with_profile(SizeProfile::FULL_BOUNDARY)
    }

    fn strategy_with_profile(profile: SizeProfile) -> BoxedStrategy<BTreeMap<K, V>> {
        let (lo, hi) =
            effective_len_range(MIN, MAX, profile, DEFAULT_COLL_LEN_CAP, EXACT_COLL_LEN_CAP);
        proptest::collection::btree_map(any::<K>(), VR::strategy_with_profile(profile), lo..=hi)
            .boxed()
    }
}

impl<K, V, KR, VR> ArbitraryRule<BTreeMap<K, V>> for AllMap<(AllKeys<KR>, AllValues<VR>)>
where
    K: VerifiedBTreeKey + fmt::Debug + 'static,
    V: StableModel + fmt::Debug + 'static,
    KR: PureFilter<K> + ArbitraryRule<K> + 'static,
    VR: ArbitraryRule<V> + 'static,
{
    type Strategy = BoxedStrategy<BTreeMap<K, V>>;

    fn arbitrary_strategy() -> Self::Strategy {
        Self::strategy_with_profile(SizeProfile::FULL_BOUNDARY)
    }

    fn strategy_with_profile(profile: SizeProfile) -> BoxedStrategy<BTreeMap<K, V>> {
        let (lo, hi) = effective_len_range(
            0,
            usize::MAX,
            profile,
            DEFAULT_COLL_LEN_CAP,
            EXACT_COLL_LEN_CAP,
        );
        proptest::collection::btree_map(
            KR::strategy_with_profile(profile),
            VR::strategy_with_profile(profile),
            lo..=hi,
        )
        .boxed()
    }
}

// ─── Layer 1 Duration & Net Generators ──────────────────────────────────────

fn edge_biased_duration(min_nanos: u128, max_nanos: u128) -> BoxedStrategy<Duration> {
    let _hi_valid = checked_duration_from_nanos(max_nanos)
        .expect("Duration max bound exceeds DURATION_MAX_NANOS");
    let lo = i128::try_from(min_nanos).expect("DURATION_MAX_NANOS fits in i128");
    let hi = i128::try_from(max_nanos).expect("DURATION_MAX_NANOS fits in i128");
    edge_biased_i128(lo, hi)
        .prop_map(|nanos| {
            let u = u128::try_from(nanos).expect("clamped duration nanos is non-negative");
            checked_duration_from_nanos(u).expect("clamped duration nanos <= DURATION_MAX_NANOS")
        })
        .boxed()
}

impl<const MIN_NANOS: u128> ArbitraryRule<Duration> for DurationAtLeast<MIN_NANOS> {
    type Strategy = BoxedStrategy<Duration>;

    fn arbitrary_strategy() -> Self::Strategy {
        edge_biased_duration(MIN_NANOS, DURATION_MAX_NANOS)
    }

    fn schema_hint() -> Option<Schema> {
        Some(Self::schema())
    }

    fn strategy_from_fused_schema(
        schema: &Schema,
        _profile: SizeProfile,
    ) -> Option<BoxedStrategy<Duration>> {
        strategy_from_duration_schema(schema)
    }
}

impl<const MAX_NANOS: u128> ArbitraryRule<Duration> for DurationAtMost<MAX_NANOS> {
    type Strategy = BoxedStrategy<Duration>;

    fn arbitrary_strategy() -> Self::Strategy {
        edge_biased_duration(0, MAX_NANOS)
    }

    fn schema_hint() -> Option<Schema> {
        Some(Self::schema())
    }

    fn strategy_from_fused_schema(
        schema: &Schema,
        _profile: SizeProfile,
    ) -> Option<BoxedStrategy<Duration>> {
        strategy_from_duration_schema(schema)
    }
}

impl<const MIN_NANOS: u128, const MAX_NANOS: u128> ArbitraryRule<Duration>
    for DurationInRange<MIN_NANOS, MAX_NANOS>
{
    type Strategy = BoxedStrategy<Duration>;

    fn arbitrary_strategy() -> Self::Strategy {
        edge_biased_duration(MIN_NANOS, MAX_NANOS)
    }

    fn schema_hint() -> Option<Schema> {
        Some(Self::schema())
    }

    fn strategy_from_fused_schema(
        schema: &Schema,
        _profile: SizeProfile,
    ) -> Option<BoxedStrategy<Duration>> {
        strategy_from_duration_schema(schema)
    }
}

impl ArbitraryRule<IpAddr> for NonLoopback {
    type Strategy = BoxedStrategy<IpAddr>;

    fn arbitrary_strategy() -> Self::Strategy {
        let v4 = (
            prop_oneof![0_u8..=126_u8, 128_u8..=255_u8],
            any::<[u8; 3]>(),
        )
            .prop_map(|(a, [b, c, d])| IpAddr::V4(Ipv4Addr::new(a, b, c, d)));
        let v6 = any::<[u8; 16]>()
            .prop_map(|bytes| IpAddr::V6(Ipv6Addr::from(bytes)))
            .prop_filter("non-loopback IPv6", |ip| !ip.is_loopback());
        let edges = proptest::sample::select(vec![
            IpAddr::V4(Ipv4Addr::UNSPECIFIED),
            IpAddr::V4(Ipv4Addr::new(126, 255, 255, 255)),
            IpAddr::V4(Ipv4Addr::new(128, 0, 0, 0)),
            IpAddr::V4(Ipv4Addr::BROADCAST),
            IpAddr::V6(Ipv6Addr::UNSPECIFIED),
            IpAddr::V6(Ipv6Addr::new(0, 0, 0, 0, 0, 0, 0, 2)),
        ]);
        prop_oneof![1 => edges, 2 => v4, 2 => v6].boxed()
    }
}

impl ArbitraryRule<IpAddr> for NonUnspecified {
    type Strategy = BoxedStrategy<IpAddr>;

    fn arbitrary_strategy() -> Self::Strategy {
        let v4 = any::<[u8; 4]>()
            .prop_map(|bytes| IpAddr::V4(Ipv4Addr::from(bytes)))
            .prop_filter("non-unspecified IPv4", |ip| !ip.is_unspecified());
        let v6 = any::<[u8; 16]>()
            .prop_map(|bytes| IpAddr::V6(Ipv6Addr::from(bytes)))
            .prop_filter("non-unspecified IPv6", |ip| !ip.is_unspecified());
        let edges = proptest::sample::select(vec![
            IpAddr::V4(Ipv4Addr::new(0, 0, 0, 1)),
            IpAddr::V4(Ipv4Addr::LOCALHOST),
            IpAddr::V4(Ipv4Addr::BROADCAST),
            IpAddr::V6(Ipv6Addr::LOCALHOST),
        ]);
        prop_oneof![1 => edges, 2 => v4, 2 => v6].boxed()
    }
}

impl ArbitraryRule<IpAddr> for NonMulticast {
    type Strategy = BoxedStrategy<IpAddr>;

    fn arbitrary_strategy() -> Self::Strategy {
        let v4 = (
            prop_oneof![0_u8..=223_u8, 240_u8..=255_u8],
            any::<[u8; 3]>(),
        )
            .prop_map(|(a, [b, c, d])| IpAddr::V4(Ipv4Addr::new(a, b, c, d)));
        let v6 = (0_u8..=254_u8, any::<[u8; 15]>()).prop_map(|(first, rest)| {
            let mut bytes = [0_u8; 16];
            bytes[0] = first;
            bytes[1..].copy_from_slice(&rest);
            IpAddr::V6(Ipv6Addr::from(bytes))
        });
        let edges = proptest::sample::select(vec![
            IpAddr::V4(Ipv4Addr::new(223, 255, 255, 255)),
            IpAddr::V4(Ipv4Addr::new(240, 0, 0, 0)),
            IpAddr::V6(Ipv6Addr::LOCALHOST),
            IpAddr::V6(Ipv6Addr::new(
                0xfeff, 0xffff, 0xffff, 0xffff, 0xffff, 0xffff, 0xffff, 0xffff,
            )),
        ]);
        prop_oneof![1 => edges, 2 => v4, 2 => v6].boxed()
    }
}

impl<R> ArbitraryRule<SocketAddr> for HostPort<R>
where
    R: PureFilter<IpAddr> + ArbitraryRule<IpAddr> + 'static,
{
    type Strategy = BoxedStrategy<SocketAddr>;

    fn arbitrary_strategy() -> Self::Strategy {
        Self::strategy_with_profile(SizeProfile::FULL_BOUNDARY)
    }

    fn strategy_with_profile(profile: SizeProfile) -> BoxedStrategy<SocketAddr> {
        let port_edges = proptest::sample::select(vec![0_u16, 1, 80, 443, 8080, u16::MAX]);
        let port = prop_oneof![1 => port_edges, 3 => any::<u16>()];
        (R::strategy_with_profile(profile), port)
            .prop_map(|(ip, p)| SocketAddr::new(ip, p))
            .boxed()
    }
}

// ─── Layer 1 Composition Operators (`PureFilter`-Gated Conjunctions) ────────

fn intersect_hints(first: Option<Schema>, rest: &[Option<Schema>]) -> Option<Schema> {
    let mut acc = first?;
    for hint in rest {
        acc = Schema::intersect(acc, hint.clone()?);
    }
    Some(acc)
}

fn intersect_available_hints(hints: &[Option<Schema>]) -> Option<Schema> {
    let mut acc: Option<Schema> = None;
    for hint in hints.iter().flatten() {
        acc = Some(acc.map_or_else(
            || hint.clone(),
            |prev| Schema::intersect(prev, hint.clone()),
        ));
    }
    acc
}

fn refine_ok<T: StableModel, R: Rule<T>>(raw: T) -> Option<T> {
    R::refine(raw).ok()
}

fn filter_by_rule<T, R>(strat: BoxedStrategy<T>) -> BoxedStrategy<T>
where
    T: StableModel + fmt::Debug + 'static,
    R: Rule<T>,
{
    let check: fn(T) -> Option<T> = refine_ok::<T, R>;
    strat
        .prop_filter_map("conjunction rejected by operand", check)
        .boxed()
}

fn union_hints(first: Option<Schema>, rest: &[Option<Schema>]) -> Option<Schema> {
    let mut acc = first?;
    for hint in rest {
        acc = Schema::union_pair(acc, hint.clone()?);
    }
    Some(acc)
}

fn resolve_fused_schema(hint: Option<Schema>, empty_msg: &str) -> Option<Schema> {
    let fused = hint?;
    assert!(!fused.is_empty(), "{empty_msg}");
    Some(fused)
}

impl<T, E, A, B> ArbitraryRule<T> for And<A, B>
where
    T: StableModel + fmt::Debug + 'static,
    E: Model,
    A: PureFilter<T, Error = E> + ArbitraryRule<T> + PipelineCompatible<T, B> + 'static,
    B: PureFilter<T, Error = E> + ArbitraryRule<T> + 'static,
{
    type Strategy = BoxedStrategy<T>;

    fn arbitrary_strategy() -> Self::Strategy {
        Self::strategy_with_profile(SizeProfile::FULL_BOUNDARY)
    }

    fn strategy_with_profile(profile: SizeProfile) -> BoxedStrategy<T> {
        resolve_fused_schema(
            Self::schema_hint(),
            "uninhabited And conjunction: empty schema intersection",
        )
        .and_then(|fused| Self::strategy_from_fused_schema(&fused, profile))
        .or_else(|| {
            A::schema_hint()
                .and_then(|sa| B::strategy_constrained_by_schema(&sa, profile))
                .map(|strat| {
                    strat
                        .prop_filter_map("And conjunction rejected by left-hand rule", |raw| {
                            A::refine(raw).ok()
                        })
                        .boxed()
                })
        })
        .or_else(|| {
            B::schema_hint()
                .and_then(|sb| A::strategy_constrained_by_schema(&sb, profile))
                .map(|strat| {
                    strat
                        .prop_filter_map("And conjunction rejected by right-hand rule", |raw| {
                            B::refine(raw).ok()
                        })
                        .boxed()
                })
        })
        .unwrap_or_else(|| {
            A::strategy_with_profile(profile)
                .prop_filter_map("And conjunction rejected by right-hand rule", |raw| {
                    B::refine(raw).ok()
                })
                .boxed()
        })
    }

    fn schema_hint() -> Option<Schema> {
        intersect_hints(A::schema_hint(), &[B::schema_hint()])
    }

    fn strategy_from_fused_schema(
        schema: &Schema,
        profile: SizeProfile,
    ) -> Option<BoxedStrategy<T>> {
        B::strategy_from_fused_schema(schema, profile)
            .or_else(|| A::strategy_from_fused_schema(schema, profile))
    }
}

impl<T, E, R, L> ArbitraryRule<T> for LiftErr<R, L, E>
where
    T: StableModel + fmt::Debug + 'static,
    E: Model,
    R: ArbitraryRule<T> + 'static,
    L: ErrorLift<R::Error, E>,
{
    type Strategy = BoxedStrategy<T>;

    fn arbitrary_strategy() -> Self::Strategy {
        Self::strategy_with_profile(SizeProfile::FULL_BOUNDARY)
    }

    fn strategy_with_profile(profile: SizeProfile) -> BoxedStrategy<T> {
        R::strategy_with_profile(profile)
    }

    fn schema_hint() -> Option<Schema> {
        R::schema_hint()
    }

    fn strategy_from_fused_schema(
        schema: &Schema,
        profile: SizeProfile,
    ) -> Option<BoxedStrategy<T>> {
        R::strategy_from_fused_schema(schema, profile)
    }
}

impl<T, E, A, LA, B, LB> ArbitraryRule<T> for AndLift<A, LA, B, LB, E>
where
    T: StableModel + fmt::Debug + 'static,
    E: Model,
    A: ArbitraryRule<T> + PipelineCompatible<T, B> + 'static,
    LA: ErrorLift<A::Error, E>,
    B: PureFilter<T> + ArbitraryRule<T> + 'static,
    LB: ErrorLift<B::Error, E>,
{
    type Strategy = BoxedStrategy<T>;

    fn arbitrary_strategy() -> Self::Strategy {
        Self::strategy_with_profile(SizeProfile::FULL_BOUNDARY)
    }

    fn strategy_with_profile(profile: SizeProfile) -> BoxedStrategy<T> {
        resolve_fused_schema(
            Self::schema_hint(),
            "uninhabited AndLift conjunction: empty schema intersection",
        )
        .and_then(|fused| Self::strategy_from_fused_schema(&fused, profile))
        .or_else(|| {
            intersect_available_hints(&[A::schema_hint(), B::schema_hint()])
                .and_then(|schema| {
                    B::strategy_constrained_by_schema(&schema, profile)
                        .or_else(|| A::strategy_constrained_by_schema(&schema, profile))
                })
                .map(filter_by_rule::<T, Self>)
        })
        .unwrap_or_else(|| {
            A::strategy_with_profile(profile)
                .prop_filter_map("AndLift conjunction rejected by right-hand rule", |raw| {
                    B::refine(raw).ok()
                })
                .boxed()
        })
    }

    fn schema_hint() -> Option<Schema> {
        intersect_hints(A::schema_hint(), &[B::schema_hint()])
    }

    fn strategy_from_fused_schema(
        schema: &Schema,
        profile: SizeProfile,
    ) -> Option<BoxedStrategy<T>> {
        B::strategy_from_fused_schema(schema, profile)
            .or_else(|| A::strategy_from_fused_schema(schema, profile))
    }
}

impl<T, E, A, B> ArbitraryRule<T> for Or<A, B>
where
    T: StableModel + VerifiedClone + fmt::Debug + 'static,
    E: Model,
    A: ArbitraryRule<T, Error = E> + OrCompatible<T, B> + 'static,
    B: ArbitraryRule<T, Error = E> + 'static,
{
    type Strategy = BoxedStrategy<T>;

    fn arbitrary_strategy() -> Self::Strategy {
        Self::strategy_with_profile(SizeProfile::FULL_BOUNDARY)
    }

    fn strategy_with_profile(profile: SizeProfile) -> BoxedStrategy<T> {
        prop_oneof![
            A::strategy_with_profile(profile),
            B::strategy_with_profile(profile),
        ]
        .boxed()
    }

    fn schema_hint() -> Option<Schema> {
        union_hints(A::schema_hint(), &[B::schema_hint()])
    }

    fn strategy_from_fused_schema(
        schema: &Schema,
        profile: SizeProfile,
    ) -> Option<BoxedStrategy<T>> {
        A::strategy_from_fused_schema(schema, profile)
            .or_else(|| B::strategy_from_fused_schema(schema, profile))
    }
}

impl<T, R, M> ArbitraryRule<T> for MapErr<R, M>
where
    T: StableModel + fmt::Debug + 'static,
    R: ArbitraryRule<T> + 'static,
    M: VerifiedErrorMapper<T, R>,
{
    type Strategy = BoxedStrategy<T>;

    fn arbitrary_strategy() -> Self::Strategy {
        Self::strategy_with_profile(SizeProfile::FULL_BOUNDARY)
    }

    fn strategy_with_profile(profile: SizeProfile) -> BoxedStrategy<T> {
        R::strategy_with_profile(profile)
    }

    fn schema_hint() -> Option<Schema> {
        R::schema_hint()
    }

    fn strategy_from_fused_schema(
        schema: &Schema,
        profile: SizeProfile,
    ) -> Option<BoxedStrategy<T>> {
        R::strategy_from_fused_schema(schema, profile)
    }
}

fn first_some_strategy<T, I: IntoIterator<Item = Option<BoxedStrategy<T>>>>(
    candidates: I,
) -> Option<BoxedStrategy<T>> {
    candidates.into_iter().find_map(core::convert::identity)
}

macro_rules! impl_all_arbitrary {
    (
        first: $First:ident;
        rest: [$($Rest:ident),+];
        compat: [$(($CL:ty, $CR:ident)),+ $(,)?];
    ) => {
        impl<T, E, $First, $($Rest),+> ArbitraryRule<T> for All<($First, $($Rest,)+)>
        where
            T: StableModel + fmt::Debug + 'static,
            E: Model,
            $First: PureFilter<T, Error = E> + ArbitraryRule<T> + 'static,
            $($Rest: PureFilter<T, Error = E> + ArbitraryRule<T> + 'static,)+
            $($CL: PipelineCompatible<T, $CR, Error = E>,)+
        {
            type Strategy = BoxedStrategy<T>;

            fn arbitrary_strategy() -> Self::Strategy {
                Self::strategy_with_profile(SizeProfile::FULL_BOUNDARY)
            }

            fn strategy_with_profile(profile: SizeProfile) -> BoxedStrategy<T> {
                resolve_fused_schema(
                    Self::schema_hint(),
                    "uninhabited All conjunction: empty schema intersection",
                )
                .and_then(|fused| Self::strategy_from_fused_schema(&fused, profile))
                .or_else(|| {
                    intersect_available_hints(&[
                        $First::schema_hint(),
                        $($Rest::schema_hint()),+
                    ])
                    .and_then(|schema| {
                        first_some_strategy([
                            $($Rest::strategy_constrained_by_schema(&schema, profile),)+
                            $First::strategy_constrained_by_schema(&schema, profile),
                        ])
                    })
                    .map(filter_by_rule::<T, Self>)
                })
                .unwrap_or_else(|| {
                    let mut strat = $First::strategy_with_profile(profile);
                    $(
                        strat = strat
                            .prop_filter_map("All conjunction rejected by operand", |raw| {
                                $Rest::refine(raw).ok()
                            })
                            .boxed();
                    )+
                    strat
                })
            }

            fn schema_hint() -> Option<Schema> {
                intersect_hints($First::schema_hint(), &[$($Rest::schema_hint()),+])
            }

            fn strategy_from_fused_schema(
                schema: &Schema,
                profile: SizeProfile,
            ) -> Option<BoxedStrategy<T>> {
                first_some_strategy([
                    $($Rest::strategy_from_fused_schema(schema, profile),)+
                    $First::strategy_from_fused_schema(schema, profile),
                ])
            }
        }
    };
}

impl_all_arbitrary!(
    first: R1;
    rest: [R2];
    compat: [(R1, R2)];
);
impl_all_arbitrary!(
    first: R1;
    rest: [R2, R3];
    compat: [(R1, R2), (All<(R1, R2)>, R3)];
);
impl_all_arbitrary!(
    first: R1;
    rest: [R2, R3, R4];
    compat: [(R1, R2), (All<(R1, R2)>, R3), (All<(R1, R2, R3)>, R4)];
);
impl_all_arbitrary!(
    first: R1;
    rest: [R2, R3, R4, R5];
    compat: [
        (R1, R2),
        (All<(R1, R2)>, R3),
        (All<(R1, R2, R3)>, R4),
        (All<(R1, R2, R3, R4)>, R5),
    ];
);
impl_all_arbitrary!(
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
impl_all_arbitrary!(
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
impl_all_arbitrary!(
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

macro_rules! impl_all_lift_arbitrary {
    (
        first: ($First:ident, $FirstLift:ident);
        rest: [$(($Rest:ident, $RestLift:ident)),+];
        base: ($B1:ident, $B2:ident);
        steps: [$(($CL:ty, $CR:ident)),* $(,)?];
    ) => {
        impl<T, E, $First, $FirstLift, $($Rest, $RestLift),+> ArbitraryRule<T>
            for AllLift<(($First, $FirstLift), $(($Rest, $RestLift),)+), E>
        where
            T: StableModel + fmt::Debug + 'static,
            E: Model,
            $First: PureFilter<T> + ArbitraryRule<T> + 'static,
            $FirstLift: ErrorLift<$First::Error, E>,
            $($Rest: PureFilter<T> + ArbitraryRule<T> + 'static, $RestLift: ErrorLift<$Rest::Error, E>,)+
            $B1: PipelineCompatible<T, $B2>,
            $($CL: PipelineCompatible<T, $CR, Error = E>,)*
        {
            type Strategy = BoxedStrategy<T>;

            fn arbitrary_strategy() -> Self::Strategy {
                Self::strategy_with_profile(SizeProfile::FULL_BOUNDARY)
            }

            fn strategy_with_profile(profile: SizeProfile) -> BoxedStrategy<T> {
                resolve_fused_schema(
                    Self::schema_hint(),
                    "uninhabited AllLift conjunction: empty schema intersection",
                )
                .and_then(|fused| Self::strategy_from_fused_schema(&fused, profile))
                .or_else(|| {
                    intersect_available_hints(&[
                        $First::schema_hint(),
                        $($Rest::schema_hint()),+
                    ])
                    .and_then(|schema| {
                        first_some_strategy([
                            $($Rest::strategy_constrained_by_schema(&schema, profile),)+
                            $First::strategy_constrained_by_schema(&schema, profile),
                        ])
                    })
                    .map(filter_by_rule::<T, Self>)
                })
                .unwrap_or_else(|| {
                    let mut strat = $First::strategy_with_profile(profile);
                    $(
                        strat = strat
                            .prop_filter_map("AllLift conjunction rejected by operand", |raw| {
                                $Rest::refine(raw).ok()
                            })
                            .boxed();
                    )+
                    strat
                })
            }

            fn schema_hint() -> Option<Schema> {
                intersect_hints($First::schema_hint(), &[$($Rest::schema_hint()),+])
            }

            fn strategy_from_fused_schema(
                schema: &Schema,
                profile: SizeProfile,
            ) -> Option<BoxedStrategy<T>> {
                first_some_strategy([
                    $($Rest::strategy_from_fused_schema(schema, profile),)+
                    $First::strategy_from_fused_schema(schema, profile),
                ])
            }
        }
    };
}

impl_all_lift_arbitrary!(
    first: (R1, L1);
    rest: [(R2, L2)];
    base: (R1, R2);
    steps: [];
);
impl_all_lift_arbitrary!(
    first: (R1, L1);
    rest: [(R2, L2), (R3, L3)];
    base: (R1, R2);
    steps: [(AllLift<((R1, L1), (R2, L2)), E>, R3)];
);
impl_all_lift_arbitrary!(
    first: (R1, L1);
    rest: [(R2, L2), (R3, L3), (R4, L4)];
    base: (R1, R2);
    steps: [
        (AllLift<((R1, L1), (R2, L2)), E>, R3),
        (AllLift<((R1, L1), (R2, L2), (R3, L3)), E>, R4),
    ];
);
impl_all_lift_arbitrary!(
    first: (R1, L1);
    rest: [(R2, L2), (R3, L3), (R4, L4), (R5, L5)];
    base: (R1, R2);
    steps: [
        (AllLift<((R1, L1), (R2, L2)), E>, R3),
        (AllLift<((R1, L1), (R2, L2), (R3, L3)), E>, R4),
        (AllLift<((R1, L1), (R2, L2), (R3, L3), (R4, L4)), E>, R5),
    ];
);
impl_all_lift_arbitrary!(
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
impl_all_lift_arbitrary!(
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
impl_all_lift_arbitrary!(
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

macro_rules! impl_any_arbitrary {
    ($count:literal; $First:ident, $($Rest:ident),+ $(,)?) => {
        impl<T, E, $First, $($Rest),+> ArbitraryRule<T> for Any<($First, $($Rest,)+)>
        where
            T: StableModel + VerifiedClone + fmt::Debug + 'static,
            E: Model,
            $First: ArbitraryRule<T, Error = E> + 'static,
            $($Rest: ArbitraryRule<T, Error = E> + 'static,)+
            Self: Rule<T, Error = [E; $count]>,
        {
            type Strategy = BoxedStrategy<T>;

            fn arbitrary_strategy() -> Self::Strategy {
                Self::strategy_with_profile(SizeProfile::FULL_BOUNDARY)
            }

            fn strategy_with_profile(profile: SizeProfile) -> BoxedStrategy<T> {
                Union::new(vec![
                    $First::strategy_with_profile(profile),
                    $($Rest::strategy_with_profile(profile),)+
                ])
                .boxed()
            }

            fn schema_hint() -> Option<Schema> {
                union_hints($First::schema_hint(), &[$($Rest::schema_hint()),+])
            }

            fn strategy_from_fused_schema(
                schema: &Schema,
                profile: SizeProfile,
            ) -> Option<BoxedStrategy<T>> {
                first_some_strategy([
                    $First::strategy_from_fused_schema(schema, profile),
                    $($Rest::strategy_from_fused_schema(schema, profile),)+
                ])
            }
        }
    };
}

impl_any_arbitrary!(2; R1, R2);
impl_any_arbitrary!(3; R1, R2, R3);
impl_any_arbitrary!(4; R1, R2, R3, R4);
impl_any_arbitrary!(5; R1, R2, R3, R4, R5);
impl_any_arbitrary!(6; R1, R2, R3, R4, R5, R6);
impl_any_arbitrary!(7; R1, R2, R3, R4, R5, R6, R7);
impl_any_arbitrary!(8; R1, R2, R3, R4, R5, R6, R7, R8);

// ─── Layer 2 `ClosedSet` & `TotalMap` Generators ────────────────────────────

/// Construct a strategy emitting valid members of a [`ClosedSet`] uniformly
/// across [`ClosedSet::members`] (`ARC-L4-01`, `VS-PRIM-06`).
///
/// # Panics
///
/// Panics loudly if a hand-written [`ClosedSet`] reports an empty member table.
pub fn arbitrary_closed_set<E: ClosedSet + fmt::Debug>() -> BoxedStrategy<E> {
    let count = core::num::NonZeroUsize::new(E::members().len())
        .expect("ClosedSet::members() must be non-empty")
        .get();
    (0..count)
        .prop_map(|idx| E::member_at(idx).expect("index in 0..members().len()").1)
        .boxed()
}

/// Construct a strategy emitting wire strings guaranteed to be rejected by
/// [`parse_closed_set`] for `E` (`ARC-L4-01`, `VS-PRIM-06`).
///
/// Combines a deterministic length-guaranteed near-miss derived from the
/// longest declared wire token with arbitrary non-member strings.
///
/// # Panics
///
/// Panics loudly if a hand-written [`ClosedSet`] reports an empty member table.
pub fn arbitrary_closed_set_invalid<E: ClosedSet>() -> BoxedStrategy<String> {
    let longest = E::members()
        .iter()
        .map(|&(wire, _)| wire)
        .max_by_key(|wire| wire.len())
        .expect("ClosedSet::members() must be non-empty");
    let guaranteed_invalid = format!("{longest}_invalid");
    let filtered = any::<String>().prop_filter("not a declared ClosedSet wire token", |raw| {
        parse_closed_set::<E>(raw).is_err()
    });
    prop_oneof![1 => Just(guaranteed_invalid), 3 => filtered].boxed()
}

/// Construct a [`TotalMap<K, V>`] strategy drawing each key's value from
/// `value_strategy` (`ARC-L4-01`, `VS-PRIM-06`).
///
/// Every generated map is built through [`TotalMap::try_new`].
///
/// # Panics
///
/// Panics loudly if `K::members()` is empty or inconsistent.
pub fn arbitrary_total_map<K, V, S>(value_strategy: S) -> BoxedStrategy<TotalMap<K, V>>
where
    K: ClosedSet + fmt::Debug,
    V: fmt::Debug + 'static,
    S: Strategy<Value = V> + 'static,
{
    let count = core::num::NonZeroUsize::new(K::members().len())
        .expect("ClosedSet::members() must be non-empty")
        .get();
    proptest::collection::vec(value_strategy, count)
        .prop_map(|values| {
            let pairs = K::members().iter().map(|&(_, key)| key).zip(values);
            TotalMap::try_new(pairs)
                .expect("TotalMap strategy must supply one value per ClosedSet member")
        })
        .boxed()
}

impl<K, V> Arbitrary for TotalMap<K, V>
where
    K: ClosedSet + fmt::Debug,
    V: Arbitrary + fmt::Debug + 'static,
    V::Strategy: 'static,
{
    type Parameters = V::Parameters;
    type Strategy = BoxedStrategy<Self>;

    fn arbitrary_with(args: Self::Parameters) -> Self::Strategy {
        arbitrary_total_map(V::arbitrary_with(args))
    }
}

#[cfg(test)]
#[path = "proptest_tests.rs"]
mod tests;
