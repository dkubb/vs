//! Layer 4 quarantined `chrono::DateTime<chrono::Utc>` boundary rules (`ARC-L4-02`,
//! `ARC-MIG-01`, `VS-CORE-06`, `VS-PRIM-05`, `VS-SCH-01`, `VS-SCH-02`, `VS-TCB-01`).
//!
//! Provides UTC instant range rules, `2_000_000_000` ticks/sec schemas, serde
//! codecs, and constructive `proptest` generators behind the `chrono` feature.
//! Supports UTC instants (`chrono::DateTime<chrono::Utc>`) exclusively; convert
//! wall-clock zoned datetimes (`DateTime<FixedOffset>`, `DateTime<Local>`) to
//! UTC at the system boundary.
//!
//! Range bounds are encoded as whole-second Unix timestamps (`i64`, matching
//! `DateTime::<Utc>::timestamp()`) because Rust 2024 does not permit
//! `DateTime` const generics. Every rule enforces representable `chrono`
//! bounds (`DATETIME_MIN_SECS..=DATETIME_MAX_SECS`) and `MIN_SECS <= MAX_SECS`
//! at compile time via sealed [`Gate`] assertions (`E0080`), and compares full
//! sub-second AND leap-second instants (`nanos in 0..2_000_000_000`) through
//! Layer 1's verified [`DateTimeTicksBound`] engine (`2_000_000_000` ticks/sec).
//!
//! ## Trust boundary (`VS-TCB-01`)
//!
//! - **Verified outside TCB:** Layer 1 [`DateTimeTicksBound`],
//!   [`whole_second_ticks`], and `lemma_timestamp_ticks_order_iso`, plus
//!   Layer 4 Verus-discharged [`VerifiedClone`], [`VerifiedEq`],
//!   [`VerifiedOrd`], [`SpecRule`], [`Rule`], [`PureFilter`], [`SchemaRule`]
//!   (including machine-checked `lemma_schema_exact`), and sealed [`Implies`]
//!   edges.
//! - **Quarantined Layer 4 TCB:** `chrono::DateTime<Utc>` external type
//!   specifications, uninterpreted `(timestamp, timestamp_subsec_nanos)`
//!   projections and thin 1-line accessors, sealed [`Gate::VALID`] const
//!   assertions, `serde` `DeserializeRule` plumbing, and `proptest`
//!   constructive strategies.
//! - **Single audited construction point:** zero `Refined::from_proven` calls
//!   exist in this module; `DeserializeRule` and `ArbitraryRule` converge on
//!   [`crate::Refined::try_new`].

use crate::algebra::schema::{IntScalarKind, Schema, SchemaRule, SchemaValue};
#[cfg(verus_only)]
use crate::algebra::schema::{SpecIntInterval, SpecScalarInterval, SpecSchema, SpecSchemaValue};
use crate::composition::And;
use crate::kernel::laws::{Implies, PureFilter, unwrap_proved_some};
use crate::kernel::sealed::{EdgeSealed, PureSealed};
use crate::kernel::traits::{
    Model, Rule, SpecRule, StableModel, VerifiedClone, VerifiedEq, VerifiedOrd,
};
use crate::primitive::pure_engines::{DateTimeTicksBound, whole_second_ticks};
#[cfg(verus_only)]
use crate::primitive::pure_engines::{
    MAX_SUBSEC_NANOS_EXCLUSIVE, lemma_timestamp_ticks_order_iso, spec_timestamp_ticks,
};
use crate::trusted_std::{Gate, force_gate, sealed::GateSealed};
use chrono::{DateTime, Utc};
use core::cmp::Ordering;
use core::error::Error;
use core::fmt::{self, Display, Formatter};
use vstd::prelude::*;

verus! {

/// Verus external trait specification for `chrono::Offset` (Layer 4 TCB).
#[cfg(verus_only)]
#[verifier::external_trait_specification]
pub trait ExOffset: Sized + Clone + core::fmt::Debug {
    type ExternalTraitSpecificationFor: chrono::Offset;
}

/// Verus external trait specification for `chrono::TimeZone` (Layer 4 TCB).
#[cfg(verus_only)]
#[verifier::external_trait_specification]
pub trait ExTimeZone: Sized + Clone {
    type ExternalTraitSpecificationFor: chrono::TimeZone;

    type Offset: chrono::Offset;
}

/// Verus external type specification for `chrono::Utc` (Layer 4 TCB).
#[cfg(verus_only)]
#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExUtc(Utc);

/// Verus external type specification for `chrono::DateTime<Tz>` (Layer 4 TCB).
#[cfg(verus_only)]
#[verifier::external_type_specification]
#[verifier::external_body]
#[verifier::reject_recursive_types(Tz)]
pub struct ExDateTime<Tz: chrono::TimeZone>(DateTime<Tz>);

/// Minimum whole-second Unix timestamp representable by `chrono::DateTime<Utc>`
/// (`DateTime::<Utc>::MIN_UTC.timestamp() == -8_334_601_228_800`,
/// `-262143-01-01T00:00:00Z`).
pub const DATETIME_MIN_SECS: i64 = -8_334_601_228_800;

/// Maximum whole-second Unix timestamp representable by `chrono::DateTime<Utc>`
/// (`DateTime::<Utc>::MAX_UTC.timestamp() == 8_210_266_876_799`,
/// `+262142-12-31T23:59:59Z`).
pub const DATETIME_MAX_SECS: i64 = 8_210_266_876_799;

/// Uninterpreted whole-second Unix timestamp projection of a
/// `chrono::DateTime<Utc>` (`DateTime::timestamp()`, Layer 4 TCB).
pub uninterp spec fn spec_datetime_secs(dt: DateTime<Utc>) -> i64;

/// Uninterpreted sub-second nanosecond projection of a `chrono::DateTime<Utc>`
/// (`DateTime::timestamp_subsec_nanos()`, in `0..2_000_000_000` including leap
/// seconds `1_000_000_000..2_000_000_000`, Layer 4 TCB).
pub uninterp spec fn spec_datetime_subsec_nanos(dt: DateTime<Utc>) -> u32;

/// Exact monotonic `2_000_000_000` ticks/sec encoding of a
/// `chrono::DateTime<Utc>`, preserving sub-second and leap-second order
/// against whole-second bounds via Layer 1 `spec_timestamp_ticks`.
pub open spec fn spec_datetime_ticks(dt: DateTime<Utc>) -> int {
    spec_timestamp_ticks(spec_datetime_secs(dt) as int, spec_datetime_subsec_nanos(dt) as int)
}

/// Layer 4 TCB projection reading `dt.timestamp()` in
/// `DATETIME_MIN_SECS..=DATETIME_MAX_SECS`.
#[verifier::external_body]
#[inline]
const fn datetime_secs(dt: DateTime<Utc>) -> (secs: i64)
    ensures
        secs == spec_datetime_secs(dt),
        DATETIME_MIN_SECS <= secs && secs <= DATETIME_MAX_SECS,
{
    datetime_secs_impl(dt)
}

/// Layer 4 TCB projection reading `dt.timestamp_subsec_nanos()` in
/// `0..2_000_000_000`.
#[verifier::external_body]
#[inline]
const fn datetime_subsec_nanos(dt: DateTime<Utc>) -> (nanos: u32)
    ensures
        nanos == spec_datetime_subsec_nanos(dt),
        nanos < MAX_SUBSEC_NANOS_EXCLUSIVE,
{
    datetime_subsec_nanos_impl(dt)
}

impl Model for DateTime<Utc> {
    type M = int;

    open spec fn model(&self) -> int {
        spec_datetime_ticks(*self)
    }
}

impl StableModel for DateTime<Utc> {

}

impl VerifiedClone for DateTime<Utc> {
    #[inline]
    fn verified_clone(&self) -> (out: Self) {
        *self
    }
}

impl VerifiedEq for DateTime<Utc> {
    #[inline]
    fn verified_eq(&self, other: &Self) -> (eq: bool) {
        let s1 = datetime_secs(*self);
        let n1 = datetime_subsec_nanos(*self);
        let s2 = datetime_secs(*other);
        let n2 = datetime_subsec_nanos(*other);
        proof {
            lemma_timestamp_ticks_order_iso(s1 as int, n1 as int, s2 as int, n2 as int);
        }
        s1 == s2 && n1 == n2
    }
}

impl VerifiedOrd for DateTime<Utc> {
    open spec fn spec_lt(a: int, b: int) -> bool {
        a < b
    }

    proof fn lemma_ord_irreflexive(_a: int) {
    }

    proof fn lemma_ord_transitive(_a: int, _b: int, _c: int) {
    }

    proof fn lemma_ord_total(_a: int, _b: int) {
    }

    #[inline]
    fn verified_cmp(&self, other: &Self) -> (ord: Ordering) {
        let s1 = datetime_secs(*self);
        let n1 = datetime_subsec_nanos(*self);
        let s2 = datetime_secs(*other);
        let n2 = datetime_subsec_nanos(*other);
        proof {
            lemma_timestamp_ticks_order_iso(s1 as int, n1 as int, s2 as int, n2 as int);
        }
        if s1 < s2 {
            Ordering::Less
        } else if s1 > s2 {
            Ordering::Greater
        } else if n1 < n2 {
            Ordering::Less
        } else if n1 > n2 {
            Ordering::Greater
        } else {
            Ordering::Equal
        }
    }
}

impl SchemaValue for DateTime<Utc> {
    open spec fn to_schema_val(v: int) -> SpecSchemaValue {
        SpecSchemaValue::DateTime(v)
    }

    open spec fn spec_in_domain(v: int) -> bool {
        spec_timestamp_ticks(DATETIME_MIN_SECS as int, 0) <= v && v <= spec_timestamp_ticks(
            DATETIME_MAX_SECS as int,
            (MAX_SUBSEC_NANOS_EXCLUSIVE - 1) as int,
        )
    }
}

// ─── Sealed compile-time bound gates ─────────────────────────────────────────
/// Sealed compile-time gate enforcing
/// `DATETIME_MIN_SECS <= SECS <= DATETIME_MAX_SECS`.
pub struct DateTimeBoundGate<const SECS: i64>;

impl<const SECS: i64> GateSealed for DateTimeBoundGate<SECS> {

}

impl<const SECS: i64> Gate for DateTimeBoundGate<SECS> {
    #[verifier::external_body]
    const VALID: () = {
        assert!(
            DATETIME_MIN_SECS <= SECS && SECS <= DATETIME_MAX_SECS,
            "datetime bound out of chrono::DateTime<Utc> range",
        );
    };

    open spec fn gate_wf() -> bool {
        DATETIME_MIN_SECS <= SECS && SECS <= DATETIME_MAX_SECS
    }
}

/// Sealed compile-time gate enforcing
/// `DATETIME_MIN_SECS <= MIN_SECS <= MAX_SECS <= DATETIME_MAX_SECS`.
pub struct DateTimeRangeGate<const MIN_SECS: i64, const MAX_SECS: i64>;

impl<const MIN_SECS: i64, const MAX_SECS: i64> GateSealed for DateTimeRangeGate<
    MIN_SECS,
    MAX_SECS,
> {

}

impl<const MIN_SECS: i64, const MAX_SECS: i64> Gate for DateTimeRangeGate<MIN_SECS, MAX_SECS> {
    #[verifier::external_body]
    const VALID: () = {
        assert!(
            DATETIME_MIN_SECS <= MIN_SECS && MIN_SECS <= DATETIME_MAX_SECS,
            "DateTimeInRange: MIN_SECS out of chrono::DateTime<Utc> range",
        );
        assert!(
            DATETIME_MIN_SECS <= MAX_SECS && MAX_SECS <= DATETIME_MAX_SECS,
            "DateTimeInRange: MAX_SECS out of chrono::DateTime<Utc> range",
        );
        assert!(
            MIN_SECS <= MAX_SECS,
            "DateTimeInRange: MIN_SECS must be <= MAX_SECS",
        );
    };

    open spec fn gate_wf() -> bool {
        DATETIME_MIN_SECS <= MIN_SECS && MIN_SECS <= MAX_SECS && MAX_SECS <= DATETIME_MAX_SECS
    }
}

/// Sealed compile-time implication gate for widening
/// `DateTimeInRange<A, B>` to `DateTimeInRange<C, D>`.
pub struct DateTimeRangeNarrowGate<const A: i64, const B: i64, const C: i64, const D: i64>;

impl<const A: i64, const B: i64, const C: i64, const D: i64> GateSealed for DateTimeRangeNarrowGate<
    A,
    B,
    C,
    D,
> {

}

impl<const A: i64, const B: i64, const C: i64, const D: i64> Gate for DateTimeRangeNarrowGate<
    A,
    B,
    C,
    D,
> {
    #[verifier::external_body]
    const VALID: () = {
        assert!(
            DATETIME_MIN_SECS <= C && C <= A && B <= D && D <= DATETIME_MAX_SECS,
            "DateTimeInRange weakening requires DATETIME_MIN_SECS <= C <= A and B <= D <= DATETIME_MAX_SECS",
        );
    };

    open spec fn gate_wf() -> bool {
        DATETIME_MIN_SECS <= C && C <= A && B <= D && D <= DATETIME_MAX_SECS
    }
}

/// Sealed compile-time implication gate for widening a lower datetime bound
/// `A` to `C <= A`.
pub struct DateTimeLowerNarrowGate<const A: i64, const C: i64>;

impl<const A: i64, const C: i64> GateSealed for DateTimeLowerNarrowGate<A, C> {

}

impl<const A: i64, const C: i64> Gate for DateTimeLowerNarrowGate<A, C> {
    #[verifier::external_body]
    const VALID: () = {
        assert!(
            DATETIME_MIN_SECS <= C && C <= A && C <= DATETIME_MAX_SECS,
            "DateTimeAtLeast weakening requires DATETIME_MIN_SECS <= C <= A <= DATETIME_MAX_SECS",
        );
    };

    open spec fn gate_wf() -> bool {
        DATETIME_MIN_SECS <= C && C <= A && C <= DATETIME_MAX_SECS
    }
}

/// Sealed compile-time implication gate for widening an upper datetime bound
/// `B` to `D >= B`.
pub struct DateTimeUpperNarrowGate<const B: i64, const D: i64>;

impl<const B: i64, const D: i64> GateSealed for DateTimeUpperNarrowGate<B, D> {

}

impl<const B: i64, const D: i64> Gate for DateTimeUpperNarrowGate<B, D> {
    #[verifier::external_body]
    const VALID: () = {
        assert!(
            DATETIME_MIN_SECS <= D && B <= D && D <= DATETIME_MAX_SECS,
            "DateTimeAtMost weakening requires DATETIME_MIN_SECS <= B <= D <= DATETIME_MAX_SECS",
        );
    };

    open spec fn gate_wf() -> bool {
        DATETIME_MIN_SECS <= D && B <= D && D <= DATETIME_MAX_SECS
    }
}

// ─── Flat domain error ───────────────────────────────────────────────────────
/// Flat domain error for [`DateTime<Utc>`] rules (`VS-CORE-05`, `VS-PRIM-05`,
/// `ARC-L4-02`).
///
/// Models injectively as `int` (ticks at `2_000_000_000` ticks/sec), since
/// `OutOfRange` is the unique variant and `DateTime<Utc>::model` is injective.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
#[verifier::allow(autoderive_clone_without_spec)]
pub enum DateTimeError {
    /// Value is outside the admissible closed range. Returned by
    /// [`DateTimeAtLeast`], [`DateTimeAtMost`], and [`DateTimeInRange`].
    OutOfRange {
        /// Offending UTC datetime value.
        value: DateTime<Utc>,
    },
}

impl Model for DateTimeError {
    type M = int;

    open spec fn model(&self) -> int {
        match *self {
            Self::OutOfRange { value } => value.model(),
        }
    }
}

impl StableModel for DateTimeError {

}

impl VerifiedClone for DateTimeError {
    #[inline]
    fn verified_clone(&self) -> (out: Self) {
        *self
    }
}

impl VerifiedEq for DateTimeError {
    #[inline]
    fn verified_eq(&self, other: &Self) -> (eq: bool) {
        let Self::OutOfRange { value: lhs } = self;
        let Self::OutOfRange { value: rhs } = other;
        lhs.verified_eq(rhs)
    }
}

// ─── DateTimeAtLeast<MIN_SECS> ───────────────────────────────────────────────
/// Reject UTC datetimes strictly before `MIN_SECS` (whole seconds since the
/// Unix epoch, `DateTime::<Utc>::timestamp()`, sub-second `0`).
///
/// Preserves exact sub-second and leap-second ordering via Layer 1's
/// `2_000_000_000` ticks/sec [`DateTimeTicksBound`] engine: a leap second at
/// `(MIN_SECS - 1, 1_999_999_999)` is strictly before `(MIN_SECS, 0)` and is
/// rejected, while `(MIN_SECS, 0)` and any later instant are admitted.
///
/// `MIN_SECS` must lie within `DATETIME_MIN_SECS..=DATETIME_MAX_SECS`,
/// enforced at compile time via [`DateTimeBoundGate`].
///
/// # Examples
///
/// ```
/// use chrono::{DateTime, TimeZone as _, Utc};
/// use vs_core::{DateTimeAtLeast, DateTimeError, Refined};
///
/// // 2024-01-01 00:00:00 UTC = 1_704_067_200 seconds since epoch.
/// type Since2024 = DateTimeAtLeast<1_704_067_200>;
///
/// let ok = Utc.with_ymd_and_hms(2024, 5, 28, 12, 0, 0).unwrap();
/// let refined = Refined::<DateTime<Utc>, Since2024>::try_new(ok).unwrap();
/// assert_eq!(*refined.as_inner(), ok);
///
/// let bad = Utc.with_ymd_and_hms(2023, 12, 31, 23, 59, 59).unwrap();
/// assert_eq!(
///     Refined::<DateTime<Utc>, Since2024>::try_new(bad),
///     Err(DateTimeError::OutOfRange { value: bad }),
/// );
/// ```
///
/// An out-of-range `chrono` timestamp bound fails at compile time (`E0080`):
///
/// ```compile_fail,E0080
/// use chrono::{DateTime, Utc};
/// use vs_core::{DateTimeAtLeast, Refined};
///
/// let _ = Refined::<DateTime<Utc>, DateTimeAtLeast<{ i64::MAX }>>::try_new(DateTime::UNIX_EPOCH);
/// ```
pub struct DateTimeAtLeast<const MIN_SECS: i64>;

impl<const MIN_SECS: i64> SpecRule<DateTime<Utc>> for DateTimeAtLeast<MIN_SECS> {
    type Error = DateTimeError;

    open spec fn rule_wf() -> bool {
        DATETIME_MIN_SECS <= MIN_SECS && MIN_SECS <= DATETIME_MAX_SECS
    }

    open spec fn is_pure_filter() -> bool {
        true
    }

    open spec fn spec_admits(raw: int) -> bool {
        raw >= spec_timestamp_ticks(MIN_SECS as int, 0)
    }

    open spec fn spec_canon(raw: int) -> int {
        raw
    }

    open spec fn spec_carried(val: int) -> bool {
        val >= spec_timestamp_ticks(MIN_SECS as int, 0)
    }

    open spec fn spec_error(raw: int) -> int {
        raw
    }

    proof fn lemma_canon_carried(_raw: int) {
    }

    proof fn lemma_carried_admits(_val: int) {
    }

    proof fn lemma_carried_idempotent(_val: int) {
    }
}

impl<const MIN_SECS: i64> Rule<DateTime<Utc>> for DateTimeAtLeast<MIN_SECS> {
    #[inline]
    fn refine(raw: DateTime<Utc>) -> (res: Result<DateTime<Utc>, DateTimeError>) {
        force_gate::<DateTimeBoundGate<MIN_SECS>>();
        let secs = datetime_secs(raw);
        let nanos = datetime_subsec_nanos(raw);
        let bound = DateTimeTicksBound::at_least_secs(MIN_SECS);
        match bound.check_timestamp(secs, nanos) {
            Ok(()) => Ok(raw),
            Err(_) => Err(DateTimeError::OutOfRange { value: raw }),
        }
    }
}

impl<const MIN_SECS: i64> PureSealed<DateTime<Utc>> for DateTimeAtLeast<MIN_SECS> {

}

impl<const MIN_SECS: i64> PureFilter<DateTime<Utc>> for DateTimeAtLeast<MIN_SECS> {
    proof fn lemma_pure_filter(_x: int) {
    }
}

impl<const MIN_SECS: i64> SchemaRule<DateTime<Utc>> for DateTimeAtLeast<MIN_SECS> {
    open spec fn spec_schema() -> SpecSchema {
        SpecSchema::Interval(
            SpecScalarInterval::Int(
                SpecIntInterval {
                    kind: IntScalarKind::DateTime,
                    lo: Some(spec_timestamp_ticks(MIN_SECS as int, 0)),
                    hi: None,
                },
            ),
        )
    }

    #[inline]
    fn schema() -> (s: Schema) {
        force_gate::<DateTimeBoundGate<MIN_SECS>>();
        let lo = whole_second_ticks(MIN_SECS);
        unwrap_proved_some(Schema::try_interval(IntScalarKind::DateTime, Some(lo), None).ok())
    }

    proof fn lemma_schema_exact(_v: int) {
    }
}

// ─── DateTimeAtMost<MAX_SECS> ────────────────────────────────────────────────
/// Reject UTC datetimes strictly after `MAX_SECS` (whole seconds since the
/// Unix epoch, `DateTime::<Utc>::timestamp()`, sub-second `0`).
///
/// Preserves exact sub-second and leap-second ordering via Layer 1's
/// `2_000_000_000` ticks/sec [`DateTimeTicksBound`] engine: `(MAX_SECS, 0)`
/// and any earlier sub-second or leap-second instant (including
/// `(MAX_SECS - 1, 1_999_999_999)` when `MAX_SECS % 60 == 0`) are admitted,
/// while `(MAX_SECS, 1)` (one nanosecond past the whole-second bound) and leap
/// seconds within `MAX_SECS` are rejected.
///
/// `MAX_SECS` must lie within `DATETIME_MIN_SECS..=DATETIME_MAX_SECS`,
/// enforced at compile time via [`DateTimeBoundGate`].
///
/// # Examples
///
/// ```
/// use chrono::{DateTime, TimeZone as _, Utc};
/// use vs_core::{DateTimeAtMost, DateTimeError, Refined};
///
/// // 2030-01-01 00:00:00 UTC = 1_893_456_000 seconds since epoch.
/// type Until2030 = DateTimeAtMost<1_893_456_000>;
///
/// let exact = DateTime::from_timestamp(1_893_456_000, 0).unwrap();
/// assert!(Refined::<DateTime<Utc>, Until2030>::try_new(exact).is_ok());
///
/// // One nanosecond past the whole-second bound is rejected.
/// let one_ns_past = DateTime::from_timestamp(1_893_456_000, 1).unwrap();
/// assert_eq!(
///     Refined::<DateTime<Utc>, Until2030>::try_new(one_ns_past),
///     Err(DateTimeError::OutOfRange { value: one_ns_past }),
/// );
///
/// // Leap second immediately preceding the bound is admitted.
/// let leap_before = Utc
///     .with_ymd_and_hms(2029, 12, 31, 23, 59, 59)
///     .unwrap()
///     .checked_add_signed(chrono::TimeDelta::nanoseconds(0))
///     .unwrap();
/// assert!(Refined::<DateTime<Utc>, Until2030>::try_new(leap_before).is_ok());
/// ```
///
/// An out-of-range `chrono` timestamp bound fails at compile time (`E0080`):
///
/// ```compile_fail,E0080
/// use chrono::{DateTime, Utc};
/// use vs_core::{DateTimeAtMost, Refined};
///
/// let _ = Refined::<DateTime<Utc>, DateTimeAtMost<{ i64::MIN }>>::try_new(DateTime::UNIX_EPOCH);
/// ```
pub struct DateTimeAtMost<const MAX_SECS: i64>;

impl<const MAX_SECS: i64> SpecRule<DateTime<Utc>> for DateTimeAtMost<MAX_SECS> {
    type Error = DateTimeError;

    open spec fn rule_wf() -> bool {
        DATETIME_MIN_SECS <= MAX_SECS && MAX_SECS <= DATETIME_MAX_SECS
    }

    open spec fn is_pure_filter() -> bool {
        true
    }

    open spec fn spec_admits(raw: int) -> bool {
        raw <= spec_timestamp_ticks(MAX_SECS as int, 0)
    }

    open spec fn spec_canon(raw: int) -> int {
        raw
    }

    open spec fn spec_carried(val: int) -> bool {
        val <= spec_timestamp_ticks(MAX_SECS as int, 0)
    }

    open spec fn spec_error(raw: int) -> int {
        raw
    }

    proof fn lemma_canon_carried(_raw: int) {
    }

    proof fn lemma_carried_admits(_val: int) {
    }

    proof fn lemma_carried_idempotent(_val: int) {
    }
}

impl<const MAX_SECS: i64> Rule<DateTime<Utc>> for DateTimeAtMost<MAX_SECS> {
    #[inline]
    fn refine(raw: DateTime<Utc>) -> (res: Result<DateTime<Utc>, DateTimeError>) {
        force_gate::<DateTimeBoundGate<MAX_SECS>>();
        let secs = datetime_secs(raw);
        let nanos = datetime_subsec_nanos(raw);
        let bound = DateTimeTicksBound::at_most_secs(MAX_SECS);
        match bound.check_timestamp(secs, nanos) {
            Ok(()) => Ok(raw),
            Err(_) => Err(DateTimeError::OutOfRange { value: raw }),
        }
    }
}

impl<const MAX_SECS: i64> PureSealed<DateTime<Utc>> for DateTimeAtMost<MAX_SECS> {

}

impl<const MAX_SECS: i64> PureFilter<DateTime<Utc>> for DateTimeAtMost<MAX_SECS> {
    proof fn lemma_pure_filter(_x: int) {
    }
}

impl<const MAX_SECS: i64> SchemaRule<DateTime<Utc>> for DateTimeAtMost<MAX_SECS> {
    open spec fn spec_schema() -> SpecSchema {
        SpecSchema::Interval(
            SpecScalarInterval::Int(
                SpecIntInterval {
                    kind: IntScalarKind::DateTime,
                    lo: None,
                    hi: Some(spec_timestamp_ticks(MAX_SECS as int, 0)),
                },
            ),
        )
    }

    #[inline]
    fn schema() -> (s: Schema) {
        force_gate::<DateTimeBoundGate<MAX_SECS>>();
        let hi = whole_second_ticks(MAX_SECS);
        unwrap_proved_some(Schema::try_interval(IntScalarKind::DateTime, None, Some(hi)).ok())
    }

    proof fn lemma_schema_exact(_v: int) {
    }
}

// ─── DateTimeInRange<MIN_SECS, MAX_SECS> ─────────────────────────────────────
/// Closed whole-second UTC range `[MIN_SECS, MAX_SECS]` over
/// [`DateTime<Utc>`].
///
/// Delegates to `And<DateTimeAtLeast<MIN_SECS>, DateTimeAtMost<MAX_SECS>>`
/// after enforcing
/// `DATETIME_MIN_SECS <= MIN_SECS <= MAX_SECS <= DATETIME_MAX_SECS` at compile
/// time via [`DateTimeRangeGate`].
///
/// # Examples
///
/// ```
/// use chrono::{DateTime, TimeZone as _, Utc};
/// use vs_core::{DateTimeError, DateTimeInRange, Refined};
///
/// // 2024-01-01 00:00:00 UTC ..= 2030-01-01 00:00:00 UTC.
/// type ThisDecade = DateTimeInRange<1_704_067_200, 1_893_456_000>;
///
/// let mid = Utc.with_ymd_and_hms(2027, 1, 1, 0, 0, 0).unwrap();
/// let ok = Refined::<DateTime<Utc>, ThisDecade>::try_new(mid).unwrap();
/// assert_eq!(*ok.as_inner(), mid);
///
/// let bad = Utc.with_ymd_and_hms(2023, 12, 31, 23, 59, 59).unwrap();
/// assert_eq!(
///     Refined::<DateTime<Utc>, ThisDecade>::try_new(bad),
///     Err(DateTimeError::OutOfRange { value: bad }),
/// );
/// ```
///
/// Inverted bounds (`MIN_SECS > MAX_SECS`) fail at compile time (`E0080`):
///
/// ```compile_fail,E0080
/// use chrono::{DateTime, Utc};
/// use vs_core::{DateTimeInRange, Refined};
///
/// let _ = Refined::<DateTime<Utc>, DateTimeInRange<100, 50>>::try_new(DateTime::UNIX_EPOCH);
/// ```
///
/// Out-of-range bounds fail at compile time (`E0080`):
///
/// ```compile_fail,E0080
/// use chrono::{DateTime, Utc};
/// use vs_core::{DATETIME_MAX_SECS, DateTimeInRange, Refined};
///
/// const TOO_HIGH: i64 = DATETIME_MAX_SECS + 1;
/// let _ = Refined::<DateTime<Utc>, DateTimeInRange<0, TOO_HIGH>>::try_new(DateTime::UNIX_EPOCH);
/// ```
pub struct DateTimeInRange<const MIN_SECS: i64, const MAX_SECS: i64>;

impl<const MIN_SECS: i64, const MAX_SECS: i64> SpecRule<DateTime<Utc>> for DateTimeInRange<
    MIN_SECS,
    MAX_SECS,
> {
    type Error = DateTimeError;

    open spec fn rule_wf() -> bool {
        DATETIME_MIN_SECS <= MIN_SECS && MIN_SECS <= MAX_SECS && MAX_SECS <= DATETIME_MAX_SECS
    }

    open spec fn is_pure_filter() -> bool {
        true
    }

    open spec fn spec_admits(raw: int) -> bool {
        spec_timestamp_ticks(MIN_SECS as int, 0) <= raw && raw <= spec_timestamp_ticks(
            MAX_SECS as int,
            0,
        )
    }

    open spec fn spec_canon(raw: int) -> int {
        raw
    }

    open spec fn spec_carried(val: int) -> bool {
        spec_timestamp_ticks(MIN_SECS as int, 0) <= val && val <= spec_timestamp_ticks(
            MAX_SECS as int,
            0,
        )
    }

    open spec fn spec_error(raw: int) -> int {
        raw
    }

    proof fn lemma_canon_carried(_raw: int) {
    }

    proof fn lemma_carried_admits(_val: int) {
    }

    proof fn lemma_carried_idempotent(_val: int) {
    }
}

impl<const MIN_SECS: i64, const MAX_SECS: i64> Rule<DateTime<Utc>> for DateTimeInRange<
    MIN_SECS,
    MAX_SECS,
> {
    #[inline]
    fn refine(raw: DateTime<Utc>) -> (res: Result<DateTime<Utc>, DateTimeError>) {
        force_gate::<DateTimeRangeGate<MIN_SECS, MAX_SECS>>();
        <And<DateTimeAtLeast<MIN_SECS>, DateTimeAtMost<MAX_SECS>> as Rule<DateTime<Utc>>>::refine(
            raw,
        )
    }
}

impl<const MIN_SECS: i64, const MAX_SECS: i64> PureSealed<DateTime<Utc>> for DateTimeInRange<
    MIN_SECS,
    MAX_SECS,
> {

}

impl<const MIN_SECS: i64, const MAX_SECS: i64> PureFilter<DateTime<Utc>> for DateTimeInRange<
    MIN_SECS,
    MAX_SECS,
> {
    proof fn lemma_pure_filter(_x: int) {
    }
}

impl<const MIN_SECS: i64, const MAX_SECS: i64> SchemaRule<DateTime<Utc>> for DateTimeInRange<
    MIN_SECS,
    MAX_SECS,
> {
    open spec fn spec_schema() -> SpecSchema {
        SpecSchema::Interval(
            SpecScalarInterval::Int(
                SpecIntInterval {
                    kind: IntScalarKind::DateTime,
                    lo: Some(spec_timestamp_ticks(MIN_SECS as int, 0)),
                    hi: Some(spec_timestamp_ticks(MAX_SECS as int, 0)),
                },
            ),
        )
    }

    #[inline]
    fn schema() -> (s: Schema) {
        force_gate::<DateTimeRangeGate<MIN_SECS, MAX_SECS>>();
        let lo = whole_second_ticks(MIN_SECS);
        let hi = whole_second_ticks(MAX_SECS);
        unwrap_proved_some(Schema::try_interval(IntScalarKind::DateTime, Some(lo), Some(hi)).ok())
    }

    proof fn lemma_schema_exact(_v: int) {
    }
}

// ─── Sealed `Implies` edges for `DateTime` range rules ───────────────────────
impl<const A: i64, const B: i64, const C: i64, const D: i64> EdgeSealed<
    DateTime<Utc>,
    DateTimeInRange<C, D>,
> for DateTimeInRange<A, B> {

}

impl<const A: i64, const B: i64, const C: i64, const D: i64> Implies<
    DateTime<Utc>,
    DateTimeInRange<C, D>,
> for DateTimeInRange<A, B> {
    type EdgeGate = DateTimeRangeNarrowGate<A, B, C, D>;

    open spec fn edge_valid() -> bool {
        DATETIME_MIN_SECS <= C && C <= A && B <= D && D <= DATETIME_MAX_SECS
    }

    proof fn lemma_gate_implies_edge() {
    }

    proof fn lemma_implies_wf() {
    }

    proof fn lemma_implies_admits(_x: int) {
    }

    proof fn lemma_implies_carried(_x: int) {
    }
}

impl<const A: i64, const B: i64, const C: i64> EdgeSealed<
    DateTime<Utc>,
    DateTimeAtLeast<C>,
> for DateTimeInRange<A, B> {

}

impl<const A: i64, const B: i64, const C: i64> Implies<
    DateTime<Utc>,
    DateTimeAtLeast<C>,
> for DateTimeInRange<A, B> {
    type EdgeGate = DateTimeLowerNarrowGate<A, C>;

    open spec fn edge_valid() -> bool {
        DATETIME_MIN_SECS <= C && C <= A && C <= DATETIME_MAX_SECS
    }

    proof fn lemma_gate_implies_edge() {
    }

    proof fn lemma_implies_wf() {
    }

    proof fn lemma_implies_admits(_x: int) {
    }

    proof fn lemma_implies_carried(_x: int) {
    }
}

impl<const A: i64, const B: i64, const D: i64> EdgeSealed<
    DateTime<Utc>,
    DateTimeAtMost<D>,
> for DateTimeInRange<A, B> {

}

impl<const A: i64, const B: i64, const D: i64> Implies<
    DateTime<Utc>,
    DateTimeAtMost<D>,
> for DateTimeInRange<A, B> {
    type EdgeGate = DateTimeUpperNarrowGate<B, D>;

    open spec fn edge_valid() -> bool {
        DATETIME_MIN_SECS <= D && B <= D && D <= DATETIME_MAX_SECS
    }

    proof fn lemma_gate_implies_edge() {
    }

    proof fn lemma_implies_wf() {
    }

    proof fn lemma_implies_admits(_x: int) {
    }

    proof fn lemma_implies_carried(_x: int) {
    }
}

impl<const A: i64, const C: i64> EdgeSealed<DateTime<Utc>, DateTimeAtLeast<C>> for DateTimeAtLeast<
    A,
> {

}

impl<const A: i64, const C: i64> Implies<DateTime<Utc>, DateTimeAtLeast<C>> for DateTimeAtLeast<A> {
    type EdgeGate = DateTimeLowerNarrowGate<A, C>;

    open spec fn edge_valid() -> bool {
        DATETIME_MIN_SECS <= C && C <= A && C <= DATETIME_MAX_SECS
    }

    proof fn lemma_gate_implies_edge() {
    }

    proof fn lemma_implies_wf() {
    }

    proof fn lemma_implies_admits(_x: int) {
    }

    proof fn lemma_implies_carried(_x: int) {
    }
}

impl<const B: i64, const D: i64> EdgeSealed<DateTime<Utc>, DateTimeAtMost<D>> for DateTimeAtMost<
    B,
> {

}

impl<const B: i64, const D: i64> Implies<DateTime<Utc>, DateTimeAtMost<D>> for DateTimeAtMost<B> {
    type EdgeGate = DateTimeUpperNarrowGate<B, D>;

    open spec fn edge_valid() -> bool {
        DATETIME_MIN_SECS <= D && B <= D && D <= DATETIME_MAX_SECS
    }

    proof fn lemma_gate_implies_edge() {
    }

    proof fn lemma_implies_wf() {
    }

    proof fn lemma_implies_admits(_x: int) {
    }

    proof fn lemma_implies_carried(_x: int) {
    }
}

} // verus!
// ─── Outside-Verus compile-time consistency assertions & Layer 4 TCB helpers ─
const _: () = {
    assert!(
        DATETIME_MIN_SECS == DateTime::<Utc>::MIN_UTC.timestamp(),
        "DATETIME_MIN_SECS must match DateTime::<Utc>::MIN_UTC.timestamp()",
    );
    assert!(
        DATETIME_MAX_SECS == DateTime::<Utc>::MAX_UTC.timestamp(),
        "DATETIME_MAX_SECS must match DateTime::<Utc>::MAX_UTC.timestamp()",
    );
    assert!(
        DateTime::<Utc>::from_timestamp(DATETIME_MIN_SECS, 0).is_some(),
        "DATETIME_MIN_SECS must be representable in chrono::DateTime<Utc>",
    );
    assert!(
        DateTime::<Utc>::from_timestamp(DATETIME_MAX_SECS, 0).is_some(),
        "DATETIME_MAX_SECS must be representable in chrono::DateTime<Utc>",
    );
    assert!(
        DateTime::<Utc>::from_timestamp(DATETIME_MIN_SECS - 1, 0).is_none(),
        "DATETIME_MIN_SECS must be the exact lower whole-second bound",
    );
    assert!(
        DateTime::<Utc>::from_timestamp(DATETIME_MAX_SECS + 1, 0).is_none(),
        "DATETIME_MAX_SECS must be the exact upper whole-second bound",
    );
    assert!(
        DateTime::<Utc>::from_timestamp(DATETIME_MAX_SECS, 1_999_999_999).is_some(),
        "DATETIME_MAX_SECS leap-second supremum (1_999_999_999 ns) must be representable in chrono::DateTime<Utc>",
    );
    assert!(
        DateTime::<Utc>::from_timestamp(DATETIME_MAX_SECS, 2_000_000_000).is_none(),
        "DATETIME_MAX_SECS sub-second overflow (2_000_000_000 ns) must be unrepresentable in chrono::DateTime<Utc>",
    );
};

#[inline]
const fn datetime_secs_impl(dt: DateTime<Utc>) -> i64 {
    dt.timestamp()
}

#[inline]
const fn datetime_subsec_nanos_impl(dt: DateTime<Utc>) -> u32 {
    dt.timestamp_subsec_nanos()
}

impl Display for DateTimeError {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        let Self::OutOfRange { value } = *self;
        write!(f, "datetime {value} out of admissible range")
    }
}

impl Error for DateTimeError {}

// ─── Layer 4 `serde` `DeserializeRule` impls ─────────────────────────────────
#[cfg(feature = "chrono-serde")]
crate::deserialize_rule! {
    impl[const MIN_SECS: i64] DeserializeRule<DateTime<Utc>>
    for DateTimeAtLeast<MIN_SECS>
}

#[cfg(feature = "chrono-serde")]
crate::deserialize_rule! {
    impl[const MAX_SECS: i64] DeserializeRule<DateTime<Utc>>
    for DateTimeAtMost<MAX_SECS>
}

#[cfg(feature = "chrono-serde")]
crate::deserialize_rule! {
    impl[const MIN_SECS: i64, const MAX_SECS: i64] DeserializeRule<DateTime<Utc>>
    for DateTimeInRange<MIN_SECS, MAX_SECS>
}

// ─── Layer 4 `proptest` constructive `ArbitraryRule` impls ───────────────────
#[cfg(feature = "proptest")]
mod proptest_support {
    use super::{
        DATETIME_MAX_SECS, DATETIME_MIN_SECS, DateTimeAtLeast, DateTimeAtMost, DateTimeBoundGate,
        DateTimeInRange, DateTimeRangeGate,
    };
    use crate::algebra::schema::{
        DATETIME_TICKS_PER_SECOND, IntScalarKind, ScalarInterval, Schema, SchemaRule as _,
        SchemaView,
    };
    use crate::algebra::size_profile::SizeProfile;
    use crate::boundary::proptest::ArbitraryRule;
    use crate::trusted_std::force_gate;
    use alloc::vec;
    use alloc::vec::Vec;
    use chrono::{DateTime, Utc};
    use proptest::prop_oneof;
    use proptest::strategy::{BoxedStrategy, Just, Strategy as _, Union};

    pub(super) const fn max_nanos_for_sec(secs: i64) -> u32 {
        if secs.rem_euclid(60) == 59 {
            1_999_999_999
        } else {
            999_999_999
        }
    }

    const fn datetime_from_secs_nanos(secs: i64, nanos: u32) -> DateTime<Utc> {
        DateTime::<Utc>::from_timestamp(secs, nanos)
            .expect("datetime strategy coordinates must lie within chrono::DateTime<Utc> range")
    }

    pub(super) fn edge_datetimes_for_secs(lo_secs: i64, hi_secs: i64) -> Vec<DateTime<Utc>> {
        let mut edges = vec![
            datetime_from_secs_nanos(lo_secs, 0),
            datetime_from_secs_nanos(hi_secs, 0),
            datetime_from_secs_nanos(lo_secs, 1),
        ];
        let hi_prev = hi_secs
            .checked_sub(1)
            .expect("lo_secs < hi_secs guarantees hi_secs > DATETIME_MIN_SECS");
        edges.push(datetime_from_secs_nanos(
            hi_prev,
            max_nanos_for_sec(hi_prev),
        ));
        if lo_secs < 0 && hi_secs > 0 {
            edges.push(datetime_from_secs_nanos(0, 0));
        }
        edges
    }

    pub(super) fn edge_biased_datetime_secs(
        lo_secs: i64,
        hi_secs: i64,
        include_hi_subsec: bool,
    ) -> BoxedStrategy<DateTime<Utc>> {
        assert!(
            lo_secs <= hi_secs,
            "uninhabited datetime range: {lo_secs} > {hi_secs}",
        );
        if lo_secs == hi_secs && !include_hi_subsec {
            return Just(datetime_from_secs_nanos(lo_secs, 0)).boxed();
        }
        let range = (lo_secs..=hi_secs).prop_flat_map(move |secs| {
            let max_nanos = if secs == hi_secs && !include_hi_subsec {
                0
            } else {
                max_nanos_for_sec(secs)
            };
            (0_u32..=max_nanos).prop_map(move |nanos| datetime_from_secs_nanos(secs, nanos))
        });
        if lo_secs == hi_secs {
            let edges = vec![
                datetime_from_secs_nanos(lo_secs, 0),
                datetime_from_secs_nanos(lo_secs, 1),
                datetime_from_secs_nanos(lo_secs, max_nanos_for_sec(lo_secs)),
            ];
            return prop_oneof![
                1 => proptest::sample::select(edges),
                3 => range,
            ]
            .boxed();
        }
        let mut edges = edge_datetimes_for_secs(lo_secs, hi_secs);
        if include_hi_subsec {
            edges.push(datetime_from_secs_nanos(
                hi_secs,
                max_nanos_for_sec(hi_secs),
            ));
        }
        prop_oneof![
            1 => proptest::sample::select(edges),
            3 => range,
        ]
        .boxed()
    }

    #[expect(
        clippy::unneeded_field_pattern,
        reason = "explicit field wildcards satisfy clippy::rest_pattern_accessible_field"
    )]
    fn collect_datetime_intervals(
        schema: &Schema,
        out: &mut Vec<(Option<i128>, Option<i128>)>,
    ) -> bool {
        match schema.view() {
            SchemaView::Interval(ScalarInterval::Int(iv))
                if iv.kind() == IntScalarKind::DateTime =>
            {
                out.push((iv.lo(), iv.hi()));
                true
            }
            SchemaView::Union(branches) => {
                for branch in branches.as_slice() {
                    if !collect_datetime_intervals(branch, out) {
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

    pub(super) fn strategy_from_datetime_schema(
        schema: &Schema,
    ) -> Option<BoxedStrategy<DateTime<Utc>>> {
        let mut pieces = Vec::new();
        if !collect_datetime_intervals(schema, &mut pieces) {
            return None;
        }
        let min_secs_wide = i128::from(DATETIME_MIN_SECS);
        let max_secs_wide = i128::from(DATETIME_MAX_SECS);
        let strategies: Vec<BoxedStrategy<DateTime<Utc>>> = pieces
            .into_iter()
            .filter_map(|(opt_lo, opt_hi)| {
                let lo_wide = opt_lo.map_or(min_secs_wide, |lo| {
                    let secs = lo.div_euclid(DATETIME_TICKS_PER_SECOND);
                    let rem = lo.rem_euclid(DATETIME_TICKS_PER_SECOND);
                    if rem == 0 {
                        secs
                    } else {
                        secs.checked_add(1)
                            .expect("div_euclid(2_000_000_000) is strictly below i128::MAX")
                    }
                });
                let hi_wide =
                    opt_hi.map_or(max_secs_wide, |hi| hi.div_euclid(DATETIME_TICKS_PER_SECOND));
                let eff_lo_wide = lo_wide.max(min_secs_wide);
                let eff_hi_wide = hi_wide.min(max_secs_wide);
                if eff_lo_wide > eff_hi_wide {
                    return None;
                }
                let eff_lo =
                    i64::try_from(eff_lo_wide).expect("clamped datetime lower bound fits in i64");
                let eff_hi =
                    i64::try_from(eff_hi_wide).expect("clamped datetime upper bound fits in i64");
                Some(edge_biased_datetime_secs(eff_lo, eff_hi, opt_hi.is_none()))
            })
            .collect();
        assert!(
            !strategies.is_empty(),
            "uninhabited datetime conjunction for DateTime::<Utc>::MIN_UTC..=MAX_UTC",
        );
        Some(Union::new(strategies).boxed())
    }

    impl<const MIN_SECS: i64> ArbitraryRule<DateTime<Utc>> for DateTimeAtLeast<MIN_SECS> {
        type Strategy = BoxedStrategy<DateTime<Utc>>;

        #[inline]
        fn arbitrary_strategy() -> Self::Strategy {
            force_gate::<DateTimeBoundGate<MIN_SECS>>();
            edge_biased_datetime_secs(MIN_SECS, DATETIME_MAX_SECS, true)
        }

        #[inline]
        fn schema_hint() -> Option<Schema> {
            Some(Self::schema())
        }

        #[inline]
        fn strategy_from_fused_schema(
            schema: &Schema,
            _profile: SizeProfile,
        ) -> Option<BoxedStrategy<DateTime<Utc>>> {
            strategy_from_datetime_schema(schema)
        }
    }

    impl<const MAX_SECS: i64> ArbitraryRule<DateTime<Utc>> for DateTimeAtMost<MAX_SECS> {
        type Strategy = BoxedStrategy<DateTime<Utc>>;

        #[inline]
        fn arbitrary_strategy() -> Self::Strategy {
            force_gate::<DateTimeBoundGate<MAX_SECS>>();
            edge_biased_datetime_secs(DATETIME_MIN_SECS, MAX_SECS, false)
        }

        #[inline]
        fn schema_hint() -> Option<Schema> {
            Some(Self::schema())
        }

        #[inline]
        fn strategy_from_fused_schema(
            schema: &Schema,
            _profile: SizeProfile,
        ) -> Option<BoxedStrategy<DateTime<Utc>>> {
            strategy_from_datetime_schema(schema)
        }
    }

    impl<const MIN_SECS: i64, const MAX_SECS: i64> ArbitraryRule<DateTime<Utc>>
        for DateTimeInRange<MIN_SECS, MAX_SECS>
    {
        type Strategy = BoxedStrategy<DateTime<Utc>>;

        #[inline]
        fn arbitrary_strategy() -> Self::Strategy {
            force_gate::<DateTimeRangeGate<MIN_SECS, MAX_SECS>>();
            edge_biased_datetime_secs(MIN_SECS, MAX_SECS, false)
        }

        #[inline]
        fn schema_hint() -> Option<Schema> {
            Some(Self::schema())
        }

        #[inline]
        fn strategy_from_fused_schema(
            schema: &Schema,
            _profile: SizeProfile,
        ) -> Option<BoxedStrategy<DateTime<Utc>>> {
            strategy_from_datetime_schema(schema)
        }
    }
}

#[cfg(test)]
#[expect(
    clippy::unwrap_used,
    clippy::disallowed_methods,
    reason = "unit tests unwrap known-valid fixtures"
)]
mod tests {
    use super::{
        DATETIME_MAX_SECS, DATETIME_MIN_SECS, DateTimeAtLeast, DateTimeAtMost, DateTimeError,
        DateTimeInRange, datetime_secs_impl, datetime_subsec_nanos_impl,
    };
    use crate::admitted_set;
    use crate::algebra::schema::{DATETIME_TICKS_PER_SECOND, IntScalarKind, Schema, SchemaRule};
    use crate::composition::And;
    use crate::kernel::carrier::Refined;
    use crate::kernel::traits::{Rule as _, VerifiedClone as _, VerifiedEq as _, VerifiedOrd as _};
    use crate::primitive::collection::{Distinct, Sorted};
    use crate::primitive::pure_engines::whole_second_ticks;
    use alloc::string::ToString as _;
    use alloc::vec;
    use chrono::{DateTime, TimeZone as _, Utc};
    use core::error::Error as _;

    const Y2024: i64 = 1_704_067_200; // 2024-01-01 00:00:00 UTC
    const Y2030: i64 = 1_893_456_000; // 2030-01-01 00:00:00 UTC
    const LEAP_2016_END_SECS: i64 = 1_483_228_800; // 2017-01-01 00:00:00 UTC

    fn dt(secs: i64, nanos: u32) -> DateTime<Utc> {
        DateTime::<Utc>::from_timestamp(secs, nanos).expect("valid test timestamp")
    }

    #[test]
    fn datetime_min_max_and_accessors_match_chrono() {
        assert_eq!(DATETIME_MIN_SECS, DateTime::<Utc>::MIN_UTC.timestamp());
        assert_eq!(DATETIME_MAX_SECS, DateTime::<Utc>::MAX_UTC.timestamp());

        let sample = dt(Y2024, 123_456_789);
        assert_eq!(datetime_secs_impl(sample), Y2024);
        assert_eq!(datetime_subsec_nanos_impl(sample), 123_456_789);

        let leap = dt(LEAP_2016_END_SECS - 1, 1_500_000_000);
        assert_eq!(datetime_secs_impl(leap), LEAP_2016_END_SECS - 1);
        assert_eq!(datetime_subsec_nanos_impl(leap), 1_500_000_000);
    }

    #[test]
    fn datetime_verified_clone_eq_ord_cover_subsecond_and_leap_second_order() {
        let a = dt(59, 0);
        let b = dt(59, 999_999_999);
        let leap_lo = dt(59, 1_000_000_000);
        let leap_hi = dt(59, 1_999_999_999);
        let next = dt(60, 0);

        assert_eq!(a.verified_clone(), a);
        assert!(a.verified_eq(&a));
        assert!(!a.verified_eq(&b));
        assert!(!a.verified_eq(&next));

        let ladder = [a, b, leap_lo, leap_hi, next];
        for (i, x) in ladder.iter().enumerate() {
            for (j, y) in ladder.iter().enumerate() {
                assert_eq!(x.verified_cmp(y), i.cmp(&j));
                assert_eq!(x.verified_cmp(y), x.cmp(y));
                assert_eq!(x.verified_eq(y), i == j);
            }
        }

        // VerifiedEq / VerifiedOrd compose directly with Distinct & Sorted.
        let sorted = Refined::<_, Sorted>::try_new(ladder.to_vec()).unwrap();
        assert_eq!(sorted.as_inner().len(), 5);
        let distinct = Refined::<_, Distinct>::try_new(ladder.to_vec()).unwrap();
        assert_eq!(distinct.as_inner().len(), 5);
        assert_eq!(
            Refined::<_, Distinct>::try_new(vec![leap_lo, leap_lo]).unwrap_err(),
            crate::primitive::collection::CollectionError::DuplicateKey { index: 1 },
        );
    }

    #[test]
    fn datetime_at_least_enforces_subsecond_and_leap_second_bounds() {
        type Since2017 = DateTimeAtLeast<LEAP_2016_END_SECS>;
        type AnyDateTime = DateTimeAtLeast<DATETIME_MIN_SECS>;

        let leap_last = dt(LEAP_2016_END_SECS - 1, 1_999_999_999);
        assert_eq!(
            Refined::<DateTime<Utc>, Since2017>::try_new(leap_last),
            Err(DateTimeError::OutOfRange { value: leap_last }),
        );
        assert!(!Since2017::accepts(leap_last));

        let exact = dt(LEAP_2016_END_SECS, 0);
        let refined = Refined::<DateTime<Utc>, Since2017>::try_new(exact).unwrap();
        assert_eq!(*refined.as_inner(), exact);
        assert_eq!(refined.clone(), refined);
        assert!(Since2017::accepts(dt(LEAP_2016_END_SECS, 1)));

        // Minimum representable bound accepts MIN_UTC and MAX_UTC + leap second.
        assert!(AnyDateTime::accepts(DateTime::<Utc>::MIN_UTC));
        assert!(AnyDateTime::accepts(dt(DATETIME_MAX_SECS, 1_999_999_999)));
    }

    #[test]
    fn datetime_at_most_enforces_subsecond_and_leap_second_bounds() {
        type Until2017 = DateTimeAtMost<LEAP_2016_END_SECS>;
        type UntilLeapSec = DateTimeAtMost<{ LEAP_2016_END_SECS - 1 }>;

        let leap_start = dt(LEAP_2016_END_SECS - 1, 1_000_000_000);
        let leap_last = dt(LEAP_2016_END_SECS - 1, 1_999_999_999);
        let exact = dt(LEAP_2016_END_SECS, 0);
        let one_ns_past = dt(LEAP_2016_END_SECS, 1);

        assert!(Until2017::accepts(leap_start));
        assert!(Until2017::accepts(leap_last));
        assert!(Until2017::accepts(exact));
        assert_eq!(
            Refined::<DateTime<Utc>, Until2017>::try_new(one_ns_past),
            Err(DateTimeError::OutOfRange { value: one_ns_past }),
        );

        // Leap second inside MAX_SECS itself (when MAX_SECS % 60 == 59) is > (MAX_SECS, 0).
        assert!(UntilLeapSec::accepts(dt(LEAP_2016_END_SECS - 1, 0)));
        assert_eq!(
            Refined::<DateTime<Utc>, UntilLeapSec>::try_new(leap_start),
            Err(DateTimeError::OutOfRange { value: leap_start }),
        );
    }

    #[test]
    fn datetime_in_range_and_singleton_bounds() {
        type Decade = DateTimeInRange<Y2024, Y2030>;
        type EpochOnly = DateTimeInRange<0, 0>;

        assert!(Decade::accepts(dt(Y2024, 0)));
        assert!(Decade::accepts(dt(Y2024, 1)));
        assert!(Decade::accepts(dt(Y2030 - 1, 1_999_999_999)));
        assert!(Decade::accepts(dt(Y2030, 0)));
        assert!(!Decade::accepts(dt(Y2024 - 1, 1_999_999_999)));
        assert!(!Decade::accepts(dt(Y2030, 1)));

        assert!(EpochOnly::accepts(DateTime::UNIX_EPOCH));
        assert!(!EpochOnly::accepts(dt(-1, 1_999_999_999)));
        assert!(!EpochOnly::accepts(dt(0, 1)));
    }

    #[test]
    fn datetime_implies_weaken_edges_preserve_values() {
        let mid = Utc.with_ymd_and_hms(2026, 6, 15, 12, 30, 45).unwrap();
        let narrow: Refined<DateTime<Utc>, DateTimeInRange<Y2024, Y2030>> =
            Refined::try_new(mid).unwrap();
        let wider: Refined<DateTime<Utc>, DateTimeInRange<0, Y2030>> = narrow.weaken();
        assert_eq!(*wider.as_inner(), mid);

        let at_least: Refined<DateTime<Utc>, DateTimeAtLeast<Y2024>> = narrow.weaken();
        let at_least_wider: Refined<DateTime<Utc>, DateTimeAtLeast<0>> = at_least.weaken();
        assert_eq!(*at_least_wider.as_inner(), mid);

        let at_most: Refined<DateTime<Utc>, DateTimeAtMost<Y2030>> = narrow.weaken();
        let at_most_wider: Refined<DateTime<Utc>, DateTimeAtMost<DATETIME_MAX_SECS>> =
            at_most.weaken();
        assert_eq!(*at_most_wider.as_inner(), mid);
    }

    #[test]
    fn datetime_schema_and_admitted_set_match_2e9_ticks() {
        let s_min = DateTimeAtLeast::<Y2024>::schema();
        assert_eq!(
            s_min,
            Schema::try_interval(
                IntScalarKind::DateTime,
                Some(whole_second_ticks(Y2024)),
                None,
            )
            .unwrap(),
        );
        assert_eq!(
            admitted_set!(DateTime<Utc>, DateTimeAtLeast<Y2024>),
            "datetime(ticks/2e9s) in 1704067200..",
        );

        let s_max = DateTimeAtMost::<Y2030>::schema();
        assert_eq!(
            s_max,
            Schema::try_interval(
                IntScalarKind::DateTime,
                None,
                Some(whole_second_ticks(Y2030)),
            )
            .unwrap(),
        );
        assert_eq!(
            admitted_set!(DateTime<Utc>, DateTimeAtMost<Y2030>),
            "datetime(ticks/2e9s) in ..=1893456000",
        );

        let s_range = DateTimeInRange::<Y2024, Y2030>::schema();
        assert_eq!(s_range, Schema::intersect(s_min, s_max),);
        assert_eq!(
            admitted_set!(DateTime<Utc>, DateTimeInRange<Y2024, Y2030>),
            "datetime(ticks/2e9s) in 1704067200..=1893456000",
        );
        assert_eq!(
            admitted_set!(
                DateTime<Utc>,
                And<DateTimeAtLeast<Y2024>, DateTimeAtMost<Y2030>>
            ),
            "datetime(ticks/2e9s) in 1704067200..=1893456000",
        );
        assert_eq!(DATETIME_TICKS_PER_SECOND, 2_000_000_000);
    }

    #[test]
    fn datetime_error_traits_and_display() {
        let a = DateTimeError::OutOfRange { value: dt(0, 0) };
        let b = DateTimeError::OutOfRange { value: dt(0, 1) };
        assert_eq!(a.verified_clone(), a);
        assert!(a.verified_eq(&a));
        assert!(!a.verified_eq(&b));
        assert_eq!(
            a.to_string(),
            "datetime 1970-01-01 00:00:00 UTC out of admissible range",
        );
        assert!(a.source().is_none());
    }

    #[cfg(feature = "chrono-serde")]
    #[test]
    fn datetime_serde_round_trip_and_rejection() {
        type Since2024 = DateTimeAtLeast<Y2024>;
        type Until2030 = DateTimeAtMost<Y2030>;
        type Decade = DateTimeInRange<Y2024, Y2030>;

        let ok_json = r#""2025-06-15T12:00:00.123456789Z""#;
        let a: Refined<DateTime<Utc>, Since2024> = serde_json::from_str(ok_json).unwrap();
        let b: Refined<DateTime<Utc>, Until2030> = serde_json::from_str(ok_json).unwrap();
        let c: Refined<DateTime<Utc>, Decade> = serde_json::from_str(ok_json).unwrap();
        assert_eq!(serde_json::to_string(&a).unwrap(), ok_json);
        assert_eq!(a.as_inner(), b.as_inner());
        assert_eq!(a.as_inner(), c.as_inner());

        let too_early = r#""2023-12-31T23:59:59.999999999Z""#;
        assert!(
            serde_json::from_str::<Refined<DateTime<Utc>, Since2024>>(too_early)
                .unwrap_err()
                .to_string()
                .contains("out of admissible range"),
        );
        assert!(
            serde_json::from_str::<Refined<DateTime<Utc>, Decade>>(too_early)
                .unwrap_err()
                .to_string()
                .contains("out of admissible range"),
        );

        let too_late = r#""2030-01-01T00:00:00.000000001Z""#;
        assert!(
            serde_json::from_str::<Refined<DateTime<Utc>, Until2030>>(too_late)
                .unwrap_err()
                .to_string()
                .contains("out of admissible range"),
        );
        assert!(
            serde_json::from_str::<Refined<DateTime<Utc>, Decade>>(too_late)
                .unwrap_err()
                .to_string()
                .contains("out of admissible range"),
        );
    }

    #[cfg(feature = "proptest")]
    mod proptest_tests {
        use super::super::proptest_support::{
            edge_biased_datetime_secs, edge_datetimes_for_secs, max_nanos_for_sec,
            strategy_from_datetime_schema,
        };
        use super::{
            DATETIME_MAX_SECS, DATETIME_MIN_SECS, DateTimeAtLeast, DateTimeAtMost, DateTimeInRange,
            LEAP_2016_END_SECS, Y2024, Y2030, dt,
        };
        use crate::algebra::schema::{
            DATETIME_TICKS_PER_SECOND, IntScalarKind, Schema, SchemaRule,
        };
        use crate::algebra::size_profile::SizeProfile;
        use crate::boundary::proptest::ArbitraryRule;
        use crate::boundary::testing::{
            SchemaProbe, assert_schema_boundary_matrix, prop_rule_schema_cross_check,
            prop_schema_cross_check,
        };
        use crate::composition::{And, Or};
        use crate::kernel::carrier::Refined;
        use crate::kernel::traits::Rule as _;
        use crate::primitive::pure_engines::timestamp_to_ticks;
        use alloc::vec;
        use chrono::{DateTime, Utc};
        use proptest::strategy::{Strategy as _, ValueTree as _};
        use proptest::test_runner::TestRunner;

        fn embed_datetime(value: &DateTime<Utc>) -> SchemaProbe {
            let ticks = timestamp_to_ticks(value.timestamp(), value.timestamp_subsec_nanos())
                .expect("chrono subsec nanos < 2_000_000_000");
            SchemaProbe::Int {
                kind: IntScalarKind::DateTime,
                value: ticks,
            }
        }

        #[expect(
            clippy::unneeded_field_pattern,
            clippy::return_and_then,
            reason = "explicit field wildcards satisfy clippy::rest_pattern_accessible_field and branch-free and_then keeps test helper 100% covered"
        )]
        fn extract_datetime(probe: &SchemaProbe) -> Option<DateTime<Utc>> {
            match *probe {
                SchemaProbe::Int {
                    kind: IntScalarKind::DateTime,
                    value: ticks,
                } => {
                    let nanos = u32::try_from(ticks.rem_euclid(DATETIME_TICKS_PER_SECOND))
                        .expect("tick remainder fits in u32");
                    i64::try_from(ticks.div_euclid(DATETIME_TICKS_PER_SECOND))
                        .ok()
                        .and_then(|secs| DateTime::<Utc>::from_timestamp(secs, nanos))
                }
                SchemaProbe::Int { kind: _, value: _ }
                | SchemaProbe::Decimal {
                    mantissa: _,
                    scale: _,
                }
                | SchemaProbe::Float(_)
                | SchemaProbe::Str(_)
                | SchemaProbe::Collection(_) => None,
            }
        }

        fn sample_raw_datetimes() -> proptest::strategy::BoxedStrategy<DateTime<Utc>> {
            let edge_samples = proptest::sample::select(vec![
                dt(LEAP_2016_END_SECS - 1, 999_999_999),
                dt(LEAP_2016_END_SECS - 1, 1_000_000_000),
                dt(LEAP_2016_END_SECS - 1, 1_999_999_999),
                dt(LEAP_2016_END_SECS, 0),
                dt(LEAP_2016_END_SECS, 1),
                dt(0, 0),
                dt(0, 1),
                dt(59, 1_500_000_000),
                dt(60, 0),
                dt(60, 1),
            ]);
            let general = edge_biased_datetime_secs(LEAP_2016_END_SECS - 120, Y2030 + 120, true);
            proptest::prop_oneof![1 => edge_samples, 3 => general].boxed()
        }

        #[test]
        fn max_nanos_and_edge_points_helpers_are_exact() {
            assert_eq!(max_nanos_for_sec(59), 1_999_999_999);
            assert_eq!(max_nanos_for_sec(-1), 1_999_999_999);
            assert_eq!(max_nanos_for_sec(0), 999_999_999);
            assert_eq!(max_nanos_for_sec(58), 999_999_999);
            assert_eq!(max_nanos_for_sec(60), 999_999_999);

            // Straddling zero includes epoch 0; non-straddling omits duplicate/out-of-range 0.
            let straddle = edge_datetimes_for_secs(-60, 60);
            assert_eq!(
                straddle,
                vec![
                    dt(-60, 0),
                    dt(60, 0),
                    dt(-60, 1),
                    dt(59, 1_999_999_999),
                    dt(0, 0),
                ],
            );
            assert_eq!(edge_datetimes_for_secs(0, 60).len(), 4);
            assert_eq!(edge_datetimes_for_secs(-60, 0).len(), 4);
            assert_eq!(edge_datetimes_for_secs(10, 20).len(), 4);
        }

        #[test]
        fn schema_boundary_matrices_and_cross_checks_cover_subsecond_and_leap_seconds() {
            assert_eq!(extract_datetime(&SchemaProbe::int(0)), None);
            assert_schema_boundary_matrix::<DateTime<Utc>, DateTimeAtLeast<LEAP_2016_END_SECS>, _, _>(
                embed_datetime,
                extract_datetime,
            );
            assert_schema_boundary_matrix::<DateTime<Utc>, DateTimeAtMost<LEAP_2016_END_SECS>, _, _>(
                embed_datetime,
                extract_datetime,
            );
            assert_schema_boundary_matrix::<DateTime<Utc>, DateTimeInRange<0, 60>, _, _>(
                embed_datetime,
                extract_datetime,
            );
            assert_schema_boundary_matrix::<DateTime<Utc>, DateTimeInRange<Y2024, Y2030>, _, _>(
                embed_datetime,
                extract_datetime,
            );

            prop_rule_schema_cross_check::<DateTime<Utc>, DateTimeAtLeast<LEAP_2016_END_SECS>, _, _>(
                sample_raw_datetimes(),
                embed_datetime,
            );
            prop_rule_schema_cross_check::<DateTime<Utc>, DateTimeAtMost<LEAP_2016_END_SECS>, _, _>(
                sample_raw_datetimes(),
                embed_datetime,
            );
            prop_rule_schema_cross_check::<DateTime<Utc>, DateTimeInRange<Y2024, Y2030>, _, _>(
                sample_raw_datetimes(),
                embed_datetime,
            );
            prop_schema_cross_check::<
                DateTime<Utc>,
                And<DateTimeAtLeast<LEAP_2016_END_SECS>, DateTimeAtMost<Y2030>>,
                _,
                _,
            >(sample_raw_datetimes(), embed_datetime);
        }

        #[test]
        fn arbitrary_datetime_fused_schemas_and_hints() {
            type FusedDecade = And<DateTimeAtLeast<Y2024>, DateTimeAtMost<Y2030>>;

            assert_eq!(
                DateTimeAtLeast::<Y2024>::schema_hint(),
                Some(DateTimeAtLeast::<Y2024>::schema()),
            );
            assert_eq!(
                DateTimeAtMost::<Y2030>::schema_hint(),
                Some(DateTimeAtMost::<Y2030>::schema()),
            );
            assert_eq!(
                DateTimeInRange::<Y2024, Y2030>::schema_hint(),
                Some(DateTimeInRange::<Y2024, Y2030>::schema()),
            );

            // Incompatible schema kinds return `None`.
            let int_schema =
                Schema::try_interval(IntScalarKind::Integer, Some(0), Some(10)).unwrap();
            assert!(
                DateTimeAtLeast::<Y2024>::strategy_from_fused_schema(
                    &int_schema,
                    SizeProfile::FULL_BOUNDARY,
                )
                .is_none()
            );
            assert!(
                DateTimeAtMost::<Y2030>::strategy_from_fused_schema(
                    &int_schema,
                    SizeProfile::FULL_BOUNDARY,
                )
                .is_none()
            );
            assert!(
                DateTimeInRange::<Y2024, Y2030>::strategy_from_fused_schema(
                    &int_schema,
                    SizeProfile::FULL_BOUNDARY,
                )
                .is_none()
            );

            // Non-datetime branch inside a union also returns `None`.
            let mixed_union = Schema::union_pair(DateTimeAtLeast::<0>::schema(), int_schema);
            assert!(strategy_from_datetime_schema(&mixed_union).is_none());

            // Valid DateTime union and sub-second lower-bound rounding work constructively.
            let subsec_lo = Schema::try_interval(
                IntScalarKind::DateTime,
                Some(1),
                Some(60 * DATETIME_TICKS_PER_SECOND),
            )
            .unwrap();
            let mut runner = TestRunner::deterministic();
            let subsec_strat = strategy_from_datetime_schema(&subsec_lo).unwrap();
            for _ in 0..32 {
                let sample = subsec_strat.new_tree(&mut runner).unwrap().current();
                assert!(DateTimeInRange::<1, 60>::accepts(sample));
            }

            let union_schema =
                <Or<DateTimeInRange<0, 10>, DateTimeInRange<60, 70>> as SchemaRule<
                    DateTime<Utc>,
                >>::schema();
            let union_strat = DateTimeInRange::<0, 10>::strategy_from_fused_schema(
                &union_schema,
                SizeProfile::FULL_BOUNDARY,
            )
            .unwrap();
            for _ in 0..32 {
                let sample = union_strat.new_tree(&mut runner).unwrap().current();
                assert!(Or::<DateTimeInRange<0, 10>, DateTimeInRange<60, 70>>::accepts(sample));
            }

            let fused_strat = FusedDecade::arbitrary_strategy();
            for _ in 0..32 {
                let sample = fused_strat.new_tree(&mut runner).unwrap().current();
                assert!(FusedDecade::accepts(sample));
            }

            let at_least_fused = DateTimeAtLeast::<Y2024>::strategy_from_fused_schema(
                &DateTimeAtLeast::<Y2024>::schema(),
                SizeProfile::FULL_BOUNDARY,
            )
            .unwrap();
            assert!(DateTimeAtLeast::<Y2024>::accepts(
                at_least_fused.new_tree(&mut runner).unwrap().current(),
            ));
            let at_most_fused = DateTimeAtMost::<Y2030>::strategy_from_fused_schema(
                &DateTimeAtMost::<Y2030>::schema(),
                SizeProfile::FULL_BOUNDARY,
            )
            .unwrap();
            assert!(DateTimeAtMost::<Y2030>::accepts(
                at_most_fused.new_tree(&mut runner).unwrap().current(),
            ));
        }

        #[test]
        fn arbitrary_datetime_singleton_and_subsecond_bounds() {
            let mut runner = TestRunner::deterministic();

            // Singleton whole-second range `[10, 10]`, fused singleton `And`, and `DateTimeAtMost<DATETIME_MIN_SECS>`.
            let singleton = DateTimeInRange::<10, 10>::arbitrary_strategy();
            let fused_singleton = <And<DateTimeAtLeast<10>, DateTimeAtMost<10>> as ArbitraryRule<
                DateTime<Utc>,
            >>::arbitrary_strategy();
            for _ in 0..8 {
                assert_eq!(
                    singleton.new_tree(&mut runner).unwrap().current(),
                    dt(10, 0),
                );
                assert_eq!(
                    fused_singleton.new_tree(&mut runner).unwrap().current(),
                    dt(10, 0),
                );
            }
            let min_only = DateTimeAtMost::<DATETIME_MIN_SECS>::arbitrary_strategy();
            assert_eq!(
                min_only.new_tree(&mut runner).unwrap().current(),
                DateTime::<Utc>::MIN_UTC,
            );

            // Single-second lower-bounded `DateTimeAtLeast<DATETIME_MAX_SECS>` includes sub-seconds.
            let max_only = DateTimeAtLeast::<DATETIME_MAX_SECS>::arbitrary_strategy();
            let mut saw_subsec = false;
            for _ in 0..64 {
                let sample = max_only.new_tree(&mut runner).unwrap().current();
                assert!(DateTimeAtLeast::<DATETIME_MAX_SECS>::accepts(sample));
                assert_eq!(sample.timestamp(), DATETIME_MAX_SECS);
                if sample.timestamp_subsec_nanos() > 0 {
                    saw_subsec = true;
                }
            }
            assert!(saw_subsec);

            // Narrow `[0, 1]` hits both `secs == hi_secs` (nanos == 0) and interior sub-seconds
            // in `secs < hi_secs` strictly between the edge values `1` and `999_999_999`.
            let narrow = DateTimeInRange::<0, 1>::arbitrary_strategy();
            let mut saw_hi_exact = false;
            let mut saw_lo_interior_subsec = false;
            for _ in 0..128 {
                let sample = narrow.new_tree(&mut runner).unwrap().current();
                let refined =
                    Refined::<DateTime<Utc>, DateTimeInRange<0, 1>>::try_new(sample).unwrap();
                if *refined.as_inner() == dt(1, 0) {
                    saw_hi_exact = true;
                }
                if refined.as_inner().timestamp() == 0
                    && (2..999_999_999).contains(&refined.as_inner().timestamp_subsec_nanos())
                {
                    saw_lo_interior_subsec = true;
                }
            }
            assert!(saw_hi_exact);
            assert!(saw_lo_interior_subsec);
        }

        #[test]
        #[should_panic(expected = "uninhabited datetime range")]
        fn edge_biased_datetime_panics_on_inverted_bounds() {
            drop(edge_biased_datetime_secs(10, 5, false));
        }

        #[test]
        #[should_panic(expected = "uninhabited And conjunction")]
        fn disjoint_datetime_and_panics_loudly() {
            drop(
                <And<DateTimeAtLeast<100>, DateTimeAtMost<50>> as ArbitraryRule<
                    DateTime<Utc>,
                >>::arbitrary_strategy(),
            );
        }

        #[test]
        #[should_panic(expected = "uninhabited datetime conjunction")]
        fn out_of_chrono_domain_schema_panics_loudly() {
            let past_max = Schema::try_interval(
                IntScalarKind::DateTime,
                Some((i128::from(DATETIME_MAX_SECS) + 10) * DATETIME_TICKS_PER_SECOND),
                None,
            )
            .unwrap();
            drop(strategy_from_datetime_schema(&past_max));
        }
    }
}
