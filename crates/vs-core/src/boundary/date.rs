//! Layer 4 quarantined `chrono::NaiveDate` boundary rules (`ARC-L4-02`,
//! `ARC-MIG-01`, `VS-CORE-06`, `VS-PRIM-05`, `VS-SCH-01`, `VS-SCH-02`,
//! `VS-TCB-01`).
//!
//! Provides verified schema reflection, codecs, and constructive property
//! generators behind the `chrono` Cargo feature.
//!
//! Range bounds are encoded as `i32` proleptic Gregorian days from Common Era
//! (`chrono::Datelike::num_days_from_ce`, with `0001-01-01 == 1` and
//! `1970-01-01 == 719_163`). Use the compile-time [`crate::date!`] macro
//! (`literals` feature) to write ISO 8601 literals directly:
//!
//! - `date!(2020-01-01..=2030-12-31)` expands to `DateInRange<737425, 741442>`.
//! - `date!(2000-01-01..)` expands to `DateAtLeast<730120>`.
//! - `date!(..=2100-12-31)` expands to `DateAtMost<767009>`.
//!
//! # Trust Boundary (`VS-TCB-01`)
//!
//! Only the minimal `chrono::NaiveDate` representation seam
//! (`ExNaiveDate`, `spec_naive_date_days`, `naive_date_days_from_ce`,
//! `date_from_ce_days`, and sealed compile-time bound gates) sits in the Layer 4
//! TCB (`docs/verification.md` §3). All range comparisons delegate directly to
//! Layer 1's Verus-verified [`DateDaysBound`] engine; `Model`, `StableModel`,
//! `VerifiedClone`, `VerifiedEq`, `VerifiedOrd`, `SpecRule`, `Rule`,
//! `PureFilter`, `Implies`, `SchemaValue`, `SchemaEqValue`, `SchemaOrdValue`,
//! and `SchemaRule::lemma_schema_exact` verify directly under Verus.
//!
//! Every `DeserializeRule` and `ArbitraryRule` path converges on
//! [`crate::Refined::try_new`] with zero `Refined::from_proven` calls in
//! Layer 4.
//!
//! # Compile-Time Weakening Gates (`Implies`)
//!
//! Valid widening edges compile cleanly and preserve the carried [`NaiveDate`]:
//!
//! ```
//! use chrono::NaiveDate;
//! use vs_core::{DateAtLeast, DateAtMost, DateInRange, Refined};
//!
//! let tight: Refined<NaiveDate, DateInRange<737_425, 741_442>> =
//!     Refined::try_new(NaiveDate::from_ymd_opt(2024, 5, 28).unwrap()).unwrap();
//! let wide: Refined<NaiveDate, DateInRange<730_120, 767_009>> = tight.weaken();
//! let lo: Refined<NaiveDate, DateAtLeast<730_120>> = wide.weaken();
//! let hi: Refined<NaiveDate, DateAtMost<767_009>> = wide.weaken();
//! assert_eq!(*lo.as_inner(), *hi.as_inner());
//! ```
//!
//! Narrowing `DateInRange` into a tighter range fails with `E0080`:
//!
//! ```compile_fail,E0080
//! use chrono::NaiveDate;
//! use vs_core::{DateInRange, Refined};
//!
//! let wide: Refined<NaiveDate, DateInRange<730_120, 767_009>> =
//!     Refined::try_new(NaiveDate::from_ymd_opt(2024, 5, 28).unwrap()).unwrap();
//! let _bad: Refined<NaiveDate, DateInRange<737_425, 741_442>> = wide.weaken();
//! ```
//!
//! Tightening `DateAtLeast` fails with `E0080`:
//!
//! ```compile_fail,E0080
//! use chrono::NaiveDate;
//! use vs_core::{DateAtLeast, Refined};
//!
//! let lo: Refined<NaiveDate, DateAtLeast<730_120>> =
//!     Refined::try_new(NaiveDate::from_ymd_opt(2024, 5, 28).unwrap()).unwrap();
//! let _bad: Refined<NaiveDate, DateAtLeast<737_425>> = lo.weaken();
//! ```
//!
//! Tightening `DateAtMost` fails with `E0080`:
//!
//! ```compile_fail,E0080
//! use chrono::NaiveDate;
//! use vs_core::{DateAtMost, Refined};
//!
//! let hi: Refined<NaiveDate, DateAtMost<767_009>> =
//!     Refined::try_new(NaiveDate::from_ymd_opt(2024, 5, 28).unwrap()).unwrap();
//! let _bad: Refined<NaiveDate, DateAtMost<741_442>> = hi.weaken();
//! ```

use crate::algebra::schema::{IntScalarKind, Schema, SchemaRule, SchemaValue};
#[cfg(verus_only)]
use crate::algebra::schema::{SpecIntInterval, SpecScalarInterval, SpecSchema, SpecSchemaValue};
use crate::algebra::schema_rules::{SchemaEqValue, SchemaOrdValue};
use crate::kernel::laws::{Implies, PureFilter, unwrap_proved_some};
use crate::kernel::sealed::{EdgeSealed, PureSealed};
use crate::kernel::traits::{
    Model, Rule, SpecRule, StableModel, VerifiedClone, VerifiedEq, VerifiedOrd,
};
use crate::primitive::pure_engines::DateDaysBound;
use crate::trusted_std::{Gate, force_gate, sealed::GateSealed};
#[cfg(feature = "proptest")]
use crate::{
    algebra::schema::{ScalarInterval, SchemaView},
    algebra::size_profile::SizeProfile,
    boundary::proptest::ArbitraryRule,
};
#[cfg(feature = "proptest")]
use alloc::vec;
#[cfg(feature = "proptest")]
use alloc::vec::Vec;
use chrono::{Datelike as _, NaiveDate};
use core::cmp::Ordering;
use core::error::Error;
use core::fmt::{self, Display, Formatter};
#[cfg(feature = "proptest")]
use proptest::prop_oneof;
#[cfg(feature = "proptest")]
use proptest::strategy::{BoxedStrategy, Strategy as _, Union};
use vstd::prelude::*;

verus! {

/// Minimum representable [`NaiveDate`] in proleptic Gregorian days from CE
/// (`NaiveDate::MIN == -262143-01-01`).
pub const NAIVE_DATE_MIN_DAYS: i32 = -95_746_129;

/// Maximum representable [`NaiveDate`] in proleptic Gregorian days from CE
/// (`NaiveDate::MAX == +262142-12-31`).
pub const NAIVE_DATE_MAX_DAYS: i32 = 95_745_399;

// ─── Minimal Layer 4 `chrono::NaiveDate` TCB bridge ──────────────────────────
/// Verus external type specification for `chrono::NaiveDate`.
#[cfg(verus_only)]
#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExNaiveDate(NaiveDate);

/// Uninterpreted logical projection of a [`NaiveDate`] to its proleptic
/// Gregorian CE day count (`chrono::Datelike::num_days_from_ce`).
pub uninterp spec fn spec_naive_date_days(d: NaiveDate) -> int;

/// Extract the proleptic Gregorian CE day count from a [`NaiveDate`].
///
/// Audited Layer 4 TCB bridge (`docs/verification.md` §3): links
/// `chrono::Datelike::num_days_from_ce` to `spec_naive_date_days` and its
/// pinned `[NAIVE_DATE_MIN_DAYS, NAIVE_DATE_MAX_DAYS]` representable domain.
#[verifier::external_body]
#[inline]
pub(crate) fn naive_date_days_from_ce(d: NaiveDate) -> (days: i32)
    ensures
        days as int == spec_naive_date_days(d),
        NAIVE_DATE_MIN_DAYS <= days && days <= NAIVE_DATE_MAX_DAYS,
{
    d.num_days_from_ce()
}

// ─── Model, StableModel, VerifiedClone, VerifiedEq, VerifiedOrd for NaiveDate ─
impl Model for NaiveDate {
    type M = int;

    open spec fn model(&self) -> int {
        spec_naive_date_days(*self)
    }
}

impl StableModel for NaiveDate {

}

impl VerifiedClone for NaiveDate {
    #[inline]
    fn verified_clone(&self) -> (out: Self) {
        *self
    }
}

impl VerifiedEq for NaiveDate {
    #[inline]
    fn verified_eq(&self, other: &Self) -> (eq: bool) {
        naive_date_days_from_ce(*self) == naive_date_days_from_ce(*other)
    }
}

impl VerifiedOrd for NaiveDate {
    open spec fn spec_lt(a: int, b: int) -> bool {
        a < b
    }

    proof fn lemma_ord_irreflexive(a: int) {
    }

    proof fn lemma_ord_transitive(a: int, b: int, c: int) {
    }

    proof fn lemma_ord_total(a: int, b: int) {
    }

    #[expect(
        clippy::comparison_chain,
        reason = "Verus verifies integer comparison branches directly without Ord::cmp"
    )]
    #[inline]
    fn verified_cmp(&self, other: &Self) -> (ord: Ordering) {
        let lhs = naive_date_days_from_ce(*self);
        let rhs = naive_date_days_from_ce(*other);
        if lhs < rhs {
            Ordering::Less
        } else if lhs > rhs {
            Ordering::Greater
        } else {
            Ordering::Equal
        }
    }
}

// ─── Sealed compile-time bound and implication gates ─────────────────────────
/// Sealed compile-time gate enforcing
/// `NAIVE_DATE_MIN_DAYS <= DAYS_FROM_CE <= NAIVE_DATE_MAX_DAYS`.
pub struct DateBoundGate<const DAYS_FROM_CE: i32>;

impl<const DAYS_FROM_CE: i32> GateSealed for DateBoundGate<DAYS_FROM_CE> {

}

impl<const DAYS_FROM_CE: i32> Gate for DateBoundGate<DAYS_FROM_CE> {
    #[verifier::external_body]
    const VALID: () = {
        assert!(
            NAIVE_DATE_MIN_DAYS <= DAYS_FROM_CE && DAYS_FROM_CE <= NAIVE_DATE_MAX_DAYS,
            "date bound out of chrono::NaiveDate representable range",
        );
    };

    open spec fn gate_wf() -> bool {
        NAIVE_DATE_MIN_DAYS <= DAYS_FROM_CE && DAYS_FROM_CE <= NAIVE_DATE_MAX_DAYS
    }
}

/// Sealed compile-time gate enforcing
/// `NAIVE_DATE_MIN_DAYS <= MIN_DAYS_FROM_CE <= MAX_DAYS_FROM_CE <= NAIVE_DATE_MAX_DAYS`.
pub struct DateRangeGate<const MIN_DAYS_FROM_CE: i32, const MAX_DAYS_FROM_CE: i32>;

impl<const MIN_DAYS_FROM_CE: i32, const MAX_DAYS_FROM_CE: i32> GateSealed for DateRangeGate<
    MIN_DAYS_FROM_CE,
    MAX_DAYS_FROM_CE,
> {

}

impl<const MIN_DAYS_FROM_CE: i32, const MAX_DAYS_FROM_CE: i32> Gate for DateRangeGate<
    MIN_DAYS_FROM_CE,
    MAX_DAYS_FROM_CE,
> {
    #[verifier::external_body]
    const VALID: () = {
        assert!(
            NAIVE_DATE_MIN_DAYS <= MIN_DAYS_FROM_CE && MIN_DAYS_FROM_CE <= NAIVE_DATE_MAX_DAYS,
            "DateInRange: MIN_DAYS_FROM_CE out of chrono::NaiveDate representable range",
        );
        assert!(
            NAIVE_DATE_MIN_DAYS <= MAX_DAYS_FROM_CE && MAX_DAYS_FROM_CE <= NAIVE_DATE_MAX_DAYS,
            "DateInRange: MAX_DAYS_FROM_CE out of chrono::NaiveDate representable range",
        );
        assert!(
            MIN_DAYS_FROM_CE <= MAX_DAYS_FROM_CE,
            "DateInRange: MIN_DAYS_FROM_CE must be <= MAX_DAYS_FROM_CE",
        );
    };

    open spec fn gate_wf() -> bool {
        NAIVE_DATE_MIN_DAYS <= MIN_DAYS_FROM_CE && MIN_DAYS_FROM_CE <= MAX_DAYS_FROM_CE
            && MAX_DAYS_FROM_CE <= NAIVE_DATE_MAX_DAYS
    }
}

/// Sealed compile-time gate for `DateInRange<A, B> -> DateInRange<C, D>`.
pub struct DateRangeNarrowGate<const A: i32, const B: i32, const C: i32, const D: i32>;

impl<const A: i32, const B: i32, const C: i32, const D: i32> GateSealed for DateRangeNarrowGate<
    A,
    B,
    C,
    D,
> {

}

impl<const A: i32, const B: i32, const C: i32, const D: i32> Gate for DateRangeNarrowGate<
    A,
    B,
    C,
    D,
> {
    #[verifier::external_body]
    const VALID: () = {
        assert!(
            NAIVE_DATE_MIN_DAYS <= C && C <= NAIVE_DATE_MAX_DAYS,
            "DateInRange -> DateInRange: target lower bound out of NaiveDate range",
        );
        assert!(
            NAIVE_DATE_MIN_DAYS <= D && D <= NAIVE_DATE_MAX_DAYS,
            "DateInRange -> DateInRange: target upper bound out of NaiveDate range",
        );
        assert!(
            C <= A && B <= D && C <= D,
            "DateInRange -> DateInRange: target range must contain source range",
        );
    };

    open spec fn gate_wf() -> bool {
        NAIVE_DATE_MIN_DAYS <= C && C <= A && B <= D && C <= D && D <= NAIVE_DATE_MAX_DAYS
    }
}

/// Sealed compile-time gate for `DateInRange<A, B>` / `DateAtLeast<A>` ->
/// `DateAtLeast<C>`.
pub struct DateLowerNarrowGate<const A: i32, const C: i32>;

impl<const A: i32, const C: i32> GateSealed for DateLowerNarrowGate<A, C> {

}

impl<const A: i32, const C: i32> Gate for DateLowerNarrowGate<A, C> {
    #[verifier::external_body]
    const VALID: () = {
        assert!(
            NAIVE_DATE_MIN_DAYS <= C && C <= NAIVE_DATE_MAX_DAYS,
            "Date -> DateAtLeast: target lower bound out of NaiveDate range",
        );
        assert!(
            C <= A,
            "Date -> DateAtLeast: target lower bound must be <= source lower bound",
        );
    };

    open spec fn gate_wf() -> bool {
        NAIVE_DATE_MIN_DAYS <= C && C <= NAIVE_DATE_MAX_DAYS && C <= A
    }
}

/// Sealed compile-time gate for `DateInRange<A, B>` / `DateAtMost<B>` ->
/// `DateAtMost<D>`.
pub struct DateUpperNarrowGate<const B: i32, const D: i32>;

impl<const B: i32, const D: i32> GateSealed for DateUpperNarrowGate<B, D> {

}

impl<const B: i32, const D: i32> Gate for DateUpperNarrowGate<B, D> {
    #[verifier::external_body]
    const VALID: () = {
        assert!(
            NAIVE_DATE_MIN_DAYS <= D && D <= NAIVE_DATE_MAX_DAYS,
            "Date -> DateAtMost: target upper bound out of NaiveDate range",
        );
        assert!(
            B <= D,
            "Date -> DateAtMost: target upper bound must be >= source upper bound",
        );
    };

    open spec fn gate_wf() -> bool {
        NAIVE_DATE_MIN_DAYS <= D && D <= NAIVE_DATE_MAX_DAYS && B <= D
    }
}

// ─── Flat domain error ───────────────────────────────────────────────────────
/// Flat domain error for [`NaiveDate`] rules (`VS-CORE-05`, `VS-PRIM-05`).
///
/// Models injectively as `int` (proleptic Gregorian CE days of the offending
/// [`NaiveDate`]).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
#[verifier::allow(autoderive_clone_without_spec)]
pub enum DateError {
    /// Value is outside the admissible closed range. Returned by
    /// [`DateAtLeast`], [`DateAtMost`], and [`DateInRange`].
    OutOfRange {
        /// Offending calendar date value.
        value: NaiveDate,
    },
}

impl Model for DateError {
    type M = int;

    open spec fn model(&self) -> int {
        match *self {
            Self::OutOfRange { value } => value.model(),
        }
    }
}

impl StableModel for DateError {

}

impl VerifiedClone for DateError {
    #[inline]
    fn verified_clone(&self) -> (out: Self) {
        *self
    }
}

impl VerifiedEq for DateError {
    #[inline]
    fn verified_eq(&self, other: &Self) -> (eq: bool) {
        let Self::OutOfRange { value: lhs } = self;
        let Self::OutOfRange { value: rhs } = other;
        lhs.verified_eq(rhs)
    }
}

// ─── DateAtLeast<MIN_DAYS_FROM_CE> ───────────────────────────────────────────
/// Reject [`NaiveDate`] values strictly before `MIN_DAYS_FROM_CE` (proleptic
/// Gregorian days from CE).
///
/// `MIN_DAYS_FROM_CE` must lie within `[NAIVE_DATE_MIN_DAYS, NAIVE_DATE_MAX_DAYS]`,
/// enforced at compile time via [`DateBoundGate`]:
///
/// ```
/// use chrono::{Datelike as _, NaiveDate};
/// use vs_core::{DateAtLeast, DateError, Refined};
///
/// // 2000-01-01 == 730_120 days from CE.
/// type SinceY2K = DateAtLeast<730_120>;
///
/// let ok = Refined::<NaiveDate, SinceY2K>::try_new(
///     NaiveDate::from_ymd_opt(2024, 5, 28).unwrap(),
/// )
/// .unwrap();
/// assert_eq!(ok.as_inner().num_days_from_ce(), 739_034);
///
/// let bad = NaiveDate::from_ymd_opt(1999, 12, 31).unwrap();
/// assert_eq!(
///     Refined::<NaiveDate, SinceY2K>::try_new(bad),
///     Err(DateError::OutOfRange { value: bad }),
/// );
/// ```
///
/// A bound outside `NaiveDate`'s representable range fails at compile time:
///
/// ```compile_fail,E0080
/// use chrono::NaiveDate;
/// use vs_core::{DateAtLeast, NAIVE_DATE_MIN_DAYS, Refined};
///
/// const TOO_SMALL: i32 = NAIVE_DATE_MIN_DAYS - 1;
/// let _ = Refined::<NaiveDate, DateAtLeast<TOO_SMALL>>::try_new(NaiveDate::MIN);
/// ```
pub struct DateAtLeast<const MIN_DAYS_FROM_CE: i32>;

impl<const MIN_DAYS_FROM_CE: i32> SpecRule<NaiveDate> for DateAtLeast<MIN_DAYS_FROM_CE> {
    type Error = DateError;

    open spec fn rule_wf() -> bool {
        NAIVE_DATE_MIN_DAYS <= MIN_DAYS_FROM_CE && MIN_DAYS_FROM_CE <= NAIVE_DATE_MAX_DAYS
    }

    open spec fn is_pure_filter() -> bool {
        true
    }

    open spec fn spec_admits(raw: int) -> bool {
        raw >= MIN_DAYS_FROM_CE as int
    }

    open spec fn spec_canon(raw: int) -> int {
        raw
    }

    open spec fn spec_carried(val: int) -> bool {
        val >= MIN_DAYS_FROM_CE as int
    }

    open spec fn spec_error(raw: int) -> int {
        raw
    }

    proof fn lemma_canon_carried(raw: int) {
    }

    proof fn lemma_carried_admits(val: int) {
    }

    proof fn lemma_carried_idempotent(val: int) {
    }
}

impl<const MIN_DAYS_FROM_CE: i32> Rule<NaiveDate> for DateAtLeast<MIN_DAYS_FROM_CE> {
    #[inline]
    fn refine(raw: NaiveDate) -> (res: Result<NaiveDate, DateError>) {
        force_gate::<DateBoundGate<MIN_DAYS_FROM_CE>>();
        let days = naive_date_days_from_ce(raw);
        if DateDaysBound::at_least(MIN_DAYS_FROM_CE).contains(days) {
            Ok(raw)
        } else {
            Err(DateError::OutOfRange { value: raw })
        }
    }
}

impl<const MIN_DAYS_FROM_CE: i32> PureSealed<NaiveDate> for DateAtLeast<MIN_DAYS_FROM_CE> {

}

impl<const MIN_DAYS_FROM_CE: i32> PureFilter<NaiveDate> for DateAtLeast<MIN_DAYS_FROM_CE> {
    proof fn lemma_pure_filter(x: int) {
    }
}

// ─── DateAtMost<MAX_DAYS_FROM_CE> ────────────────────────────────────────────
/// Reject [`NaiveDate`] values strictly after `MAX_DAYS_FROM_CE` (proleptic
/// Gregorian days from CE).
///
/// `MAX_DAYS_FROM_CE` must lie within `[NAIVE_DATE_MIN_DAYS, NAIVE_DATE_MAX_DAYS]`,
/// enforced at compile time via [`DateBoundGate`]:
///
/// ```
/// use chrono::{Datelike as _, NaiveDate};
/// use vs_core::{DateAtMost, DateError, Refined};
///
/// // 2100-12-31 == 767_009 days from CE.
/// type ThisCentury = DateAtMost<767_009>;
///
/// let ok = Refined::<NaiveDate, ThisCentury>::try_new(
///     NaiveDate::from_ymd_opt(2100, 12, 31).unwrap(),
/// )
/// .unwrap();
/// assert_eq!(ok.as_inner().num_days_from_ce(), 767_009);
///
/// let bad = NaiveDate::from_ymd_opt(2101, 1, 1).unwrap();
/// assert_eq!(
///     Refined::<NaiveDate, ThisCentury>::try_new(bad),
///     Err(DateError::OutOfRange { value: bad }),
/// );
/// ```
///
/// A bound outside `NaiveDate`'s representable range fails at compile time:
///
/// ```compile_fail,E0080
/// use chrono::NaiveDate;
/// use vs_core::{DateAtMost, NAIVE_DATE_MAX_DAYS, Refined};
///
/// const TOO_BIG: i32 = NAIVE_DATE_MAX_DAYS + 1;
/// let _ = Refined::<NaiveDate, DateAtMost<TOO_BIG>>::try_new(NaiveDate::MAX);
/// ```
pub struct DateAtMost<const MAX_DAYS_FROM_CE: i32>;

impl<const MAX_DAYS_FROM_CE: i32> SpecRule<NaiveDate> for DateAtMost<MAX_DAYS_FROM_CE> {
    type Error = DateError;

    open spec fn rule_wf() -> bool {
        NAIVE_DATE_MIN_DAYS <= MAX_DAYS_FROM_CE && MAX_DAYS_FROM_CE <= NAIVE_DATE_MAX_DAYS
    }

    open spec fn is_pure_filter() -> bool {
        true
    }

    open spec fn spec_admits(raw: int) -> bool {
        raw <= MAX_DAYS_FROM_CE as int
    }

    open spec fn spec_canon(raw: int) -> int {
        raw
    }

    open spec fn spec_carried(val: int) -> bool {
        val <= MAX_DAYS_FROM_CE as int
    }

    open spec fn spec_error(raw: int) -> int {
        raw
    }

    proof fn lemma_canon_carried(raw: int) {
    }

    proof fn lemma_carried_admits(val: int) {
    }

    proof fn lemma_carried_idempotent(val: int) {
    }
}

impl<const MAX_DAYS_FROM_CE: i32> Rule<NaiveDate> for DateAtMost<MAX_DAYS_FROM_CE> {
    #[inline]
    fn refine(raw: NaiveDate) -> (res: Result<NaiveDate, DateError>) {
        force_gate::<DateBoundGate<MAX_DAYS_FROM_CE>>();
        let days = naive_date_days_from_ce(raw);
        if DateDaysBound::at_most(MAX_DAYS_FROM_CE).contains(days) {
            Ok(raw)
        } else {
            Err(DateError::OutOfRange { value: raw })
        }
    }
}

impl<const MAX_DAYS_FROM_CE: i32> PureSealed<NaiveDate> for DateAtMost<MAX_DAYS_FROM_CE> {

}

impl<const MAX_DAYS_FROM_CE: i32> PureFilter<NaiveDate> for DateAtMost<MAX_DAYS_FROM_CE> {
    proof fn lemma_pure_filter(x: int) {
    }
}

// ─── DateInRange<MIN_DAYS_FROM_CE, MAX_DAYS_FROM_CE> ─────────────────────────
/// Closed proleptic Gregorian CE-day range `[MIN_DAYS_FROM_CE, MAX_DAYS_FROM_CE]`
/// over [`NaiveDate`].
///
/// Enforces `NAIVE_DATE_MIN_DAYS <= MIN_DAYS_FROM_CE <= MAX_DAYS_FROM_CE <= NAIVE_DATE_MAX_DAYS`
/// at compile time via [`DateRangeGate`] and delegates membership checking to
/// Layer 1's verified [`DateDaysBound`]:
///
/// ```
/// use chrono::{Datelike as _, NaiveDate};
/// use vs_core::{DateError, DateInRange, Refined};
///
/// // 2000-01-01 ..= 2100-12-31.
/// type ThisMillennium = DateInRange<730_120, 767_009>;
///
/// let ok = Refined::<NaiveDate, ThisMillennium>::try_new(
///     NaiveDate::from_ymd_opt(2050, 6, 15).unwrap(),
/// )
/// .unwrap();
/// assert_eq!(ok.as_inner().year(), 2050);
///
/// let bad = NaiveDate::from_ymd_opt(1999, 12, 31).unwrap();
/// assert_eq!(
///     Refined::<NaiveDate, ThisMillennium>::try_new(bad),
///     Err(DateError::OutOfRange { value: bad }),
/// );
/// ```
///
/// Inverted bounds (`MIN_DAYS_FROM_CE > MAX_DAYS_FROM_CE`) fail at compile time:
///
/// ```compile_fail,E0080
/// use chrono::NaiveDate;
/// use vs_core::{DateInRange, Refined};
///
/// let _ = Refined::<NaiveDate, DateInRange<767_009, 730_120>>::try_new(
///     NaiveDate::from_ymd_opt(2050, 1, 1).unwrap(),
/// );
/// ```
pub struct DateInRange<const MIN_DAYS_FROM_CE: i32, const MAX_DAYS_FROM_CE: i32>;

impl<const MIN_DAYS_FROM_CE: i32, const MAX_DAYS_FROM_CE: i32> SpecRule<NaiveDate> for DateInRange<
    MIN_DAYS_FROM_CE,
    MAX_DAYS_FROM_CE,
> {
    type Error = DateError;

    open spec fn rule_wf() -> bool {
        NAIVE_DATE_MIN_DAYS <= MIN_DAYS_FROM_CE && MIN_DAYS_FROM_CE <= MAX_DAYS_FROM_CE
            && MAX_DAYS_FROM_CE <= NAIVE_DATE_MAX_DAYS
    }

    open spec fn is_pure_filter() -> bool {
        true
    }

    open spec fn spec_admits(raw: int) -> bool {
        MIN_DAYS_FROM_CE as int <= raw && raw <= MAX_DAYS_FROM_CE as int
    }

    open spec fn spec_canon(raw: int) -> int {
        raw
    }

    open spec fn spec_carried(val: int) -> bool {
        MIN_DAYS_FROM_CE as int <= val && val <= MAX_DAYS_FROM_CE as int
    }

    open spec fn spec_error(raw: int) -> int {
        raw
    }

    proof fn lemma_canon_carried(raw: int) {
    }

    proof fn lemma_carried_admits(val: int) {
    }

    proof fn lemma_carried_idempotent(val: int) {
    }
}

impl<const MIN_DAYS_FROM_CE: i32, const MAX_DAYS_FROM_CE: i32> Rule<NaiveDate> for DateInRange<
    MIN_DAYS_FROM_CE,
    MAX_DAYS_FROM_CE,
> {
    #[inline]
    fn refine(raw: NaiveDate) -> (res: Result<NaiveDate, DateError>) {
        force_gate::<DateRangeGate<MIN_DAYS_FROM_CE, MAX_DAYS_FROM_CE>>();
        let bound = unwrap_proved_some(
            DateDaysBound::try_new(MIN_DAYS_FROM_CE, MAX_DAYS_FROM_CE).ok(),
        );
        let days = naive_date_days_from_ce(raw);
        if bound.contains(days) {
            Ok(raw)
        } else {
            Err(DateError::OutOfRange { value: raw })
        }
    }
}

impl<const MIN_DAYS_FROM_CE: i32, const MAX_DAYS_FROM_CE: i32> PureSealed<
    NaiveDate,
> for DateInRange<MIN_DAYS_FROM_CE, MAX_DAYS_FROM_CE> {

}

impl<const MIN_DAYS_FROM_CE: i32, const MAX_DAYS_FROM_CE: i32> PureFilter<
    NaiveDate,
> for DateInRange<MIN_DAYS_FROM_CE, MAX_DAYS_FROM_CE> {
    proof fn lemma_pure_filter(x: int) {
    }
}

// ─── Sealed Implies edges (`weaken`) ─────────────────────────────────────────
impl<const A: i32, const B: i32, const C: i32, const D: i32> EdgeSealed<
    NaiveDate,
    DateInRange<C, D>,
> for DateInRange<A, B> {

}

impl<const A: i32, const B: i32, const C: i32, const D: i32> Implies<
    NaiveDate,
    DateInRange<C, D>,
> for DateInRange<A, B> {
    type EdgeGate = DateRangeNarrowGate<A, B, C, D>;

    open spec fn edge_valid() -> bool {
        NAIVE_DATE_MIN_DAYS <= C && C <= A && B <= D && C <= D && D <= NAIVE_DATE_MAX_DAYS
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

impl<const A: i32, const B: i32, const C: i32> EdgeSealed<
    NaiveDate,
    DateAtLeast<C>,
> for DateInRange<A, B> {

}

impl<const A: i32, const B: i32, const C: i32> Implies<NaiveDate, DateAtLeast<C>> for DateInRange<
    A,
    B,
> {
    type EdgeGate = DateLowerNarrowGate<A, C>;

    open spec fn edge_valid() -> bool {
        NAIVE_DATE_MIN_DAYS <= C && C <= NAIVE_DATE_MAX_DAYS && C <= A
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

impl<const A: i32, const B: i32, const D: i32> EdgeSealed<NaiveDate, DateAtMost<D>> for DateInRange<
    A,
    B,
> {

}

impl<const A: i32, const B: i32, const D: i32> Implies<NaiveDate, DateAtMost<D>> for DateInRange<
    A,
    B,
> {
    type EdgeGate = DateUpperNarrowGate<B, D>;

    open spec fn edge_valid() -> bool {
        NAIVE_DATE_MIN_DAYS <= D && D <= NAIVE_DATE_MAX_DAYS && B <= D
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

impl<const A: i32, const C: i32> EdgeSealed<NaiveDate, DateAtLeast<C>> for DateAtLeast<A> {

}

impl<const A: i32, const C: i32> Implies<NaiveDate, DateAtLeast<C>> for DateAtLeast<A> {
    type EdgeGate = DateLowerNarrowGate<A, C>;

    open spec fn edge_valid() -> bool {
        NAIVE_DATE_MIN_DAYS <= C && C <= NAIVE_DATE_MAX_DAYS && C <= A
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

impl<const B: i32, const D: i32> EdgeSealed<NaiveDate, DateAtMost<D>> for DateAtMost<B> {

}

impl<const B: i32, const D: i32> Implies<NaiveDate, DateAtMost<D>> for DateAtMost<B> {
    type EdgeGate = DateUpperNarrowGate<B, D>;

    open spec fn edge_valid() -> bool {
        NAIVE_DATE_MIN_DAYS <= D && D <= NAIVE_DATE_MAX_DAYS && B <= D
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

// ─── Verified `SchemaValue` & `SchemaRule` (`IntScalarKind::Date`) ───────────
impl SchemaValue for NaiveDate {
    open spec fn to_schema_val(v: int) -> SpecSchemaValue {
        SpecSchemaValue::Date(v)
    }

    open spec fn spec_in_domain(v: int) -> bool {
        NAIVE_DATE_MIN_DAYS as int <= v && v <= NAIVE_DATE_MAX_DAYS as int
    }
}

impl SchemaEqValue for NaiveDate {
    proof fn lemma_schema_val_eq_exact(_a: int, _b: int) {
    }
}

impl SchemaOrdValue for NaiveDate {
    proof fn lemma_schema_val_lt_exact(_a: int, _b: int) {
    }
}

impl<const MIN_DAYS_FROM_CE: i32> SchemaRule<NaiveDate> for DateAtLeast<MIN_DAYS_FROM_CE> {
    open spec fn spec_schema() -> SpecSchema {
        SpecSchema::Interval(
            SpecScalarInterval::Int(
                SpecIntInterval {
                    kind: IntScalarKind::Date,
                    lo: Some(MIN_DAYS_FROM_CE as int),
                    hi: None,
                },
            ),
        )
    }

    #[expect(
        clippy::as_conversions,
        clippy::cast_lossless,
        reason = "Verus requires integer `as` widening inside verus!; i32 -> i128 is lossless"
    )]
    #[inline]
    fn schema() -> (s: Schema) {
        force_gate::<DateBoundGate<MIN_DAYS_FROM_CE>>();
        unwrap_proved_some(
            Schema::try_interval(IntScalarKind::Date, Some(MIN_DAYS_FROM_CE as i128), None).ok(),
        )
    }

    proof fn lemma_schema_exact(_v: int) {
    }
}

impl<const MAX_DAYS_FROM_CE: i32> SchemaRule<NaiveDate> for DateAtMost<MAX_DAYS_FROM_CE> {
    open spec fn spec_schema() -> SpecSchema {
        SpecSchema::Interval(
            SpecScalarInterval::Int(
                SpecIntInterval {
                    kind: IntScalarKind::Date,
                    lo: None,
                    hi: Some(MAX_DAYS_FROM_CE as int),
                },
            ),
        )
    }

    #[expect(
        clippy::as_conversions,
        clippy::cast_lossless,
        reason = "Verus requires integer `as` widening inside verus!; i32 -> i128 is lossless"
    )]
    #[inline]
    fn schema() -> (s: Schema) {
        force_gate::<DateBoundGate<MAX_DAYS_FROM_CE>>();
        unwrap_proved_some(
            Schema::try_interval(IntScalarKind::Date, None, Some(MAX_DAYS_FROM_CE as i128)).ok(),
        )
    }

    proof fn lemma_schema_exact(_v: int) {
    }
}

impl<const MIN_DAYS_FROM_CE: i32, const MAX_DAYS_FROM_CE: i32> SchemaRule<
    NaiveDate,
> for DateInRange<MIN_DAYS_FROM_CE, MAX_DAYS_FROM_CE> {
    open spec fn spec_schema() -> SpecSchema {
        SpecSchema::Interval(
            SpecScalarInterval::Int(
                SpecIntInterval {
                    kind: IntScalarKind::Date,
                    lo: Some(MIN_DAYS_FROM_CE as int),
                    hi: Some(MAX_DAYS_FROM_CE as int),
                },
            ),
        )
    }

    #[expect(
        clippy::as_conversions,
        clippy::cast_lossless,
        reason = "Verus requires integer `as` widening inside verus!; i32 -> i128 is lossless"
    )]
    #[inline]
    fn schema() -> (s: Schema) {
        force_gate::<DateRangeGate<MIN_DAYS_FROM_CE, MAX_DAYS_FROM_CE>>();
        unwrap_proved_some(
            Schema::try_interval(
                IntScalarKind::Date,
                Some(MIN_DAYS_FROM_CE as i128),
                Some(MAX_DAYS_FROM_CE as i128),
            ).ok(),
        )
    }

    proof fn lemma_schema_exact(_v: int) {
    }
}

} // verus!

// Pin `NAIVE_DATE_MIN_DAYS` and `NAIVE_DATE_MAX_DAYS` against `chrono::NaiveDate`
// at compile time so any upstream range drift fails compilation immediately.
const _: () = {
    assert!(
        matches!(
            NaiveDate::from_num_days_from_ce_opt(NAIVE_DATE_MIN_DAYS),
            Some(d) if d.to_epoch_days() == NaiveDate::MIN.to_epoch_days(),
        ),
        "NAIVE_DATE_MIN_DAYS must match chrono::NaiveDate::MIN",
    );
    assert!(
        NaiveDate::from_num_days_from_ce_opt(NAIVE_DATE_MIN_DAYS - 1).is_none(),
        "NAIVE_DATE_MIN_DAYS - 1 must lie outside chrono::NaiveDate",
    );
    assert!(
        matches!(
            NaiveDate::from_num_days_from_ce_opt(NAIVE_DATE_MAX_DAYS),
            Some(d) if d.to_epoch_days() == NaiveDate::MAX.to_epoch_days(),
        ),
        "NAIVE_DATE_MAX_DAYS must match chrono::NaiveDate::MAX",
    );
    assert!(
        NaiveDate::from_num_days_from_ce_opt(NAIVE_DATE_MAX_DAYS + 1).is_none(),
        "NAIVE_DATE_MAX_DAYS + 1 must lie outside chrono::NaiveDate",
    );
};

impl Display for DateError {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        let Self::OutOfRange { value } = *self;
        write!(f, "date {value} out of admissible range")
    }
}

impl Error for DateError {}

// ─── Serde `DeserializeRule` (`#[cfg(feature = "serde")]`) ───────────────────
//
// Uses `parse_then_refine` (converging on `Refined::try_new`, zero
// `Refined::from_proven`). `vs-core`'s `serde` feature forwards `chrono?/serde`
// so `Refined<NaiveDate, R>` and `refinement!` date newtypes serialize and
// deserialize cleanly whenever both `chrono` and `serde` are enabled
// (`ARC-L4-02`, `ARC-MIG-01`, `VS-CORE-06`).

#[cfg(feature = "serde")]
crate::deserialize_rule! {
    impl[const MIN_DAYS_FROM_CE: i32] DeserializeRule<NaiveDate>
    for DateAtLeast<MIN_DAYS_FROM_CE>
}

#[cfg(feature = "serde")]
crate::deserialize_rule! {
    impl[const MAX_DAYS_FROM_CE: i32] DeserializeRule<NaiveDate>
    for DateAtMost<MAX_DAYS_FROM_CE>
}

#[cfg(feature = "serde")]
crate::deserialize_rule! {
    impl[const MIN_DAYS_FROM_CE: i32, const MAX_DAYS_FROM_CE: i32] DeserializeRule<NaiveDate>
    for DateInRange<MIN_DAYS_FROM_CE, MAX_DAYS_FROM_CE>
}

// ─── Proptest `ArbitraryRule` (`#[cfg(feature = "proptest")]`) ───────────────
//
// Constructive, edge-biased generators over `[NAIVE_DATE_MIN_DAYS, NAIVE_DATE_MAX_DAYS]`
// with schema-fusion support for `And`/`All`/`Or`/`Any` conjunctions. Every
// generated `Refined<NaiveDate, R>` converges on `Refined::try_new` (zero
// `Refined::from_proven`).

#[cfg(feature = "proptest")]
#[inline]
const fn date_from_ce_days(days_from_ce: i32) -> NaiveDate {
    NaiveDate::from_num_days_from_ce_opt(days_from_ce)
        .expect("clamped CE day count must lie within NaiveDate::MIN..=NaiveDate::MAX")
}

#[cfg(feature = "proptest")]
fn date_edge_points(lo: i32, hi: i32) -> Vec<i32> {
    let mut edges = vec![lo];
    if lo < hi {
        edges.push(hi);
        let lo_next = lo
            .checked_add(1)
            .expect("NaiveDate CE days fit well inside i32");
        if lo_next < hi {
            edges.push(lo_next);
        }
        let hi_prev = hi
            .checked_sub(1)
            .expect("NaiveDate CE days fit well inside i32");
        if hi_prev > lo_next {
            edges.push(hi_prev);
        }
    }
    edges
}

#[cfg(feature = "proptest")]
fn edge_biased_date(lo: i32, hi: i32) -> BoxedStrategy<NaiveDate> {
    let edges = date_edge_points(lo, hi);
    prop_oneof![
        1 => proptest::sample::select(edges),
        3 => lo..=hi,
    ]
    .prop_map(date_from_ce_days)
    .boxed()
}

#[cfg(feature = "proptest")]
#[expect(
    clippy::unneeded_field_pattern,
    reason = "explicit field wildcards satisfy clippy::rest_pattern_accessible_field"
)]
fn collect_date_intervals(schema: &Schema, out: &mut Vec<(i128, i128)>) -> bool {
    let min_i128 = i128::from(NAIVE_DATE_MIN_DAYS);
    let max_i128 = i128::from(NAIVE_DATE_MAX_DAYS);
    match schema.view() {
        SchemaView::Interval(ScalarInterval::Int(iv)) if iv.kind() == IntScalarKind::Date => {
            out.push((iv.lo().unwrap_or(min_i128), iv.hi().unwrap_or(max_i128)));
            true
        }
        SchemaView::Union(branches) => {
            for branch in branches.as_slice() {
                if !collect_date_intervals(branch, out) {
                    return false;
                }
            }
            true
        }
        SchemaView::Empty
        | SchemaView::Interval(ScalarInterval::Int(_) | ScalarInterval::Float(_))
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

#[cfg(feature = "proptest")]
fn strategy_from_date_schema(schema: &Schema) -> Option<BoxedStrategy<NaiveDate>> {
    let mut pieces = Vec::new();
    if !collect_date_intervals(schema, &mut pieces) {
        return None;
    }
    let min_i128 = i128::from(NAIVE_DATE_MIN_DAYS);
    let max_i128 = i128::from(NAIVE_DATE_MAX_DAYS);
    let strategies: Vec<BoxedStrategy<NaiveDate>> = pieces
        .into_iter()
        .filter_map(|(lo, hi)| {
            let eff_lo = lo.max(min_i128);
            let eff_hi = hi.min(max_i128);
            (eff_lo <= eff_hi).then(|| {
                let lo_i32 = i32::try_from(eff_lo).expect("clamped CE day bound fits in i32");
                let hi_i32 = i32::try_from(eff_hi).expect("clamped CE day bound fits in i32");
                edge_biased_date(lo_i32, hi_i32)
            })
        })
        .collect();
    assert!(
        !strategies.is_empty(),
        "uninhabited date conjunction for NaiveDate::MIN..=NaiveDate::MAX",
    );
    Some(Union::new(strategies).boxed())
}

#[cfg(feature = "proptest")]
impl<const MIN_DAYS_FROM_CE: i32> ArbitraryRule<NaiveDate> for DateAtLeast<MIN_DAYS_FROM_CE> {
    type Strategy = BoxedStrategy<NaiveDate>;

    fn arbitrary_strategy() -> Self::Strategy {
        force_gate::<DateBoundGate<MIN_DAYS_FROM_CE>>();
        edge_biased_date(MIN_DAYS_FROM_CE, NAIVE_DATE_MAX_DAYS)
    }

    fn schema_hint() -> Option<Schema> {
        Some(Self::schema())
    }

    fn strategy_from_fused_schema(
        schema: &Schema,
        _profile: SizeProfile,
    ) -> Option<BoxedStrategy<NaiveDate>> {
        strategy_from_date_schema(schema)
    }
}

#[cfg(feature = "proptest")]
impl<const MAX_DAYS_FROM_CE: i32> ArbitraryRule<NaiveDate> for DateAtMost<MAX_DAYS_FROM_CE> {
    type Strategy = BoxedStrategy<NaiveDate>;

    fn arbitrary_strategy() -> Self::Strategy {
        force_gate::<DateBoundGate<MAX_DAYS_FROM_CE>>();
        edge_biased_date(NAIVE_DATE_MIN_DAYS, MAX_DAYS_FROM_CE)
    }

    fn schema_hint() -> Option<Schema> {
        Some(Self::schema())
    }

    fn strategy_from_fused_schema(
        schema: &Schema,
        _profile: SizeProfile,
    ) -> Option<BoxedStrategy<NaiveDate>> {
        strategy_from_date_schema(schema)
    }
}

#[cfg(feature = "proptest")]
impl<const MIN_DAYS_FROM_CE: i32, const MAX_DAYS_FROM_CE: i32> ArbitraryRule<NaiveDate>
    for DateInRange<MIN_DAYS_FROM_CE, MAX_DAYS_FROM_CE>
{
    type Strategy = BoxedStrategy<NaiveDate>;

    fn arbitrary_strategy() -> Self::Strategy {
        force_gate::<DateRangeGate<MIN_DAYS_FROM_CE, MAX_DAYS_FROM_CE>>();
        edge_biased_date(MIN_DAYS_FROM_CE, MAX_DAYS_FROM_CE)
    }

    fn schema_hint() -> Option<Schema> {
        Some(Self::schema())
    }

    fn strategy_from_fused_schema(
        schema: &Schema,
        _profile: SizeProfile,
    ) -> Option<BoxedStrategy<NaiveDate>> {
        strategy_from_date_schema(schema)
    }
}

#[cfg(test)]
#[expect(
    clippy::unwrap_used,
    clippy::disallowed_methods,
    reason = "explicit in test code"
)]
mod tests {
    use alloc::string::ToString as _;
    use chrono::NaiveDate;
    use core::cmp::Ordering;
    use core::error::Error as _;

    use crate::admitted_set;
    use crate::algebra::schema::{IntScalarKind, Schema, SchemaRule};
    use crate::composition::And;
    use crate::kernel::carrier::Refined;
    use crate::kernel::traits::{Rule as _, VerifiedClone as _, VerifiedEq as _, VerifiedOrd as _};

    use super::{
        DateAtLeast, DateAtMost, DateError, DateInRange, NAIVE_DATE_MAX_DAYS, NAIVE_DATE_MIN_DAYS,
    };

    const Y2K: i32 = 730_120; // 2000-01-01
    const CENTURY_END: i32 = 767_009; // 2100-12-31
    const LEAP_2024: i32 = 738_945; // 2024-02-29

    fn ymd(year: i32, month: u32, day: u32) -> NaiveDate {
        NaiveDate::from_ymd_opt(year, month, day).unwrap()
    }

    #[test]
    fn naive_date_verified_clone_eq_and_ord_cover_all_branches() {
        let a = ymd(2000, 1, 1);
        let b = ymd(2024, 2, 29);

        assert_eq!(a.verified_clone(), a);
        assert!(a.verified_eq(&a));
        assert!(!a.verified_eq(&b));

        assert_eq!(a.verified_cmp(&b), Ordering::Less);
        assert_eq!(b.verified_cmp(&a), Ordering::Greater);
        assert_eq!(a.verified_cmp(&a), Ordering::Equal);
    }

    #[test]
    fn date_at_least_boundary_checks() {
        type SinceY2K = DateAtLeast<Y2K>;
        type AnyDate = DateAtLeast<NAIVE_DATE_MIN_DAYS>;

        assert_eq!(
            *Refined::<NaiveDate, SinceY2K>::try_new(ymd(2000, 1, 1))
                .unwrap()
                .as_inner(),
            ymd(2000, 1, 1),
        );
        assert_eq!(
            *Refined::<NaiveDate, SinceY2K>::try_new(NaiveDate::MAX)
                .unwrap()
                .as_inner(),
            NaiveDate::MAX,
        );

        let below = ymd(1999, 12, 31);
        assert_eq!(
            Refined::<NaiveDate, SinceY2K>::try_new(below).unwrap_err(),
            DateError::OutOfRange { value: below },
        );
        assert!(SinceY2K::accepts(ymd(2000, 1, 1)));
        assert!(!SinceY2K::accepts(below));

        assert_eq!(
            *Refined::<NaiveDate, AnyDate>::try_new(NaiveDate::MIN)
                .unwrap()
                .as_inner(),
            NaiveDate::MIN,
        );
    }

    #[test]
    fn date_at_most_boundary_checks() {
        type ThisCentury = DateAtMost<CENTURY_END>;
        type AnyDate = DateAtMost<NAIVE_DATE_MAX_DAYS>;

        assert_eq!(
            *Refined::<NaiveDate, ThisCentury>::try_new(ymd(2100, 12, 31))
                .unwrap()
                .as_inner(),
            ymd(2100, 12, 31),
        );
        assert_eq!(
            *Refined::<NaiveDate, ThisCentury>::try_new(NaiveDate::MIN)
                .unwrap()
                .as_inner(),
            NaiveDate::MIN,
        );

        let above = ymd(2101, 1, 1);
        assert_eq!(
            Refined::<NaiveDate, ThisCentury>::try_new(above).unwrap_err(),
            DateError::OutOfRange { value: above },
        );
        assert!(ThisCentury::accepts(ymd(2100, 12, 31)));
        assert!(!ThisCentury::accepts(above));

        assert_eq!(
            *Refined::<NaiveDate, AnyDate>::try_new(NaiveDate::MAX)
                .unwrap()
                .as_inner(),
            NaiveDate::MAX,
        );
    }

    #[test]
    fn date_in_range_boundary_and_singleton_checks() {
        type Mill = DateInRange<Y2K, CENTURY_END>;
        type LeapOnly = DateInRange<LEAP_2024, LEAP_2024>;

        assert_eq!(
            *Refined::<NaiveDate, Mill>::try_new(ymd(2000, 1, 1))
                .unwrap()
                .as_inner(),
            ymd(2000, 1, 1),
        );
        assert_eq!(
            *Refined::<NaiveDate, Mill>::try_new(ymd(2024, 2, 29))
                .unwrap()
                .as_inner(),
            ymd(2024, 2, 29),
        );
        assert_eq!(
            *Refined::<NaiveDate, Mill>::try_new(ymd(2100, 12, 31))
                .unwrap()
                .as_inner(),
            ymd(2100, 12, 31),
        );

        let below = ymd(1999, 12, 31);
        assert_eq!(
            Refined::<NaiveDate, Mill>::try_new(below).unwrap_err(),
            DateError::OutOfRange { value: below },
        );
        let above = ymd(2101, 1, 1);
        assert_eq!(
            Refined::<NaiveDate, Mill>::try_new(above).unwrap_err(),
            DateError::OutOfRange { value: above },
        );

        assert_eq!(
            *Refined::<NaiveDate, LeapOnly>::try_new(ymd(2024, 2, 29))
                .unwrap()
                .as_inner(),
            ymd(2024, 2, 29),
        );
        assert_eq!(
            Refined::<NaiveDate, LeapOnly>::try_new(ymd(2024, 2, 28)).unwrap_err(),
            DateError::OutOfRange {
                value: ymd(2024, 2, 28),
            },
        );
        assert_eq!(
            Refined::<NaiveDate, LeapOnly>::try_new(ymd(2024, 3, 1)).unwrap_err(),
            DateError::OutOfRange {
                value: ymd(2024, 3, 1),
            },
        );
    }

    #[test]
    fn date_error_traits_and_display() {
        let e1 = DateError::OutOfRange {
            value: ymd(1999, 12, 31),
        };
        let e2 = DateError::OutOfRange {
            value: ymd(2000, 1, 1),
        };
        assert_eq!(e1.verified_clone(), e1);
        assert!(e1.verified_eq(&e1));
        assert!(!e1.verified_eq(&e2));
        assert_eq!(e1.to_string(), "date 1999-12-31 out of admissible range");
        assert!(e1.source().is_none());
    }

    #[test]
    fn date_implies_weaken_edges_preserve_values() {
        let d =
            Refined::<NaiveDate, DateInRange<737_425, 741_442>>::try_new(ymd(2024, 5, 28)).unwrap();
        let wider: Refined<NaiveDate, DateInRange<Y2K, CENTURY_END>> = d.weaken();
        assert_eq!(*wider.as_inner(), ymd(2024, 5, 28));

        let lower: Refined<NaiveDate, DateAtLeast<Y2K>> = wider.weaken();
        assert_eq!(*lower.as_inner(), ymd(2024, 5, 28));
        let lower_wide: Refined<NaiveDate, DateAtLeast<1>> = lower.weaken();
        assert_eq!(*lower_wide.as_inner(), ymd(2024, 5, 28));

        let upper: Refined<NaiveDate, DateAtMost<CENTURY_END>> = wider.weaken();
        assert_eq!(*upper.as_inner(), ymd(2024, 5, 28));
        let upper_wide: Refined<NaiveDate, DateAtMost<NAIVE_DATE_MAX_DAYS>> = upper.weaken();
        assert_eq!(*upper_wide.as_inner(), ymd(2024, 5, 28));
    }

    #[test]
    fn date_schema_rules_and_admitted_set_match_expected_intervals() {
        assert_eq!(
            <DateAtLeast<Y2K> as SchemaRule<NaiveDate>>::schema(),
            Schema::try_interval(IntScalarKind::Date, Some(i128::from(Y2K)), None).unwrap(),
        );
        assert_eq!(
            <DateAtMost<CENTURY_END> as SchemaRule<NaiveDate>>::schema(),
            Schema::try_interval(IntScalarKind::Date, None, Some(i128::from(CENTURY_END))).unwrap(),
        );
        assert_eq!(
            <DateInRange<Y2K, CENTURY_END> as SchemaRule<NaiveDate>>::schema(),
            Schema::try_interval(
                IntScalarKind::Date,
                Some(i128::from(Y2K)),
                Some(i128::from(CENTURY_END)),
            )
            .unwrap(),
        );
        assert_eq!(
            <And<DateAtLeast<Y2K>, DateAtMost<CENTURY_END>> as SchemaRule<NaiveDate>>::schema(),
            <DateInRange<Y2K, CENTURY_END> as SchemaRule<NaiveDate>>::schema(),
        );

        let desc = admitted_set!(NaiveDate, DateInRange<Y2K, CENTURY_END>);
        assert_eq!(desc, "date(days from CE) in 730120..=767009");
    }

    #[cfg(feature = "serde")]
    #[test]
    fn date_rules_serde_round_trip_and_reject_out_of_range() {
        let lo_val: Refined<NaiveDate, DateAtLeast<Y2K>> =
            serde_json::from_str(r#""2000-01-01""#).unwrap();
        assert_eq!(serde_json::to_string(&lo_val).unwrap(), r#""2000-01-01""#);
        let lo_err =
            serde_json::from_str::<Refined<NaiveDate, DateAtLeast<Y2K>>>(r#""1999-12-31""#)
                .unwrap_err();
        assert!(
            lo_err
                .to_string()
                .contains("date 1999-12-31 out of admissible range"),
        );

        let hi_val: Refined<NaiveDate, DateAtMost<CENTURY_END>> =
            serde_json::from_str(r#""2100-12-31""#).unwrap();
        assert_eq!(serde_json::to_string(&hi_val).unwrap(), r#""2100-12-31""#);
        let hi_err =
            serde_json::from_str::<Refined<NaiveDate, DateAtMost<CENTURY_END>>>(r#""2101-01-01""#)
                .unwrap_err();
        assert!(
            hi_err
                .to_string()
                .contains("date 2101-01-01 out of admissible range"),
        );

        let range_val: Refined<NaiveDate, DateInRange<Y2K, CENTURY_END>> =
            serde_json::from_str(r#""2024-02-29""#).unwrap();
        assert_eq!(
            serde_json::to_string(&range_val).unwrap(),
            r#""2024-02-29""#,
        );
        let range_err = serde_json::from_str::<Refined<NaiveDate, DateInRange<Y2K, CENTURY_END>>>(
            r#""1999-12-31""#,
        )
        .unwrap_err();
        assert!(
            range_err
                .to_string()
                .contains("date 1999-12-31 out of admissible range"),
        );

        // Malformed ISO date syntax is rejected by chrono's wire parser before refine.
        let bad_iso = serde_json::from_str::<Refined<NaiveDate, DateInRange<Y2K, CENTURY_END>>>(
            r#""2023-02-29""#,
        )
        .unwrap_err();
        assert!(bad_iso.is_data());
    }

    #[cfg(feature = "proptest")]
    mod proptest_and_schema_oracle {
        use alloc::vec;
        use chrono::{Datelike as _, NaiveDate};
        use proptest::strategy::{Strategy as _, ValueTree as _};
        use proptest::test_runner::TestRunner;

        use crate::algebra::schema::{IntScalarKind, Schema, SchemaRule};
        use crate::algebra::size_profile::SizeProfile;
        use crate::boundary::proptest::ArbitraryRule;
        use crate::boundary::testing::{
            SchemaProbe, assert_schema_boundary_matrix, prop_rule_schema_cross_check,
        };
        use crate::composition::{And, Or};
        use crate::kernel::carrier::Refined;

        use super::super::{
            DateAtLeast, DateAtMost, DateInRange, NAIVE_DATE_MAX_DAYS, NAIVE_DATE_MIN_DAYS,
            date_edge_points, date_from_ce_days, strategy_from_date_schema,
        };
        use super::{CENTURY_END, LEAP_2024, Y2K};

        #[expect(
            clippy::trivially_copy_pass_by_ref,
            reason = "matches testing::assert_schema_boundary_matrix fn(&T) signature"
        )]
        fn embed_date(value: &NaiveDate) -> SchemaProbe {
            SchemaProbe::Int {
                kind: IntScalarKind::Date,
                value: i128::from(value.num_days_from_ce()),
            }
        }

        #[expect(
            clippy::unneeded_field_pattern,
            reason = "explicit field wildcards satisfy clippy::rest_pattern_accessible_field"
        )]
        fn extract_date(probe: &SchemaProbe) -> Option<NaiveDate> {
            match probe {
                SchemaProbe::Int {
                    kind: IntScalarKind::Date,
                    value,
                } => i32::try_from(*value)
                    .ok()
                    .and_then(NaiveDate::from_num_days_from_ce_opt),
                SchemaProbe::Int {
                    kind:
                        IntScalarKind::Integer
                        | IntScalarKind::Duration
                        | IntScalarKind::DateTime
                        | IntScalarKind::Decimal { scale: _ },
                    value: _,
                }
                | SchemaProbe::Float(_)
                | SchemaProbe::Str(_)
                | SchemaProbe::Collection(_) => None,
            }
        }

        fn raw_date_strategy() -> impl proptest::strategy::Strategy<Value = NaiveDate> {
            (NAIVE_DATE_MIN_DAYS..=NAIVE_DATE_MAX_DAYS).prop_map(date_from_ce_days)
        }

        #[test]
        fn date_edge_points_handles_singleton_adjacent_and_interior_spans() {
            assert_eq!(date_edge_points(5, 5), vec![5]);
            assert_eq!(date_edge_points(5, 6), vec![5, 6]);
            assert_eq!(date_edge_points(5, 7), vec![5, 7, 6]);
            assert_eq!(date_edge_points(5, 8), vec![5, 8, 6, 7]);
        }

        #[test]
        fn schema_boundary_matrices_and_cross_checks_for_date_rules() {
            assert_schema_boundary_matrix::<NaiveDate, DateAtLeast<Y2K>, _, _>(
                embed_date,
                extract_date,
            );
            assert_schema_boundary_matrix::<NaiveDate, DateAtMost<CENTURY_END>, _, _>(
                embed_date,
                extract_date,
            );
            assert_schema_boundary_matrix::<NaiveDate, DateInRange<Y2K, CENTURY_END>, _, _>(
                embed_date,
                extract_date,
            );
            assert_schema_boundary_matrix::<NaiveDate, DateInRange<LEAP_2024, LEAP_2024>, _, _>(
                embed_date,
                extract_date,
            );
            assert_schema_boundary_matrix::<NaiveDate, DateAtLeast<NAIVE_DATE_MIN_DAYS>, _, _>(
                embed_date,
                extract_date,
            );
            assert_schema_boundary_matrix::<NaiveDate, DateAtMost<NAIVE_DATE_MAX_DAYS>, _, _>(
                embed_date,
                extract_date,
            );

            prop_rule_schema_cross_check::<NaiveDate, DateAtLeast<Y2K>, _, _>(
                raw_date_strategy(),
                embed_date,
            );
            prop_rule_schema_cross_check::<NaiveDate, DateAtMost<CENTURY_END>, _, _>(
                raw_date_strategy(),
                embed_date,
            );
            prop_rule_schema_cross_check::<NaiveDate, DateInRange<Y2K, CENTURY_END>, _, _>(
                raw_date_strategy(),
                embed_date,
            );
            prop_rule_schema_cross_check::<NaiveDate, DateInRange<0, 1>, _, _>(
                raw_date_strategy(),
                embed_date,
            );
        }

        #[test]
        fn arbitrary_date_and_fused_conjunctions_sample_admissible_values() {
            let mut runner = TestRunner::deterministic();

            for _ in 0..32 {
                let d1 = proptest::arbitrary::any::<Refined<NaiveDate, DateAtLeast<Y2K>>>()
                    .new_tree(&mut runner)
                    .unwrap()
                    .current();
                assert!(d1.as_inner().num_days_from_ce() >= Y2K);

                let d2 = proptest::arbitrary::any::<Refined<NaiveDate, DateAtMost<CENTURY_END>>>()
                    .new_tree(&mut runner)
                    .unwrap()
                    .current();
                assert!(d2.as_inner().num_days_from_ce() <= CENTURY_END);

                let d3 =
                    proptest::arbitrary::any::<Refined<NaiveDate, DateInRange<Y2K, CENTURY_END>>>()
                        .new_tree(&mut runner)
                        .unwrap()
                        .current();
                assert!((Y2K..=CENTURY_END).contains(&d3.as_inner().num_days_from_ce()));

                let singleton = proptest::arbitrary::any::<
                    Refined<NaiveDate, DateInRange<LEAP_2024, LEAP_2024>>,
                >()
                .new_tree(&mut runner)
                .unwrap()
                .current();
                assert_eq!(singleton.as_inner().num_days_from_ce(), LEAP_2024);

                let fused = proptest::arbitrary::any::<
                    Refined<NaiveDate, And<DateAtLeast<Y2K>, DateAtMost<CENTURY_END>>>,
                >()
                .new_tree(&mut runner)
                .unwrap()
                .current();
                assert!((Y2K..=CENTURY_END).contains(&fused.as_inner().num_days_from_ce()));

                let union_fused = proptest::arbitrary::any::<
                    Refined<
                        NaiveDate,
                        And<
                            Or<DateInRange<730_120, 730_130>, DateInRange<730_200, 730_210>>,
                            Or<DateAtLeast<730_125>, DateAtLeast<730_125>>,
                        >,
                    >,
                >()
                .new_tree(&mut runner)
                .unwrap()
                .current();
                let days = union_fused.as_inner().num_days_from_ce();
                assert!((730_125..=730_130).contains(&days) | (730_200..=730_210).contains(&days));
            }
        }

        #[test]
        fn strategy_from_date_schema_handles_unions_and_rejects_non_date_schemas() {
            let int_schema =
                Schema::try_interval(IntScalarKind::Integer, Some(0), Some(10)).unwrap();
            let date_a =
                Schema::try_interval(IntScalarKind::Date, Some(730_120), Some(730_130)).unwrap();
            let date_b =
                Schema::try_interval(IntScalarKind::Date, Some(730_200), Some(730_210)).unwrap();
            let date_union = Schema::union_pair(date_a.clone(), date_b);
            assert_eq!(
                <DateAtLeast<Y2K> as ArbitraryRule<NaiveDate>>::schema_hint(),
                Some(<DateAtLeast<Y2K> as SchemaRule<NaiveDate>>::schema()),
            );
            assert_eq!(
                <DateAtMost<CENTURY_END> as ArbitraryRule<NaiveDate>>::schema_hint(),
                Some(<DateAtMost<CENTURY_END> as SchemaRule<NaiveDate>>::schema()),
            );
            assert_eq!(
                <DateInRange<Y2K, CENTURY_END> as ArbitraryRule<NaiveDate>>::schema_hint(),
                Some(<DateInRange<Y2K, CENTURY_END> as SchemaRule<NaiveDate>>::schema()),
            );

            let mut runner = TestRunner::deterministic();
            for strat in [
                <DateAtLeast<Y2K> as ArbitraryRule<NaiveDate>>::strategy_from_fused_schema(
                    &date_a,
                    SizeProfile::FULL_BOUNDARY,
                )
                .expect("DateAtLeast must build strategy from Date schema"),
                <DateAtMost<CENTURY_END> as ArbitraryRule<NaiveDate>>::strategy_from_fused_schema(
                    &date_a,
                    SizeProfile::FULL_BOUNDARY,
                )
                .expect("DateAtMost must build strategy from Date schema"),
                <DateInRange<Y2K, CENTURY_END> as ArbitraryRule<NaiveDate>>::strategy_from_fused_schema(
                    &date_a,
                    SizeProfile::FULL_BOUNDARY,
                )
                .expect("DateInRange must build strategy from Date schema"),
            ] {
                let d = strat.new_tree(&mut runner).unwrap().current();
                assert!((730_120..=730_130).contains(&d.num_days_from_ce()));
            }

            let mixed_union = Schema::union_pair(date_a, int_schema.clone());

            let union_strat =
                strategy_from_date_schema(&date_union).expect("pure date union must build");
            for _ in 0..16 {
                let d = union_strat.new_tree(&mut runner).unwrap().current();
                let days = d.num_days_from_ce();
                assert!((730_120..=730_130).contains(&days) | (730_200..=730_210).contains(&days));
            }

            assert!(extract_date(&SchemaProbe::int(0)).is_none());
            assert!(strategy_from_date_schema(&Schema::empty()).is_none());
            assert!(strategy_from_date_schema(&int_schema).is_none());
            assert!(strategy_from_date_schema(&mixed_union).is_none());
            assert!(
                <DateAtLeast<Y2K> as ArbitraryRule<NaiveDate>>::strategy_from_fused_schema(
                    &int_schema,
                    SizeProfile::FULL_BOUNDARY,
                )
                .is_none()
            );
            assert!(
                <DateAtMost<CENTURY_END> as ArbitraryRule<NaiveDate>>::strategy_from_fused_schema(
                    &int_schema,
                    SizeProfile::FULL_BOUNDARY,
                )
                .is_none()
            );
            assert!(
                <DateInRange<Y2K, CENTURY_END> as ArbitraryRule<NaiveDate>>::strategy_from_fused_schema(
                    &int_schema,
                    SizeProfile::FULL_BOUNDARY,
                )
                .is_none()
            );
        }

        #[test]
        #[should_panic(expected = "uninhabited And conjunction: empty schema intersection")]
        fn disjoint_date_conjunction_panics_loudly() {
            drop(proptest::arbitrary::any::<
                Refined<NaiveDate, And<DateAtLeast<CENTURY_END>, DateAtMost<Y2K>>>,
            >());
        }

        #[test]
        #[should_panic(
            expected = "uninhabited date conjunction for NaiveDate::MIN..=NaiveDate::MAX"
        )]
        fn out_of_naive_date_domain_schema_panics_loudly() {
            let beyond_max = Schema::try_interval(
                IntScalarKind::Date,
                Some(i128::from(NAIVE_DATE_MAX_DAYS) + 1),
                None,
            )
            .unwrap();
            drop(strategy_from_date_schema(&beyond_max));
        }
    }
}
