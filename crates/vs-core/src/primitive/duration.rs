//! Layer 1 `core::time::Duration` comparison laws and nanosecond range rules
//! (`ARC-L1-04`, `VS-PRIM-05`, `VS-VERUS-02`, `VS-VERUS-04`).
//!
//! Provides:
//!
//! - Model-faithful [`VerifiedEq`] and strict total [`VerifiedOrd`] for
//!   [`core::time::Duration`], built solely above [`crate::trusted_std`]'s
//!   whole-second and sub-second nanosecond projections with zero additional
//!   TCB bridges.
//! - Lossless, Verus-proved `u128 -> (u64, u32)` conversion
//!   ([`checked_duration_from_nanos`]) bounded by [`DURATION_MAX_NANOS`].
//! - Pure-filter range rules [`DurationAtLeast`], [`DurationAtMost`], and
//!   [`DurationInRange`] with sealed compile-time [`Gate`] enforcement and the
//!   flat [`DurationError`] type.

use crate::composition::And;
use crate::kernel::laws::PureFilter;
use crate::kernel::sealed::PureSealed;
use crate::kernel::traits::{
    Model, Rule, SpecRule, StableModel, VerifiedClone, VerifiedEq, VerifiedOrd,
};
use crate::trusted_std::{
    Gate, duration_as_secs, duration_new, duration_subsec_nanos, force_gate, sealed::GateSealed,
};
use core::cmp::Ordering;
use core::error::Error;
use core::fmt::{self, Display, Formatter};
use core::time::Duration;
use vstd::prelude::*;

verus! {

/// Nanoseconds in one whole second (`10^9`).
pub const NANOS_PER_SEC: u128 = 1_000_000_000;

/// Maximum representable `core::time::Duration` in total nanoseconds
/// (`u64::MAX * 1_000_000_000 + 999_999_999 == Duration::MAX.as_nanos()`).
pub const DURATION_MAX_NANOS: u128 = 18_446_744_073_709_551_615_999_999_999;

// ─── Duration VerifiedEq & VerifiedOrd laws ──────────────────────────────────
impl VerifiedEq for Duration {
    #[inline]
    fn verified_eq(&self, other: &Self) -> (eq: bool) {
        let s1 = duration_as_secs(*self);
        let n1 = duration_subsec_nanos(*self);
        let s2 = duration_as_secs(*other);
        let n2 = duration_subsec_nanos(*other);
        s1 == s2 && n1 == n2
    }
}

impl VerifiedOrd for Duration {
    open spec fn spec_lt(a: int, b: int) -> bool {
        a < b
    }

    proof fn lemma_ord_irreflexive(a: int) {
    }

    proof fn lemma_ord_transitive(a: int, b: int, c: int) {
    }

    proof fn lemma_ord_total(a: int, b: int) {
    }

    #[inline]
    fn verified_cmp(&self, other: &Self) -> (ord: Ordering) {
        let s1 = duration_as_secs(*self);
        let n1 = duration_subsec_nanos(*self);
        let s2 = duration_as_secs(*other);
        let n2 = duration_subsec_nanos(*other);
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

// ─── Lossless u128 -> (u64, u32) -> Duration conversion ──────────────────────
/// Losslessly decompose a valid `u128` nanosecond count (`<= DURATION_MAX_NANOS`)
/// into `(whole_secs: u64, subsec_nanos: u32)` with `subsec_nanos < 1_000_000_000`.
#[inline]
#[must_use]
pub const fn nanos_to_secs_subsec(nanos: u128) -> (parts: (u64, u32))
    requires
        nanos <= DURATION_MAX_NANOS,
    ensures
        parts.1 < 1_000_000_000,
        (parts.0 as int) * 1_000_000_000 + (parts.1 as int) == nanos as int,
{
    #[expect(
        clippy::integer_division,
        clippy::integer_division_remainder_used,
        reason = "Euclidean quotient by constant 1_000_000_000 is exact whole seconds"
    )]
    let secs_wide = nanos / NANOS_PER_SEC;
    #[expect(
        clippy::integer_division_remainder_used,
        reason = "Euclidean remainder by constant 1_000_000_000 is exact sub-second nanoseconds"
    )]
    let subsec_wide = nanos % NANOS_PER_SEC;
    #[expect(
        clippy::as_conversions,
        clippy::cast_possible_truncation,
        reason = "Verus proves nanos <= DURATION_MAX_NANOS implies secs_wide <= u64::MAX"
    )]
    let secs = secs_wide as u64;
    #[expect(
        clippy::as_conversions,
        reason = "Verus proves subsec_wide < 1_000_000_000 <= u32::MAX"
    )]
    let subsec = subsec_wide as u32;
    (secs, subsec)
}

/// Construct a [`Duration`] from a statically bounded `u128` nanosecond count.
#[inline]
const fn duration_from_valid_nanos(nanos: u128) -> (out: Duration)
    requires
        nanos <= DURATION_MAX_NANOS,
    ensures
        out.model() == nanos as int,
{
    let (secs, subsec) = nanos_to_secs_subsec(nanos);
    duration_new(secs, subsec)
}

/// Fallibly convert a `u128` total-nanosecond count into a [`Duration`].
///
/// Returns `None` when `nanos > DURATION_MAX_NANOS`, and `Some(d)` with
/// `d.as_nanos() == nanos` otherwise.
#[inline]
#[must_use]
pub const fn checked_duration_from_nanos(nanos: u128) -> (out: Option<Duration>)
    ensures
        out.is_some() <==> (nanos <= DURATION_MAX_NANOS),
        match out {
            Some(d) => d.model() == nanos as int,
            None => nanos > DURATION_MAX_NANOS,
        },
{
    if nanos > DURATION_MAX_NANOS {
        None
    } else {
        Some(duration_from_valid_nanos(nanos))
    }
}

// ─── Sealed compile-time bound gates ─────────────────────────────────────────
/// Sealed compile-time gate enforcing `NANOS <= DURATION_MAX_NANOS`.
pub struct DurationBoundGate<const NANOS: u128>;

impl<const NANOS: u128> GateSealed for DurationBoundGate<NANOS> {

}

impl<const NANOS: u128> Gate for DurationBoundGate<NANOS> {
    #[verifier::external_body]
    const VALID: () =
        assert!(
        NANOS <= DURATION_MAX_NANOS,
        "duration bound exceeds core::time::Duration::MAX"
    );

    open spec fn gate_wf() -> bool {
        NANOS <= DURATION_MAX_NANOS
    }
}

/// Sealed compile-time gate enforcing `MIN_NANOS <= MAX_NANOS <= DURATION_MAX_NANOS`.
pub struct DurationRangeGate<const MIN_NANOS: u128, const MAX_NANOS: u128>;

impl<const MIN_NANOS: u128, const MAX_NANOS: u128> GateSealed for DurationRangeGate<
    MIN_NANOS,
    MAX_NANOS,
> {

}

impl<const MIN_NANOS: u128, const MAX_NANOS: u128> Gate for DurationRangeGate<
    MIN_NANOS,
    MAX_NANOS,
> {
    #[verifier::external_body]
    const VALID: () = {
        assert!(
            MIN_NANOS <= DURATION_MAX_NANOS,
            "DurationInRange: MIN_NANOS exceeds core::time::Duration::MAX"
        );
        assert!(
            MAX_NANOS <= DURATION_MAX_NANOS,
            "DurationInRange: MAX_NANOS exceeds core::time::Duration::MAX"
        );
        assert!(
            MIN_NANOS <= MAX_NANOS,
            "DurationInRange: MIN_NANOS must be <= MAX_NANOS"
        );
    };

    open spec fn gate_wf() -> bool {
        MIN_NANOS <= MAX_NANOS && MAX_NANOS <= DURATION_MAX_NANOS
    }
}

// ─── Flat domain error ───────────────────────────────────────────────────────
/// Flat domain error for [`Duration`] rules (`VS-CORE-05`, `VS-PRIM-05`).
///
/// Models injectively as `int` (total nanoseconds of the offending `Duration`),
/// since `OutOfRange` is the unique variant and `Duration::model` is injective.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
#[verifier::allow(autoderive_clone_without_spec)]
pub enum DurationError {
    /// Value is outside the admissible closed range. Returned by
    /// [`DurationAtLeast`], [`DurationAtMost`], and [`DurationInRange`].
    OutOfRange {
        /// Offending duration value.
        value: Duration,
    },
}

impl Model for DurationError {
    type M = int;

    open spec fn model(&self) -> int {
        match *self {
            Self::OutOfRange { value } => value.model(),
        }
    }
}

impl StableModel for DurationError {

}

impl VerifiedClone for DurationError {
    #[inline]
    fn verified_clone(&self) -> (out: Self) {
        *self
    }
}

impl VerifiedEq for DurationError {
    #[inline]
    fn verified_eq(&self, other: &Self) -> (eq: bool) {
        let Self::OutOfRange { value: lhs } = self;
        let Self::OutOfRange { value: rhs } = other;
        lhs.verified_eq(rhs)
    }
}

// ─── DurationAtLeast<MIN_NANOS> ──────────────────────────────────────────────
/// Reject durations strictly shorter than `MIN_NANOS` total nanoseconds.
///
/// `MIN_NANOS` must satisfy `MIN_NANOS <= DURATION_MAX_NANOS`, enforced at
/// compile time via [`DurationBoundGate`]:
///
/// ```
/// use core::time::Duration;
/// use vs_core::{DurationAtLeast, DurationError, Refined};
///
/// type MinBackoff = DurationAtLeast<250_000_000>;
/// let ok = Refined::<Duration, MinBackoff>::try_new(Duration::from_secs(1)).unwrap();
/// assert_eq!(ok.as_inner().as_nanos(), 1_000_000_000);
///
/// let bad = Duration::from_millis(100);
/// let err = Refined::<Duration, MinBackoff>::try_new(bad).unwrap_err();
/// assert_eq!(err, DurationError::OutOfRange { value: bad });
/// ```
///
/// A bound exceeding `Duration::MAX.as_nanos()` fails at compile time:
///
/// ```compile_fail
/// use core::time::Duration;
/// use vs_core::{DURATION_MAX_NANOS, DurationAtLeast, Refined};
///
/// const TOO_BIG: u128 = DURATION_MAX_NANOS + 1;
/// let _ = Refined::<Duration, DurationAtLeast<TOO_BIG>>::try_new(Duration::ZERO);
/// ```
pub struct DurationAtLeast<const MIN_NANOS: u128>;

impl<const MIN_NANOS: u128> SpecRule<Duration> for DurationAtLeast<MIN_NANOS> {
    type Error = DurationError;

    open spec fn rule_wf() -> bool {
        MIN_NANOS <= DURATION_MAX_NANOS
    }

    open spec fn is_pure_filter() -> bool {
        true
    }

    open spec fn spec_admits(raw: int) -> bool {
        raw >= MIN_NANOS as int
    }

    open spec fn spec_canon(raw: int) -> int {
        raw
    }

    open spec fn spec_carried(val: int) -> bool {
        val >= MIN_NANOS as int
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

impl<const MIN_NANOS: u128> Rule<Duration> for DurationAtLeast<MIN_NANOS> {
    #[inline]
    fn refine(raw: Duration) -> (res: Result<Duration, DurationError>) {
        force_gate::<DurationBoundGate<MIN_NANOS>>();
        let bound = duration_from_valid_nanos(MIN_NANOS);
        match raw.verified_cmp(&bound) {
            Ordering::Less => Err(DurationError::OutOfRange { value: raw }),
            Ordering::Equal | Ordering::Greater => Ok(raw),
        }
    }
}

impl<const MIN_NANOS: u128> PureSealed<Duration> for DurationAtLeast<MIN_NANOS> {

}

impl<const MIN_NANOS: u128> PureFilter<Duration> for DurationAtLeast<MIN_NANOS> {
    proof fn lemma_pure_filter(x: int) {
    }
}

// ─── DurationAtMost<MAX_NANOS> ───────────────────────────────────────────────
/// Reject durations strictly longer than `MAX_NANOS` total nanoseconds.
///
/// `MAX_NANOS` must satisfy `MAX_NANOS <= DURATION_MAX_NANOS`, enforced at
/// compile time via [`DurationBoundGate`]:
///
/// ```
/// use core::time::Duration;
/// use vs_core::{DurationAtMost, DurationError, Refined};
///
/// type RequestTimeout = DurationAtMost<30_000_000_000>;
/// let ok = Refined::<Duration, RequestTimeout>::try_new(Duration::from_secs(30)).unwrap();
/// assert_eq!(ok.as_inner().as_secs(), 30);
///
/// let bad = Duration::from_secs(31);
/// let err = Refined::<Duration, RequestTimeout>::try_new(bad).unwrap_err();
/// assert_eq!(err, DurationError::OutOfRange { value: bad });
/// ```
///
/// A bound exceeding `Duration::MAX.as_nanos()` fails at compile time:
///
/// ```compile_fail
/// use core::time::Duration;
/// use vs_core::{DURATION_MAX_NANOS, DurationAtMost, Refined};
///
/// const TOO_BIG: u128 = DURATION_MAX_NANOS + 1;
/// let _ = Refined::<Duration, DurationAtMost<TOO_BIG>>::try_new(Duration::ZERO);
/// ```
pub struct DurationAtMost<const MAX_NANOS: u128>;

impl<const MAX_NANOS: u128> SpecRule<Duration> for DurationAtMost<MAX_NANOS> {
    type Error = DurationError;

    open spec fn rule_wf() -> bool {
        MAX_NANOS <= DURATION_MAX_NANOS
    }

    open spec fn is_pure_filter() -> bool {
        true
    }

    open spec fn spec_admits(raw: int) -> bool {
        raw <= MAX_NANOS as int
    }

    open spec fn spec_canon(raw: int) -> int {
        raw
    }

    open spec fn spec_carried(val: int) -> bool {
        val <= MAX_NANOS as int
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

impl<const MAX_NANOS: u128> Rule<Duration> for DurationAtMost<MAX_NANOS> {
    #[inline]
    fn refine(raw: Duration) -> (res: Result<Duration, DurationError>) {
        force_gate::<DurationBoundGate<MAX_NANOS>>();
        let bound = duration_from_valid_nanos(MAX_NANOS);
        match raw.verified_cmp(&bound) {
            Ordering::Greater => Err(DurationError::OutOfRange { value: raw }),
            Ordering::Less | Ordering::Equal => Ok(raw),
        }
    }
}

impl<const MAX_NANOS: u128> PureSealed<Duration> for DurationAtMost<MAX_NANOS> {

}

impl<const MAX_NANOS: u128> PureFilter<Duration> for DurationAtMost<MAX_NANOS> {
    proof fn lemma_pure_filter(x: int) {
    }
}

// ─── DurationInRange<MIN_NANOS, MAX_NANOS> ───────────────────────────────────
/// Closed nanosecond range `[MIN_NANOS, MAX_NANOS]` over [`Duration`].
///
/// Delegates directly to `And<DurationAtLeast<MIN_NANOS>, DurationAtMost<MAX_NANOS>>`
/// after enforcing `MIN_NANOS <= MAX_NANOS <= DURATION_MAX_NANOS` via
/// [`DurationRangeGate`]:
///
/// ```
/// use core::time::Duration;
/// use vs_core::{DurationError, DurationInRange, Refined};
///
/// type RetryBackoff = DurationInRange<250_000_000, 30_000_000_000>;
/// let ok = Refined::<Duration, RetryBackoff>::try_new(Duration::from_secs(5)).unwrap();
/// assert_eq!(ok.as_inner().as_secs(), 5);
///
/// let bad = Duration::from_millis(100);
/// let err = Refined::<Duration, RetryBackoff>::try_new(bad).unwrap_err();
/// assert_eq!(err, DurationError::OutOfRange { value: bad });
/// ```
///
/// Inverted bounds (`MIN_NANOS > MAX_NANOS`) fail at compile time:
///
/// ```compile_fail
/// use core::time::Duration;
/// use vs_core::{DurationInRange, Refined};
///
/// let _ = Refined::<Duration, DurationInRange<10, 5>>::try_new(Duration::from_nanos(7));
/// ```
pub struct DurationInRange<const MIN_NANOS: u128, const MAX_NANOS: u128>;

impl<const MIN_NANOS: u128, const MAX_NANOS: u128> SpecRule<Duration> for DurationInRange<
    MIN_NANOS,
    MAX_NANOS,
> {
    type Error = DurationError;

    open spec fn rule_wf() -> bool {
        MIN_NANOS <= MAX_NANOS && MAX_NANOS <= DURATION_MAX_NANOS
    }

    open spec fn is_pure_filter() -> bool {
        true
    }

    open spec fn spec_admits(raw: int) -> bool {
        MIN_NANOS as int <= raw && raw <= MAX_NANOS as int
    }

    open spec fn spec_canon(raw: int) -> int {
        raw
    }

    open spec fn spec_carried(val: int) -> bool {
        MIN_NANOS as int <= val && val <= MAX_NANOS as int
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

impl<const MIN_NANOS: u128, const MAX_NANOS: u128> Rule<Duration> for DurationInRange<
    MIN_NANOS,
    MAX_NANOS,
> {
    #[inline]
    fn refine(raw: Duration) -> (res: Result<Duration, DurationError>) {
        force_gate::<DurationRangeGate<MIN_NANOS, MAX_NANOS>>();
        <And<DurationAtLeast<MIN_NANOS>, DurationAtMost<MAX_NANOS>> as Rule<Duration>>::refine(raw)
    }
}

impl<const MIN_NANOS: u128, const MAX_NANOS: u128> PureSealed<Duration> for DurationInRange<
    MIN_NANOS,
    MAX_NANOS,
> {

}

impl<const MIN_NANOS: u128, const MAX_NANOS: u128> PureFilter<Duration> for DurationInRange<
    MIN_NANOS,
    MAX_NANOS,
> {
    proof fn lemma_pure_filter(x: int) {
    }
}

} // verus!

const _: () = assert!(
    DURATION_MAX_NANOS == Duration::MAX.as_nanos(),
    "DURATION_MAX_NANOS must match Duration::MAX.as_nanos()"
);

impl Display for DurationError {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        let Self::OutOfRange { value } = *self;
        let value_nanos = value.as_nanos();
        write!(f, "duration {value_nanos}ns out of admissible range")
    }
}

impl Error for DurationError {}

#[cfg(test)]
#[expect(
    clippy::unwrap_used,
    clippy::disallowed_methods,
    reason = "explicit in test code"
)]
mod tests {
    use alloc::string::ToString as _;
    use core::cmp::Ordering;
    use core::error::Error as _;
    use core::time::Duration;

    use crate::kernel::carrier::Refined;
    use crate::kernel::traits::{Rule as _, VerifiedClone as _, VerifiedEq as _, VerifiedOrd as _};

    use super::{
        DURATION_MAX_NANOS, DurationAtLeast, DurationAtMost, DurationError, DurationInRange,
        checked_duration_from_nanos, nanos_to_secs_subsec,
    };

    const MIN: u128 = 250_000_000;
    const MAX: u128 = 30_000_000_000;

    const fn from_nanos(nanos: u128) -> Duration {
        checked_duration_from_nanos(nanos).expect("test nanos within Duration range")
    }

    #[test]
    fn duration_verified_eq_and_ord_cover_all_branches() {
        let a = Duration::new(1, 100);
        let b = Duration::new(1, 200);
        let c = Duration::new(2, 50);

        assert!(a.verified_eq(&a));
        assert!(!a.verified_eq(&b));
        assert!(!a.verified_eq(&c));

        assert_eq!(a.verified_cmp(&c), Ordering::Less);
        assert_eq!(c.verified_cmp(&a), Ordering::Greater);
        assert_eq!(a.verified_cmp(&b), Ordering::Less);
        assert_eq!(b.verified_cmp(&a), Ordering::Greater);
        assert_eq!(a.verified_cmp(&a), Ordering::Equal);
    }

    #[test]
    fn nanos_decomposition_round_trips_and_checks_ceiling() {
        assert_eq!(nanos_to_secs_subsec(0), (0, 0));
        assert_eq!(nanos_to_secs_subsec(1_500_000_000), (1, 500_000_000));
        assert_eq!(
            nanos_to_secs_subsec(DURATION_MAX_NANOS),
            (u64::MAX, 999_999_999)
        );

        assert_eq!(
            checked_duration_from_nanos(1_500_000_000),
            Some(Duration::new(1, 500_000_000))
        );
        assert_eq!(
            checked_duration_from_nanos(DURATION_MAX_NANOS),
            Some(Duration::MAX)
        );
        assert_eq!(checked_duration_from_nanos(DURATION_MAX_NANOS + 1), None);
    }

    #[test]
    fn duration_at_least_boundary_checks() {
        type MinBackoff = DurationAtLeast<MIN>;
        assert_eq!(
            Refined::<Duration, MinBackoff>::try_new(from_nanos(MIN))
                .unwrap()
                .as_inner()
                .as_nanos(),
            MIN
        );
        assert_eq!(
            Refined::<Duration, MinBackoff>::try_new(Duration::from_secs(1))
                .unwrap()
                .as_inner()
                .as_nanos(),
            1_000_000_000
        );
        let bad = from_nanos(MIN - 1);
        assert_eq!(
            Refined::<Duration, MinBackoff>::try_new(bad).unwrap_err(),
            DurationError::OutOfRange { value: bad }
        );
        assert!(MinBackoff::accepts(from_nanos(MIN)));
        assert!(!MinBackoff::accepts(bad));
    }

    #[test]
    fn duration_at_most_boundary_checks() {
        type RequestTimeout = DurationAtMost<MAX>;
        type AnyDuration = DurationAtMost<DURATION_MAX_NANOS>;
        assert_eq!(
            Refined::<Duration, RequestTimeout>::try_new(from_nanos(MAX))
                .unwrap()
                .as_inner()
                .as_nanos(),
            MAX
        );
        assert_eq!(
            Refined::<Duration, RequestTimeout>::try_new(Duration::from_secs(1))
                .unwrap()
                .as_inner()
                .as_nanos(),
            1_000_000_000
        );
        let bad = from_nanos(MAX + 1);
        assert_eq!(
            Refined::<Duration, RequestTimeout>::try_new(bad).unwrap_err(),
            DurationError::OutOfRange { value: bad }
        );

        assert_eq!(
            *Refined::<Duration, AnyDuration>::try_new(Duration::MAX)
                .unwrap()
                .as_inner(),
            Duration::MAX
        );
    }

    #[test]
    fn duration_in_range_boundary_checks() {
        type RetryBackoff = DurationInRange<MIN, MAX>;
        type ZeroOnly = DurationInRange<0, 0>;
        assert_eq!(
            Refined::<Duration, RetryBackoff>::try_new(from_nanos(MIN))
                .unwrap()
                .as_inner()
                .as_nanos(),
            MIN
        );
        assert_eq!(
            Refined::<Duration, RetryBackoff>::try_new(Duration::from_secs(5))
                .unwrap()
                .as_inner()
                .as_secs(),
            5
        );
        assert_eq!(
            Refined::<Duration, RetryBackoff>::try_new(from_nanos(MAX))
                .unwrap()
                .as_inner()
                .as_nanos(),
            MAX
        );

        let below = from_nanos(MIN - 1);
        assert_eq!(
            Refined::<Duration, RetryBackoff>::try_new(below).unwrap_err(),
            DurationError::OutOfRange { value: below }
        );
        let above = from_nanos(MAX + 1);
        assert_eq!(
            Refined::<Duration, RetryBackoff>::try_new(above).unwrap_err(),
            DurationError::OutOfRange { value: above }
        );

        // Degenerate single-point closed interval `[0, 0]`.
        assert_eq!(
            *Refined::<Duration, ZeroOnly>::try_new(Duration::ZERO)
                .unwrap()
                .as_inner(),
            Duration::ZERO
        );
        assert_eq!(
            Refined::<Duration, ZeroOnly>::try_new(Duration::from_nanos(1)).unwrap_err(),
            DurationError::OutOfRange {
                value: Duration::from_nanos(1)
            }
        );
    }

    #[test]
    fn duration_error_traits_and_display() {
        let e1 = DurationError::OutOfRange {
            value: Duration::from_millis(100),
        };
        let e2 = DurationError::OutOfRange {
            value: Duration::from_millis(200),
        };
        assert_eq!(e1.verified_clone(), e1);
        assert!(e1.verified_eq(&e1));
        assert!(!e1.verified_eq(&e2));
        assert_eq!(
            e1.to_string(),
            "duration 100000000ns out of admissible range"
        );
        assert!(e1.source().is_none());
    }
}
