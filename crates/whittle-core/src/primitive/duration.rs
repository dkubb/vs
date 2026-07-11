//! `core::time::Duration` primitive rules.
//!
//! Validation rules for `core::time::Duration`. Each primitive is a
//! `Rule<Duration>` and returns the flat [`DurationError`] enum.
//! Timeouts and retry budgets are bounded values everywhere in
//! application code; these rules make the bound part of the type.
//!
//! Range bounds are encoded as `u128` total nanoseconds (the value
//! returned by `Duration::as_nanos`) because Rust 2024 does not
//! allow `Duration` const generics:
//!
//! - `Duration::from_millis(250).as_nanos()` is `250_000_000`.
//! - `Duration::from_secs(30).as_nanos()` is `30_000_000_000`.
//!
//! Compute the bound once and write it as a const-generic literal.
//! `Duration` represents at most `u64::MAX` seconds plus
//! `999_999_999` nanoseconds — `Duration::MAX`, roughly 5.8 × 10¹¹
//! years, `18_446_744_073_709_551_615_999_999_999` total nanoseconds;
//! larger bounds are caught at compile time via the materialised
//! bound consts.
//!
//! # No `SchemaRule`
//!
//! These rules deliberately have no
//! [`SchemaRule`](crate::schema::SchemaRule) impls: the schema
//! vocabulary's [`ScalarKind`](crate::schema::ScalarKind) has no
//! duration kind, and reusing `ScalarKind::Integer` for nanosecond
//! endpoints would conflate a duration interval with a plain integer
//! interval — the kind exists precisely so integer-encoded carriers
//! with the same endpoint numbers do not compare equal. A `Duration`
//! kind is added to the schema vocabulary when a consumer needs it,
//! as a deliberately loud enum extension.

use core::time::Duration;

#[cfg(feature = "proptest")]
use crate::rule::ArbitraryRule;
use crate::rule::Rule;

/// Flat domain error for `Duration` rules.
#[derive(Debug, PartialEq, Eq)]
pub enum DurationError {
    /// Value is outside the admissible closed range. Returned by
    /// [`DurationAtLeast`], [`DurationAtMost`], and
    /// [`DurationInRange`]. Carries the offending value.
    OutOfRange {
        /// Offending value.
        value: Duration,
    },
}

impl core::fmt::Display for DurationError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match *self {
            Self::OutOfRange { value } => {
                let value_nanos = value.as_nanos();
                write!(f, "duration {value_nanos}ns out of admissible range")
            }
        }
    }
}

impl core::error::Error for DurationError {}

/// Nanoseconds in one second.
const NANOS_PER_SEC: u128 = 1_000_000_000;

/// The representable ceiling: `Duration::MAX` in total nanoseconds
/// (`u64::MAX` seconds plus `999_999_999` nanoseconds).
const DURATION_MAX_NANOS: u128 = Duration::MAX.as_nanos();

/// Fallible conversion of a `u128` total-nanosecond count into a
/// `Duration`. Returns `None` when the count exceeds
/// [`DURATION_MAX_NANOS`].
const fn checked_duration_from_nanos(nanos: u128) -> Option<Duration> {
    if nanos > DURATION_MAX_NANOS {
        None
    } else {
        // The range guard bounds the quotient by `u64::MAX` and the
        // remainder by `NANOS_PER_SEC - 1`, so both narrowing casts
        // are lossless.
        #[expect(
            clippy::cast_possible_truncation,
            reason = "quotient <= u64::MAX and remainder < NANOS_PER_SEC by the range guard"
        )]
        let duration = Duration::new(
            nanos.div_euclid(NANOS_PER_SEC) as u64,
            nanos.rem_euclid(NANOS_PER_SEC) as u32,
        );
        Some(duration)
    }
}

/// Compile-time conversion of a `u128` total-nanosecond bound into a
/// `Duration`. Fails at const-eval if the value is beyond
/// `Duration::MAX`.
#[inline]
const fn duration_from_nanos(nanos: u128) -> Duration {
    checked_duration_from_nanos(nanos).expect("duration bound out of core::time::Duration range")
}

/// Reject durations strictly shorter than `MIN_NANOS` (as
/// `Duration::as_nanos`).
///
/// `MIN_NANOS` must lie within `Duration`'s representable range —
/// enforced at compile time via the materialised bound const.
///
/// # Examples
///
/// ```
/// use core::time::Duration;
/// use whittle_core::Refined;
/// use whittle_core::primitive::{DurationAtLeast, DurationError};
///
/// // 250ms = 250_000_000 nanoseconds.
/// type MinBackoff = DurationAtLeast<250_000_000>;
///
/// // Admit: a duration at or above the bound.
/// let ok: Refined<Duration, MinBackoff> =
///     Refined::try_new(Duration::from_secs(1)).unwrap();
/// assert_eq!(ok.as_inner().as_nanos(), 1_000_000_000);
///
/// // Reject: a duration below the bound.
/// let bad = Duration::from_millis(100);
/// let err = Refined::<Duration, MinBackoff>::try_new(bad).unwrap_err();
/// assert_eq!(err, DurationError::OutOfRange { value: bad });
/// ```
pub struct DurationAtLeast<const MIN_NANOS: u128>;

impl<const MIN_NANOS: u128> DurationAtLeast<MIN_NANOS> {
    const MIN_DURATION: Duration = duration_from_nanos(MIN_NANOS);
}

impl<const MIN_NANOS: u128> Rule<Duration> for DurationAtLeast<MIN_NANOS> {
    type Error = DurationError;

    #[inline]
    fn refine(raw: Duration) -> Result<Duration, Self::Error> {
        if raw >= Self::MIN_DURATION {
            Ok(raw)
        } else {
            Err(DurationError::OutOfRange { value: raw })
        }
    }
}

/// Reject durations strictly longer than `MAX_NANOS`.
///
/// `MAX_NANOS` must lie within `Duration`'s representable range —
/// enforced at compile time via the materialised bound const.
///
/// # Examples
///
/// ```
/// use core::time::Duration;
/// use whittle_core::Refined;
/// use whittle_core::primitive::{DurationAtMost, DurationError};
///
/// // 30s = 30_000_000_000 nanoseconds.
/// type RequestTimeout = DurationAtMost<30_000_000_000>;
///
/// // Admit: a duration at or below the bound.
/// let ok: Refined<Duration, RequestTimeout> =
///     Refined::try_new(Duration::from_secs(30)).unwrap();
/// assert_eq!(ok.as_inner().as_nanos(), 30_000_000_000);
///
/// // Reject: a duration above the bound.
/// let bad = Duration::from_secs(31);
/// let err = Refined::<Duration, RequestTimeout>::try_new(bad).unwrap_err();
/// assert_eq!(err, DurationError::OutOfRange { value: bad });
/// ```
pub struct DurationAtMost<const MAX_NANOS: u128>;

impl<const MAX_NANOS: u128> DurationAtMost<MAX_NANOS> {
    const MAX_DURATION: Duration = duration_from_nanos(MAX_NANOS);
}

impl<const MAX_NANOS: u128> Rule<Duration> for DurationAtMost<MAX_NANOS> {
    type Error = DurationError;

    #[inline]
    fn refine(raw: Duration) -> Result<Duration, Self::Error> {
        if raw <= Self::MAX_DURATION {
            Ok(raw)
        } else {
            Err(DurationError::OutOfRange { value: raw })
        }
    }
}

/// Closed range `[MIN_NANOS, MAX_NANOS]` in total nanoseconds.
///
/// Nominal domain rule that hides
/// `And<DurationAtLeast<MIN_NANOS>, DurationAtMost<MAX_NANOS>>` and
/// surfaces the shared `DurationError` directly. Both endpoints are
/// admissible. Both bounds must lie within `Duration`'s representable
/// range, and `MIN_NANOS <= MAX_NANOS` — both checks happen at
/// compile time, so the empty range is unrepresentable.
///
/// # Examples
///
/// ```
/// use core::time::Duration;
/// use whittle_core::Refined;
/// use whittle_core::primitive::{DurationError, DurationInRange};
///
/// // 250ms ..= 30s — a retry-backoff window.
/// type RetryBackoff = DurationInRange<250_000_000, 30_000_000_000>;
///
/// // Admit: midpoint.
/// let ok: Refined<Duration, RetryBackoff> =
///     Refined::try_new(Duration::from_secs(5)).unwrap();
/// assert_eq!(ok.as_inner().as_secs(), 5);
///
/// // Reject: below the lower bound.
/// let bad = Duration::from_millis(100);
/// let err = Refined::<Duration, RetryBackoff>::try_new(bad).unwrap_err();
/// assert_eq!(err, DurationError::OutOfRange { value: bad });
/// ```
pub struct DurationInRange<const MIN_NANOS: u128, const MAX_NANOS: u128>;

impl<const MIN_NANOS: u128, const MAX_NANOS: u128> DurationInRange<MIN_NANOS, MAX_NANOS> {
    const VALID: () = const {
        // Force compile-time validation of both endpoints against
        // `Duration`'s representable range.
        let _lo: Duration = duration_from_nanos(MIN_NANOS);
        let _hi: Duration = duration_from_nanos(MAX_NANOS);
        assert!(
            MIN_NANOS <= MAX_NANOS,
            "DurationInRange<MIN_NANOS, MAX_NANOS>: MIN_NANOS must be <= MAX_NANOS",
        );
    };
}

impl<const MIN_NANOS: u128, const MAX_NANOS: u128> Rule<Duration>
    for DurationInRange<MIN_NANOS, MAX_NANOS>
{
    type Error = DurationError;

    #[inline]
    fn refine(raw: Duration) -> Result<Duration, Self::Error> {
        let () = Self::VALID;
        <crate::composition::And<DurationAtLeast<MIN_NANOS>, DurationAtMost<MAX_NANOS>> as Rule<
            Duration,
        >>::refine(raw)
    }
}

/// Per-rule `Duration` strategy used by the blanket
/// `Refined<Duration, R>: Arbitrary` impl.
///
/// Each rule samples directly inside its admissible interval — no
/// rejection sampling. The blanket `Refined<Duration, R>:
/// Arbitrary` impl maps the strategy through `Refined::try_new`.
///
/// Available behind the `proptest` feature.
#[cfg(feature = "proptest")]
pub trait ArbitraryDuration: Rule<Duration> {
    /// Concrete strategy type. Always resolves to a
    /// [`proptest::strategy::BoxedStrategy`] for API stability.
    type Strategy: proptest::strategy::Strategy<Value = Duration>;

    /// Build the rule's `Duration` strategy.
    ///
    /// # Examples
    ///
    /// ```
    /// # #[cfg(feature = "proptest")] {
    /// use core::time::Duration;
    /// use proptest::strategy::{Strategy as _, ValueTree as _};
    /// use proptest::test_runner::TestRunner;
    /// use whittle_core::Rule;
    /// use whittle_core::primitive::{ArbitraryDuration, DurationAtLeast};
    ///
    /// type NonZeroWait = DurationAtLeast<1>;
    ///
    /// let strategy = NonZeroWait::arbitrary_duration();
    /// let mut runner = TestRunner::deterministic();
    /// let value = strategy.new_tree(&mut runner).unwrap().current();
    ///
    /// assert!(NonZeroWait::accepts(value));
    /// # }
    /// ```
    fn arbitrary_duration() -> Self::Strategy;
}

// ─── `PureFilter` impls. ──────────────────────────────────────────
//
// SOUNDNESS: every duration rule's `refine` compares against
// compile-time `Duration` bounds and returns the input itself on
// acceptance — no canonicalisation anywhere in the family.

impl<const MIN_NANOS: u128> crate::rule::PureFilter for DurationAtLeast<MIN_NANOS> {}
impl<const MAX_NANOS: u128> crate::rule::PureFilter for DurationAtMost<MAX_NANOS> {}
impl<const MIN_NANOS: u128, const MAX_NANOS: u128> crate::rule::PureFilter
    for DurationInRange<MIN_NANOS, MAX_NANOS>
{
}

// ─── Serde `DeserializeRule` impls: default parse-then-refine.
//      serde's own `core::time::Duration` impls are core-based —
//      the wire shape is a `{secs, nanos}` struct — and available
//      under whittle's no_std `serde/alloc` configuration. ─────────

#[cfg(feature = "serde")]
crate::deserialize_rule! {
    impl[const MIN_NANOS: u128] DeserializeRule<Duration>
    for DurationAtLeast<MIN_NANOS>
}

#[cfg(feature = "serde")]
crate::deserialize_rule! {
    impl[const MAX_NANOS: u128] DeserializeRule<Duration>
    for DurationAtMost<MAX_NANOS>
}

#[cfg(feature = "serde")]
crate::deserialize_rule! {
    impl[const MIN_NANOS: u128, const MAX_NANOS: u128] DeserializeRule<Duration>
    for DurationInRange<MIN_NANOS, MAX_NANOS>
}

#[cfg(feature = "proptest")]
impl<R: ArbitraryDuration> ArbitraryRule<Duration> for R {
    type Strategy = R::Strategy;

    #[inline]
    fn arbitrary_strategy() -> Self::Strategy {
        R::arbitrary_duration()
    }
}

#[cfg(feature = "proptest")]
impl<const MIN_NANOS: u128> ArbitraryDuration for DurationAtLeast<MIN_NANOS> {
    type Strategy = proptest::strategy::BoxedStrategy<Duration>;

    #[inline]
    fn arbitrary_duration() -> Self::Strategy {
        use proptest::strategy::Strategy as _;
        (MIN_NANOS..=DURATION_MAX_NANOS)
            .prop_map(duration_from_nanos)
            .boxed()
    }
}

#[cfg(feature = "proptest")]
impl<const MAX_NANOS: u128> ArbitraryDuration for DurationAtMost<MAX_NANOS> {
    type Strategy = proptest::strategy::BoxedStrategy<Duration>;

    #[inline]
    fn arbitrary_duration() -> Self::Strategy {
        use proptest::strategy::Strategy as _;
        (0..=MAX_NANOS).prop_map(duration_from_nanos).boxed()
    }
}

#[cfg(feature = "proptest")]
impl<const MIN_NANOS: u128, const MAX_NANOS: u128> ArbitraryDuration
    for DurationInRange<MIN_NANOS, MAX_NANOS>
{
    type Strategy = proptest::strategy::BoxedStrategy<Duration>;

    #[inline]
    fn arbitrary_duration() -> Self::Strategy {
        use proptest::strategy::Strategy as _;
        let () = Self::VALID;
        (MIN_NANOS..=MAX_NANOS)
            .prop_map(duration_from_nanos)
            .boxed()
    }
}

#[cfg(test)]
#[expect(
    clippy::unwrap_used,
    clippy::disallowed_methods,
    reason = "explicit in test code"
)]
mod tests {
    use alloc::string::ToString;
    use core::time::Duration;

    use crate::Refined;

    use super::{
        DURATION_MAX_NANOS, DurationAtLeast, DurationAtMost, DurationError, DurationInRange,
        checked_duration_from_nanos,
    };

    /// 250ms in nanoseconds — the retry-backoff window's floor.
    const MIN: u128 = 250_000_000;
    /// 30s in nanoseconds — the retry-backoff window's ceiling.
    const MAX: u128 = 30_000_000_000;

    const fn from_nanos(nanos: u128) -> Duration {
        checked_duration_from_nanos(nanos).expect("test nanos within Duration range")
    }

    // ─── DurationAtLeast. ─────────────────────────────────────────

    #[test]
    fn duration_at_least_admits_endpoint() {
        type MinBackoff = DurationAtLeast<MIN>;
        let r: Refined<Duration, MinBackoff> = Refined::try_new(from_nanos(MIN)).unwrap();
        assert_eq!(r.as_inner().as_nanos(), MIN);
    }

    #[test]
    fn duration_at_least_admits_above() {
        type MinBackoff = DurationAtLeast<MIN>;
        let r: Refined<Duration, MinBackoff> = Refined::try_new(Duration::from_secs(1)).unwrap();
        assert_eq!(r.as_inner().as_nanos(), 1_000_000_000);
    }

    #[test]
    fn duration_at_least_rejects_one_nanosecond_below() {
        type MinBackoff = DurationAtLeast<MIN>;
        let bad = from_nanos(MIN - 1);
        let res: Result<Refined<Duration, MinBackoff>, _> = Refined::try_new(bad);
        assert_eq!(res.unwrap_err(), DurationError::OutOfRange { value: bad });
    }

    // ─── DurationAtMost. ──────────────────────────────────────────

    #[test]
    fn duration_at_most_admits_endpoint() {
        type RequestTimeout = DurationAtMost<MAX>;
        let r: Refined<Duration, RequestTimeout> = Refined::try_new(from_nanos(MAX)).unwrap();
        assert_eq!(r.as_inner().as_nanos(), MAX);
    }

    #[test]
    fn duration_at_most_admits_below() {
        type RequestTimeout = DurationAtMost<MAX>;
        let r: Refined<Duration, RequestTimeout> =
            Refined::try_new(Duration::from_secs(1)).unwrap();
        assert_eq!(r.as_inner().as_nanos(), 1_000_000_000);
    }

    #[test]
    fn duration_at_most_rejects_one_nanosecond_above() {
        type RequestTimeout = DurationAtMost<MAX>;
        let bad = from_nanos(MAX + 1);
        let res: Result<Refined<Duration, RequestTimeout>, _> = Refined::try_new(bad);
        assert_eq!(res.unwrap_err(), DurationError::OutOfRange { value: bad });
    }

    #[test]
    fn duration_at_most_ceiling_bound_admits_duration_max() {
        type AnyDuration = DurationAtMost<DURATION_MAX_NANOS>;
        let r: Refined<Duration, AnyDuration> = Refined::try_new(Duration::MAX).unwrap();
        assert_eq!(*r.as_inner(), Duration::MAX);
    }

    // ─── DurationInRange. ─────────────────────────────────────────

    #[test]
    fn duration_in_range_admits_midpoint() {
        type RetryBackoff = DurationInRange<MIN, MAX>;
        let r: Refined<Duration, RetryBackoff> = Refined::try_new(Duration::from_secs(5)).unwrap();
        assert_eq!(r.as_inner().as_secs(), 5);
    }

    #[test]
    fn duration_in_range_admits_lower_endpoint() {
        type RetryBackoff = DurationInRange<MIN, MAX>;
        let r: Refined<Duration, RetryBackoff> = Refined::try_new(from_nanos(MIN)).unwrap();
        assert_eq!(r.as_inner().as_nanos(), MIN);
    }

    #[test]
    fn duration_in_range_admits_upper_endpoint() {
        type RetryBackoff = DurationInRange<MIN, MAX>;
        let r: Refined<Duration, RetryBackoff> = Refined::try_new(from_nanos(MAX)).unwrap();
        assert_eq!(r.as_inner().as_nanos(), MAX);
    }

    #[test]
    fn duration_in_range_rejects_below_lower() {
        type RetryBackoff = DurationInRange<MIN, MAX>;
        let bad = from_nanos(MIN - 1);
        let res: Result<Refined<Duration, RetryBackoff>, _> = Refined::try_new(bad);
        assert_eq!(res.unwrap_err(), DurationError::OutOfRange { value: bad });
    }

    #[test]
    fn duration_in_range_rejects_above_upper() {
        type RetryBackoff = DurationInRange<MIN, MAX>;
        let bad = from_nanos(MAX + 1);
        let res: Result<Refined<Duration, RetryBackoff>, _> = Refined::try_new(bad);
        assert_eq!(res.unwrap_err(), DurationError::OutOfRange { value: bad });
    }

    // ─── Display. ─────────────────────────────────────────────────

    #[test]
    fn display_out_of_range() {
        let err = DurationError::OutOfRange {
            value: Duration::from_millis(100),
        };
        assert_eq!(
            err.to_string(),
            "duration 100000000ns out of admissible range",
        );
    }

    // ─── The nanosecond decomposition. ────────────────────────────

    #[test]
    fn checked_duration_from_nanos_splits_seconds_and_subseconds() {
        assert_eq!(
            checked_duration_from_nanos(1_500_000_000),
            Some(Duration::new(1, 500_000_000)),
        );
    }

    #[test]
    fn checked_duration_from_nanos_admits_the_ceiling() {
        assert_eq!(
            checked_duration_from_nanos(DURATION_MAX_NANOS),
            Some(Duration::MAX),
        );
    }

    #[test]
    fn checked_duration_from_nanos_rejects_beyond_the_ceiling() {
        assert_eq!(checked_duration_from_nanos(DURATION_MAX_NANOS + 1), None);
    }

    // ─── Serde ingress: the `{secs, nanos}` wire shape. ───────────

    #[cfg(feature = "serde")]
    mod serde_ingress {
        use alloc::string::ToString;
        use core::time::Duration;

        use crate::Refined;

        use super::super::DurationInRange;
        use super::{MAX, MIN};

        type RetryBackoff = DurationInRange<MIN, MAX>;

        #[test]
        fn deserialize_admits_in_range() {
            let r: Refined<Duration, RetryBackoff> =
                serde_json::from_str(r#"{"secs":1,"nanos":0}"#).unwrap();
            assert_eq!(*r.as_inner(), Duration::from_secs(1));
        }

        #[test]
        fn deserialize_rejects_out_of_range() {
            let err =
                serde_json::from_str::<Refined<Duration, RetryBackoff>>(r#"{"secs":31,"nanos":0}"#)
                    .unwrap_err();
            assert_eq!(
                err.to_string(),
                "duration 31000000000ns out of admissible range",
            );
        }
    }

    // ─── Arbitrary strategy soundness. ────────────────────────────

    #[cfg(feature = "proptest")]
    proptest::proptest! {
        #[test]
        fn arbitrary_duration_at_least_value_in_range(
            r in proptest::arbitrary::any::<Refined<Duration, DurationAtLeast<MIN>>>()
        ) {
            proptest::prop_assert!(r.as_inner().as_nanos() >= MIN);
        }

        #[test]
        fn arbitrary_duration_at_most_value_in_range(
            r in proptest::arbitrary::any::<Refined<Duration, DurationAtMost<MAX>>>()
        ) {
            proptest::prop_assert!(r.as_inner().as_nanos() <= MAX);
        }

        #[test]
        fn arbitrary_duration_in_range_value_in_range(
            r in proptest::arbitrary::any::<Refined<Duration, DurationInRange<MIN, MAX>>>()
        ) {
            let nanos = r.as_inner().as_nanos();
            proptest::prop_assert!((MIN..=MAX).contains(&nanos));
        }
    }
}
