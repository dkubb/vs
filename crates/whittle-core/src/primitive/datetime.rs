//! `DateTime<Utc>` primitive rules.
//!
//! Validation rules for `chrono::DateTime<chrono::Utc>`. Each
//! primitive is a `Rule<DateTime<Utc>>` and returns the flat
//! [`DateTimeError`] enum.
//!
//! Available behind the `chrono` Cargo feature.
//!
//! Range bounds are encoded as `i64` seconds since the Unix epoch
//! (the value returned by `DateTime::<Utc>::timestamp`) because
//! Rust 2024 does not yet allow `DateTime` const generics:
//!
//! - `DateTime::<Utc>::from_timestamp(0, 0).unwrap()` is
//!   `1970-01-01 00:00:00 UTC` — timestamp `0`.
//! - `2024-01-01 00:00:00 UTC` has timestamp `1_704_067_200`.
//! - `2030-01-01 00:00:00 UTC` has timestamp `1_893_456_000`.
//!
//! Compute the bound once and write it as a const-generic literal.
//! `DateTime<Utc>` spans roughly the same `NaiveDateTime` range as
//! `NaiveDate`; values outside it are caught at compile time via
//! `const { DateTime::<Utc>::from_timestamp(...) }`.
//!
//! This module supports only `DateTime<Utc>` — wall-clock-zoned
//! datetimes (`DateTime<FixedOffset>`, `DateTime<Local>`) are not
//! exposed; convert to UTC at the boundary.

use chrono::{DateTime, Utc};

#[cfg(feature = "proptest")]
use crate::rule::ArbitraryRule;
use crate::rule::Rule;
use crate::schema::{Bound, DATETIME_TICKS_PER_SECOND, Scalar, ScalarKind, Schema, SchemaRule};

/// Flat domain error for `DateTime<Utc>` rules.
#[derive(Debug, PartialEq, Eq)]
pub enum DateTimeError {
    /// Value is outside the admissible closed range. Returned by
    /// [`DateTimeAtLeast`], [`DateTimeAtMost`], and
    /// [`DateTimeInRange`]. Carries the offending value.
    OutOfRange {
        /// Offending value.
        value: DateTime<Utc>,
    },
}

impl core::fmt::Display for DateTimeError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match *self {
            Self::OutOfRange { value } => {
                write!(f, "datetime {value} out of admissible range")
            }
        }
    }
}

impl core::error::Error for DateTimeError {}

/// Compile-time conversion of an `i64` seconds-since-Unix-epoch
/// bound into a `DateTime<Utc>`. Fails at const-eval if the value
/// is out of `DateTime<Utc>`'s representable range.
#[inline]
const fn datetime_from_epoch_secs(secs_since_epoch: i64) -> DateTime<Utc> {
    DateTime::<Utc>::from_timestamp(secs_since_epoch, 0)
        .expect("datetime bound out of chrono::DateTime<Utc> range")
}

/// Reject datetimes strictly before the instant
/// `MIN_SECS_SINCE_EPOCH.000000000`.
///
/// The bound is the whole-second instant; comparison runs at the
/// carrier's full nanosecond granularity, so a value inside the
/// bound's second but before its `.0` nanosecond is rejected.
///
/// `MIN_SECS_SINCE_EPOCH` must lie within `DateTime<Utc>`'s
/// representable range — enforced at compile time via `const { ... }`.
///
/// # Examples
///
/// ```
/// # #[cfg(feature = "chrono")] {
/// use chrono::{DateTime, TimeZone, Utc};
/// use whittle_core::Refined;
/// use whittle_core::primitive::{DateTimeAtLeast, DateTimeError};
///
/// // 2024-01-01 00:00:00 UTC = 1_704_067_200 seconds since epoch.
/// type Since2024 = DateTimeAtLeast<1_704_067_200>;
///
/// // Admit: a datetime after the bound.
/// let later = Utc.with_ymd_and_hms(2024, 5, 28, 12, 0, 0).unwrap();
/// let ok: Refined<DateTime<Utc>, Since2024> =
///     Refined::try_new(later).unwrap();
/// assert_eq!(*ok.as_inner(), later);
///
/// // Reject: a datetime before the bound.
/// let bad = Utc.with_ymd_and_hms(2023, 12, 31, 23, 59, 59).unwrap();
/// let err = Refined::<DateTime<Utc>, Since2024>::try_new(bad).unwrap_err();
/// assert_eq!(err, DateTimeError::OutOfRange { value: bad });
/// # }
/// ```
pub struct DateTimeAtLeast<const MIN_SECS_SINCE_EPOCH: i64>;

impl<const MIN_SECS_SINCE_EPOCH: i64> DateTimeAtLeast<MIN_SECS_SINCE_EPOCH> {
    const MIN_DATETIME: DateTime<Utc> = datetime_from_epoch_secs(MIN_SECS_SINCE_EPOCH);
}

impl<const MIN_SECS_SINCE_EPOCH: i64> Rule<DateTime<Utc>>
    for DateTimeAtLeast<MIN_SECS_SINCE_EPOCH>
{
    type Error = DateTimeError;

    #[inline]
    fn refine(raw: DateTime<Utc>) -> Result<DateTime<Utc>, Self::Error> {
        if raw >= Self::MIN_DATETIME {
            Ok(raw)
        } else {
            Err(DateTimeError::OutOfRange { value: raw })
        }
    }
}

/// Reject datetimes strictly after the instant
/// `MAX_SECS_SINCE_EPOCH.000000000`.
///
/// The bound is the whole-second instant; comparison runs at the
/// carrier's full nanosecond granularity, so a value inside the
/// bound's second but carrying sub-second nanoseconds is already
/// past the bound and is rejected.
///
/// `MAX_SECS_SINCE_EPOCH` must lie within `DateTime<Utc>`'s
/// representable range — enforced at compile time via `const { ... }`.
///
/// # Examples
///
/// ```
/// # #[cfg(feature = "chrono")] {
/// use chrono::{DateTime, TimeZone, Utc};
/// use whittle_core::Refined;
/// use whittle_core::primitive::{DateTimeAtMost, DateTimeError};
///
/// // 2030-01-01 00:00:00 UTC = 1_893_456_000 seconds since epoch.
/// type Until2030 = DateTimeAtMost<1_893_456_000>;
///
/// // Admit: a datetime at or before the bound.
/// let inside = Utc.with_ymd_and_hms(2024, 5, 28, 12, 0, 0).unwrap();
/// let ok: Refined<DateTime<Utc>, Until2030> =
///     Refined::try_new(inside).unwrap();
/// assert_eq!(*ok.as_inner(), inside);
///
/// // Reject: a datetime after the bound.
/// let bad = Utc.with_ymd_and_hms(2030, 1, 1, 0, 0, 1).unwrap();
/// let err = Refined::<DateTime<Utc>, Until2030>::try_new(bad).unwrap_err();
/// assert_eq!(err, DateTimeError::OutOfRange { value: bad });
/// # }
/// ```
pub struct DateTimeAtMost<const MAX_SECS_SINCE_EPOCH: i64>;

impl<const MAX_SECS_SINCE_EPOCH: i64> DateTimeAtMost<MAX_SECS_SINCE_EPOCH> {
    const MAX_DATETIME: DateTime<Utc> = datetime_from_epoch_secs(MAX_SECS_SINCE_EPOCH);
}

impl<const MAX_SECS_SINCE_EPOCH: i64> Rule<DateTime<Utc>> for DateTimeAtMost<MAX_SECS_SINCE_EPOCH> {
    type Error = DateTimeError;

    #[inline]
    fn refine(raw: DateTime<Utc>) -> Result<DateTime<Utc>, Self::Error> {
        if raw <= Self::MAX_DATETIME {
            Ok(raw)
        } else {
            Err(DateTimeError::OutOfRange { value: raw })
        }
    }
}

/// Closed range `[MIN_SECS_SINCE_EPOCH, MAX_SECS_SINCE_EPOCH]` in
/// seconds since the Unix epoch.
///
/// Nominal domain rule that hides `And<DateTimeAtLeast<MIN>,
/// DateTimeAtMost<MAX>>` and surfaces the shared `DateTimeError`
/// directly. Both endpoints are admissible. Both bounds must lie
/// within `DateTime<Utc>`'s range, and `MIN <= MAX` — both checks
/// happen at compile time.
///
/// # Examples
///
/// ```
/// # #[cfg(feature = "chrono")] {
/// use chrono::{DateTime, TimeZone, Utc};
/// use whittle_core::Refined;
/// use whittle_core::primitive::{DateTimeError, DateTimeInRange};
///
/// // 2024-01-01 ..= 2030-01-01 UTC.
/// type ThisDecade = DateTimeInRange<1_704_067_200, 1_893_456_000>;
///
/// // Admit: midpoint.
/// let mid = Utc.with_ymd_and_hms(2027, 1, 1, 0, 0, 0).unwrap();
/// let ok: Refined<DateTime<Utc>, ThisDecade> =
///     Refined::try_new(mid).unwrap();
/// assert_eq!(*ok.as_inner(), mid);
///
/// // Reject: before the lower bound.
/// let bad = Utc.with_ymd_and_hms(2023, 12, 31, 23, 59, 59).unwrap();
/// let err = Refined::<DateTime<Utc>, ThisDecade>::try_new(bad).unwrap_err();
/// assert_eq!(err, DateTimeError::OutOfRange { value: bad });
/// # }
/// ```
pub struct DateTimeInRange<const MIN_SECS_SINCE_EPOCH: i64, const MAX_SECS_SINCE_EPOCH: i64>;

impl<const MIN_SECS_SINCE_EPOCH: i64, const MAX_SECS_SINCE_EPOCH: i64>
    DateTimeInRange<MIN_SECS_SINCE_EPOCH, MAX_SECS_SINCE_EPOCH>
{
    const VALID: () = const {
        // Force compile-time validation of both endpoints against
        // `DateTime<Utc>`'s representable range.
        let _lo: DateTime<Utc> = datetime_from_epoch_secs(MIN_SECS_SINCE_EPOCH);
        let _hi: DateTime<Utc> = datetime_from_epoch_secs(MAX_SECS_SINCE_EPOCH);
        assert!(
            MIN_SECS_SINCE_EPOCH <= MAX_SECS_SINCE_EPOCH,
            "DateTimeInRange<MIN_SECS_SINCE_EPOCH, MAX_SECS_SINCE_EPOCH>: MIN_SECS_SINCE_EPOCH must be <= MAX_SECS_SINCE_EPOCH",
        );
    };
}

impl<const MIN_SECS_SINCE_EPOCH: i64, const MAX_SECS_SINCE_EPOCH: i64> Rule<DateTime<Utc>>
    for DateTimeInRange<MIN_SECS_SINCE_EPOCH, MAX_SECS_SINCE_EPOCH>
{
    type Error = DateTimeError;

    #[inline]
    fn refine(raw: DateTime<Utc>) -> Result<DateTime<Utc>, Self::Error> {
        let () = Self::VALID;
        <crate::composition::And<
            DateTimeAtLeast<MIN_SECS_SINCE_EPOCH>,
            DateTimeAtMost<MAX_SECS_SINCE_EPOCH>,
        > as Rule<DateTime<Utc>>>::refine(raw)
    }
}

/// Per-rule `DateTime<Utc>` strategy used by the blanket
/// `Refined<DateTime<Utc>, R>: Arbitrary` impl.
///
/// Each rule samples directly inside its admissible interval — no
/// rejection sampling. The blanket `Refined<DateTime<Utc>, R>:
/// Arbitrary` impl maps the strategy through `Refined::try_new`.
///
/// Available behind the `chrono` and `proptest` features.
#[cfg(feature = "proptest")]
pub trait ArbitraryDateTime: Rule<DateTime<Utc>> {
    /// Concrete strategy type. Always resolves to a
    /// [`proptest::strategy::BoxedStrategy`] for API stability.
    type Strategy: proptest::strategy::Strategy<Value = DateTime<Utc>>;

    /// Build the rule's `DateTime<Utc>` strategy.
    ///
    /// # Examples
    ///
    /// ```
    /// # #[cfg(all(feature = "chrono", feature = "proptest"))] {
    /// use chrono::{DateTime, Utc};
    /// use proptest::strategy::{Strategy as _, ValueTree as _};
    /// use proptest::test_runner::TestRunner;
    /// use whittle_core::Rule;
    /// use whittle_core::primitive::{ArbitraryDateTime, DateTimeAtLeast};
    ///
    /// type SinceEpoch = DateTimeAtLeast<0>;
    ///
    /// let strategy = SinceEpoch::arbitrary_datetime();
    /// let mut runner = TestRunner::deterministic();
    /// let value = strategy.new_tree(&mut runner).unwrap().current();
    ///
    /// assert!(SinceEpoch::accepts(value));
    /// # }
    /// ```
    fn arbitrary_datetime() -> Self::Strategy;
}

// ─── `PureFilter` impls. ──────────────────────────────────────────
//
// SOUNDNESS: every datetime rule's `refine` compares against
// compile-time `DateTime<Utc>` bounds and returns the input itself
// on acceptance — no canonicalisation anywhere in the family.

impl<const MIN_SECS_SINCE_EPOCH: i64> crate::rule::PureFilter
    for DateTimeAtLeast<MIN_SECS_SINCE_EPOCH>
{
}
impl<const MAX_SECS_SINCE_EPOCH: i64> crate::rule::PureFilter
    for DateTimeAtMost<MAX_SECS_SINCE_EPOCH>
{
}
impl<const MIN_SECS_SINCE_EPOCH: i64, const MAX_SECS_SINCE_EPOCH: i64> crate::rule::PureFilter
    for DateTimeInRange<MIN_SECS_SINCE_EPOCH, MAX_SECS_SINCE_EPOCH>
{
}

// ─── `SchemaRule` impls. ──────────────────────────────────────────
//
// Datetime schemas are integer intervals of kind `DateTime` whose
// endpoints are sub-second-exact ticks
// (`timestamp * DATETIME_TICKS_PER_SECOND + subsec_nanos`, see
// `ScalarKind::DateTime`) — read back from the SAME bound consts
// `refine` compares against (`MIN_DATETIME` / `MAX_DATETIME`), so
// the compile-time range validation is forced here exactly as it is
// in `refine`.
//
// SOUNDNESS: the tick embedding is strictly monotone and injective
// over every representable `DateTime<Utc>` — chrono orders datetimes
// lexicographically on `(timestamp, subsec_nanos)` with the
// sub-second payload below `2_000_000_000` (leap seconds occupy
// `1_000_000_000..`), which is exactly the tick order — so
// `raw >= MIN_DATETIME` in `refine` holds iff
// `ticks(raw) >= ticks(MIN_DATETIME)` in the schema, at full
// sub-second precision. A whole-second bound's payload is zero, so
// its ticks are `secs * DATETIME_TICKS_PER_SECOND`.

/// One whole-second bound's tick encoding (sub-second payload zero).
const fn datetime_ticks_from_epoch_secs(secs_since_epoch: i64) -> i128 {
    secs_since_epoch as i128 * DATETIME_TICKS_PER_SECOND
}

impl<const MIN_SECS_SINCE_EPOCH: i64> SchemaRule<DateTime<Utc>>
    for DateTimeAtLeast<MIN_SECS_SINCE_EPOCH>
{
    #[inline]
    fn schema() -> Schema {
        Schema::interval(
            ScalarKind::DateTime,
            Bound::Inclusive(Scalar::Int(datetime_ticks_from_epoch_secs(
                Self::MIN_DATETIME.timestamp(),
            ))),
            Bound::Unbounded,
        )
    }
}

impl<const MAX_SECS_SINCE_EPOCH: i64> SchemaRule<DateTime<Utc>>
    for DateTimeAtMost<MAX_SECS_SINCE_EPOCH>
{
    #[inline]
    fn schema() -> Schema {
        Schema::interval(
            ScalarKind::DateTime,
            Bound::Unbounded,
            Bound::Inclusive(Scalar::Int(datetime_ticks_from_epoch_secs(
                Self::MAX_DATETIME.timestamp(),
            ))),
        )
    }
}

impl<const MIN_SECS_SINCE_EPOCH: i64, const MAX_SECS_SINCE_EPOCH: i64> SchemaRule<DateTime<Utc>>
    for DateTimeInRange<MIN_SECS_SINCE_EPOCH, MAX_SECS_SINCE_EPOCH>
{
    #[inline]
    fn schema() -> Schema {
        let () = Self::VALID;
        Schema::interval(
            ScalarKind::DateTime,
            Bound::Inclusive(Scalar::Int(datetime_ticks_from_epoch_secs(
                MIN_SECS_SINCE_EPOCH,
            ))),
            Bound::Inclusive(Scalar::Int(datetime_ticks_from_epoch_secs(
                MAX_SECS_SINCE_EPOCH,
            ))),
        )
    }
}

// ─── Serde `DeserializeRule` impls: default parse-then-refine.
//      Applicable only when `chrono`'s own `serde` support is
//      enabled by the consumer (the `DateTime<Utc>:
//      Deserialize<'de>` bound is satisfied through feature
//      unification). ──────────────────────────────────────────────

#[cfg(feature = "serde")]
crate::deserialize_rule! {
    impl[const MIN_SECS_SINCE_EPOCH: i64] DeserializeRule<DateTime<Utc>>
    for DateTimeAtLeast<MIN_SECS_SINCE_EPOCH>
}

#[cfg(feature = "serde")]
crate::deserialize_rule! {
    impl[const MAX_SECS_SINCE_EPOCH: i64] DeserializeRule<DateTime<Utc>>
    for DateTimeAtMost<MAX_SECS_SINCE_EPOCH>
}

#[cfg(feature = "serde")]
crate::deserialize_rule! {
    impl[const MIN_SECS_SINCE_EPOCH: i64, const MAX_SECS_SINCE_EPOCH: i64]
    DeserializeRule<DateTime<Utc>>
    for DateTimeInRange<MIN_SECS_SINCE_EPOCH, MAX_SECS_SINCE_EPOCH>
}

#[cfg(feature = "proptest")]
impl<R: ArbitraryDateTime> ArbitraryRule<DateTime<Utc>> for R {
    type Strategy = R::Strategy;

    #[inline]
    fn arbitrary_strategy() -> Self::Strategy {
        R::arbitrary_datetime()
    }
}

#[cfg(feature = "proptest")]
const DATETIME_MIN_SECS: i64 = DateTime::<Utc>::MIN_UTC.timestamp();
#[cfg(feature = "proptest")]
const DATETIME_MAX_SECS: i64 = DateTime::<Utc>::MAX_UTC.timestamp();

#[cfg(feature = "proptest")]
impl<const MIN_SECS_SINCE_EPOCH: i64> ArbitraryDateTime for DateTimeAtLeast<MIN_SECS_SINCE_EPOCH> {
    type Strategy = proptest::strategy::BoxedStrategy<DateTime<Utc>>;

    #[inline]
    fn arbitrary_datetime() -> Self::Strategy {
        use proptest::strategy::Strategy as _;
        (MIN_SECS_SINCE_EPOCH..=DATETIME_MAX_SECS)
            .prop_map(datetime_from_epoch_secs)
            .boxed()
    }
}

#[cfg(feature = "proptest")]
impl<const MAX_SECS_SINCE_EPOCH: i64> ArbitraryDateTime for DateTimeAtMost<MAX_SECS_SINCE_EPOCH> {
    type Strategy = proptest::strategy::BoxedStrategy<DateTime<Utc>>;

    #[inline]
    fn arbitrary_datetime() -> Self::Strategy {
        use proptest::strategy::Strategy as _;
        (DATETIME_MIN_SECS..=MAX_SECS_SINCE_EPOCH)
            .prop_map(datetime_from_epoch_secs)
            .boxed()
    }
}

#[cfg(feature = "proptest")]
impl<const MIN_SECS_SINCE_EPOCH: i64, const MAX_SECS_SINCE_EPOCH: i64> ArbitraryDateTime
    for DateTimeInRange<MIN_SECS_SINCE_EPOCH, MAX_SECS_SINCE_EPOCH>
{
    type Strategy = proptest::strategy::BoxedStrategy<DateTime<Utc>>;

    #[inline]
    fn arbitrary_datetime() -> Self::Strategy {
        use proptest::strategy::Strategy as _;
        let () = Self::VALID;
        (MIN_SECS_SINCE_EPOCH..=MAX_SECS_SINCE_EPOCH)
            .prop_map(datetime_from_epoch_secs)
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

    use chrono::{DateTime, TimeZone, Utc};

    use crate::Refined;

    use super::{DateTimeAtLeast, DateTimeAtMost, DateTimeError, DateTimeInRange};

    fn at(year: i32, month: u32, day: u32, hour: u32, min: u32, sec: u32) -> DateTime<Utc> {
        Utc.with_ymd_and_hms(year, month, day, hour, min, sec)
            .unwrap()
    }

    // ─── DateTimeAtLeast. ─────────────────────────────────────────

    #[test]
    fn datetime_at_least_admits_endpoint() {
        type Since2024 = DateTimeAtLeast<1_704_067_200>;
        let r: Refined<DateTime<Utc>, Since2024> =
            Refined::try_new(at(2024, 1, 1, 0, 0, 0)).unwrap();
        assert_eq!(*r.as_inner(), at(2024, 1, 1, 0, 0, 0));
    }

    #[test]
    fn datetime_at_least_admits_above() {
        type Since2024 = DateTimeAtLeast<1_704_067_200>;
        let r: Refined<DateTime<Utc>, Since2024> =
            Refined::try_new(at(2024, 5, 28, 12, 0, 0)).unwrap();
        assert_eq!(r.as_inner().timestamp(), 1_716_897_600);
    }

    #[test]
    fn datetime_at_least_rejects_below() {
        type Since2024 = DateTimeAtLeast<1_704_067_200>;
        let bad = at(2023, 12, 31, 23, 59, 59);
        let res: Result<Refined<DateTime<Utc>, Since2024>, _> = Refined::try_new(bad);
        assert_eq!(res.unwrap_err(), DateTimeError::OutOfRange { value: bad });
    }

    // ─── DateTimeAtMost. ──────────────────────────────────────────

    #[test]
    fn datetime_at_most_admits_endpoint() {
        type Until2030 = DateTimeAtMost<1_893_456_000>;
        let r: Refined<DateTime<Utc>, Until2030> =
            Refined::try_new(at(2030, 1, 1, 0, 0, 0)).unwrap();
        assert_eq!(*r.as_inner(), at(2030, 1, 1, 0, 0, 0));
    }

    #[test]
    fn datetime_at_most_admits_below() {
        type Until2030 = DateTimeAtMost<1_893_456_000>;
        let r: Refined<DateTime<Utc>, Until2030> =
            Refined::try_new(at(2024, 5, 28, 12, 0, 0)).unwrap();
        assert_eq!(r.as_inner().timestamp(), 1_716_897_600);
    }

    #[test]
    fn datetime_at_most_rejects_above() {
        type Until2030 = DateTimeAtMost<1_893_456_000>;
        let bad = at(2030, 1, 1, 0, 0, 1);
        let res: Result<Refined<DateTime<Utc>, Until2030>, _> = Refined::try_new(bad);
        assert_eq!(res.unwrap_err(), DateTimeError::OutOfRange { value: bad });
    }

    // ─── DateTimeInRange. ─────────────────────────────────────────

    #[test]
    fn datetime_in_range_admits_midpoint() {
        type ThisDecade = DateTimeInRange<1_704_067_200, 1_893_456_000>;
        let r: Refined<DateTime<Utc>, ThisDecade> =
            Refined::try_new(at(2027, 1, 1, 0, 0, 0)).unwrap();
        assert_eq!(*r.as_inner(), at(2027, 1, 1, 0, 0, 0));
    }

    #[test]
    fn datetime_in_range_admits_lower_endpoint() {
        type ThisDecade = DateTimeInRange<1_704_067_200, 1_893_456_000>;
        let r: Refined<DateTime<Utc>, ThisDecade> =
            Refined::try_new(at(2024, 1, 1, 0, 0, 0)).unwrap();
        assert_eq!(*r.as_inner(), at(2024, 1, 1, 0, 0, 0));
    }

    #[test]
    fn datetime_in_range_admits_upper_endpoint() {
        type ThisDecade = DateTimeInRange<1_704_067_200, 1_893_456_000>;
        let r: Refined<DateTime<Utc>, ThisDecade> =
            Refined::try_new(at(2030, 1, 1, 0, 0, 0)).unwrap();
        assert_eq!(*r.as_inner(), at(2030, 1, 1, 0, 0, 0));
    }

    #[test]
    fn datetime_in_range_rejects_below_lower() {
        type ThisDecade = DateTimeInRange<1_704_067_200, 1_893_456_000>;
        let bad = at(2023, 12, 31, 23, 59, 59);
        let res: Result<Refined<DateTime<Utc>, ThisDecade>, _> = Refined::try_new(bad);
        assert_eq!(res.unwrap_err(), DateTimeError::OutOfRange { value: bad });
    }

    #[test]
    fn datetime_in_range_rejects_above_upper() {
        type ThisDecade = DateTimeInRange<1_704_067_200, 1_893_456_000>;
        let bad = at(2030, 1, 1, 0, 0, 1);
        let res: Result<Refined<DateTime<Utc>, ThisDecade>, _> = Refined::try_new(bad);
        assert_eq!(res.unwrap_err(), DateTimeError::OutOfRange { value: bad });
    }

    // ─── Display. ─────────────────────────────────────────────────

    #[test]
    fn display_out_of_range() {
        let err = DateTimeError::OutOfRange {
            value: at(2023, 12, 31, 23, 59, 59),
        };
        assert_eq!(
            err.to_string(),
            "datetime 2023-12-31 23:59:59 UTC out of admissible range",
        );
    }

    // ─── SchemaRule: the constructive descriptions. ────────────────

    use crate::schema::{Bound, DATETIME_TICKS_PER_SECOND, Scalar, ScalarKind, Schema, SchemaRule};

    fn datetime_interval(lo: Bound, hi: Bound) -> Schema {
        Schema::interval(ScalarKind::DateTime, lo, hi)
    }

    /// One whole-second bound, in the schema's tick encoding.
    fn ticks(secs: i128) -> Bound {
        Bound::Inclusive(Scalar::Int(secs * DATETIME_TICKS_PER_SECOND))
    }

    fn datetime_scalar(value: DateTime<Utc>) -> Scalar {
        Scalar::Int(
            i128::from(value.timestamp()) * DATETIME_TICKS_PER_SECOND
                + i128::from(value.timestamp_subsec_nanos()),
        )
    }

    #[test]
    fn schema_reads_the_same_bounds_refine_reads() {
        assert_eq!(
            <DateTimeAtLeast<1_704_067_200> as SchemaRule<DateTime<Utc>>>::schema(),
            datetime_interval(ticks(1_704_067_200), Bound::Unbounded),
        );
        assert_eq!(
            <DateTimeAtLeast<0> as SchemaRule<DateTime<Utc>>>::schema(),
            datetime_interval(ticks(0), Bound::Unbounded),
        );
        assert_eq!(
            <DateTimeAtMost<1_893_456_000> as SchemaRule<DateTime<Utc>>>::schema(),
            datetime_interval(Bound::Unbounded, ticks(1_893_456_000)),
        );
        assert_eq!(
            <DateTimeAtMost<0> as SchemaRule<DateTime<Utc>>>::schema(),
            datetime_interval(Bound::Unbounded, ticks(0)),
        );
        assert_eq!(
            <DateTimeInRange<1_704_067_200, 1_893_456_000> as SchemaRule<DateTime<Utc>>>::schema(),
            datetime_interval(ticks(1_704_067_200), ticks(1_893_456_000)),
        );
        assert_eq!(
            <DateTimeInRange<0, 60> as SchemaRule<DateTime<Utc>>>::schema(),
            datetime_interval(ticks(0), ticks(60)),
        );
    }

    /// The sub-second hazard, resolved: a datetime one nanosecond
    /// past an inclusive upper bound is rejected by `refine` AND a
    /// non-member of the schema — the tick encoding keeps the two
    /// determinants in agreement below one second.
    #[test]
    fn schema_membership_is_subsecond_exact_at_the_upper_bound() {
        type Until2030 = DateTimeAtMost<1_893_456_000>;
        let past_bound = DateTime::<Utc>::from_timestamp(1_893_456_000, 1).unwrap();
        assert_eq!(
            <Until2030 as crate::Rule<DateTime<Utc>>>::refine(past_bound),
            Err(DateTimeError::OutOfRange { value: past_bound }),
        );
        assert_eq!(
            <Until2030 as SchemaRule<DateTime<Utc>>>::schema()
                .scalar_membership(ScalarKind::DateTime, &datetime_scalar(past_bound)),
            Some(false),
        );
    }

    /// Leap seconds use nanosecond payloads in
    /// `1_000_000_000..2_000_000_000` on the previous second. The
    /// 2e9 tick scale keeps those payloads ordered before the next
    /// whole second, so schema membership and `DateTime` ordering
    /// agree at the leap-second edge.
    #[test]
    fn schema_membership_orders_leap_second_payloads_before_the_next_second() {
        type SinceNextMinute = DateTimeAtLeast<60>;
        type UntilNextMinute = DateTimeAtMost<60>;

        let last_regular = DateTime::<Utc>::from_timestamp(59, 999_999_999).unwrap();
        let leap = DateTime::<Utc>::from_timestamp(59, 1_500_000_000).unwrap();
        let next_minute = DateTime::<Utc>::from_timestamp(60, 0).unwrap();

        assert!(last_regular < leap);
        assert!(leap < next_minute);

        assert_eq!(
            datetime_scalar(last_regular).as_int(),
            Some(59 * DATETIME_TICKS_PER_SECOND + 999_999_999),
        );
        assert_eq!(
            datetime_scalar(leap).as_int(),
            Some(59 * DATETIME_TICKS_PER_SECOND + 1_500_000_000),
        );
        assert_eq!(
            datetime_scalar(next_minute).as_int(),
            Some(60 * DATETIME_TICKS_PER_SECOND),
        );

        assert_eq!(
            <UntilNextMinute as crate::Rule<DateTime<Utc>>>::refine(leap),
            Ok(leap),
        );
        assert_eq!(
            <SinceNextMinute as crate::Rule<DateTime<Utc>>>::refine(leap),
            Err(DateTimeError::OutOfRange { value: leap }),
        );
        assert_eq!(
            <UntilNextMinute as SchemaRule<DateTime<Utc>>>::schema()
                .scalar_membership(ScalarKind::DateTime, &datetime_scalar(leap)),
            Some(true),
        );
        assert_eq!(
            <SinceNextMinute as SchemaRule<DateTime<Utc>>>::schema()
                .scalar_membership(ScalarKind::DateTime, &datetime_scalar(leap)),
            Some(false),
        );
    }

    /// Display renders tick endpoints as whole seconds, and appends
    /// the sub-second payload only when one is present.
    #[test]
    fn schema_display_renders_ticks_as_seconds() {
        assert_eq!(
            <DateTimeInRange<0, 60> as SchemaRule<DateTime<Utc>>>::schema().to_string(),
            "datetime(ticks/2e9s) in 0..=60",
        );
        let subsecond = datetime_interval(
            Bound::Inclusive(Scalar::Int(DATETIME_TICKS_PER_SECOND + 1)),
            Bound::Unbounded,
        );
        assert_eq!(subsecond.to_string(), "datetime(ticks/2e9s) in 1s+1ns..");
    }

    #[cfg(feature = "proptest")]
    mod schema_cross_checks {
        use super::super::{DateTimeAtLeast, DateTimeAtMost, DateTimeInRange};
        use crate::schema::{Scalar, ScalarKind};
        use crate::testing::{assert_schema_boundary_matrix, prop_schema_cross_check};
        use chrono::{DateTime, Utc};

        use crate::schema::DATETIME_TICKS_PER_SECOND;

        fn embed_datetime(value: &DateTime<Utc>) -> (ScalarKind, Scalar) {
            (
                ScalarKind::DateTime,
                Scalar::Int(
                    i128::from(value.timestamp()) * DATETIME_TICKS_PER_SECOND
                        + i128::from(value.timestamp_subsec_nanos()),
                ),
            )
        }

        #[expect(
            clippy::return_and_then,
            reason = "the branch-free and_then chain keeps this fn fully covered: a `?` \
                      would add a None arm no boundary candidate reaches"
        )]
        fn extract_datetime(_kind: ScalarKind, scalar: Scalar) -> Option<DateTime<Utc>> {
            // A tick neighbour one below a whole-second bound has a
            // leap-second payload (`1_999_999_999`); chrono accepts
            // sub-second nanos up to `2_000_000_000`, so the
            // extraction is total over in-range tick values.
            scalar.as_int().and_then(|ticks| {
                let nanos = u32::try_from(ticks.rem_euclid(DATETIME_TICKS_PER_SECOND))
                    .expect("tick payloads are below 2_000_000_000");
                i64::try_from(ticks.div_euclid(DATETIME_TICKS_PER_SECOND))
                    .ok()
                    .and_then(|secs| DateTime::<Utc>::from_timestamp(secs, nanos))
            })
        }

        /// Schema endpoints pass refine and strategy samples are
        /// schema members, two instantiations per datetime rule.
        #[test]
        fn schema_cross_checks_datetime_rules() {
            prop_schema_cross_check::<DateTime<Utc>, DateTimeAtLeast<1_704_067_200>>(
                embed_datetime,
                extract_datetime,
            );
            prop_schema_cross_check::<DateTime<Utc>, DateTimeAtLeast<0>>(
                embed_datetime,
                extract_datetime,
            );
            prop_schema_cross_check::<DateTime<Utc>, DateTimeAtMost<1_893_456_000>>(
                embed_datetime,
                extract_datetime,
            );
            prop_schema_cross_check::<DateTime<Utc>, DateTimeAtMost<0>>(
                embed_datetime,
                extract_datetime,
            );
            prop_schema_cross_check::<DateTime<Utc>, DateTimeInRange<1_704_067_200, 1_893_456_000>>(
                embed_datetime,
                extract_datetime,
            );
            prop_schema_cross_check::<DateTime<Utc>, DateTimeInRange<0, 60>>(
                embed_datetime,
                extract_datetime,
            );
        }

        /// The schema-derived R-T1 boundary matrix over the 2e9-tick
        /// scalar encoding: each whole-second endpoint and its
        /// adjacent ticks, placement read off the schema.
        #[test]
        fn boundary_matrices_for_datetime_rules() {
            assert_schema_boundary_matrix::<DateTime<Utc>, DateTimeAtLeast<1_704_067_200>>(
                embed_datetime,
                extract_datetime,
            );
            assert_schema_boundary_matrix::<DateTime<Utc>, DateTimeAtMost<1_893_456_000>>(
                embed_datetime,
                extract_datetime,
            );
            assert_schema_boundary_matrix::<DateTime<Utc>, DateTimeInRange<0, 60>>(
                embed_datetime,
                extract_datetime,
            );
        }
    }

    // ─── Arbitrary strategy soundness. ────────────────────────────

    #[cfg(feature = "proptest")]
    proptest::proptest! {
        #[test]
        fn arbitrary_datetime_at_least_value_in_range(
            r in proptest::arbitrary::any::<
                Refined<DateTime<Utc>, DateTimeAtLeast<1_704_067_200>>,
            >()
        ) {
            proptest::prop_assert!(r.as_inner().timestamp() >= 1_704_067_200);
        }

        #[test]
        fn arbitrary_datetime_at_most_value_in_range(
            r in proptest::arbitrary::any::<
                Refined<DateTime<Utc>, DateTimeAtMost<1_893_456_000>>,
            >()
        ) {
            proptest::prop_assert!(r.as_inner().timestamp() <= 1_893_456_000);
        }

        #[test]
        fn arbitrary_datetime_in_range_value_in_range(
            r in proptest::arbitrary::any::<
                Refined<DateTime<Utc>, DateTimeInRange<1_704_067_200, 1_893_456_000>>,
            >()
        ) {
            let secs = r.as_inner().timestamp();
            proptest::prop_assert!((1_704_067_200..=1_893_456_000).contains(&secs));
        }
    }
}
