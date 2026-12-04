//! UTC `DateTime<Utc>` boundary rules (`L4-07b`, `ARC-L4-02`, `ARC-MIG-01`,
//! `VS-PRIM-05`, `VS-SCH-01`).
//!
//! Exercises `DateTimeAtLeast`, `DateTimeAtMost`, `DateTimeInRange`, exact
//! `2_000_000_000` ticks/sec sub-second and leap-second ordering, canonical
//! `SchemaRule` reflection, `VerifiedEq`/`VerifiedOrd` collection composition,
//! sealed `Implies` weakening, and `refinement!` domain newtypes.

#![expect(
    clippy::unwrap_used,
    clippy::disallowed_methods,
    reason = "integration test: unwrap keeps the focus on the API"
)]

use chrono::{DateTime, TimeZone as _, Utc};
use vs::{
    And, DATETIME_MAX_SECS, DATETIME_MIN_SECS, DATETIME_TICKS_PER_SECOND, DateTimeAtLeast,
    DateTimeAtMost, DateTimeError, DateTimeInRange, Distinct, Refined, Rule as _, Schema,
    SchemaRule, Sorted, admitted_set, refinement,
};

const Y2024: i64 = 1_704_067_200; // 2024-01-01 00:00:00 UTC
const Y2030: i64 = 1_893_456_000; // 2030-01-01 00:00:00 UTC
const LEAP_2016_END: i64 = 1_483_228_800; // 2017-01-01 00:00:00 UTC

refinement! {
    /// Named domain type for UTC timestamps within the 2024..=2030 window.
    #[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
    pub EventTimestamp: DateTime<Utc>, DateTimeInRange<1_704_067_200, 1_893_456_000>;
    weaken into_post_epoch_timestamp => PostEpochTimestamp;
}

refinement! {
    /// Wider named domain type for UTC timestamps at or after the Unix epoch.
    #[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
    pub PostEpochTimestamp: DateTime<Utc>, DateTimeAtLeast<0>;
}

const fn dt(secs: i64, nanos: u32) -> DateTime<Utc> {
    DateTime::<Utc>::from_timestamp(secs, nanos).expect("valid UTC timestamp")
}

#[test]
fn datetime_rules_preserve_subsecond_and_leap_second_order_against_whole_second_bounds() {
    type Since2017 = DateTimeAtLeast<LEAP_2016_END>;
    type Until2017 = DateTimeAtMost<LEAP_2016_END>;
    type UntilLeapSecondBase = DateTimeAtMost<{ LEAP_2016_END - 1 }>;

    let normal_end = dt(LEAP_2016_END - 1, 999_999_999);
    let leap_start = dt(LEAP_2016_END - 1, 1_000_000_000);
    let leap_end = dt(LEAP_2016_END - 1, 1_999_999_999);
    let bound = dt(LEAP_2016_END, 0);
    let one_ns_past = dt(LEAP_2016_END, 1);

    // Every instant strictly before `2017-01-01T00:00:00Z` — including the
    // 2016-12-31T23:59:60 leap second — is rejected by `Since2017` and admitted
    // by `Until2017`.
    for before in [normal_end, leap_start, leap_end] {
        assert_eq!(
            Refined::<DateTime<Utc>, Since2017>::try_new(before),
            Err(DateTimeError::OutOfRange { value: before }),
        );
        let ok = Refined::<DateTime<Utc>, Until2017>::try_new(before).unwrap();
        assert_eq!(*ok.as_inner(), before);
    }

    // Exact whole-second bound is admitted by both sides.
    assert_eq!(
        *Refined::<DateTime<Utc>, Since2017>::try_new(bound)
            .unwrap()
            .as_inner(),
        bound,
    );
    assert_eq!(
        *Refined::<DateTime<Utc>, Until2017>::try_new(bound)
            .unwrap()
            .as_inner(),
        bound,
    );

    // One nanosecond past the whole-second bound is rejected by `Until2017`
    // and admitted by `Since2017`.
    assert!(Since2017::accepts(one_ns_past));
    assert_eq!(
        Refined::<DateTime<Utc>, Until2017>::try_new(one_ns_past),
        Err(DateTimeError::OutOfRange { value: one_ns_past }),
    );

    // A leap second inside `MAX_SECS` itself exceeds `(MAX_SECS, 0)` and is rejected.
    assert!(UntilLeapSecondBase::accepts(dt(LEAP_2016_END - 1, 0)));
    assert_eq!(
        Refined::<DateTime<Utc>, UntilLeapSecondBase>::try_new(leap_start),
        Err(DateTimeError::OutOfRange { value: leap_start }),
    );
}

#[test]
fn datetime_bounds_cover_chrono_extremes_and_singleton_ranges() {
    type AllChrono = DateTimeAtLeast<DATETIME_MIN_SECS>;
    type UpToMaxWholeSec = DateTimeAtMost<DATETIME_MAX_SECS>;
    type ExactEpoch = DateTimeInRange<0, 0>;

    assert!(AllChrono::accepts(DateTime::<Utc>::MIN_UTC));
    assert!(AllChrono::accepts(DateTime::<Utc>::MAX_UTC));
    assert!(AllChrono::accepts(dt(DATETIME_MAX_SECS, 1_999_999_999)));

    // `DateTime::<Utc>::MAX_UTC` carries `.999_999_999` sub-second nanos, so it
    // is strictly greater than whole-second `DATETIME_MAX_SECS.000_000_000`.
    assert!(UpToMaxWholeSec::accepts(dt(DATETIME_MAX_SECS, 0)));
    assert!(!UpToMaxWholeSec::accepts(DateTime::<Utc>::MAX_UTC));

    assert!(ExactEpoch::accepts(DateTime::UNIX_EPOCH));
    assert!(!ExactEpoch::accepts(dt(-1, 1_999_999_999)));
    assert!(!ExactEpoch::accepts(dt(0, 1)));
}

#[test]
fn datetime_schema_reflection_and_intersection_fusion_are_exact() {
    assert_eq!(DATETIME_TICKS_PER_SECOND, 2_000_000_000);
    assert_eq!(
        admitted_set!(DateTime<Utc>, DateTimeAtLeast<Y2024>),
        "datetime(ticks/2e9s) in 1704067200..",
    );
    assert_eq!(
        admitted_set!(DateTime<Utc>, DateTimeAtMost<Y2030>),
        "datetime(ticks/2e9s) in ..=1893456000",
    );
    assert_eq!(
        admitted_set!(DateTime<Utc>, DateTimeInRange<Y2024, Y2030>),
        "datetime(ticks/2e9s) in 1704067200..=1893456000",
    );
    assert_eq!(
        <And<DateTimeAtLeast<Y2024>, DateTimeAtMost<Y2030>> as SchemaRule<DateTime<Utc>>>::schema(),
        DateTimeInRange::<Y2024, Y2030>::schema(),
    );
    assert!(
        Schema::intersect(
            DateTimeAtLeast::<Y2030>::schema(),
            DateTimeAtMost::<Y2024>::schema(),
        )
        .is_empty()
    );
}

#[test]
fn datetime_composes_with_sorted_distinct_weaken_and_refinement_macro() {
    let items = vec![
        dt(59, 999_999_999),
        dt(59, 1_000_000_000),
        dt(59, 1_999_999_999),
        dt(60, 0),
    ];
    let sorted = Refined::<_, Sorted>::try_new(items.clone()).unwrap();
    let distinct = Refined::<_, Distinct>::try_new(items).unwrap();
    assert_eq!(sorted.as_inner(), distinct.as_inner());

    let ts =
        EventTimestamp::try_new(Utc.with_ymd_and_hms(2026, 3, 14, 9, 26, 53).unwrap()).unwrap();
    let widened: PostEpochTimestamp = ts.into_post_epoch_timestamp();
    assert_eq!(widened.as_inner(), ts.as_inner());

    let bad = Utc.with_ymd_and_hms(2023, 12, 31, 23, 59, 59).unwrap();
    let err = EventTimestamp::try_new(bad).unwrap_err();
    assert_eq!(err, DateTimeError::OutOfRange { value: bad });
    assert_eq!(
        err.to_string(),
        "datetime 2023-12-31 23:59:59 UTC out of admissible range",
    );
}
