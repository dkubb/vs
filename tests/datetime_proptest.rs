//! Constructive proptest strategies and schema cross-checks for `DateTime<Utc>`
//! rules (`L4-07b`, `ARC-L4-02`, `VS-SCH-01`, `VS-SCH-02`).

use chrono::{DateTime, Utc};
use proptest::proptest;
use proptest::strategy::Strategy as _;
use vs::testing::{
    SchemaProbe, assert_schema_boundary_matrix, prop_rule_schema_cross_check,
    prop_schema_cross_check,
};
use vs::{
    And, ArbitraryRule, DATETIME_TICKS_PER_SECOND, DateTimeAtLeast, DateTimeAtMost,
    DateTimeInRange, IntScalarKind, Refined, Rule as _, SizeProfile, profiled_refined, refinement,
};

const Y2024: i64 = 1_704_067_200;
const Y2030: i64 = 1_893_456_000;
const LEAP_2016_END: i64 = 1_483_228_800;

refinement! {
    /// Named domain type verifying `refinement!` proptest forwarding for `DateTime<Utc>`.
    #[derive(Debug, Clone, Copy, PartialEq, Eq)]
    pub WindowTimestamp: DateTime<Utc>, DateTimeInRange<1_704_067_200, 1_893_456_000>;
}

const fn assert_rule<T: vs::StableModel + core::fmt::Debug + 'static, R>()
where
    R: ArbitraryRule<T>,
{
}

fn embed_datetime(value: &DateTime<Utc>) -> SchemaProbe {
    let ticks = vs::primitive::pure_engines::timestamp_to_ticks(
        value.timestamp(),
        value.timestamp_subsec_nanos(),
    )
    .expect("chrono subsec nanos < 2_000_000_000");
    SchemaProbe::Int {
        kind: IntScalarKind::DateTime,
        value: ticks,
    }
}

#[expect(
    clippy::unneeded_field_pattern,
    reason = "explicit field wildcards satisfy clippy::rest_pattern_accessible_field"
)]
fn extract_datetime(probe: &SchemaProbe) -> Option<DateTime<Utc>> {
    match *probe {
        SchemaProbe::Int {
            kind: IntScalarKind::DateTime,
            value: ticks,
        } => {
            let nanos = u32::try_from(ticks.rem_euclid(DATETIME_TICKS_PER_SECOND))
                .expect("tick remainder fits in u32");
            let secs = i64::try_from(ticks.div_euclid(DATETIME_TICKS_PER_SECOND)).ok()?;
            DateTime::<Utc>::from_timestamp(secs, nanos)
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

#[test]
fn datetime_rules_implement_arbitrary_rule() {
    assert_rule::<DateTime<Utc>, DateTimeAtLeast<Y2024>>();
    assert_rule::<DateTime<Utc>, DateTimeAtMost<Y2030>>();
    assert_rule::<DateTime<Utc>, DateTimeInRange<Y2024, Y2030>>();
    assert_rule::<DateTime<Utc>, And<DateTimeAtLeast<Y2024>, DateTimeAtMost<Y2030>>>();
}

#[test]
fn arbitrary_datetime_values_are_admissible_by_construction() {
    proptest!(|(
        since in proptest::arbitrary::any::<Refined<DateTime<Utc>, DateTimeAtLeast<Y2024>>>(),
        until in proptest::arbitrary::any::<Refined<DateTime<Utc>, DateTimeAtMost<Y2030>>>(),
        window in proptest::arbitrary::any::<WindowTimestamp>(),
        profiled in profiled_refined::<DateTime<Utc>, DateTimeInRange<0, 60>>(
            SizeProfile::small_valid(8),
        ),
    )| {
        assert!(DateTimeAtLeast::<Y2024>::accepts(*since.as_inner()));
        assert!(DateTimeAtMost::<Y2030>::accepts(*until.as_inner()));
        assert!(DateTimeInRange::<Y2024, Y2030>::accepts(*window.as_inner()));
        assert!(DateTimeInRange::<0, 60>::accepts(*profiled.as_inner()));
    });
}

#[test]
fn datetime_schema_boundary_matrices_and_cross_checks_hold_with_leap_seconds() {
    assert_schema_boundary_matrix::<DateTime<Utc>, DateTimeAtLeast<LEAP_2016_END>, _, _>(
        embed_datetime,
        extract_datetime,
    );
    assert_schema_boundary_matrix::<DateTime<Utc>, DateTimeAtMost<LEAP_2016_END>, _, _>(
        embed_datetime,
        extract_datetime,
    );
    assert_schema_boundary_matrix::<DateTime<Utc>, DateTimeInRange<LEAP_2016_END, Y2030>, _, _>(
        embed_datetime,
        extract_datetime,
    );

    let raw_around_leap = (LEAP_2016_END - 5..=LEAP_2016_END + 5).prop_flat_map(|secs| {
        let max_nanos = if secs.rem_euclid(60) == 59 {
            1_999_999_999_u32
        } else {
            999_999_999_u32
        };
        (0_u32..=max_nanos).prop_map(move |nanos| {
            DateTime::<Utc>::from_timestamp(secs, nanos).expect("valid test timestamp")
        })
    });

    prop_rule_schema_cross_check::<DateTime<Utc>, DateTimeAtLeast<LEAP_2016_END>, _, _>(
        raw_around_leap.clone(),
        embed_datetime,
    );
    prop_rule_schema_cross_check::<DateTime<Utc>, DateTimeAtMost<LEAP_2016_END>, _, _>(
        raw_around_leap.clone(),
        embed_datetime,
    );
    prop_schema_cross_check::<
        DateTime<Utc>,
        And<DateTimeAtLeast<LEAP_2016_END>, DateTimeAtMost<Y2030>>,
        _,
        _,
    >(raw_around_leap, embed_datetime);
}

#[test]
#[should_panic(expected = "uninhabited And conjunction")]
fn empty_datetime_conjunction_fails_loudly() {
    drop(
        <And<DateTimeAtLeast<Y2030>, DateTimeAtMost<Y2024>> as ArbitraryRule<
            DateTime<Utc>,
        >>::arbitrary_strategy(),
    );
}
