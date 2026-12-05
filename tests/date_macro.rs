//! End-to-end integration tests for `vs::date!` and Layer 4 `Date*` boundary
//! rules through the `vs` facade crate (`L4-07a`, `ARC-L3-03`, `ARC-L4-02`,
//! `VS-CORE-06`, `VS-PRIM-05`, `VS-SCH-01`, `VS-SCH-02`).

use chrono::{Datelike as _, NaiveDate};
use vs::{
    DateAtLeast, DateAtMost, DateError, DateInRange, IntScalarKind, Refined, Rule as _, Schema,
    SchemaRule, admitted_set, date, refinement,
};

const fn ymd(year: i32, month: u32, day: u32) -> NaiveDate {
    NaiveDate::from_ymd_opt(year, month, day).expect("valid test calendar date")
}

type ReleaseWindowRule = date!(2020 - 01 - 01..=2030 - 12 - 31);

refinement! {
    /// Named domain date constrained via `date!(...)` in a `refinement!`
    /// declaration.
    #[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
    pub ReleaseDate: NaiveDate, ReleaseWindowRule;
    impl Display;
    verified(Clone, Eq, Ord);

    /// Domain error for [`ReleaseDate`].
    error DateError => pub ReleaseDateError {
        /// Calendar date fell outside the 2020..=2030 release window.
        DateError::OutOfRange { value } => OutOfWindow {
            /// Offending date.
            value: NaiveDate,
        }: "release date {value} outside 2020-01-01..=2030-12-31",
    }
}

#[test]
fn closed_date_range_admits_and_rejects_boundaries_via_facade() {
    type ReleaseWindow = date!(2020 - 01 - 01..=2030 - 12 - 31);

    let lo = Refined::<NaiveDate, ReleaseWindow>::try_new(ymd(2020, 1, 1))
        .expect("lower boundary must be admitted");
    assert_eq!(lo.as_inner().num_days_from_ce(), 737_425);

    let mid = Refined::<NaiveDate, ReleaseWindow>::try_new(ymd(2024, 5, 28))
        .expect("interior date must be admitted");
    assert_eq!(mid.as_inner().num_days_from_ce(), 739_034);

    let hi = Refined::<NaiveDate, ReleaseWindow>::try_new(ymd(2030, 12, 31))
        .expect("upper boundary must be admitted");
    assert_eq!(hi.as_inner().num_days_from_ce(), 741_442);

    let below = ymd(2019, 12, 31);
    assert_eq!(
        Refined::<NaiveDate, ReleaseWindow>::try_new(below),
        Err(DateError::OutOfRange { value: below }),
    );

    let above = ymd(2031, 1, 1);
    assert_eq!(
        Refined::<NaiveDate, ReleaseWindow>::try_new(above),
        Err(DateError::OutOfRange { value: above }),
    );

    // Confirm exact type identity with DateInRange<lo, hi>.
    let same: Refined<NaiveDate, DateInRange<737_425, 741_442>> = mid;
    assert_eq!(*same.as_inner(), ymd(2024, 5, 28));
}

#[test]
fn open_ended_date_bounds_work_via_facade() {
    type SinceY2K = date!(2000 - 01 - 01..);
    type ThisCentury = date!(..=2100 - 12 - 31);

    assert!(SinceY2K::accepts(ymd(2000, 1, 1)));
    assert!(SinceY2K::accepts(NaiveDate::MAX));
    assert!(!SinceY2K::accepts(ymd(1999, 12, 31)));

    assert!(ThisCentury::accepts(NaiveDate::MIN));
    assert!(ThisCentury::accepts(ymd(2100, 12, 31)));
    assert!(!ThisCentury::accepts(ymd(2101, 1, 1)));

    let r_lo: Refined<NaiveDate, DateAtLeast<730_120>> =
        Refined::<NaiveDate, SinceY2K>::try_new(ymd(2024, 2, 29)).expect("leap day admitted");
    let r_hi: Refined<NaiveDate, DateAtMost<767_009>> =
        Refined::<NaiveDate, ThisCentury>::try_new(*r_lo.as_inner()).expect("leap day admitted");
    assert_eq!(*r_hi.as_inner(), ymd(2024, 2, 29));
}

#[test]
fn leap_days_year_zero_and_max_iso_date_via_facade() {
    type LeapDayOnly = date!(2024 - 02 - 29..=2024 - 02 - 29);
    type Century400Leap = date!(2000 - 02 - 29..=2000 - 03 - 01);
    type YearZeroToOne = date!(0000 - 01 - 01..=0001 - 01 - 01);
    type MaxIso = date!(9999 - 12 - 31..=9999 - 12 - 31);

    assert!(LeapDayOnly::accepts(ymd(2024, 2, 29)));
    assert!(!LeapDayOnly::accepts(ymd(2024, 2, 28)));
    assert!(!LeapDayOnly::accepts(ymd(2024, 3, 1)));

    assert!(Century400Leap::accepts(ymd(2000, 2, 29)));
    assert!(Century400Leap::accepts(ymd(2000, 3, 1)));
    assert!(!Century400Leap::accepts(ymd(2000, 2, 28)));

    assert!(YearZeroToOne::accepts(ymd(0, 1, 1)));
    assert!(YearZeroToOne::accepts(ymd(0, 2, 29)));
    assert!(YearZeroToOne::accepts(ymd(0, 12, 31)));
    assert!(YearZeroToOne::accepts(ymd(1, 1, 1)));
    assert!(!YearZeroToOne::accepts(ymd(-1, 12, 31)));
    assert!(!YearZeroToOne::accepts(ymd(1, 1, 2)));

    assert!(MaxIso::accepts(ymd(9999, 12, 31)));
    assert!(!MaxIso::accepts(ymd(9999, 12, 30)));
}

#[test]
fn date_macro_integrates_with_refinement_weaken_and_schema() {
    type Window = date!(2020 - 01 - 01..=2030 - 12 - 31);
    type Millennium = date!(2000 - 01 - 01..=2100 - 12 - 31);
    type SinceY2K = date!(2000 - 01 - 01..);

    let rd = ReleaseDate::try_new(ymd(2024, 5, 28)).expect("valid release date");
    assert_eq!(rd.to_string(), "2024-05-28");
    let err = ReleaseDate::try_new(ymd(2019, 12, 31)).expect_err("2019-12-31 is before window");
    assert_eq!(
        err.to_string(),
        "release date 2019-12-31 outside 2020-01-01..=2030-12-31",
    );

    let widened: Refined<NaiveDate, Millennium> = rd.into_refined().weaken();
    let lower: Refined<NaiveDate, SinceY2K> = widened.weaken();
    assert_eq!(*lower.as_inner(), ymd(2024, 5, 28));

    assert_eq!(
        <Window as SchemaRule<NaiveDate>>::schema(),
        Schema::try_interval(IntScalarKind::Date, Some(737_425), Some(741_442)).expect("valid"),
    );
    assert_eq!(
        admitted_set!(NaiveDate, Window),
        "date(days from CE) in 737425..=741442",
    );
}

#[cfg(feature = "serde")]
#[test]
fn date_macro_refinement_serde_round_trip_and_rejection_via_facade() {
    let rd: ReleaseDate = serde_json::from_str(r#""2024-05-28""#).expect("valid release date");
    assert_eq!(*rd.as_inner(), ymd(2024, 5, 28));
    assert_eq!(
        serde_json::to_string(&rd).expect("serialize"),
        r#""2024-05-28""#,
    );

    let err = serde_json::from_str::<ReleaseDate>(r#""2019-12-31""#)
        .expect_err("out-of-window date must fail deserialization");
    assert!(
        err.to_string()
            .contains("release date 2019-12-31 outside 2020-01-01..=2030-12-31"),
    );
}

#[cfg(feature = "proptest")]
#[test]
fn date_macro_proptest_and_schema_oracle_via_facade() {
    use proptest::strategy::{Strategy as _, ValueTree as _};
    use proptest::test_runner::TestRunner;
    use vs::testing::{SchemaProbe, assert_schema_boundary_matrix, prop_rule_schema_cross_check};

    type Window = date!(2020 - 01 - 01..=2030 - 12 - 31);

    #[expect(
        clippy::trivially_copy_pass_by_ref,
        reason = "matches testing helper fn(&T) signature"
    )]
    fn embed(d: &NaiveDate) -> SchemaProbe {
        SchemaProbe::Int {
            kind: IntScalarKind::Date,
            value: i128::from(d.num_days_from_ce()),
        }
    }

    #[expect(
        clippy::unneeded_field_pattern,
        reason = "explicit field wildcards satisfy clippy::rest_pattern_accessible_field"
    )]
    fn extract(probe: &SchemaProbe) -> Option<NaiveDate> {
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

    assert_schema_boundary_matrix::<NaiveDate, Window, _, _>(embed, extract);

    let raw_strat = (730_000_i32..=750_000_i32)
        .prop_map(|days| NaiveDate::from_num_days_from_ce_opt(days).expect("valid day"));
    prop_rule_schema_cross_check::<NaiveDate, Window, _, _>(raw_strat, embed);

    let mut runner = TestRunner::deterministic();
    for _ in 0..16 {
        let sample = proptest::arbitrary::any::<ReleaseDate>()
            .new_tree(&mut runner)
            .expect("value tree")
            .current();
        assert!((737_425..=741_442).contains(&sample.as_inner().num_days_from_ce()));
    }
}
