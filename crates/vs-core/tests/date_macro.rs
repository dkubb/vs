//! End-to-end integration tests for `vs_core::date!` directly against
//! `vs-core` (exercising `proc-macro-crate`'s `::vs` -> `::vs_core` fallback)
//! (`L4-07a`, `ARC-L3-03`, `ARC-L4-02`).

use chrono::{Datelike as _, NaiveDate};
use vs_core::{DateError, Refined, Rule as _, date};

const fn ymd(year: i32, month: u32, day: u32) -> NaiveDate {
    NaiveDate::from_ymd_opt(year, month, day).expect("valid test calendar date")
}

#[test]
fn closed_and_open_ended_date_macro_resolves_directly_via_vs_core() {
    type Window = date!(2020 - 01 - 01..=2030 - 12 - 31);
    type SinceY2K = date!(2000 - 01 - 01..);
    type ThisCentury = date!(..=2100 - 12 - 31);
    type YearZero = date!(0000 - 01 - 01..=0000 - 12 - 31);

    let ok = Refined::<NaiveDate, Window>::try_new(ymd(2020, 1, 1))
        .expect("lower boundary must be admitted");
    assert_eq!(ok.as_inner().num_days_from_ce(), 737_425);

    let too_early = ymd(2019, 12, 31);
    assert_eq!(
        Refined::<NaiveDate, Window>::try_new(too_early),
        Err(DateError::OutOfRange { value: too_early }),
    );

    assert!(SinceY2K::accepts(ymd(2000, 1, 1)));
    assert!(SinceY2K::accepts(NaiveDate::MAX));
    assert!(!SinceY2K::accepts(ymd(1999, 12, 31)));

    assert!(ThisCentury::accepts(NaiveDate::MIN));
    assert!(ThisCentury::accepts(ymd(2100, 12, 31)));
    assert!(!ThisCentury::accepts(ymd(2101, 1, 1)));

    assert!(YearZero::accepts(ymd(0, 1, 1)));
    assert!(YearZero::accepts(ymd(0, 2, 29)));
    assert!(YearZero::accepts(ymd(0, 12, 31)));
    assert!(!YearZero::accepts(ymd(1, 1, 1)));
}
