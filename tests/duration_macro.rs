//! End-to-end integration tests for `vs::duration!` through the `vs` facade
//! crate (`L3-03`, `ARC-L3-03`, `ARC-L1-04`).

#![cfg(feature = "literals")]

use core::time::Duration;

use vs::{DURATION_MAX_NANOS, DurationError, Refined, Rule as _, duration};

#[test]
fn closed_duration_range_admits_and_rejects_boundaries_via_facade() {
    type Backoff = duration!(250ms..=30s);

    let lo = Refined::<Duration, Backoff>::try_new(Duration::from_millis(250))
        .expect("lower boundary must be admitted");
    assert_eq!(lo.as_inner().as_nanos(), 250_000_000);

    let mid = Refined::<Duration, Backoff>::try_new(Duration::from_secs(5))
        .expect("interior duration must be admitted");
    assert_eq!(mid.as_inner().as_secs(), 5);

    let hi = Refined::<Duration, Backoff>::try_new(Duration::from_secs(30))
        .expect("upper boundary must be admitted");
    assert_eq!(hi.as_inner().as_secs(), 30);

    let below = Duration::from_nanos(249_999_999);
    assert_eq!(
        Refined::<Duration, Backoff>::try_new(below),
        Err(DurationError::OutOfRange { value: below }),
    );

    let above = Duration::new(30, 1);
    assert_eq!(
        Refined::<Duration, Backoff>::try_new(above),
        Err(DurationError::OutOfRange { value: above }),
    );
}

#[test]
fn open_ended_duration_bounds_work_via_facade() {
    type MinDelay = duration!(500us..);
    type MaxTimeout = duration!(..=2h);

    assert!(MinDelay::accepts(Duration::from_micros(500)));
    assert!(MinDelay::accepts(Duration::MAX));
    assert!(!MinDelay::accepts(Duration::from_nanos(499_999)));

    assert!(MaxTimeout::accepts(Duration::ZERO));
    assert!(MaxTimeout::accepts(Duration::from_secs(7_200)));
    assert!(!MaxTimeout::accepts(Duration::new(7_200, 1)));
}

#[test]
fn supports_all_units_underscores_degenerate_and_duration_max_via_facade() {
    type ZeroOnly = duration!(0ns..=0ns);
    type CrossUnitEqual = duration!(1_000ms..=1s);
    type MinToDay = duration!(1m..=1d);
    type MaxOnly = duration!(18446744073709551615999999999ns..=18446744073709551615999999999ns);

    assert!(ZeroOnly::accepts(Duration::ZERO));
    assert!(!ZeroOnly::accepts(Duration::from_nanos(1)));

    assert!(CrossUnitEqual::accepts(Duration::from_secs(1)));
    assert!(!CrossUnitEqual::accepts(Duration::from_millis(999)));
    assert!(!CrossUnitEqual::accepts(Duration::from_millis(1_001)));

    assert!(MinToDay::accepts(Duration::from_secs(60)));
    assert!(MinToDay::accepts(Duration::from_hours(24)));
    assert!(!MinToDay::accepts(Duration::from_secs(59)));
    assert!(!MinToDay::accepts(Duration::from_secs(86_401)));

    let max_refined = Refined::<Duration, MaxOnly>::try_new(Duration::MAX)
        .expect("exact Duration::MAX must be admitted");
    assert_eq!(max_refined.as_inner().as_nanos(), DURATION_MAX_NANOS);
    assert!(!MaxOnly::accepts(Duration::new(u64::MAX, 999_999_998)));
}
