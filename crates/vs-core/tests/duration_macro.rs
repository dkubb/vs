//! End-to-end integration tests for `vs_core::duration!` directly against
//! `vs-core` (exercising `proc-macro-crate`'s `::vs` -> `::vs_core` fallback)
//! (`L3-03`, `ARC-L3-03`, `ARC-L1-04`).

#![cfg(feature = "literals")]

use core::time::Duration;

use vs_core::{DURATION_MAX_NANOS, DurationError, Refined, Rule as _, duration};

#[test]
fn closed_and_open_ended_duration_macro_resolves_directly_via_vs_core() {
    type Backoff = duration!(250ms..=30s);
    type AtLeastOneSec = duration!(1s..);
    type AtMostOneDay = duration!(..=1d);
    type ExactMax = duration!(18446744073709551615999999999ns..);

    let ok = Refined::<Duration, Backoff>::try_new(Duration::from_millis(250))
        .expect("250ms is in range");
    assert_eq!(ok.as_inner().as_nanos(), 250_000_000);

    let too_short = Duration::from_millis(249);
    assert_eq!(
        Refined::<Duration, Backoff>::try_new(too_short),
        Err(DurationError::OutOfRange { value: too_short }),
    );

    assert!(AtLeastOneSec::accepts(Duration::from_secs(1)));
    assert!(AtLeastOneSec::accepts(Duration::MAX));
    assert!(!AtLeastOneSec::accepts(Duration::from_nanos(999_999_999)));

    assert!(AtMostOneDay::accepts(Duration::from_hours(24)));
    assert!(!AtMostOneDay::accepts(Duration::from_secs(86_401)));

    let max =
        Refined::<Duration, ExactMax>::try_new(Duration::MAX).expect("Duration::MAX is admitted");
    assert_eq!(max.as_inner().as_nanos(), DURATION_MAX_NANOS);
}
