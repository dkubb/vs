//! Serde ingress and egress for `DateTime<Utc>` range rules (`L4-07b`,
//! `ARC-L4-02`, `VS-CORE-06`, `VS-PRIM-05`).
//!
//! Verifies wire-transparent RFC 3339 round-trips, sub-second boundary
//! enforcement, leap-second ingress, timezone-offset normalization to UTC
//! before refinement, and `refinement!` serde forwarding.

#![expect(
    clippy::unwrap_used,
    clippy::disallowed_methods,
    reason = "integration test: unwrap keeps the focus on the API"
)]

use chrono::{DateTime, Utc};
use serde::{Deserialize, Serialize};
use vs::{DateTimeAtLeast, DateTimeAtMost, DateTimeInRange, Refined, refinement};

const Y2024: i64 = 1_704_067_200; // 2024-01-01 00:00:00 UTC
const Y2030: i64 = 1_893_456_000; // 2030-01-01 00:00:00 UTC
const LEAP_2016_END: i64 = 1_483_228_800; // 2017-01-01 00:00:00 UTC

#[derive(Debug, Serialize, Deserialize, PartialEq, Eq)]
struct Envelope {
    since: Refined<DateTime<Utc>, DateTimeAtLeast<Y2024>>,
    until: Refined<DateTime<Utc>, DateTimeAtMost<Y2030>>,
    window: Refined<DateTime<Utc>, DateTimeInRange<Y2024, Y2030>>,
}

refinement! {
    /// Named domain type verifying `refinement!` serde forwarding for `DateTime<Utc>`.
    #[derive(Debug, Clone, Copy, PartialEq, Eq)]
    pub AuditTimestamp: DateTime<Utc>, DateTimeInRange<1_704_067_200, 1_893_456_000>;
}

#[test]
fn datetime_round_trips_through_json_transparently() {
    let json = concat!(
        r#"{"since":"2024-01-01T00:00:00Z","#,
        r#""until":"2030-01-01T00:00:00Z","#,
        r#""window":"2026-07-04T18:30:45.123456789Z"}"#,
    );
    let decoded: Envelope = serde_json::from_str(json).unwrap();
    assert_eq!(decoded.since.as_inner().timestamp(), Y2024);
    assert_eq!(decoded.until.as_inner().timestamp(), Y2030);
    assert_eq!(
        decoded.window.as_inner().timestamp_subsec_nanos(),
        123_456_789
    );
    assert_eq!(serde_json::to_string(&decoded).unwrap(), json);
}

#[test]
fn datetime_serde_enforces_subsecond_and_leap_second_boundaries() {
    type Since2017 = Refined<DateTime<Utc>, DateTimeAtLeast<LEAP_2016_END>>;
    type Until2017 = Refined<DateTime<Utc>, DateTimeAtMost<LEAP_2016_END>>;
    type UntilLeapBase = Refined<DateTime<Utc>, DateTimeAtMost<{ LEAP_2016_END - 1 }>>;

    // Real 2016-12-31T23:59:60 leap second: admitted by `Until2017`, rejected by
    // `Since2017` and `UntilLeapBase`.
    let leap_json = r#""2016-12-31T23:59:60.999999999Z""#;
    let admitted: Until2017 = serde_json::from_str(leap_json).unwrap();
    assert_eq!(admitted.as_inner().timestamp(), LEAP_2016_END - 1);
    assert_eq!(admitted.as_inner().timestamp_subsec_nanos(), 1_999_999_999);
    assert_eq!(serde_json::to_string(&admitted).unwrap(), leap_json);

    let err_low = serde_json::from_str::<Since2017>(leap_json).unwrap_err();
    assert!(err_low.to_string().contains("out of admissible range"));

    let err_leap_high = serde_json::from_str::<UntilLeapBase>(leap_json).unwrap_err();
    assert!(
        err_leap_high
            .to_string()
            .contains("out of admissible range")
    );

    // One nanosecond past the inclusive whole-second upper bound is rejected.
    let one_ns_past = r#""2017-01-01T00:00:00.000000001Z""#;
    let err_high = serde_json::from_str::<Until2017>(one_ns_past).unwrap_err();
    assert!(err_high.to_string().contains("out of admissible range"));
}

#[test]
fn datetime_serde_converts_rfc3339_offsets_to_utc_before_refining() {
    // 2024-01-01T00:00:00+01:00 is 2023-12-31T23:00:00Z, strictly before Y2024.
    let offset_before = r#""2024-01-01T00:00:00+01:00""#;
    let err = serde_json::from_str::<AuditTimestamp>(offset_before).unwrap_err();
    assert!(err.to_string().contains("out of admissible range"));

    // 2023-12-31T23:00:00-01:00 is 2024-01-01T00:00:00Z, exact lower bound.
    let offset_exact = r#""2023-12-31T23:00:00-01:00""#;
    let ok: AuditTimestamp = serde_json::from_str(offset_exact).unwrap();
    assert_eq!(ok.as_inner().timestamp(), Y2024);
    assert_eq!(
        serde_json::to_string(&ok).unwrap(),
        r#""2024-01-01T00:00:00Z""#
    );

    // Malformed / wrong-type wire values fail cleanly.
    drop(serde_json::from_str::<AuditTimestamp>(r#""not-a-timestamp""#).unwrap_err());
    drop(serde_json::from_str::<AuditTimestamp>("1704067200").unwrap_err());
}
