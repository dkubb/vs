//! Serde round-trip for `closed_set!`-generated enums (`VS-CORE-06`,
//! `VS-PRIM-06`, `VS-SELF-03`, `ARC-L3-02`, `ARC-L4-01`).
//!
//! The macro emits `Serialize`/`Deserialize` impls behind `vs`'s `serde`
//! feature: the wire shape is the **plain wire string** — no enum-variant
//! wrapping — and deserialization routes through `parse_closed_set`, so
//! untrusted ingress is gated by the same boundary morphism as every other
//! construction path and rejections carry bounded `ClosedSetError`
//! diagnostics.

#![expect(
    clippy::unwrap_used,
    clippy::disallowed_methods,
    reason = "integration test: unwrap keeps the focus on the API"
)]

use serde::{Deserialize, Serialize};
use vs::{CLOSED_SET_ERROR_MAX_CHARS, closed_set};

closed_set! {
    /// Account activity status as reported by the provider.
    pub enum ActivityStatus {
        /// The account is in active use.
        Active = "active",
        /// The account is dormant.
        Inactive = "inactive",
    }
}

closed_set! {
    /// Ten-member closed set exercising expected-list overflow truncation in
    /// `ClosedSetError` formatting at serde ingress.
    enum PipelineStage {
        Stage0 = "stage_0",
        Stage1 = "stage_1",
        Stage2 = "stage_2",
        Stage3 = "stage_3",
        Stage4 = "stage_4",
        Stage5 = "stage_5",
        Stage6 = "stage_6",
        Stage7 = "stage_7",
        Stage8 = "stage_8",
        Stage9 = "stage_9",
    }
}

/// A provider payload embedding the closed-set enum as a field.
#[derive(Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct Account {
    /// Current activity status.
    status: ActivityStatus,
}

#[test]
fn round_trips_the_plain_wire_string() {
    let account = Account {
        status: ActivityStatus::Active,
    };
    let json = serde_json::to_string(&account).unwrap();
    assert_eq!(json, r#"{"status":"active"}"#);

    let back: Account = serde_json::from_str(&json).unwrap();
    assert_eq!(back, account);

    let bare = serde_json::to_string(&ActivityStatus::Inactive).unwrap();
    assert_eq!(bare, r#""inactive""#);
    assert_eq!(
        serde_json::from_str::<ActivityStatus>(&bare).unwrap(),
        ActivityStatus::Inactive,
    );
}

#[test]
fn rejects_non_members_at_deserialize_time_with_domain_diagnostics() {
    let err = serde_json::from_str::<Account>(r#"{"status":"actve"}"#).unwrap_err();
    assert!(
        err.to_string()
            .contains(r#"invalid value "actve": expected one of "active", "inactive""#),
    );
}

#[test]
fn rejects_non_string_wire_values_naming_the_expected_set() {
    let err = serde_json::from_str::<Account>(r#"{"status":7}"#).unwrap_err();
    assert!(err.to_string().contains(r#"one of "active", "inactive""#));
}

#[test]
fn truncates_overlong_multibyte_wire_values_and_large_expected_sets() {
    // 80 multi-byte scalars (`é` = 2 UTF-8 bytes) exceeds `CLOSED_SET_ERROR_MAX_CHARS` (64).
    let long_utf8 = "é".repeat(80);
    let wire = serde_json::to_string(&long_utf8).unwrap();
    let err = serde_json::from_str::<ActivityStatus>(&wire).unwrap_err();
    let expected = format!(
        r#"invalid value "{}": expected one of "active", "inactive" at line 1 column 162"#,
        "é".repeat(CLOSED_SET_ERROR_MAX_CHARS),
    );
    assert_eq!(err.to_string(), expected);

    // >8 members truncates the expected set with the total count at serde ingress.
    let stage_err = serde_json::from_str::<PipelineStage>(r#""stage_99""#).unwrap_err();
    assert!(
        stage_err
            .to_string()
            .contains(r#"invalid value "stage_99""#)
    );
    assert!(stage_err.to_string().contains("(10 total)"));
}
