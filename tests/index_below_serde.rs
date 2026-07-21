//! Serde ingress and egress for `IndexBelow<N>`.
//!
//! The wire shape stays a plain `usize`; deserialization reconstructs
//! the proof through the rule and rejects an index at or above `N`.

#![expect(
    clippy::unwrap_used,
    clippy::disallowed_methods,
    reason = "integration test: unwrap keeps the focus on the API"
)]

use whittle::Refined;
use whittle::primitive::IndexBelow;

type StateId = Refined<usize, IndexBelow<4>>;

#[test]
fn round_trips_as_a_plain_usize() {
    let state: StateId = Refined::try_new(3).unwrap();

    let json = serde_json::to_string(&state).unwrap();
    let round: StateId = serde_json::from_str(&json).unwrap();

    assert_eq!(json, "3");
    assert_eq!(round, state);
}

#[test]
fn rejects_the_upper_bound_at_ingress() {
    let error = serde_json::from_str::<StateId>("4").unwrap_err();

    assert_eq!(error.to_string(), "index 4 is not below its upper bound",);
}

#[test]
fn rejects_non_usize_wire_values_before_refinement() {
    let error = serde_json::from_str::<StateId>("-1").unwrap_err();

    assert_eq!(
        error.to_string(),
        "invalid value: integer `-1`, expected usize at line 1 column 2",
    );
}
