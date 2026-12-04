//! Serde round-trips for `TotalMap<K, V>` over `closed_set!` keys (`VS-CORE-06`,
//! `VS-PRIM-06`, `VS-SELF-03`, `ARC-L2-03`, `ARC-L3-02`, `ARC-L4-01`).
//!
//! Egress uses the `ClosedSet` wire strings in declaration order; ingress
//! rejects unknown, missing, and duplicate keys — as well as invalid nested
//! `refinement!` values — before a total map can exist.

#![expect(
    clippy::unwrap_used,
    clippy::disallowed_methods,
    reason = "integration test: unwrap keeps the focus on the API"
)]

use vs::primitive::{NumericError, Within};
use vs::{TotalMap, closed_set, refinement};

closed_set! {
    /// A service region.
    pub enum Region {
        /// Western region.
        West = "west",
        /// Eastern region.
        East = "east",
    }
}

closed_set! {
    /// Three-member deployment environment to verify declaration-order missing
    /// key reporting.
    pub enum Environment {
        /// Development environment.
        Dev = "dev",
        /// Staging environment.
        Staging = "staging",
        /// Production environment.
        Prod = "prod",
    }
}

refinement! {
    /// Positive quota ceiling in `1..=100`.
    #[derive(Debug, Clone, Copy, PartialEq, Eq)]
    pub Quota: u32, Within<1, 100>;

    /// Flat domain error for [`Quota`].
    error NumericError => pub QuotaError {
        /// Quota outside `1..=100`.
        NumericError::OutOfRange { value } => OutOfRange {
            /// Offending numeric value.
            value: i128,
        }: "quota {value} not in 1..=100",
    }
}

#[test]
fn round_trips_the_total_wire_map_in_declaration_order() {
    let quotas = TotalMap::try_new([(Region::East, 20_u32), (Region::West, 10)]).unwrap();

    let json = serde_json::to_string(&quotas).unwrap();
    let round: TotalMap<Region, u32> = serde_json::from_str(&json).unwrap();

    assert_eq!(json, r#"{"west":10,"east":20}"#);
    assert_eq!(round, quotas);
}

#[test]
fn rejects_missing_duplicate_and_unknown_keys() {
    let missing = serde_json::from_str::<TotalMap<Region, u32>>(r#"{"west":10}"#).unwrap_err();
    assert_eq!(
        missing.to_string(),
        r#"missing value for key "east" at line 1 column 11"#,
    );

    let duplicate =
        serde_json::from_str::<TotalMap<Region, u32>>(r#"{"west":10,"west":11,"east":20}"#)
            .unwrap_err();
    assert_eq!(
        duplicate.to_string(),
        r#"duplicate value for key "west" at line 1 column 20"#,
    );

    let unknown =
        serde_json::from_str::<TotalMap<Region, u32>>(r#"{"west":10,"north":30,"east":20}"#)
            .unwrap_err();
    assert_eq!(
        unknown.to_string(),
        r#"invalid value "north": expected one of "west", "east" at line 1 column 18"#,
    );
}

#[test]
fn reports_first_missing_key_in_declaration_order() {
    let empty = serde_json::from_str::<TotalMap<Environment, u32>>("{}").unwrap_err();
    assert_eq!(
        empty.to_string(),
        r#"missing value for key "dev" at line 1 column 2"#,
    );

    let missing_dev_and_prod =
        serde_json::from_str::<TotalMap<Environment, u32>>(r#"{"staging":2}"#).unwrap_err();
    assert_eq!(
        missing_dev_and_prod.to_string(),
        r#"missing value for key "dev" at line 1 column 13"#,
    );
}

#[test]
fn rejects_non_map_wire_representations() {
    let error = serde_json::from_str::<TotalMap<Region, u32>>("[]").unwrap_err();

    assert_eq!(
        error.to_string(),
        "invalid type: sequence, expected a map with exactly one value for each of 2 declared keys at line 1 column 0",
    );
}

#[test]
fn formats_values_with_wire_keys_in_declaration_order() {
    let map = TotalMap::try_new([(Region::East, 20_u32), (Region::West, 10)]).unwrap();

    assert_eq!(format!("{map:?}"), r#"{"west": 10, "east": 20}"#);
}

#[test]
fn gates_nested_refinement_values_at_wire_ingress() {
    let valid = TotalMap::try_new([
        (Region::West, Quota::try_new(10).unwrap()),
        (Region::East, Quota::try_new(50).unwrap()),
    ])
    .unwrap();
    let json = serde_json::to_string(&valid).unwrap();
    assert_eq!(json, r#"{"west":10,"east":50}"#);
    let round: TotalMap<Region, Quota> = serde_json::from_str(&json).unwrap();
    assert_eq!(round, valid);

    let bad_val =
        serde_json::from_str::<TotalMap<Region, Quota>>(r#"{"west":10,"east":0}"#).unwrap_err();
    assert_eq!(
        bad_val.to_string(),
        "quota 0 not in 1..=100 at line 1 column 20",
    );
}
