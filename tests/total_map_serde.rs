//! Serde round-trips for `TotalMap`.
//!
//! Egress uses the `ClosedSet` wire strings in declaration order;
//! ingress rejects unknown, missing, and duplicate keys before a
//! total map can exist.

#![expect(
    clippy::unwrap_used,
    clippy::disallowed_methods,
    reason = "integration test: unwrap keeps the focus on the API"
)]

use whittle::{TotalMap, closed_set};

closed_set! {
    /// A service region.
    pub enum Region {
        /// Western region.
        West = "west",
        /// Eastern region.
        East = "east",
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
