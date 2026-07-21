//! Property round-trips for `TotalMap` construction and serde.

#![expect(
    clippy::unwrap_used,
    clippy::disallowed_methods,
    reason = "integration property test: unwrap keeps the focus on the API"
)]

use proptest::prelude::*;
use whittle::{TotalMap, closed_set};

closed_set! {
    /// A property-test key.
    pub enum Key {
        /// First key.
        First = "first",
        /// Second key.
        Second = "second",
    }
}

fn invalid_assignments() -> impl Strategy<Value = Vec<(Key, i64)>> {
    let key = prop_oneof![Just(Key::First), Just(Key::Second)];
    prop::collection::vec((key, any::<i64>()), 0..=6).prop_filter(
        "assignment must be missing or duplicate at least one key",
        |entries| {
            let first = entries.iter().filter(|(key, _)| *key == Key::First).count();
            let second = entries
                .iter()
                .filter(|(key, _)| *key == Key::Second)
                .count();
            first != 1 || second != 1
        },
    )
}

fn invalid_wire_maps() -> impl Strategy<Value = String> {
    let missing = prop_oneof![
        Just("{}".to_string()),
        any::<i64>().prop_map(|value| format!(r#"{{"first":{value}}}"#)),
        any::<i64>().prop_map(|value| format!(r#"{{"second":{value}}}"#)),
    ];
    let duplicate = (
        prop_oneof![Just("first"), Just("second")],
        any::<i64>(),
        any::<i64>(),
        any::<bool>(),
    )
        .prop_map(|(key, first, second, include_other)| {
            let middle = if include_other {
                if key == "first" {
                    ",\"second\":0"
                } else {
                    ",\"first\":0"
                }
            } else {
                ""
            };
            format!(r#"{{"{key}":{first}{middle},"{key}":{second}}}"#)
        });
    let unknown = whittle::closed_set::rejects::<Key>().prop_map(|key| {
        let encoded = serde_json::to_string(&key).unwrap();
        format!("{{{encoded}:0}}")
    });

    prop_oneof![missing, duplicate, unknown]
}

proptest! {
    #[test]
    fn complete_assignments_round_trip_through_construction(first: i64, second: i64) {
        let entries = [(Key::Second, second), (Key::First, first)];

        let map = TotalMap::try_new(entries).unwrap();

        prop_assert_eq!(map[Key::First], first);
        prop_assert_eq!(map[Key::Second], second);
    }

    #[test]
    fn every_structurally_invalid_assignment_is_rejected(entries in invalid_assignments()) {
        prop_assert!(TotalMap::try_new(entries).is_err());
    }

    #[test]
    fn data_and_wire_representations_round_trip(map in any::<TotalMap<Key, i64>>()) {
        let json = serde_json::to_string(&map).unwrap();

        let round: TotalMap<Key, i64> = serde_json::from_str(&json).unwrap();

        prop_assert_eq!(round, map);
    }

    #[test]
    fn every_invalid_wire_map_is_rejected(wire in invalid_wire_maps()) {
        prop_assert!(serde_json::from_str::<TotalMap<Key, i64>>(&wire).is_err());
    }
}

#[test]
fn rejects_non_map_wire_representations() {
    let error = serde_json::from_str::<TotalMap<Key, i64>>("[]").unwrap_err();

    assert_eq!(
        error.to_string(),
        "invalid type: sequence, expected a map with exactly one value for each of 2 declared keys at line 1 column 0",
    );
}

#[test]
fn rejects_duplicate_wire_keys() {
    let error = serde_json::from_str::<TotalMap<Key, i64>>(r#"{"first":1,"first":2,"second":3}"#)
        .unwrap_err();

    assert_eq!(
        error.to_string(),
        r#"duplicate value for key "first" at line 1 column 20"#,
    );
}

#[test]
fn rejects_unknown_wire_keys() {
    let error = serde_json::from_str::<TotalMap<Key, i64>>(r#"{"first":1,"other":2,"second":3}"#)
        .unwrap_err();

    assert_eq!(
        error.to_string(),
        r#"invalid value "other": expected one of "first", "second" at line 1 column 18"#,
    );
}

#[test]
fn formats_values_with_wire_keys_in_declaration_order() {
    let map = TotalMap::try_new([(Key::Second, 2_i64), (Key::First, 1)]).unwrap();

    assert_eq!(format!("{map:?}"), r#"{"first": 1, "second": 2}"#);
}

#[test]
fn formats_construction_errors_with_the_wire_key() {
    let error = TotalMap::try_new([(Key::First, 1_i64)]).unwrap_err();

    assert_eq!(error.to_string(), r#"missing value for key "second""#);
}
