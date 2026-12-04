//! Property tests for `TotalMap<K, V>`, `closed_set!`, and `record!` filtered
//! `Arbitrary` generation (`VS-PRIM-06`, `VS-API-03`, `VS-SCH-02`, `ARC-L3-02`,
//! `ARC-L4-01`).
//!
//! Compiles and passes with `--features proptest` alone; when `serde` is also
//! enabled (e.g., `--all-features`), additionally verifies `TotalMap` and
//! `record!` wire round-trip and invalid-wire rejection properties.

#![expect(
    clippy::unwrap_used,
    clippy::disallowed_methods,
    reason = "integration property test: unwrap keeps the focus on the API"
)]

use proptest::prelude::*;
use vs::primitive::Within;
use vs::testing::prop_total;
use vs::{
    CLOSED_SET_ERROR_MAX_CHARS, ClosedSet, TotalMap, arbitrary_closed_set_invalid,
    arbitrary_total_map, closed_set, record, refinement,
};

closed_set! {
    /// A property-test closed-set key.
    pub enum Key {
        /// First key.
        First = "first",
        /// Second key.
        Second = "second",
    }
}

refinement! {
    /// Calendar year in `2000..=2100`.
    #[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
    pub Year: u16, Within<2000, 2100>;
    const try_new;
    verified(Clone, Eq, Ord);
}

record! {
    /// Pure single-source `record!` enforcing `lo <= hi`.
    #[derive(Debug, Clone, Copy, PartialEq, Eq)]
    pub struct OrderedSpan {
        /// Inclusive lower endpoint.
        lo: u16,
        /// Inclusive upper endpoint.
        hi: u16,
    }

    rule(lo, hi) {
        if *lo <= *hi {
            Ok(())
        } else {
            Err(OrderedSpanError::Inverted)
        }
    }

    /// Error returned by [`OrderedSpan::try_new`].
    #[derive(Clone, Copy)]
    error OrderedSpanError {
        /// Endpoints are inverted.
        Inverted => "lo must be <= hi",
    }
}

record! {
    /// Split `exec_rule` / `spec_rule` / `proof_equiv` `record!` combining
    /// nested `refinement!` (`Year`) and `closed_set!` (`Key`) fields.
    #[derive(Debug, Clone, Copy, PartialEq, Eq)]
    pub struct TaggedYearWindow {
        /// Key labelling this window.
        tag: Key,
        /// Inclusive start year.
        start: Year,
        /// Inclusive end year.
        end: Year,
    }

    exec_rule(tag, start, end) {
        let _: &Key = tag;
        if *start.as_inner() <= *end.as_inner() {
            Ok(())
        } else {
            Err(TaggedYearWindowError::EndBeforeStart)
        }
    }

    spec_rule(tag, start, end) {
        let _ = tag;
        if start <= end {
            Ok(())
        } else {
            Err(TaggedYearWindowError::EndBeforeStart)
        }
    }

    proof_equiv(tag, start, end) {
        let _ = (tag, start, end);
    }

    /// Error returned by [`TaggedYearWindow::try_new`].
    #[derive(Clone, Copy)]
    error TaggedYearWindowError {
        /// End year precedes start year.
        EndBeforeStart => "end year precedes start year",
    }
}

fn invalid_assignments() -> impl Strategy<Value = Vec<(Key, i64)>> {
    let key = prop_oneof![Just(Key::First), Just(Key::Second)];
    prop::collection::vec((key, any::<i64>()), 0..=6).prop_filter(
        "assignment must be missing or duplicate at least one key",
        |entries| {
            let first = entries.iter().filter(|(k, _)| *k == Key::First).count();
            let second = entries.iter().filter(|(k, _)| *k == Key::Second).count();
            first != 1 || second != 1
        },
    )
}

proptest! {
    #[test]
    fn closed_set_arbitrary_round_trips_losslessly(key in any::<Key>()) {
        let wire = key.as_str();
        prop_assert_eq!(Key::parse(wire), Ok(key));
        prop_assert_eq!(wire.parse::<Key>(), Ok(key));
    }

    #[test]
    fn closed_set_invalid_generator_always_rejects_with_bounded_preview(
        bad in arbitrary_closed_set_invalid::<Key>(),
    ) {
        let err = Key::parse(&bad).unwrap_err();
        prop_assert!(err.value().chars().count() <= CLOSED_SET_ERROR_MAX_CHARS);
    }

    #[test]
    fn complete_assignments_round_trip_through_construction(first: i64, second: i64) {
        let entries = [(Key::Second, second), (Key::First, first)];

        let map = TotalMap::try_new(entries).unwrap();

        prop_assert_eq!(map[Key::First], first);
        prop_assert_eq!(map[Key::Second], second);
        prop_assert_eq!(map.try_get(Key::First), Some(&first));
        prop_assert_eq!(map.try_get(Key::Second), Some(&second));
    }

    #[test]
    fn every_structurally_invalid_assignment_is_rejected(entries in invalid_assignments()) {
        prop_assert!(TotalMap::try_new(entries).is_err());
    }

    #[test]
    fn total_map_arbitrary_preserves_totality_map_and_zip(
        left in any::<TotalMap<Key, i32>>(),
        right in arbitrary_total_map::<Key, i32, _>(-100_i32..=100_i32),
    ) {
        prop_assert_eq!(left.len(), Key::COUNT);
        prop_assert_eq!(right.len(), Key::COUNT);

        let incremented = left.clone().map(|_k, v| v.saturating_add(1));
        let zipped = left.clone().zip(right.clone());
        for &(_, k) in Key::members() {
            prop_assert_eq!(left.try_get(k), Some(left.get(k)));
            prop_assert_eq!(*incremented.get(k), left.get(k).saturating_add(1));
            prop_assert_eq!(*zipped.get(k), (*left.get(k), *right.get(k)));
        }
    }

    #[test]
    fn pure_record_arbitrary_always_satisfies_cross_field_invariant(span in any::<OrderedSpan>()) {
        prop_assert!(*span.lo() <= *span.hi());
        let rebuilt = OrderedSpan::try_new(*span.lo(), *span.hi()).unwrap();
        prop_assert_eq!(rebuilt, span);
    }

    #[test]
    fn split_record_with_refinement_and_closed_set_fields_satisfies_all_invariants(
        window in any::<TaggedYearWindow>(),
    ) {
        let start = *window.start().as_inner();
        let end = *window.end().as_inner();
        prop_assert!((2000..=2100).contains(&start));
        prop_assert!((2000..=2100).contains(&end));
        prop_assert!(start <= end);
        prop_assert_eq!(Key::parse(window.tag().as_str()), Ok(*window.tag()));

        let rebuilt = TaggedYearWindow::try_new(*window.tag(), *window.start(), *window.end()).unwrap();
        prop_assert_eq!(rebuilt, window);
    }
}

#[test]
fn record_and_total_map_accessors_are_total() {
    prop_total(any::<TaggedYearWindow>(), |w| {
        (*w.tag(), *w.start().as_inner(), *w.end().as_inner())
    });
    prop_total(any::<TotalMap<Key, i16>>(), |m| {
        (m[Key::First], m[Key::Second])
    });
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

#[cfg(feature = "serde")]
mod serde_proptest {
    use super::{Key, TaggedYearWindow, TotalMap, arbitrary_closed_set_invalid};
    use proptest::prelude::*;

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
        let unknown = arbitrary_closed_set_invalid::<Key>().prop_map(|key| {
            let encoded = serde_json::to_string(&key).unwrap();
            format!("{{{encoded}:0}}")
        });

        prop_oneof![missing, duplicate, unknown]
    }

    proptest! {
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

        #[test]
        fn record_arbitrary_round_trips_through_flat_json(window in any::<TaggedYearWindow>()) {
            let json = serde_json::to_string(&window).unwrap();
            let round: TaggedYearWindow = serde_json::from_str(&json).unwrap();

            prop_assert_eq!(round, window);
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
        let error =
            serde_json::from_str::<TotalMap<Key, i64>>(r#"{"first":1,"first":2,"second":3}"#)
                .unwrap_err();

        assert_eq!(
            error.to_string(),
            r#"duplicate value for key "first" at line 1 column 20"#,
        );
    }

    #[test]
    fn rejects_unknown_wire_keys() {
        let error =
            serde_json::from_str::<TotalMap<Key, i64>>(r#"{"first":1,"other":2,"second":3}"#)
                .unwrap_err();

        assert_eq!(
            error.to_string(),
            r#"invalid value "other": expected one of "first", "second" at line 1 column 18"#,
        );
    }
}
