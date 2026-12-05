//! Macro-free property tests for handwritten `ClosedSet` and `TotalMap<K, V>`
//! (`ARC-L4-01`, `VS-PRIM-06`, `VS-SCH-02`).

#![expect(
    clippy::unwrap_used,
    clippy::disallowed_methods,
    reason = "integration test: unwrap keeps the focus on the facade API"
)]

use proptest::prelude::*;
use vs::{
    ClosedSet, TotalMap, arbitrary_closed_set, arbitrary_closed_set_invalid, arbitrary_total_map,
    parse_closed_set, verify_table,
};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Tier {
    Free,
    Pro,
    Enterprise,
}

impl ClosedSet for Tier {
    fn members() -> &'static [(&'static str, Self)] {
        &[
            ("free", Self::Free),
            ("pro", Self::Pro),
            ("enterprise", Self::Enterprise),
        ]
    }

    fn index_of(self) -> usize {
        match self {
            Self::Free => 0,
            Self::Pro => 1,
            Self::Enterprise => 2,
        }
    }

    fn as_str(self) -> &'static str {
        match self {
            Self::Free => "free",
            Self::Pro => "pro",
            Self::Enterprise => "enterprise",
        }
    }
}

#[test]
fn handwritten_closed_set_table_is_valid() {
    assert_eq!(verify_table::<Tier>(), Ok(()));
}

proptest! {
    #[test]
    fn closed_set_admissible_generator_round_trips_losslessly(tier in arbitrary_closed_set::<Tier>()) {
        let wire = tier.as_str();
        prop_assert_eq!(parse_closed_set::<Tier>(wire), Ok(tier));
    }

    #[test]
    fn closed_set_invalid_generator_always_rejects(bad in arbitrary_closed_set_invalid::<Tier>()) {
        let err = parse_closed_set::<Tier>(&bad).unwrap_err();
        prop_assert!(err.value().chars().count() <= 64);
    }

    #[test]
    fn total_map_arbitrary_covers_every_key_and_preserves_map_zip_laws(
        left in any::<TotalMap<Tier, i16>>(),
        right in arbitrary_total_map::<Tier, i16, _>(-100_i16..=100_i16),
    ) {
        prop_assert_eq!(left.len(), Tier::members().len());
        prop_assert_eq!(right.len(), Tier::members().len());

        let doubled = left.clone().map(|_k, v| i32::from(v).checked_mul(2).unwrap());
        let zipped = left.clone().zip(right.clone());

        for &(_, key) in Tier::members() {
            prop_assert_eq!(left.try_get(key), Some(left.get(key)));
            prop_assert_eq!(*doubled.get(key), i32::from(*left.get(key)).checked_mul(2).unwrap());
            prop_assert_eq!(*zipped.get(key), (*left.get(key), *right.get(key)));
        }
    }
}
