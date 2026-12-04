//! Bidirectional construction, arithmetic, macro, and wire properties for
//! `IndexBelow<N>` (`VS-PRIM-01`, `VS-CORE-06`, `VS-SCH-02`, `ARC-L4-01`).

#![expect(
    clippy::unwrap_used,
    clippy::disallowed_methods,
    reason = "integration property test: unwrap keeps the focus on the API"
)]

use proptest::prelude::*;
use vs::primitive::{IndexBelow, IndexError};
use vs::{Refined, refinement};

type Index = Refined<usize, IndexBelow<7>>;

refinement! {
    /// Named domain index in `0..7` generated via `refinement!`.
    #[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
    pub DaySlot: usize, IndexBelow<7>;
    const try_new;
    impl Display;
}

proptest! {
    #[test]
    fn constructor_admits_every_value_below_the_bound(raw in 0_usize..7) {
        let index = Index::try_new(raw).unwrap();

        prop_assert_eq!(*index.as_inner(), raw);
    }

    #[test]
    fn constructor_rejects_every_value_at_or_above_the_bound(raw in 7_usize..=usize::MAX) {
        prop_assert_eq!(
            Index::try_new(raw),
            Err(IndexError::OutOfRange { value: raw }),
        );
    }

    #[test]
    fn checked_add_is_some_exactly_for_in_range_native_sums(
        raw in 0_usize..7,
        rhs in any::<usize>(),
    ) {
        let index = Index::try_new(raw).unwrap();
        let expected = raw.checked_add(rhs).filter(|sum| *sum < 7);

        prop_assert_eq!(index.checked_add(rhs).map(|sum| *sum.as_inner()), expected);
    }

    #[test]
    fn checked_sub_is_some_exactly_without_native_underflow(
        raw in 0_usize..7,
        rhs in any::<usize>(),
    ) {
        let index = Index::try_new(raw).unwrap();
        let expected = raw.checked_sub(rhs);

        prop_assert_eq!(index.checked_sub(rhs).map(|difference| *difference.as_inner()), expected);
    }

    #[test]
    fn arbitrary_refined_indices_are_always_below_the_bound(index in any::<Index>()) {
        prop_assert!(*index.as_inner() < 7);
    }

    #[test]
    fn typed_indices_round_trip_through_the_wire(index in any::<Index>()) {
        let json = serde_json::to_string(&index).unwrap();
        let round: Index = serde_json::from_str(&json).unwrap();

        prop_assert_eq!(round, index);
    }

    #[test]
    fn every_admissible_wire_usize_reconstructs_the_same_index(raw in 0_usize..7) {
        let json = serde_json::to_string(&raw).unwrap();
        let index: Index = serde_json::from_str(&json).unwrap();

        prop_assert_eq!(*index.as_inner(), raw);
    }

    #[test]
    fn every_inadmissible_wire_usize_is_rejected(raw in 7_usize..=usize::MAX) {
        let json = serde_json::to_string(&raw).unwrap();

        prop_assert!(serde_json::from_str::<Index>(&json).is_err());
    }

    #[test]
    fn refinement_domain_index_arbitrary_and_serde_round_trip(slot in any::<DaySlot>()) {
        prop_assert!(*slot.as_inner() < 7);

        let json = serde_json::to_string(&slot).unwrap();
        let round: DaySlot = serde_json::from_str(&json).unwrap();
        prop_assert_eq!(round, slot);
        prop_assert_eq!(round.to_string(), slot.as_inner().to_string());
    }
}
