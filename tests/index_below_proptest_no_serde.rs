//! Serde-free property tests for `IndexBelow<N>` (`ARC-L4-01`, `VS-PRIM-01`,
//! `VS-SCH-02`).
//!
//! Serde-using `tests/index_below_proptest.rs` ports in `L4-03` once
//! cross-feature integration tests are enabled.

#![expect(
    clippy::unwrap_used,
    clippy::disallowed_methods,
    reason = "integration test: unwrap keeps the focus on the facade API"
)]

use proptest::prelude::*;
use vs::Refined;
use vs::primitive::IndexBelow;
use vs::testing::prop_total;

type Slot8 = Refined<usize, IndexBelow<8>>;
type Slot1 = Refined<usize, IndexBelow<1>>;

proptest! {
    #[test]
    fn generated_index_is_strictly_below_bound_and_indexes_safely(idx in any::<Slot8>()) {
        let arr = [10_u32, 20, 30, 40, 50, 60, 70, 80];
        let raw = *idx.as_inner();
        prop_assert!(raw < 8);
        let expected = u32::try_from(raw).unwrap().checked_add(1).unwrap().checked_mul(10).unwrap();
        prop_assert_eq!(*idx.get_from(&arr), expected);

        let mut mut_arr = arr;
        *idx.get_mut_from(&mut mut_arr) = 999;
        prop_assert_eq!(*idx.get_from(&mut_arr), 999);
    }

    #[test]
    fn checked_add_and_sub_preserve_index_invariant(
        idx in any::<Slot8>(),
        delta in 0_usize..12_usize,
    ) {
        let raw = *idx.as_inner();
        match idx.checked_add(delta) {
            Some(next) => prop_assert_eq!(*next.as_inner(), raw.checked_add(delta).unwrap()),
            None => prop_assert!(raw.checked_add(delta).is_none_or(|sum| sum >= 8)),
        }
        match idx.checked_sub(delta) {
            Some(prev) => prop_assert_eq!(*prev.as_inner(), raw.checked_sub(delta).unwrap()),
            None => prop_assert!(delta > raw),
        }
    }

    #[test]
    fn singleton_index_below_one_always_yields_zero(idx in any::<Slot1>()) {
        prop_assert_eq!(*idx.as_inner(), 0);
        let single = [42_u8];
        prop_assert_eq!(*idx.get_from(&single), 42);
    }
}

#[test]
fn get_from_is_total_across_generated_indices() {
    let table = [0_usize, 1, 2, 3, 4, 5, 6, 7];
    prop_total(any::<Slot8>(), |idx| *idx.get_from(&table));
}
