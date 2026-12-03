//! Integration test verifying `Refined::try_extend` unwind safety when the
//! caller-supplied iterator panics mid-iteration (`ARC-L1-03`, `VS-PRIM-04`).

use core::panic::AssertUnwindSafe;
use std::panic::catch_unwind;
use vs_core::{LenItems, Refined};

struct PanickingAfterOne {
    emitted: bool,
}

impl Iterator for PanickingAfterOne {
    type Item = i32;

    fn next(&mut self) -> Option<Self::Item> {
        assert!(!self.emitted, "simulated iterator panic on second item");
        self.emitted = true;
        Some(99)
    }
}

#[test]
fn try_extend_preserves_receiver_when_iterator_panics() {
    let mut items = Refined::<Vec<i32>, LenItems<1, 4>>::try_new(vec![1, 2])
        .expect("initial vector satisfies LenItems<1, 4>");

    let outcome = catch_unwind(AssertUnwindSafe(|| {
        drop(items.try_extend(PanickingAfterOne { emitted: false }));
    }));
    assert!(outcome.is_err(), "iterator must panic during staging");
    assert_eq!(
        items.as_inner(),
        &[1, 2],
        "receiver must remain completely unchanged after iterator panic"
    );

    // Subsequent mutations still obey LenItems<1, 4>:
    items.try_push(3).expect("receiver remains usable");
    assert_eq!(items.as_inner(), &[1, 2, 3]);
}
