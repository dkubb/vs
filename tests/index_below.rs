//! `usize`-native finite indices with `IndexBelow<N>`.
//!
//! The SAME const parameter binds the index proof to a sized table;
//! construction rejects every value outside `0..N`, checked arithmetic returns
//! the same typed index only while it stays valid, and `get_from` /
//! `get_mut_from` provide Verus-proved panic-free array indexing.

#![expect(
    clippy::unwrap_used,
    clippy::disallowed_methods,
    reason = "integration test: unwrap keeps the focus on the API"
)]

use vs::Refined;
use vs::primitive::{IndexBelow, IndexError};

type StateId<const N: usize> = Refined<usize, IndexBelow<N>>;

fn state_name<'name, const N: usize>(states: &[&'name str; N], state: StateId<N>) -> &'name str {
    state.get_from(states)
}

#[test]
fn constructs_exactly_the_indices_below_the_bound() {
    let first: StateId<4> = Refined::try_new(0).unwrap();
    let last: StateId<4> = Refined::try_new(3).unwrap();

    assert_eq!(*first.as_inner(), 0);
    assert_eq!(*last.as_inner(), 3);
    assert_eq!(
        Refined::<usize, IndexBelow<4>>::try_new(4),
        Err(IndexError::OutOfRange { value: 4 }),
    );
}

#[test]
fn const_constructor_produces_a_refined_index() {
    const START: StateId<4> = match IndexBelow::<4>::try_new(0) {
        Ok(state) => state,
        Err(_) => panic!("valid state literal"),
    };

    assert_eq!(*START.as_inner(), 0);
}

#[test]
fn the_same_bound_ties_the_index_to_the_table() {
    let mut states = ["idle", "running", "done"];
    let current: StateId<3> = Refined::try_new(1).unwrap();

    assert_eq!(state_name(&states, current), "running");
    *current.get_mut_from(&mut states) = "paused";
    assert_eq!(state_name(&states, current), "paused");
}

#[test]
fn checked_arithmetic_preserves_the_bound() {
    let state: StateId<4> = Refined::try_new(1).unwrap();

    assert_eq!(state.checked_add(2).map(|next| *next.as_inner()), Some(3));
    assert_eq!(state.checked_add(3), None);
    assert_eq!(
        state.checked_add(2).and_then(|next| next.checked_sub(3)),
        Some(IndexBelow::<4>::try_new(0).unwrap()),
    );
    assert_eq!(state.checked_sub(2), None);
}
