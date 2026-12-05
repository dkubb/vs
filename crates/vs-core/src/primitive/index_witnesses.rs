//! Layer 1 proof and execution witnesses for [`IndexBelow`] (`L1-01`,
//! `ARC-L1-01`).
//!
//! Compiled ONLY under `cfg(verus_only)` (discharged by Z3 in `scripts/verify`)
//! and `cfg(test)` (executed by `cargo test` and `just coverage`).

use crate::kernel::carrier::Refined;
use crate::kernel::laws::unwrap_proved_some;
#[cfg(verus_only)]
use crate::kernel::traits::Model;
use crate::primitive::index::IndexBelow;
use vstd::prelude::*;

verus! {

/// Proof witness: `get_from` returns the exact array element at `idx.model()`
/// with zero runtime bounds panics.
const fn witness_index_get_from(table: &[u32; 4], idx: Refined<usize, IndexBelow<4>>) -> (val: u32)
    ensures
        val == table@[idx.model()],
{
    *idx.get_from(table)
}

/// Proof witness: `get_mut_from` updates the exact slot at `idx.model()` while
/// preserving all other array slots.
const fn witness_index_set_slot(
    table: &mut [u32; 4],
    idx: Refined<usize, IndexBelow<4>>,
    new_val: u32,
)
    ensures
        final(table)@ == old(table)@.update(idx.model(), new_val),
{
    let slot = idx.get_mut_from(table);
    *slot = new_val;
}

/// Proof witness: `checked_add` followed by proved-succeeding `checked_sub`
/// preserves `< N` and exact integer arithmetic.
#[expect(
    clippy::option_if_let_else,
    reason = "Verus verifies explicit Option match directly without closure spec plumbing"
)]
fn witness_index_arithmetic(idx: Refined<usize, IndexBelow<5>>) -> (res: Option<usize>)
    ensures
        idx.model() + 2 < 5 ==> res == Some((idx.model() + 1) as usize),
        idx.model() + 2 >= 5 ==> res.is_none(),
{
    match idx.checked_add(2) {
        Some(bumped) => {
            let back = unwrap_proved_some(bumped.checked_sub(1));
            Some(*back.as_inner())
        },
        None => None,
    }
}

/// Proof witness: `checked_sub` exercises both underflow and in-range paths.
const fn witness_index_sub(idx: Refined<usize, IndexBelow<5>>, delta: usize) -> (res: Option<usize>)
    ensures
        idx.model() >= delta as int ==> res == Some((idx.model() - delta as int) as usize),
        idx.model() < delta as int ==> res.is_none(),
{
    match idx.checked_sub(delta) {
        Some(back) => Some(*back.as_inner()),
        None => None,
    }
}

} // verus!

#[cfg(test)]
mod tests {
    use super::{
        witness_index_arithmetic, witness_index_get_from, witness_index_set_slot, witness_index_sub,
    };
    use crate::kernel::carrier::Refined;
    use crate::primitive::index::IndexBelow;

    #[test]
    fn index_witnesses_execute_all_reachable_paths() {
        let mut table = [10_u32, 20, 30, 40];
        let idx = Refined::<usize, IndexBelow<4>>::try_new(2).expect("2 < 4");
        assert_eq!(witness_index_get_from(&table, idx), 30);

        witness_index_set_slot(&mut table, idx, 99);
        assert_eq!(table, [10, 20, 99, 40]);

        let low = Refined::<usize, IndexBelow<5>>::try_new(1).expect("1 < 5");
        assert_eq!(witness_index_arithmetic(low), Some(2));
        assert_eq!(witness_index_sub(low, 1), Some(0));
        assert_eq!(witness_index_sub(low, 2), None);

        let high = Refined::<usize, IndexBelow<5>>::try_new(3).expect("3 < 5");
        assert_eq!(witness_index_arithmetic(high), None);
    }
}
