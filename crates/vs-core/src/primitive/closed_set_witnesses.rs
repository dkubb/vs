//! Layer 1 proof and execution witness for `L1-04a` ([`ClosedSet`],
//! `member_at`, `index_of`, `as_str`, `lemma_table_wf`, `lemma_bijection`,
//! generic corollaries, and [`verify_table`]).
//!
//! Compiled ONLY under `cfg(verus_only)` (discharged by Z3 in `scripts/verify`)
//! and `cfg(test)` (executed by `cargo test` and `just coverage`). Excluded
//! from non-test release library builds.

use crate::kernel::traits::{Model, StableModel};
use crate::primitive::closed_set_core::ClosedSet;
#[cfg(verus_only)]
use crate::primitive::closed_set_core::{
    lemma_closed_set_index_injective, lemma_closed_set_member_index_roundtrip,
    lemma_closed_set_wire_injective,
};
use vstd::prelude::*;

verus! {

/// Verus-verified closed-set witness enum exercising every [`ClosedSet`]
/// trait method, proof obligation, and corollary lemma.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum WitnessStatus {
    Active,
    Pending,
    Closed,
}

impl Model for WitnessStatus {
    type M = Self;

    open spec fn model(&self) -> Self {
        *self
    }
}

impl StableModel for WitnessStatus {

}

#[expect(
    clippy::redundant_static_lifetimes,
    reason = "Verus lowers `const` items into functions requiring explicit `'static` lifetimes"
)]
const WITNESS_MEMBERS: [(&'static str, WitnessStatus); 3] = [
    ("active", WitnessStatus::Active),
    ("pending", WitnessStatus::Pending),
    ("closed", WitnessStatus::Closed),
];

impl ClosedSet for WitnessStatus {
    open spec fn spec_members() -> Seq<(Seq<char>, Self)> {
        seq![
            ("active"@, WitnessStatus::Active),
            ("pending"@, WitnessStatus::Pending),
            ("closed"@, WitnessStatus::Closed),
        ]
    }

    open spec fn spec_index(self) -> int {
        match self {
            WitnessStatus::Active => 0,
            WitnessStatus::Pending => 1,
            WitnessStatus::Closed => 2,
        }
    }

    fn members() -> (table: &'static [(&'static str, Self)]) {
        &WITNESS_MEMBERS
    }

    proof fn lemma_table_wf() {
        reveal_strlit("active");
        reveal_strlit("pending");
        reveal_strlit("closed");
        assert("active"@[0] == 'a');
        assert("pending"@[0] == 'p');
        assert("closed"@[0] == 'c');
    }

    proof fn lemma_bijection(v: Self) {
    }

    fn index_of(self) -> (idx: usize) {
        match self {
            Self::Active => 0,
            Self::Pending => 1,
            Self::Closed => 2,
        }
    }

    fn as_str(self) -> (s: &'static str) {
        match self {
            Self::Active => "active",
            Self::Pending => "pending",
            Self::Closed => "closed",
        }
    }
}

/// Proof witness exercising the generic closed-set corollaries on `WitnessStatus`.
proof fn lemma_witness_corollaries(a: WitnessStatus, b: WitnessStatus)
    ensures
        (WitnessStatus::spec_index(a) == WitnessStatus::spec_index(b)) <==> (a == b),
        (WitnessStatus::spec_members()[WitnessStatus::spec_index(a)].0
            == WitnessStatus::spec_members()[WitnessStatus::spec_index(b)].0) <==> (a == b),
        WitnessStatus::spec_index(WitnessStatus::spec_members()[0].1) == 0,
        WitnessStatus::spec_index(WitnessStatus::spec_members()[1].1) == 1,
        WitnessStatus::spec_index(WitnessStatus::spec_members()[2].1) == 2,
{
    lemma_closed_set_index_injective(a, b);
    lemma_closed_set_wire_injective(a, b);
    lemma_closed_set_member_index_roundtrip::<WitnessStatus>(0);
    lemma_closed_set_member_index_roundtrip::<WitnessStatus>(1);
    lemma_closed_set_member_index_roundtrip::<WitnessStatus>(2);
}

/// Executable witness proving `member_at(v.index_of())` returns `Some((wire, v))`
/// matching `spec_members()[spec_index(v)]`.
pub fn witness_roundtrip(v: WitnessStatus) -> (entry: Option<(&'static str, WitnessStatus)>)
    ensures
        match entry {
            Some((s, out)) => s@ == WitnessStatus::spec_members()[WitnessStatus::spec_index(v)].0
                && out == v,
            None => false,
        },
{
    proof {
        WitnessStatus::lemma_bijection(v);
    }
    WitnessStatus::member_at(v.index_of())
}

} // verus!
#[cfg(test)]
mod tests {
    use super::{WitnessStatus, witness_roundtrip};
    use crate::kernel::traits::{Model, StableModel};
    use crate::primitive::closed_set_core::{ClosedSet, ClosedSetTableError, verify_table};

    fn assert_model_stable<T: Model + StableModel>() {}

    #[test]
    fn verified_witness_satisfies_closed_set_and_verify_table() {
        assert_model_stable::<WitnessStatus>();
        assert_model_stable::<ClosedSetTableError>();
        assert_eq!(verify_table::<WitnessStatus>(), Ok(()));

        let members = WitnessStatus::members();
        assert_eq!(
            members,
            &[
                ("active", WitnessStatus::Active),
                ("pending", WitnessStatus::Pending),
                ("closed", WitnessStatus::Closed),
            ]
        );

        for (idx, &(wire, variant)) in members.iter().enumerate() {
            assert_eq!(WitnessStatus::member_at(idx), Some((wire, variant)));
            assert_eq!(variant.index_of(), idx);
            assert_eq!(variant.as_str(), wire);
            assert_eq!(witness_roundtrip(variant), Some((wire, variant)));
        }
        assert_eq!(WitnessStatus::member_at(3), None);
        assert_eq!(WitnessStatus::member_at(usize::MAX), None);
    }
}
