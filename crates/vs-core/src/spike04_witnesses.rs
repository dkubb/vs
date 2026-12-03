//! `SPIKE-04` proof and runtime witnesses for `BTreeMap` owned-entry
//! canonicalisation (`AllValues`) and `VerifiedOrd` <-> `vstd::laws_cmp` proofs
//! under `vstd` (`alloc`) (`VS-PRIM-04`, `VS-VERUS-02`, `ARC-L1-03`).
//!
//! Compiled ONLY under `cfg(verus_only)` (discharged by Z3 in `scripts/verify`)
//! and `cfg(test)` (executed by `cargo test` and `just coverage`).
//!
//! Key architectural results proved by this spike:
//! 1. Owned traversal of `BTreeMap<K, V>` WITHOUT `K: Clone` or `V: Clone` is
//!    proved via the single-line audited Foundation TCB bridge
//!    `trusted_std::btree_map_pop_first` (delegating to stable
//!    `BTreeMap::pop_first`, zero auxiliary `Vec` allocation).
//! 2. `VerifiedBTreeKey` links Rust's `Ord` (`OrdSpec::cmp_spec` +
//!    `vstd::laws_cmp::obeys_cmp` + `vstd::laws_eq::obeys_concrete_eq`) to
//!    `vs-core`'s `VerifiedOrd::spec_lt`, deriving `K::model()` injectivity and
//!    exact `btree_map_model` correspondence without any TCB assumptions.
//! 3. Existence and uniqueness of `spec_sorted_keys::<K>(dom)` prove exact
//!    key-set preservation, pointwise value canonicalisation, and the exact
//!    0-based first failing index in ascending `K` order.

use crate::kernel::carrier::Refined;
#[cfg(verus_only)]
use crate::kernel::carriers::btree_map_model;
use crate::kernel::traits::{Model, Rule, SpecRule, StableModel, VerifiedEq, VerifiedOrd};
use crate::trusted_std::{RuleMarker, btree_map_pop_first};
use alloc::collections::BTreeMap;
use core::cmp::Ordering;
#[cfg(verus_only)]
use vstd::laws_cmp::{
    group_laws_cmp, obeys_cmp, obeys_cmp_ord, obeys_cmp_partial_ord,
    obeys_partial_cmp_spec_properties,
};
#[cfg(verus_only)]
use vstd::laws_eq::{group_laws_eq, obeys_concrete_eq, obeys_eq, obeys_eq_spec_properties};
use vstd::prelude::*;
#[cfg(verus_only)]
use vstd::std_specs::btree::group_btree_axioms;
#[cfg(verus_only)]
use vstd::std_specs::cmp::{
    OrdSpec, OrdSpecImpl, PartialEqSpec, PartialEqSpecImpl, PartialOrdSpec, PartialOrdSpecImpl,
};

verus! {

// ─── VerifiedBTreeKey: pure Verus bridge between `Ord` and `VerifiedOrd` ─────
/// Pure Verus proof contract connecting a key type's Rust `Ord` (`cmp_spec`)
/// to `vs-core`'s `VerifiedOrd::spec_lt` and `Model` (`ARC-L1-03`).
///
/// Enforcing this contract prevents a pathological `Ord` implementation that
/// disagrees with `VerifiedOrd::spec_lt` (e.g., reversed order) from breaking
/// `BTreeMap` sorted-order error indices or `btree_map_model` injectivity.
pub trait VerifiedBTreeKey: Ord + VerifiedOrd + StableModel + Sized {
    /// Prove that `Ord` obeys `vstd`'s `obeys_cmp` and `obeys_concrete_eq`,
    /// and that `cmp_spec` agrees identically with `VerifiedOrd::spec_lt`.
    proof fn lemma_ord_matches_verified_ord()
        ensures
            obeys_cmp::<Self>(),
            obeys_concrete_eq::<Self>(),
            forall|a: Self, b: Self|
                #![trigger a.cmp_spec(&b)]
                {
                    &&& (a.cmp_spec(&b) == Ordering::Less) <==> Self::spec_lt(a.model(), b.model())
                    &&& (a.cmp_spec(&b) == Ordering::Equal) <==> (a.model() == b.model())
                    &&& (a.cmp_spec(&b) == Ordering::Greater) <==> Self::spec_lt(
                        b.model(),
                        a.model(),
                    )
                },
    ;
}

/// Pure proof that `K::model()` is injective for every `VerifiedBTreeKey`.
pub proof fn lemma_btree_key_model_injective<K: VerifiedBTreeKey>(a: K, b: K)
    requires
        a.model() == b.model(),
    ensures
        a == b,
{
    K::lemma_ord_matches_verified_ord();
    reveal(obeys_cmp_ord);
    reveal(obeys_cmp_partial_ord);
    reveal(obeys_concrete_eq);
    assert(a.cmp_spec(&b) == Ordering::Equal);
    assert(a.partial_cmp_spec(&b) == Some(Ordering::Equal));
    assert(a.eq_spec(&b));
}

/// Exact domain and pointwise lookup correspondence between `m@` and `m.model()`
/// for any `BTreeMap<K, V>` with `K: VerifiedBTreeKey`.
pub proof fn lemma_btree_map_model_properties<K: VerifiedBTreeKey, V: Model>(m: BTreeMap<K, V>)
    ensures
        m.model().dom() == m@.dom().map(|k: K| k.model()),
        forall|k: K| #[trigger]
            m@.contains_key(k) ==> m.model().contains_key(k.model()) && m.model()[k.model()]
                == m@[k].model(),
        forall|mk: K::M| #[trigger]
            m.model().contains_key(mk) ==> exists|k: K|
                k.model() == mk && #[trigger] m@.contains_key(k),
{
    reveal(btree_map_model);
    assert(m.model().dom() =~= m@.dom().map(|k: K| k.model()));
    assert forall|k: K| #[trigger] m@.contains_key(k) implies m.model().contains_key(k.model())
        && m.model()[k.model()] == m@[k].model() by {
        assert(m.model().dom().contains(k.model()));
        let chosen = choose|c: K| m@.contains_key(c) && #[trigger] c.model() == k.model();
        lemma_btree_key_model_injective::<K>(chosen, k);
        assert(chosen == k);
    }
    assert forall|mk: K::M| #[trigger] m.model().contains_key(mk) implies exists|k: K|
        k.model() == mk && #[trigger] m@.contains_key(k) by {
        assert(m@.dom().map(|k: K| k.model()).contains(mk));
    }
}

/// Built-in scalar `VerifiedBTreeKey` implementation for `i32`.
impl VerifiedBTreeKey for i32 {
    proof fn lemma_ord_matches_verified_ord() {
        broadcast use group_laws_cmp, group_laws_eq;

        assert(obeys_cmp::<i32>());
        assert(obeys_concrete_eq::<i32>());
    }
}

// ─── Sorted key sequence existence & uniqueness under `VerifiedOrd` ─────────
/// Predicate asserting that `ks` enumerates `dom` in strictly ascending
/// `K::spec_lt` order.
pub open spec fn is_sorted_keys<K: VerifiedOrd>(ks: Seq<K::M>, dom: Set<K::M>) -> bool {
    &&& ks.to_set() == dom
    &&& forall|i: int, j: int|
        0 <= i < j < ks.len() ==> K::spec_lt(#[trigger] ks[i], #[trigger] ks[j])
}

/// Insert a fresh key `x` into a strictly sorted sequence `ks`, preserving
/// strict ascending order.
proof fn lemma_insert_sorted_key<K: VerifiedOrd>(ks: Seq<K::M>, x: K::M) -> (out: Seq<K::M>)
    requires
        !ks.to_set().contains(x),
        forall|i: int, j: int|
            0 <= i < j < ks.len() ==> K::spec_lt(#[trigger] ks[i], #[trigger] ks[j]),
    ensures
        out.to_set() == ks.to_set().insert(x),
        out.len() == ks.len() + 1,
        forall|i: int, j: int|
            0 <= i < j < out.len() ==> K::spec_lt(#[trigger] out[i], #[trigger] out[j]),
    decreases ks.len(),
{
    if ks.len() == 0 {
        let out = seq![x];
        assert(out[0] == x);
        assert(out.to_set() =~= ks.to_set().insert(x)) by {
            assert forall|e: K::M|
                #![auto]
                out.to_set().contains(e) <==> ks.to_set().insert(x).contains(e) by {
                if out.to_set().contains(e) {
                    let idx = choose|idx: int| 0 <= idx < out.len() && out[idx] == e;
                    assert(idx == 0);
                }
                if ks.to_set().insert(x).contains(e) {
                    if ks.to_set().contains(e) {
                        let idx = choose|idx: int| 0 <= idx < ks.len() && ks[idx] == e;
                        assert(0 <= idx < 0);
                    }
                    assert(e == x);
                }
            }
        }
        out
    } else {
        let head = ks[0];
        let tail = ks.skip(1);
        assert(ks.to_set().contains(head)) by {
            assert(ks[0] == head);
        }
        assert(head != x);
        K::lemma_ord_total(x, head);
        if K::spec_lt(x, head) {
            let out = seq![x] + ks;
            assert forall|i: int, j: int| 0 <= i < j < out.len() implies K::spec_lt(
                #[trigger] out[i],
                #[trigger] out[j],
            ) by {
                if i == 0 {
                    if j == 1 {
                        assert(out[1] == head);
                    } else {
                        assert(K::spec_lt(ks[0], ks[j - 1]));
                        K::lemma_ord_transitive(x, head, ks[j - 1]);
                    }
                } else {
                    assert(out[i] == ks[i - 1]);
                    assert(out[j] == ks[j - 1]);
                }
            }
            assert(out.to_set() =~= ks.to_set().insert(x)) by {
                assert forall|e: K::M|
                    #![auto]
                    out.to_set().contains(e) <==> ks.to_set().insert(x).contains(e) by {
                    if out.to_set().contains(e) {
                        let idx = choose|idx: int| 0 <= idx < out.len() && out[idx] == e;
                        if idx == 0 {
                            assert(e == x);
                        } else {
                            assert(ks[idx - 1] == e);
                        }
                    }
                    if ks.to_set().insert(x).contains(e) {
                        if e == x {
                            assert(out[0] == x);
                        } else {
                            let idx = choose|idx: int| 0 <= idx < ks.len() && ks[idx] == e;
                            assert(out[idx + 1] == e);
                        }
                    }
                }
            }
            out
        } else {
            assert(K::spec_lt(head, x));
            assert(!tail.to_set().contains(x)) by {
                if tail.to_set().contains(x) {
                    let idx = choose|idx: int| 0 <= idx < tail.len() && tail[idx] == x;
                    assert(ks[idx + 1] == x);
                }
            }
            assert forall|i: int, j: int| 0 <= i < j < tail.len() implies K::spec_lt(
                #[trigger] tail[i],
                #[trigger] tail[j],
            ) by {
                assert(tail[i] == ks[i + 1]);
                assert(tail[j] == ks[j + 1]);
            }
            let tail_ins = lemma_insert_sorted_key::<K>(tail, x);
            let out = seq![head] + tail_ins;
            assert forall|i: int, j: int| 0 <= i < j < out.len() implies K::spec_lt(
                #[trigger] out[i],
                #[trigger] out[j],
            ) by {
                if i == 0 {
                    let elem = tail_ins[j - 1];
                    assert(tail_ins.to_set().contains(elem));
                    if elem == x {
                        assert(K::spec_lt(head, x));
                    } else {
                        assert(tail.to_set().contains(elem));
                        let idx = choose|idx: int| 0 <= idx < tail.len() && tail[idx] == elem;
                        assert(ks[idx + 1] == elem);
                        assert(K::spec_lt(ks[0], ks[idx + 1]));
                    }
                } else {
                    assert(out[i] == tail_ins[i - 1]);
                    assert(out[j] == tail_ins[j - 1]);
                }
            }
            assert(out.to_set() =~= ks.to_set().insert(x)) by {
                assert forall|e: K::M|
                    #![auto]
                    out.to_set().contains(e) <==> ks.to_set().insert(x).contains(e) by {
                    if out.to_set().contains(e) {
                        let idx = choose|idx: int| 0 <= idx < out.len() && out[idx] == e;
                        if idx == 0 {
                            assert(e == head);
                        } else {
                            let te = tail_ins[idx - 1];
                            assert(tail_ins.to_set().contains(te));
                            if te != x {
                                assert(tail.to_set().contains(te));
                                let tidx = choose|tidx: int|
                                    0 <= tidx < tail.len() && tail[tidx] == te;
                                assert(ks[tidx + 1] == te);
                            }
                        }
                    }
                    if ks.to_set().insert(x).contains(e) {
                        if e == head {
                            assert(out[0] == head);
                        } else if e == x {
                            assert(tail_ins.to_set().contains(x));
                            let tidx = choose|tidx: int|
                                0 <= tidx < tail_ins.len() && tail_ins[tidx] == x;
                            assert(out[tidx + 1] == x);
                        } else {
                            let kidx = choose|kidx: int| 0 <= kidx < ks.len() && ks[kidx] == e;
                            assert(kidx > 0);
                            assert(tail[kidx - 1] == e);
                            assert(tail_ins.to_set().contains(e));
                            let tidx = choose|tidx: int|
                                0 <= tidx < tail_ins.len() && tail_ins[tidx] == e;
                            assert(out[tidx + 1] == e);
                        }
                    }
                }
            }
            out
        }
    }
}

/// Existence: every finite set of `K::M` admits a strictly sorted key sequence.
proof fn lemma_sorted_keys_exists<K: VerifiedOrd>(dom: Set<K::M>) -> (ks: Seq<K::M>)
    ensures
        is_sorted_keys::<K>(ks, dom),
        ks.len() == dom.len(),
    decreases dom.len(),
{
    if dom.is_empty() {
        let ks = Seq::<K::M>::empty();
        assert(ks.to_set() =~= dom);
        ks
    } else {
        let x = dom.choose();
        let rest = dom.remove(x);
        let ks_rest = lemma_sorted_keys_exists::<K>(rest);
        let ks = lemma_insert_sorted_key::<K>(ks_rest, x);
        assert(rest.insert(x) =~= dom);
        ks
    }
}

/// Helper: removing the minimum element `ks[0]` from a strictly sorted sequence
/// yields a strictly sorted sequence for `dom.remove(ks[0])`.
proof fn lemma_sorted_keys_tail<K: VerifiedOrd>(ks: Seq<K::M>, dom: Set<K::M>)
    requires
        is_sorted_keys::<K>(ks, dom),
        ks.len() > 0,
    ensures
        is_sorted_keys::<K>(ks.skip(1), dom.remove(ks[0])),
{
    let head = ks[0];
    let tail = ks.skip(1);
    assert forall|i: int, j: int| 0 <= i < j < tail.len() implies K::spec_lt(
        #[trigger] tail[i],
        #[trigger] tail[j],
    ) by {
        assert(tail[i] == ks[i + 1]);
        assert(tail[j] == ks[j + 1]);
    }
    assert(tail.to_set() =~= dom.remove(head)) by {
        assert forall|e: K::M|
            #![auto]
            tail.to_set().contains(e) <==> dom.remove(head).contains(e) by {
            if tail.to_set().contains(e) {
                let idx = choose|idx: int| 0 <= idx < tail.len() && tail[idx] == e;
                assert(ks[idx + 1] == e);
                assert(K::spec_lt(ks[0], ks[idx + 1]));
                if e == head {
                    K::lemma_ord_irreflexive(head);
                }
                assert(e != head);
                assert(ks.to_set().contains(e));
            }
            if dom.remove(head).contains(e) {
                assert(ks.to_set().contains(e));
                let idx = choose|idx: int| 0 <= idx < ks.len() && ks[idx] == e;
                assert(idx > 0);
                assert(tail[idx - 1] == e);
            }
        }
    }
}

/// Uniqueness: any two strictly sorted enumerations of `dom` are identical.
pub proof fn lemma_sorted_keys_unique<K: VerifiedOrd>(
    ks1: Seq<K::M>,
    ks2: Seq<K::M>,
    dom: Set<K::M>,
)
    requires
        is_sorted_keys::<K>(ks1, dom),
        is_sorted_keys::<K>(ks2, dom),
    ensures
        ks1 == ks2,
    decreases ks1.len(),
{
    if ks1.len() == 0 {
        if ks2.len() > 0 {
            assert(ks2.to_set().contains(ks2[0]));
            assert(ks1.to_set().contains(ks2[0]));
            let idx = choose|idx: int| 0 <= idx < ks1.len() && ks1[idx] == ks2[0];
            assert(0 <= idx < 0);
        }
        assert(ks1 =~= ks2);
    } else {
        assert(ks1.to_set().contains(ks1[0]));
        assert(ks2.to_set().contains(ks1[0]));
        let j = choose|j: int| 0 <= j < ks2.len() && ks2[j] == ks1[0];
        assert(ks2.len() > 0);
        assert(ks2.to_set().contains(ks2[0]));
        assert(ks1.to_set().contains(ks2[0]));
        let i = choose|i: int| 0 <= i < ks1.len() && ks1[i] == ks2[0];
        if j > 0 {
            assert(K::spec_lt(ks2[0], ks2[j]));
            if i == 0 {
                K::lemma_ord_irreflexive(ks1[0]);
            } else {
                assert(K::spec_lt(ks1[0], ks1[i]));
                K::lemma_ord_transitive(ks1[0], ks1[i], ks1[0]);
                K::lemma_ord_irreflexive(ks1[0]);
            }
        }
        assert(ks1[0] == ks2[0]);
        lemma_sorted_keys_tail::<K>(ks1, dom);
        lemma_sorted_keys_tail::<K>(ks2, dom);
        lemma_sorted_keys_unique::<K>(ks1.skip(1), ks2.skip(1), dom.remove(ks1[0]));
        assert(ks1.len() == ks2.len());
        assert forall|idx: int| 0 <= idx < ks1.len() implies ks1[idx] == ks2[idx] by {
            if idx > 0 {
                assert(ks1[idx] == ks1.skip(1)[idx - 1]);
                assert(ks2[idx] == ks2.skip(1)[idx - 1]);
            }
        }
        assert(ks1 =~= ks2);
    }
}

/// The unique strictly ascending key sequence for a finite key set `dom`.
pub open spec fn spec_sorted_keys<K: VerifiedOrd>(dom: Set<K::M>) -> Seq<K::M> {
    choose|ks: Seq<K::M>| is_sorted_keys::<K>(ks, dom)
}

/// Fundamental properties of `spec_sorted_keys(dom)`.
pub proof fn lemma_spec_sorted_keys<K: VerifiedOrd>(dom: Set<K::M>)
    ensures
        is_sorted_keys::<K>(spec_sorted_keys::<K>(dom), dom),
        spec_sorted_keys::<K>(dom).len() == dom.len(),
{
    let witness = lemma_sorted_keys_exists::<K>(dom);
    let chosen = spec_sorted_keys::<K>(dom);
    assert(is_sorted_keys::<K>(chosen, dom));
    lemma_sorted_keys_unique::<K>(chosen, witness, dom);
}

/// Characterization lemma: any strictly sorted enumeration of `dom` equals
/// `spec_sorted_keys(dom)`.
pub proof fn lemma_spec_sorted_keys_eq<K: VerifiedOrd>(ks: Seq<K::M>, dom: Set<K::M>)
    requires
        is_sorted_keys::<K>(ks, dom),
    ensures
        ks == spec_sorted_keys::<K>(dom),
{
    lemma_spec_sorted_keys::<K>(dom);
    lemma_sorted_keys_unique::<K>(ks, spec_sorted_keys::<K>(dom), dom);
}

// ─── SpikeAllValues<R>: owned-map canonicalisation & first-failing-index ────
/// Prototype map value error carrying the exact 0-based sorted-order index of
/// the first failing entry.
#[derive(Debug, PartialEq, Eq)]
pub enum SpikeMapError<EV> {
    /// Entry at 0-based sorted key index `index` failed value refinement.
    BadValue {
        /// 0-based index in ascending `K` order.
        index: usize,
        /// Exact value error returned by `R::refine`.
        source: EV,
    },
}

impl<EV: Model> Model for SpikeMapError<EV> {
    type M = SpikeMapError<EV::M>;

    open spec fn model(&self) -> SpikeMapError<EV::M> {
        match self {
            Self::BadValue { index, source } => SpikeMapError::BadValue {
                index: *index,
                source: source.model(),
            },
        }
    }
}

/// Predicate: `idx` is the exact 0-based first index in `ks` whose value in
/// `raw` fails `R::spec_admits`.
pub open spec fn is_first_bad_index<K: Model, V: StableModel, R: SpecRule<V>>(
    raw: Map<K::M, V::M>,
    ks: Seq<K::M>,
    idx: int,
) -> bool {
    &&& 0 <= idx < ks.len()
    &&& !R::spec_admits(raw[ks[idx]])
    &&& forall|j: int| 0 <= j < idx ==> R::spec_admits(raw[#[trigger] ks[j]])
}

/// Exact 0-based first failing index in ascending `K::spec_lt` order.
pub open spec fn spec_first_bad_index<K: VerifiedOrd, V: StableModel, R: SpecRule<V>>(
    raw: Map<K::M, V::M>,
) -> int {
    let ks = spec_sorted_keys::<K>(raw.dom());
    choose|idx: int| is_first_bad_index::<K, V, R>(raw, ks, idx)
}

/// Uniqueness of the first failing index in `spec_sorted_keys(raw.dom())`.
pub proof fn lemma_first_bad_index_eq<K: VerifiedOrd, V: StableModel, R: SpecRule<V>>(
    raw: Map<K::M, V::M>,
    idx: int,
)
    requires
        is_first_bad_index::<K, V, R>(raw, spec_sorted_keys::<K>(raw.dom()), idx),
    ensures
        spec_first_bad_index::<K, V, R>(raw) == idx,
{
    let ks = spec_sorted_keys::<K>(raw.dom());
    let chosen = spec_first_bad_index::<K, V, R>(raw);
    assert(is_first_bad_index::<K, V, R>(raw, ks, chosen));
    if chosen < idx {
        assert(R::spec_admits(raw[ks[chosen]]));
    } else if idx < chosen {
        assert(R::spec_admits(raw[ks[idx]]));
    }
}

/// Pointwise value canonicalisation over `Map<K::M, V::M>` preserving exact
/// domain `raw.dom()`.
pub open spec fn spec_map_values_canon<K: Model, V: StableModel, R: SpecRule<V>>(
    raw: Map<K::M, V::M>,
) -> Map<K::M, V::M> {
    Map::new(raw.dom(), |k: K::M| R::spec_canon(raw[k]))
}

/// Prototype `AllValues<R>` rule over `BTreeMap<K, V>` with zero `Clone` bounds
/// on `K` or `V`.
#[verifier::reject_recursive_types(R)]
pub struct SpikeAllValues<R>(RuleMarker<R>);

impl<K: VerifiedBTreeKey, V: StableModel, R: SpecRule<V>> SpecRule<
    BTreeMap<K, V>,
> for SpikeAllValues<R> {
    type Error = SpikeMapError<R::Error>;

    open spec fn rule_wf() -> bool {
        R::rule_wf()
    }

    open spec fn is_pure_filter() -> bool {
        false
    }

    open spec fn spec_admits(raw: Map<K::M, V::M>) -> bool {
        forall|k: K::M| #[trigger] raw.contains_key(k) ==> R::spec_admits(raw[k])
    }

    open spec fn spec_canon(raw: Map<K::M, V::M>) -> Map<K::M, V::M> {
        spec_map_values_canon::<K, V, R>(raw)
    }

    open spec fn spec_carried(val: Map<K::M, V::M>) -> bool {
        forall|k: K::M| #[trigger] val.contains_key(k) ==> R::spec_carried(val[k])
    }

    open spec fn spec_error(raw: Map<K::M, V::M>) -> SpikeMapError<<R::Error as Model>::M> {
        let ks = spec_sorted_keys::<K>(raw.dom());
        let idx = spec_first_bad_index::<K, V, R>(raw);
        SpikeMapError::BadValue { index: idx as usize, source: R::spec_error(raw[ks[idx]]) }
    }

    proof fn lemma_canon_carried(raw: Map<K::M, V::M>) {
        let out = spec_map_values_canon::<K, V, R>(raw);
        assert forall|k: K::M| #[trigger] out.contains_key(k) implies R::spec_carried(out[k]) by {
            assert(raw.contains_key(k));
            assert(R::spec_admits(raw[k]));
            R::lemma_canon_carried(raw[k]);
        }
    }

    proof fn lemma_carried_admits(val: Map<K::M, V::M>) {
        assert forall|k: K::M| #[trigger] val.contains_key(k) implies R::spec_admits(val[k]) by {
            R::lemma_carried_admits(val[k]);
        }
    }

    proof fn lemma_carried_idempotent(val: Map<K::M, V::M>) {
        let out = spec_map_values_canon::<K, V, R>(val);
        assert forall|k: K::M| #[trigger] val.contains_key(k) implies out[k] == val[k] by {
            R::lemma_carried_idempotent(val[k]);
        }
        assert(out =~= val);
    }
}

/// Helper proof: concatenating `visited.push(k_model)` with the sorted keys of
/// `rem_dom` yields `spec_sorted_keys(orig_dom)` when `visited` is strictly
/// ascending, `visited < k_model < rem_dom`, and their disjoint union is
/// `orig_dom`.
proof fn lemma_split_equals_sorted_keys<K: VerifiedOrd>(
    visited: Seq<K::M>,
    k_model: K::M,
    rem_dom: Set<K::M>,
    orig_dom: Set<K::M>,
)
    requires
        forall|i: int, j: int|
            0 <= i < j < visited.len() ==> K::spec_lt(#[trigger] visited[i], #[trigger] visited[j]),
        forall|i: int| 0 <= i < visited.len() ==> K::spec_lt(#[trigger] visited[i], k_model),
        forall|other: K::M| #[trigger] rem_dom.contains(other) ==> K::spec_lt(k_model, other),
        visited.to_set().insert(k_model).union(rem_dom) == orig_dom,
    ensures
        spec_sorted_keys::<K>(orig_dom).len() == visited.len() + 1 + rem_dom.len(),
        spec_sorted_keys::<K>(orig_dom)[visited.len() as int] == k_model,
        forall|i: int|
            0 <= i < visited.len() ==> spec_sorted_keys::<K>(orig_dom)[i] == #[trigger] visited[i],
{
    lemma_spec_sorted_keys::<K>(rem_dom);
    let rem_sorted = spec_sorted_keys::<K>(rem_dom);
    let prefix = visited.push(k_model);
    let full = prefix + rem_sorted;

    assert forall|i: int, j: int| 0 <= i < j < full.len() implies K::spec_lt(
        #[trigger] full[i],
        #[trigger] full[j],
    ) by {
        if j < visited.len() {
            assert(full[i] == visited[i]);
            assert(full[j] == visited[j]);
        } else if j == visited.len() {
            assert(full[i] == visited[i]);
            assert(full[j] == k_model);
        } else if i < visited.len() {
            let r = rem_sorted[j - prefix.len()];
            assert(rem_sorted.to_set().contains(r));
            assert(rem_dom.contains(r));
            assert(K::spec_lt(visited[i], k_model));
            assert(K::spec_lt(k_model, r));
            K::lemma_ord_transitive(visited[i], k_model, r);
        } else if i == visited.len() {
            let r = rem_sorted[j - prefix.len()];
            assert(rem_sorted.to_set().contains(r));
            assert(rem_dom.contains(r));
            assert(full[i] == k_model);
            assert(full[j] == r);
        } else {
            assert(full[i] == rem_sorted[i - prefix.len()]);
            assert(full[j] == rem_sorted[j - prefix.len()]);
        }
    }

    assert(full.to_set() =~= orig_dom) by {
        assert forall|e: K::M| #![auto] full.to_set().contains(e) <==> orig_dom.contains(e) by {
            if full.to_set().contains(e) {
                let idx = choose|idx: int| 0 <= idx < full.len() && full[idx] == e;
                if idx < visited.len() {
                    assert(visited[idx] == e);
                    assert(visited.to_set().contains(e));
                } else if idx == visited.len() {
                    assert(e == k_model);
                } else {
                    assert(rem_sorted[idx - prefix.len()] == e);
                    assert(rem_sorted.to_set().contains(e));
                }
            }
            if orig_dom.contains(e) {
                if visited.to_set().contains(e) {
                    let idx = choose|idx: int| 0 <= idx < visited.len() && visited[idx] == e;
                    assert(full[idx] == e);
                } else if e == k_model {
                    assert(full[visited.len() as int] == k_model);
                } else {
                    assert(rem_dom.contains(e));
                    assert(rem_sorted.to_set().contains(e));
                    let ridx = choose|ridx: int|
                        0 <= ridx < rem_sorted.len() && rem_sorted[ridx] == e;
                    assert(full[prefix.len() + ridx] == e);
                }
            }
        }
    }

    lemma_spec_sorted_keys_eq::<K>(full, orig_dom);
    assert(full == spec_sorted_keys::<K>(orig_dom));
}

/// Helper proof for one successful `R::refine(v)` iteration in `SpikeAllValues::refine`.
proof fn lemma_all_values_step_ok<K: VerifiedBTreeKey, V: StableModel, R: SpecRule<V>>(
    orig_map: Map<K, V>,
    old_visited: Seq<K>,
    pre_raw_dom: Set<K>,
    rem_raw: Map<K, V>,
    old_out: Map<K, V>,
    new_out: Map<K, V>,
    k: K,
    canon_v: V,
)
    requires
        R::rule_wf(),
        old_out.dom() == old_visited.to_set(),
        old_visited.to_set().union(pre_raw_dom) == orig_map.dom(),
        old_visited.to_set().disjoint(pre_raw_dom),
        pre_raw_dom.contains(k),
        rem_raw.dom() == pre_raw_dom.remove(k),
        new_out == old_out.insert(k, canon_v),
        orig_map.contains_key(k),
        R::spec_admits(orig_map[k].model()),
        canon_v.model() == R::spec_canon(orig_map[k].model()),
        R::spec_carried(canon_v.model()),
        forall|i: int, j: int|
            0 <= i < j < old_visited.len() ==> K::spec_lt(
                (#[trigger] old_visited[i]).model(),
                (#[trigger] old_visited[j]).model(),
            ),
        forall|i: int|
            0 <= i < old_visited.len() ==> K::spec_lt(
                (#[trigger] old_visited[i]).model(),
                k.model(),
            ),
        forall|i: int, other: K|
            0 <= i < old_visited.len() && #[trigger] pre_raw_dom.contains(other) ==> K::spec_lt(
                (#[trigger] old_visited[i]).model(),
                other.model(),
            ),
        forall|other: K| #[trigger]
            rem_raw.contains_key(other) ==> K::spec_lt(k.model(), other.model()),
        forall|k0: K| #[trigger]
            old_out.contains_key(k0) ==> orig_map.contains_key(k0) && R::spec_admits(
                orig_map[k0].model(),
            ) && old_out[k0].model() == R::spec_canon(orig_map[k0].model()) && R::spec_carried(
                old_out[k0].model(),
            ),
    ensures
        ({
            let visited = old_visited.push(k);
            &&& new_out.dom() == visited.to_set()
            &&& visited.to_set().union(rem_raw.dom()) == orig_map.dom()
            &&& visited.to_set().disjoint(rem_raw.dom())
            &&& forall|i: int, j: int|
                0 <= i < j < visited.len() ==> K::spec_lt(
                    (#[trigger] visited[i]).model(),
                    (#[trigger] visited[j]).model(),
                )
            &&& forall|i: int, other: K|
                0 <= i < visited.len() && #[trigger] rem_raw.contains_key(other) ==> K::spec_lt(
                    (#[trigger] visited[i]).model(),
                    other.model(),
                )
            &&& forall|k0: K| #[trigger]
                new_out.contains_key(k0) ==> orig_map.contains_key(k0) && R::spec_admits(
                    orig_map[k0].model(),
                ) && new_out[k0].model() == R::spec_canon(orig_map[k0].model()) && R::spec_carried(
                    new_out[k0].model(),
                )
        }),
{
    let visited = old_visited.push(k);
    assert(new_out.dom() =~= visited.to_set()) by {
        assert forall|x: K|
            #![auto]
            new_out.dom().contains(x) <==> visited.to_set().contains(x) by {
            if x == k {
                assert(visited[old_visited.len() as int] == k);
            } else {
                if old_visited.to_set().contains(x) {
                    let j = choose|j: int| 0 <= j < old_visited.len() && old_visited[j] == x;
                    assert(visited[j] == x);
                }
                if visited.to_set().contains(x) {
                    let j = choose|j: int| 0 <= j < visited.len() && visited[j] == x;
                    assert(j < old_visited.len());
                    assert(old_visited[j] == x);
                }
            }
        }
    }
    assert(visited.to_set().union(rem_raw.dom()) =~= orig_map.dom());
    assert(visited.to_set().disjoint(rem_raw.dom())) by {
        assert forall|x: K|
            #![auto]
            !(visited.to_set().contains(x) && rem_raw.dom().contains(x)) by {
            if visited.to_set().contains(x) && rem_raw.dom().contains(x) {
                if x == k {
                    assert(false);
                } else {
                    assert(old_visited.to_set().contains(x));
                    assert(pre_raw_dom.contains(x));
                }
            }
        }
    }
    assert forall|i: int, j: int| 0 <= i < j < visited.len() implies K::spec_lt(
        (#[trigger] visited[i]).model(),
        (#[trigger] visited[j]).model(),
    ) by {
        if j < old_visited.len() {
            assert(visited[i] == old_visited[i]);
            assert(visited[j] == old_visited[j]);
        } else {
            assert(visited[j] == k);
            assert(visited[i] == old_visited[i]);
        }
    }
    assert forall|i: int, other: K|
        0 <= i < visited.len() && #[trigger] rem_raw.contains_key(other) implies K::spec_lt(
        (#[trigger] visited[i]).model(),
        other.model(),
    ) by {
        if i < old_visited.len() {
            assert(visited[i] == old_visited[i]);
            assert(pre_raw_dom.contains(other));
        } else {
            assert(visited[i] == k);
        }
    }
    assert forall|k0: K| #[trigger] new_out.contains_key(k0) implies orig_map.contains_key(k0)
        && R::spec_admits(orig_map[k0].model()) && new_out[k0].model() == R::spec_canon(
        orig_map[k0].model(),
    ) && R::spec_carried(new_out[k0].model()) by {
        if k0 == k {
            assert(new_out[k] == canon_v);
        } else {
            assert(old_visited.to_set().contains(k0));
        }
    }
}

/// Helper proof for the failing `Err(err)` branch of `SpikeAllValues::refine`,
/// establishing that `idx` is the exact 0-based first failing sorted-order index.
proof fn lemma_all_values_step_err<K: VerifiedBTreeKey, V: StableModel, R: SpecRule<V>>(
    orig: BTreeMap<K, V>,
    visited: Seq<K>,
    rem_raw: Map<K, V>,
    out_map: Map<K, V>,
    k: K,
    idx: usize,
)
    requires
        R::rule_wf(),
        idx as nat == visited.len(),
        out_map.dom() == visited.to_set(),
        visited.to_set().insert(k).union(rem_raw.dom()) == orig@.dom(),
        orig@.contains_key(k),
        !R::spec_admits(orig@[k].model()),
        forall|i: int, j: int|
            0 <= i < j < visited.len() ==> K::spec_lt(
                (#[trigger] visited[i]).model(),
                (#[trigger] visited[j]).model(),
            ),
        forall|i: int|
            0 <= i < visited.len() ==> K::spec_lt((#[trigger] visited[i]).model(), k.model()),
        forall|other: K| #[trigger]
            rem_raw.contains_key(other) ==> K::spec_lt(k.model(), other.model()),
        forall|k0: K| #[trigger]
            out_map.contains_key(k0) ==> orig@.contains_key(k0) && R::spec_admits(
                orig@[k0].model(),
            ),
    ensures
        !<SpikeAllValues<R> as SpecRule<BTreeMap<K, V>>>::spec_admits(orig.model()),
        spec_first_bad_index::<K, V, R>(orig.model()) == idx as int,
        spec_sorted_keys::<K>(orig.model().dom())[idx as int] == k.model(),
        orig.model()[k.model()] == orig@[k].model(),
{
    lemma_btree_map_model_properties::<K, V>(orig);
    let orig_map = orig@;
    let orig_model = orig.model();
    let visited_models = Seq::new(visited.len(), |i: int| visited[i].model());
    let rem_dom = rem_raw.dom().map(|x: K| x.model());
    assert(visited_models.to_set().insert(k.model()).union(rem_dom) =~= orig_model.dom()) by {
        assert forall|mk: K::M|
            #![auto]
            visited_models.to_set().insert(k.model()).union(rem_dom).contains(mk)
                <==> orig_model.dom().contains(mk) by {
            if visited_models.to_set().contains(mk) {
                let j = choose|j: int| 0 <= j < visited_models.len() && visited_models[j] == mk;
                assert(visited[j].model() == mk);
                assert(visited.to_set().contains(visited[j]));
                assert(orig_map.contains_key(visited[j]));
            } else if mk == k.model() {
                assert(orig_map.contains_key(k));
            } else if rem_dom.contains(mk) {
                let rk = choose|rk: K| rem_raw.dom().contains(rk) && #[trigger] rk.model() == mk;
                assert(orig_map.contains_key(rk));
            }
            if orig_model.dom().contains(mk) {
                let ok = choose|ok: K| ok.model() == mk && #[trigger] orig_map.contains_key(ok);
                if visited.to_set().contains(ok) {
                    let j = choose|j: int| 0 <= j < visited.len() && visited[j] == ok;
                    assert(visited_models[j] == mk);
                } else if ok == k {
                    assert(mk == k.model());
                } else {
                    assert(rem_raw.dom().contains(ok));
                    assert(rem_dom.contains(mk));
                }
            }
        }
    }
    assert forall|other: K::M| #[trigger] rem_dom.contains(other) implies K::spec_lt(
        k.model(),
        other,
    ) by {
        let rk = choose|rk: K| rem_raw.dom().contains(rk) && #[trigger] rk.model() == other;
        assert(rem_raw.contains_key(rk));
        assert(K::spec_lt(k.model(), rk.model()));
    }
    lemma_split_equals_sorted_keys::<K>(visited_models, k.model(), rem_dom, orig_model.dom());
    let ks = spec_sorted_keys::<K>(orig_model.dom());
    assert(ks[idx as int] == k.model());
    assert(!R::spec_admits(orig_model[k.model()]));
    assert(!<SpikeAllValues<R> as SpecRule<BTreeMap<K, V>>>::spec_admits(orig_model));
    assert forall|j: int| 0 <= j < idx as int implies R::spec_admits(
        orig_model[#[trigger] ks[j]],
    ) by {
        assert(ks[j] == visited_models[j]);
        assert(visited.to_set().contains(visited[j]));
        assert(out_map.contains_key(visited[j]));
        assert(orig_model[visited[j].model()] == orig_map[visited[j]].model());
    }
    assert(is_first_bad_index::<K, V, R>(orig_model, ks, idx as int));
    lemma_first_bad_index_eq::<K, V, R>(orig_model, idx as int);
}

/// Helper proof for successful loop completion in `SpikeAllValues::refine`.
proof fn lemma_all_values_done<K: VerifiedBTreeKey, V: StableModel, R: SpecRule<V>>(
    orig: BTreeMap<K, V>,
    out: BTreeMap<K, V>,
)
    requires
        R::rule_wf(),
        out@.dom() == orig@.dom(),
        forall|k0: K| #[trigger]
            out@.contains_key(k0) ==> orig@.contains_key(k0) && R::spec_admits(orig@[k0].model())
                && out@[k0].model() == R::spec_canon(orig@[k0].model()) && R::spec_carried(
                out@[k0].model(),
            ),
    ensures
        <SpikeAllValues<R> as SpecRule<BTreeMap<K, V>>>::spec_admits(orig.model()),
        out.model() == <SpikeAllValues<R> as SpecRule<BTreeMap<K, V>>>::spec_canon(orig.model()),
        <SpikeAllValues<R> as SpecRule<BTreeMap<K, V>>>::spec_carried(out.model()),
{
    lemma_btree_map_model_properties::<K, V>(orig);
    lemma_btree_map_model_properties::<K, V>(out);
    let orig_map = orig@;
    let orig_model = orig.model();
    assert(out.model().dom() =~= orig_model.dom()) by {
        assert forall|mk: K::M|
            #![auto]
            out.model().dom().contains(mk) <==> orig_model.dom().contains(mk) by {
            if out.model().dom().contains(mk) {
                let ok = choose|ok: K| ok.model() == mk && #[trigger] out@.contains_key(ok);
                assert(orig_map.contains_key(ok));
            }
            if orig_model.dom().contains(mk) {
                let ok = choose|ok: K| ok.model() == mk && #[trigger] orig_map.contains_key(ok);
                assert(out@.contains_key(ok));
            }
        }
    }
    assert forall|mk: K::M| #[trigger] orig_model.contains_key(mk) implies R::spec_admits(
        orig_model[mk],
    ) && out.model()[mk] == R::spec_canon(orig_model[mk]) && R::spec_carried(out.model()[mk]) by {
        let ok = choose|ok: K| ok.model() == mk && #[trigger] orig_map.contains_key(ok);
        assert(out@.contains_key(ok));
        assert(orig_model[mk] == orig_map[ok].model());
        assert(out.model()[mk] == out@[ok].model());
    }
    assert(<SpikeAllValues<R> as SpecRule<BTreeMap<K, V>>>::spec_admits(orig_model));
    assert(out.model() =~= <SpikeAllValues<R> as SpecRule<BTreeMap<K, V>>>::spec_canon(orig_model));
    assert(<SpikeAllValues<R> as SpecRule<BTreeMap<K, V>>>::spec_carried(out.model()));
}

/// Loop invariant predicate for `SpikeAllValues::refine`.
spec fn all_values_loop_inv<K: VerifiedBTreeKey, V: StableModel, R: SpecRule<V>>(
    orig: BTreeMap<K, V>,
    rem: BTreeMap<K, V>,
    out: BTreeMap<K, V>,
    visited: Seq<K>,
    idx: usize,
    total_len: usize,
) -> bool {
    let orig_map = orig@;
    &&& R::rule_wf()
    &&& obeys_cmp::<K>()
    &&& obeys_concrete_eq::<K>()
    &&& forall|a: K, b: K|
        #![trigger a.cmp_spec(&b)]
        {
            &&& (a.cmp_spec(&b) == Ordering::Less) <==> K::spec_lt(a.model(), b.model())
            &&& (a.cmp_spec(&b) == Ordering::Equal) <==> (a.model() == b.model())
            &&& (a.cmp_spec(&b) == Ordering::Greater) <==> K::spec_lt(b.model(), a.model())
        }
    &&& total_len as nat == orig_map.len()
    &&& idx as nat == visited.len()
    &&& idx as nat + rem@.len() == orig_map.len()
    &&& out@.dom() == visited.to_set()
    &&& visited.to_set().union(rem@.dom()) == orig_map.dom()
    &&& visited.to_set().disjoint(rem@.dom())
    &&& forall|k0: K| #[trigger]
        rem@.contains_key(k0) ==> orig_map.contains_key(k0) && rem@[k0] == orig_map[k0]
    &&& forall|i: int, j: int|
        0 <= i < j < visited.len() ==> K::spec_lt(
            (#[trigger] visited[i]).model(),
            (#[trigger] visited[j]).model(),
        )
    &&& forall|i: int, other: K|
        0 <= i < visited.len() && #[trigger] rem@.contains_key(other) ==> K::spec_lt(
            (#[trigger] visited[i]).model(),
            other.model(),
        )
    &&& forall|k0: K| #[trigger]
        out@.contains_key(k0) ==> orig_map.contains_key(k0) && R::spec_admits(orig_map[k0].model())
            && out@[k0].model() == R::spec_canon(orig_map[k0].model()) && R::spec_carried(
            out@[k0].model(),
        )
}

impl<K: VerifiedBTreeKey, V: StableModel, R: Rule<V>> Rule<BTreeMap<K, V>> for SpikeAllValues<R> {
    #[expect(
        clippy::arithmetic_side_effects,
        reason = "Verus loop invariant proves idx < orig_len <= usize::MAX before incrementing"
    )]
    fn refine(raw: BTreeMap<K, V>) -> (res: Result<BTreeMap<K, V>, SpikeMapError<R::Error>>) {
        proof {
            broadcast use group_btree_axioms;

            K::lemma_ord_matches_verified_ord();
            lemma_btree_map_model_properties::<K, V>(raw);
        }

        let ghost orig = raw;
        let ghost total_len: usize = raw.len();

        let mut rem = raw;
        let mut out: BTreeMap<K, V> = BTreeMap::new();
        let mut idx: usize = 0;
        let ghost mut visited: Seq<K> = Seq::empty();

        proof {
            assert(visited.to_set() =~= Set::empty());
            assert(out@.dom() =~= visited.to_set());
            assert(visited.to_set().union(rem@.dom()) =~= orig@.dom());
            assert(visited.to_set().disjoint(rem@.dom()));
        }

        loop
            invariant
                orig == raw,
                all_values_loop_inv::<K, V, R>(orig, rem, out, visited, idx, total_len),
            ensures
                out@.dom() == orig@.dom(),
                forall|k0: K| #[trigger]
                    out@.contains_key(k0) ==> orig@.contains_key(k0) && R::spec_admits(
                        orig@[k0].model(),
                    ) && out@[k0].model() == R::spec_canon(orig@[k0].model()) && R::spec_carried(
                        out@[k0].model(),
                    ),
            decreases rem@.len(),
        {
            let ghost pre_rem = rem@;
            match btree_map_pop_first(&mut rem) {
                None => {
                    proof {
                        assert(rem@.dom() =~= Set::empty());
                        assert(out@.dom() =~= orig@.dom());
                    }
                    break;
                },
                Some((k, v)) => {
                    proof {
                        assert(pre_rem.contains_key(k) && pre_rem[k] == v);
                        assert(rem@.dom() =~= pre_rem.dom().remove(k));
                        assert(visited.to_set().insert(k).union(rem@.dom()) =~= orig@.dom());
                        assert(orig@.contains_key(k) && orig@[k] == v);
                        assert forall|other: K| #[trigger]
                            rem@.contains_key(other) implies K::spec_lt(
                            k.model(),
                            other.model(),
                        ) by {
                            assert(k.cmp_spec(&other) == Ordering::Less);
                        }
                    }

                    match R::refine(v) {
                        Ok(canon_v) => {
                            let ghost old_out = out@;
                            let _replaced: Option<V> = out.insert(k, canon_v);
                            proof {
                                lemma_all_values_step_ok::<K, V, R>(
                                    orig@,
                                    visited,
                                    pre_rem.dom(),
                                    rem@,
                                    old_out,
                                    out@,
                                    k,
                                    canon_v,
                                );
                                visited = visited.push(k);
                            }
                            idx += 1;
                        },
                        Err(err) => {
                            proof {
                                lemma_all_values_step_err::<K, V, R>(
                                    orig,
                                    visited,
                                    rem@,
                                    out@,
                                    k,
                                    idx,
                                );
                            }
                            return Err(SpikeMapError::BadValue { index: idx, source: err });
                        },
                    }
                },
            }
        }

        proof {
            lemma_all_values_done::<K, V, R>(orig, out);
        }
        Ok(out)
    }
}

// ─── Non-Clone key & value fixtures (proving ZERO Clone bounds) ──────────────
/// Strictly non-`Clone`, non-`Copy` key type implementing `Ord`, `VerifiedOrd`,
/// and `VerifiedBTreeKey` purely inside Verus (zero TCB).
#[derive(Debug)]
pub struct NonCloneKey(pub i32);

impl Model for NonCloneKey {
    type M = int;

    open spec fn model(&self) -> int {
        self.0 as int
    }
}

impl StableModel for NonCloneKey {

}

impl VerifiedEq for NonCloneKey {
    fn verified_eq(&self, other: &Self) -> (eq: bool) {
        self.0 == other.0
    }
}

impl VerifiedOrd for NonCloneKey {
    open spec fn spec_lt(a: int, b: int) -> bool {
        a < b
    }

    proof fn lemma_ord_irreflexive(a: int) {
    }

    proof fn lemma_ord_transitive(a: int, b: int, c: int) {
    }

    proof fn lemma_ord_total(a: int, b: int) {
    }

    #[expect(
        clippy::comparison_chain,
        reason = "Verus verifies explicit primitive `<` and `>` branches directly"
    )]
    fn verified_cmp(&self, other: &Self) -> (ord: Ordering) {
        if self.0 < other.0 {
            Ordering::Less
        } else if self.0 > other.0 {
            Ordering::Greater
        } else {
            Ordering::Equal
        }
    }
}

#[cfg(verus_only)]
impl PartialEqSpecImpl for NonCloneKey {
    open spec fn obeys_eq_spec() -> bool {
        true
    }

    open spec fn eq_spec(&self, other: &Self) -> bool {
        self.0 == other.0
    }
}

impl PartialEq for NonCloneKey {
    fn eq(&self, other: &Self) -> (eq: bool) {
        self.0 == other.0
    }
}

impl Eq for NonCloneKey {

}

#[cfg(verus_only)]
impl PartialOrdSpecImpl for NonCloneKey {
    open spec fn obeys_partial_cmp_spec() -> bool {
        true
    }

    open spec fn partial_cmp_spec(&self, other: &Self) -> Option<Ordering> {
        if self.0 < other.0 {
            Some(Ordering::Less)
        } else if self.0 > other.0 {
            Some(Ordering::Greater)
        } else {
            Some(Ordering::Equal)
        }
    }
}

impl PartialOrd for NonCloneKey {
    fn partial_cmp(&self, other: &Self) -> (ord: Option<Ordering>) {
        Some(self.cmp(other))
    }
}

#[cfg(verus_only)]
impl OrdSpecImpl for NonCloneKey {
    open spec fn obeys_cmp_spec() -> bool {
        true
    }

    open spec fn cmp_spec(&self, other: &Self) -> Ordering {
        if self.0 < other.0 {
            Ordering::Less
        } else if self.0 > other.0 {
            Ordering::Greater
        } else {
            Ordering::Equal
        }
    }
}

impl Ord for NonCloneKey {
    fn cmp(&self, other: &Self) -> (ord: Ordering) {
        self.verified_cmp(other)
    }
}

impl VerifiedBTreeKey for NonCloneKey {
    proof fn lemma_ord_matches_verified_ord() {
        reveal(obeys_eq_spec_properties);
        reveal(obeys_concrete_eq);
        reveal(obeys_partial_cmp_spec_properties);
        reveal(obeys_cmp_partial_ord);
        reveal(obeys_cmp_ord);
        assert(obeys_eq::<NonCloneKey>());
        assert(obeys_concrete_eq::<NonCloneKey>());
        assert(obeys_cmp::<NonCloneKey>());
    }
}

/// Strictly non-`Clone`, non-`Copy` value type proving `AllValues` never
/// requires `V: Clone`.
#[derive(Debug, PartialEq, Eq)]
pub struct NonCloneVal(pub i32);

impl Model for NonCloneVal {
    type M = int;

    open spec fn model(&self) -> int {
        self.0 as int
    }
}

impl StableModel for NonCloneVal {

}

/// Error returned when `CanonNonCloneVal` rejects `0` or `i32::MIN`.
#[derive(Debug, PartialEq, Eq)]
pub enum ValErr {
    /// Zero is rejected.
    Zero,
    /// `i32::MIN` cannot be negated without overflow.
    MinInt,
}

impl Model for ValErr {
    type M = Self;

    open spec fn model(&self) -> Self {
        match self {
            Self::Zero => Self::Zero,
            Self::MinInt => Self::MinInt,
        }
    }
}

/// Canonicalising rule on `NonCloneVal`: rejects `0` and `i32::MIN`, negates
/// negative values to positive, and preserves positive values.
pub struct CanonNonCloneVal;

impl SpecRule<NonCloneVal> for CanonNonCloneVal {
    type Error = ValErr;

    open spec fn rule_wf() -> bool {
        true
    }

    open spec fn spec_admits(raw: int) -> bool {
        raw != 0 && raw != i32::MIN as int
    }

    open spec fn spec_canon(raw: int) -> int {
        if raw < 0 {
            -raw
        } else {
            raw
        }
    }

    open spec fn spec_carried(val: int) -> bool {
        val > 0
    }

    open spec fn spec_error(raw: int) -> ValErr {
        if raw == 0 {
            ValErr::Zero
        } else {
            ValErr::MinInt
        }
    }

    proof fn lemma_canon_carried(raw: int) {
    }

    proof fn lemma_carried_admits(val: int) {
    }

    proof fn lemma_carried_idempotent(val: int) {
    }
}

impl Rule<NonCloneVal> for CanonNonCloneVal {
    #[expect(
        clippy::arithmetic_side_effects,
        reason = "Verus proves raw.0 != i32::MIN before negating raw.0"
    )]
    fn refine(raw: NonCloneVal) -> (res: Result<NonCloneVal, ValErr>) {
        if raw.0 == 0 {
            Err(ValErr::Zero)
        } else if raw.0 == i32::MIN {
            Err(ValErr::MinInt)
        } else if raw.0 < 0 {
            Ok(NonCloneVal(-raw.0))
        } else {
            Ok(raw)
        }
    }
}

// ─── Named Verus proof & execution witnesses (`SPIKE-04`) ───────────────────
/// Refined `BTreeMap` carrier alias for `SpikeAllValues<R>`.
pub type RefinedAllValues<K, V, R> = Refined<BTreeMap<K, V>, SpikeAllValues<R>>;

/// Return type alias for `SpikeAllValues<R>` refinement witnesses.
pub type AllValuesResult<K, V, R> = Result<
    RefinedAllValues<K, V, R>,
    SpikeMapError<<R as SpecRule<V>>::Error>,
>;

/// Generic owned-map canonicalisation and first-failing-index witness over
/// `BTreeMap<K, V>` with NO `Clone` bound on `K` or `V`.
pub fn witness_all_values_owned_canon<K: VerifiedBTreeKey, V: StableModel, R: Rule<V>>(
    raw: BTreeMap<K, V>,
) -> (res: AllValuesResult<K, V, R>)
    requires
        R::rule_wf(),
    ensures
        res.is_ok() <==> (forall|k: K::M| #[trigger]
            raw.model().contains_key(k) ==> R::spec_admits(raw.model()[k])),
        match res {
            Ok(refined) => {
                &&& refined.model().dom() == raw.model().dom()
                &&& forall|k: K::M| #[trigger]
                    raw.model().contains_key(k) ==> refined.model()[k] == R::spec_canon(
                        raw.model()[k],
                    ) && R::spec_carried(refined.model()[k])
            },
            Err(err) => {
                let ks = spec_sorted_keys::<K>(raw.model().dom());
                let idx = spec_first_bad_index::<K, V, R>(raw.model());
                err.model() == SpikeMapError::BadValue {
                    index: idx as usize,
                    source: R::spec_error(raw.model()[ks[idx]]),
                }
            },
        },
{
    Refined::<BTreeMap<K, V>, SpikeAllValues<R>>::try_new(raw)
}

/// Concrete owned-map witness with strictly non-`Clone` keys (`NonCloneKey`)
/// and strictly non-`Clone` values (`NonCloneVal`).
pub fn witness_all_values_non_clone_refined(raw: BTreeMap<NonCloneKey, NonCloneVal>) -> (res:
    AllValuesResult<NonCloneKey, NonCloneVal, CanonNonCloneVal>)
    ensures
        res.is_ok() <==> (forall|k: int| #[trigger]
            raw.model().contains_key(k) ==> raw.model()[k] != 0 && raw.model()[k]
                != i32::MIN as int),
        match res {
            Ok(refined) => {
                &&& refined.model().dom() == raw.model().dom()
                &&& forall|k: int| #[trigger]
                    raw.model().contains_key(k) ==> refined.model()[k] == (if raw.model()[k] < 0 {
                        -raw.model()[k]
                    } else {
                        raw.model()[k]
                    })
            },
            Err(err) => {
                let ks = spec_sorted_keys::<NonCloneKey>(raw.model().dom());
                let idx = spec_first_bad_index::<NonCloneKey, NonCloneVal, CanonNonCloneVal>(
                    raw.model(),
                );
                err.model() == SpikeMapError::BadValue {
                    index: idx as usize,
                    source: CanonNonCloneVal::spec_error(raw.model()[ks[idx]]),
                }
            },
        },
{
    witness_all_values_owned_canon::<NonCloneKey, NonCloneVal, CanonNonCloneVal>(raw)
}

/// Concrete owned-map witness using built-in scalar `i32` keys (`vstd::laws_cmp`)
/// and non-`Clone` values (`NonCloneVal`).
pub fn witness_all_values_i32_keys(raw: BTreeMap<i32, NonCloneVal>) -> (res: AllValuesResult<
    i32,
    NonCloneVal,
    CanonNonCloneVal,
>)
    ensures
        res.is_ok() <==> (forall|k: int| #[trigger]
            raw.model().contains_key(k) ==> raw.model()[k] != 0 && raw.model()[k]
                != i32::MIN as int),
        match res {
            Ok(refined) => refined.model().dom() == raw.model().dom(),
            Err(err) => {
                let ks = spec_sorted_keys::<i32>(raw.model().dom());
                let idx = spec_first_bad_index::<i32, NonCloneVal, CanonNonCloneVal>(raw.model());
                err.model() == SpikeMapError::BadValue {
                    index: idx as usize,
                    source: CanonNonCloneVal::spec_error(raw.model()[ks[idx]]),
                }
            },
        },
{
    witness_all_values_owned_canon::<i32, NonCloneVal, CanonNonCloneVal>(raw)
}

/// Proof witness: on the 3-entry map `{10 -> -1, 20 -> 0, 30 -> i32::MIN}`,
/// `spec_sorted_keys` is `[10, 20, 30]`, the exact first failing sorted-order
/// index is `1` (key `20`, NOT `2` for key `30`), and `spec_error` reports
/// `BadValue { index: 1, source: ValErr::Zero }`.
pub proof fn lemma_spike_all_values_sorted_first_failure()
    ensures
        ({
            let m = Map::<int, int>::empty().insert(30, i32::MIN as int).insert(10, -1).insert(
                20,
                0,
            );
            &&& spec_sorted_keys::<NonCloneKey>(m.dom()) == seq![10int, 20int, 30int]
            &&& !<SpikeAllValues<CanonNonCloneVal> as SpecRule<
                BTreeMap<NonCloneKey, NonCloneVal>,
            >>::spec_admits(m)
            &&& spec_first_bad_index::<NonCloneKey, NonCloneVal, CanonNonCloneVal>(m) == 1
            &&& <SpikeAllValues<CanonNonCloneVal> as SpecRule<
                BTreeMap<NonCloneKey, NonCloneVal>,
            >>::spec_error(m) == SpikeMapError::BadValue { index: 1usize, source: ValErr::Zero }
        }),
{
    let m = Map::<int, int>::empty().insert(30, i32::MIN as int).insert(10, -1).insert(20, 0);
    let ks = seq![10int, 20int, 30int];
    assert(m.contains_key(10) && m[10] == -1);
    assert(m.contains_key(20) && m[20] == 0);
    assert(m.contains_key(30) && m[30] == i32::MIN as int);
    assert(ks.to_set() =~= m.dom()) by {
        assert(ks[0] == 10);
        assert(ks[1] == 20);
        assert(ks[2] == 30);
    }
    assert(is_sorted_keys::<NonCloneKey>(ks, m.dom()));
    lemma_spec_sorted_keys_eq::<NonCloneKey>(ks, m.dom());
    assert(CanonNonCloneVal::spec_admits(m[10]));
    assert(!CanonNonCloneVal::spec_admits(m[20]));
    assert(is_first_bad_index::<NonCloneKey, NonCloneVal, CanonNonCloneVal>(m, ks, 1));
    lemma_first_bad_index_eq::<NonCloneKey, NonCloneVal, CanonNonCloneVal>(m, 1);
    assert(CanonNonCloneVal::spec_error(m[20]) == ValErr::Zero);
}

/// Proof witness: canonicalising an admissible map preserves the exact key set
/// and is idempotent on carried outputs.
pub proof fn lemma_spike_all_values_idempotent(m: Map<int, int>)
    requires
        <SpikeAllValues<CanonNonCloneVal> as SpecRule<
            BTreeMap<NonCloneKey, NonCloneVal>,
        >>::spec_admits(m),
    ensures
        ({
            let c1 = <SpikeAllValues<CanonNonCloneVal> as SpecRule<
                BTreeMap<NonCloneKey, NonCloneVal>,
            >>::spec_canon(m);
            let c2 = <SpikeAllValues<CanonNonCloneVal> as SpecRule<
                BTreeMap<NonCloneKey, NonCloneVal>,
            >>::spec_canon(c1);
            &&& c1.dom() == m.dom()
            &&& c2 == c1
        }),
{
    <SpikeAllValues<CanonNonCloneVal> as SpecRule<
        BTreeMap<NonCloneKey, NonCloneVal>,
    >>::lemma_canon_carried(m);
    let c1 = <SpikeAllValues<CanonNonCloneVal> as SpecRule<
        BTreeMap<NonCloneKey, NonCloneVal>,
    >>::spec_canon(m);
    <SpikeAllValues<CanonNonCloneVal> as SpecRule<
        BTreeMap<NonCloneKey, NonCloneVal>,
    >>::lemma_carried_idempotent(c1);
}

} // verus!
#[cfg(test)]
mod tests {
    use alloc::collections::BTreeMap;
    use core::cmp::Ordering;

    use super::{
        NonCloneKey, NonCloneVal, SpikeMapError, ValErr, witness_all_values_i32_keys,
        witness_all_values_non_clone_refined,
    };
    use crate::kernel::traits::{VerifiedEq, VerifiedOrd};

    #[test]
    fn non_clone_key_ordering_and_equality_cover_all_relations() {
        let a = NonCloneKey(1);
        let b = NonCloneKey(2);
        let a_dup = NonCloneKey(1);

        assert!(a.verified_eq(&a_dup));
        assert!(!a.verified_eq(&b));
        assert_eq!(a.verified_cmp(&b), Ordering::Less);
        assert_eq!(b.verified_cmp(&a), Ordering::Greater);
        assert_eq!(a.verified_cmp(&a_dup), Ordering::Equal);

        assert_eq!(a, a_dup);
        assert_ne!(a, b);
        assert_eq!(a.partial_cmp(&b), Some(Ordering::Less));
        assert_eq!(b.partial_cmp(&a), Some(Ordering::Greater));
        assert_eq!(a.partial_cmp(&a_dup), Some(Ordering::Equal));
        assert_eq!(a.cmp(&b), Ordering::Less);
        assert_eq!(b.cmp(&a), Ordering::Greater);
        assert_eq!(a.cmp(&a_dup), Ordering::Equal);
    }

    #[test]
    fn empty_non_clone_map_succeeds_with_empty_key_set() {
        let map: BTreeMap<NonCloneKey, NonCloneVal> = BTreeMap::new();
        let refined = witness_all_values_non_clone_refined(map).expect("empty map is valid");
        assert!(refined.as_inner().is_empty());
    }

    #[test]
    fn non_clone_map_canonicalises_values_and_preserves_exact_key_set() {
        // Insert out of sorted key order to prove sorted traversal + key-set preservation.
        let mut map = BTreeMap::new();
        assert!(map.insert(NonCloneKey(30), NonCloneVal(-3)).is_none());
        assert!(map.insert(NonCloneKey(10), NonCloneVal(1)).is_none());
        assert!(map.insert(NonCloneKey(20), NonCloneVal(-2)).is_none());

        let refined =
            witness_all_values_non_clone_refined(map).expect("all non-zero non-MIN values admit");
        let inner = refined.into_inner();
        assert_eq!(inner.len(), 3);
        assert_eq!(inner.get(&NonCloneKey(10)), Some(&NonCloneVal(1)));
        assert_eq!(inner.get(&NonCloneKey(20)), Some(&NonCloneVal(2)));
        assert_eq!(inner.get(&NonCloneKey(30)), Some(&NonCloneVal(3)));

        // Re-running on canonicalised output is idempotent:
        let again = witness_all_values_non_clone_refined(inner)
            .expect("canonicalised map is idempotent")
            .into_inner();
        assert_eq!(again.get(&NonCloneKey(10)), Some(&NonCloneVal(1)));
        assert_eq!(again.get(&NonCloneKey(20)), Some(&NonCloneVal(2)));
        assert_eq!(again.get(&NonCloneKey(30)), Some(&NonCloneVal(3)));
    }

    #[test]
    fn first_failing_index_follows_ascending_key_order() {
        // Failure at sorted index 0 (smallest key fails even when inserted last):
        let mut fail_first = BTreeMap::new();
        assert!(fail_first.insert(NonCloneKey(30), NonCloneVal(3)).is_none());
        assert!(fail_first.insert(NonCloneKey(20), NonCloneVal(0)).is_none());
        assert!(
            fail_first
                .insert(NonCloneKey(10), NonCloneVal(i32::MIN))
                .is_none()
        );
        assert_eq!(
            witness_all_values_non_clone_refined(fail_first)
                .expect_err("key 10 at sorted index 0 must fail first"),
            SpikeMapError::BadValue {
                index: 0,
                source: ValErr::MinInt,
            }
        );

        // Failure at sorted index 1 when BOTH index 1 and index 2 fail:
        let mut fail_middle = BTreeMap::new();
        assert!(
            fail_middle
                .insert(NonCloneKey(30), NonCloneVal(i32::MIN))
                .is_none()
        );
        assert!(
            fail_middle
                .insert(NonCloneKey(10), NonCloneVal(-1))
                .is_none()
        );
        assert!(
            fail_middle
                .insert(NonCloneKey(20), NonCloneVal(0))
                .is_none()
        );
        assert_eq!(
            witness_all_values_non_clone_refined(fail_middle)
                .expect_err("key 20 at sorted index 1 must fail before key 30"),
            SpikeMapError::BadValue {
                index: 1,
                source: ValErr::Zero,
            }
        );

        // Failure at sorted index 2 (last key):
        let mut fail_last = BTreeMap::new();
        assert!(fail_last.insert(NonCloneKey(10), NonCloneVal(1)).is_none());
        assert!(fail_last.insert(NonCloneKey(20), NonCloneVal(-2)).is_none());
        assert!(fail_last.insert(NonCloneKey(30), NonCloneVal(0)).is_none());
        assert_eq!(
            witness_all_values_non_clone_refined(fail_last)
                .expect_err("key 30 at sorted index 2 must fail"),
            SpikeMapError::BadValue {
                index: 2,
                source: ValErr::Zero,
            }
        );
    }

    #[test]
    fn builtin_i32_key_witness_canonicalises_and_reports_sorted_error_index() {
        let mut ok_map = BTreeMap::new();
        assert!(ok_map.insert(2, NonCloneVal(-4)).is_none());
        assert!(ok_map.insert(1, NonCloneVal(5)).is_none());
        let refined = witness_all_values_i32_keys(ok_map)
            .expect("i32-keyed map with valid values succeeds")
            .into_inner();
        assert_eq!(refined.get(&1), Some(&NonCloneVal(5)));
        assert_eq!(refined.get(&2), Some(&NonCloneVal(4)));

        let mut bad_map = BTreeMap::new();
        assert!(bad_map.insert(20, NonCloneVal(0)).is_none());
        assert!(bad_map.insert(10, NonCloneVal(-7)).is_none());
        assert_eq!(
            witness_all_values_i32_keys(bad_map).expect_err("key 20 fails at sorted index 1"),
            SpikeMapError::BadValue {
                index: 1,
                source: ValErr::Zero,
            }
        );
    }
}
