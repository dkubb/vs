//! Layer 1 `BTreeMap` verification laws, refinement rules, coherence-safe error
//! lifts, and ergonomic map composition (`ARC-L1-03`, `ARC-L1-05`, `VS-PRIM-04`,
//! `VS-CORE-04`, `VS-API-01`, `VS-VERUS-02`, `VS-VERUS-04`).
//!
//! This module provides:
//!
//! - [`VerifiedBTreeKey`]: pure-Verus order-authority contract connecting
//!   Rust's `Ord` (`OrdSpec::cmp_spec`, `obeys_cmp`, `obeys_concrete_eq`) to
//!   `vs-core`'s [`VerifiedOrd`] (`spec_lt`) and [`Model`], preventing order/model
//!   divergence and deriving key model injectivity without TCB axioms.
//! - Lexicographical [`VerifiedEq`] and [`VerifiedOrd`] implementations for
//!   `BTreeMap<K, V>` over sorted `(K, V)` pairs with zero `Clone` bounds.
//! - Map rules over `BTreeMap<K, V>` with zero `Clone` bounds on `K` or `V`:
//!   [`LenEntries`], [`AllKeys`] (restricted to `R: PureFilter<K>` so key
//!   canonicalisation can never collide distinct keys), and [`AllValues`]
//!   (owned-map traversal via `trusted_std::btree_map_pop_first`,
//!   preserving exact key set and canonicalising values pointwise).
//! - Heterogeneous error plumbing without `Infallible` coherence conflicts:
//!   [`MapError`], zero-sized [`ErrorLift`] markers [`MapLenLift`],
//!   [`MapKeyLift`], and [`MapValLift`], plus [`AllMap`] for ergonomic
//!   multi-rule map composition (supporting both pure and canonicalising
//!   value rules).

use crate::composition::ErrorLift;
use crate::kernel::carrier::Refined;
#[cfg(verus_only)]
use crate::kernel::carriers::btree_map_model;
use crate::kernel::laws::{PureFilter, unwrap_proved_some};
use crate::kernel::sealed::PureSealed;
use crate::kernel::traits::{
    Model, Rule, SpecRule, StableModel, VerifiedClone, VerifiedEq, VerifiedOrd,
};
use crate::primitive::pure_engines::BoundOrderGate;
use crate::trusted_std::{RuleMarker, btree_map_pop_first, force_gate};
#[cfg(verus_only)]
use crate::trusted_std::{lemma_btree_map_ext_eq, lemma_infallible_absurd};
use alloc::collections::BTreeMap;
use core::cmp::Ordering;
use core::convert::Infallible;
use core::error::Error;
use core::fmt::{self, Display, Formatter};
#[cfg(verus_only)]
use vstd::laws_cmp::{
    group_laws_cmp, lemma_option_obeys_cmp_spec, obeys_cmp, obeys_cmp_ord, obeys_cmp_partial_ord,
    obeys_partial_cmp_spec_properties,
};
#[cfg(verus_only)]
use vstd::laws_eq::{
    group_laws_eq, lemma_option_obeys_concrete_eq, obeys_concrete_eq, obeys_eq,
    obeys_eq_spec_properties,
};
use vstd::prelude::*;
#[cfg(verus_only)]
use vstd::std_specs::btree::group_btree_axioms;
#[cfg(verus_only)]
use vstd::std_specs::cmp::{OrdSpec, PartialEqSpec, PartialOrdSpec};
#[cfg(verus_only)]
use vstd::std_specs::iter::IteratorSpec;

verus! {

// ─── VerifiedBTreeKey: pure-Verus order-authority bridge ────────────────────
/// Pure-Verus order-authority contract connecting Rust [`Ord`] to
/// [`VerifiedOrd`] (`ARC-L1-03`, `VS-VERUS-02`).
///
/// Requires `OrdSpec::cmp_spec`, `vstd::laws_cmp::obeys_cmp`, and
/// `vstd::laws_eq::obeys_concrete_eq` to agree identically with
/// [`VerifiedOrd`]'s `spec_lt` and [`Model`], preventing pathological `Ord`
/// implementations from breaking `BTreeMap` sorted-order error indices,
/// lexicographical map ordering, or `btree_map_model` key injectivity.
pub trait VerifiedBTreeKey: Ord + VerifiedOrd + StableModel + Sized {
    /// Prove that [`Ord`] obeys `vstd`'s `obeys_cmp` and `obeys_concrete_eq`,
    /// and that `cmp_spec` agrees identically with [`VerifiedOrd::spec_lt`].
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

/// Pure proof that `K::model()` is injective for every [`VerifiedBTreeKey`].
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

/// Helper proof: mapping an injective key-model projection over a finite set
/// preserves exact cardinality.
proof fn lemma_key_model_map_len<K: VerifiedBTreeKey>(s: Set<K>)
    ensures
        s.map(|k: K| k.model()).len() == s.len(),
    decreases s.len(),
{
    if s.is_empty() {
        assert(s.map(|k: K| k.model()) =~= Set::<K::M>::empty());
    } else {
        let x = s.choose();
        let rest = s.remove(x);
        lemma_key_model_map_len::<K>(rest);
        assert(!rest.map(|k: K| k.model()).contains(x.model())) by {
            if rest.map(|k: K| k.model()).contains(x.model()) {
                let y = choose|y: K| rest.contains(y) && #[trigger] y.model() == x.model();
                lemma_btree_key_model_injective::<K>(y, x);
                assert(y == x);
            }
        }
        let lhs = s.map(|k: K| k.model());
        let rhs = rest.map(|k: K| k.model()).insert(x.model());
        assert(lhs =~= rhs) by {
            assert forall|mk: K::M| #![auto] lhs.contains(mk) <==> rhs.contains(mk) by {
                if lhs.contains(mk) {
                    let y = choose|y: K| s.contains(y) && #[trigger] y.model() == mk;
                    if y != x {
                        assert(rest.contains(y));
                    }
                }
                if rhs.contains(mk) {
                    if mk == x.model() {
                        assert(s.contains(x));
                    } else {
                        let y = choose|y: K| rest.contains(y) && #[trigger] y.model() == mk;
                        assert(s.contains(y));
                    }
                }
            }
        }
    }
}

/// Exact cardinality correspondence between `m.model().len()` and `m@.len()`
/// for any `BTreeMap<K, V>` with `K: VerifiedBTreeKey`.
pub proof fn lemma_btree_map_model_len<K: VerifiedBTreeKey, V: Model>(m: BTreeMap<K, V>)
    ensures
        m.model().len() == m@.len(),
{
    lemma_btree_map_model_properties::<K, V>(m);
    lemma_key_model_map_len::<K>(m@.dom());
}

// ─── Built-in VerifiedBTreeKey impls ────────────────────────────────────────
impl<K: VerifiedBTreeKey> VerifiedBTreeKey for Option<K> {
    proof fn lemma_ord_matches_verified_ord() {
        broadcast use lemma_option_obeys_cmp_spec, lemma_option_obeys_concrete_eq;

        K::lemma_ord_matches_verified_ord();
        assert(obeys_cmp::<Option<K>>());
        assert(obeys_concrete_eq::<Option<K>>());
        assert forall|a: Option<K>, b: Option<K>| #[trigger]
            a.cmp_spec(&b) == Ordering::Less <==> Option::<K>::spec_lt(a.model(), b.model()) by {
            match (a, b) {
                (Some(x), Some(y)) => {
                    assert(x.cmp_spec(&y) == Ordering::Less <==> K::spec_lt(x.model(), y.model()));
                },
                _ => {},
            }
        }
        assert forall|a: Option<K>, b: Option<K>| #[trigger]
            a.cmp_spec(&b) == Ordering::Equal <==> (a.model() == b.model()) by {
            match (a, b) {
                (Some(x), Some(y)) => {
                    assert(x.cmp_spec(&y) == Ordering::Equal <==> x.model() == y.model());
                },
                _ => {},
            }
        }
        assert forall|a: Option<K>, b: Option<K>| #[trigger]
            a.cmp_spec(&b) == Ordering::Greater <==> Option::<K>::spec_lt(b.model(), a.model()) by {
            match (a, b) {
                (Some(x), Some(y)) => {
                    assert(x.cmp_spec(&y) == Ordering::Greater <==> K::spec_lt(
                        y.model(),
                        x.model(),
                    ));
                },
                _ => {},
            }
        }
    }
}

impl<K: VerifiedBTreeKey, R: SpecRule<K>> VerifiedBTreeKey for Refined<K, R> {
    proof fn lemma_ord_matches_verified_ord() {
        K::lemma_ord_matches_verified_ord();
        reveal(obeys_eq_spec_properties);
        reveal(obeys_concrete_eq);
        reveal(obeys_partial_cmp_spec_properties);
        reveal(obeys_cmp_partial_ord);
        reveal(obeys_cmp_ord);
        assert forall|a: Refined<K, R>, b: Refined<K, R>| a.eq_spec(&b) <==> a == b by {
            if a.eq_spec(&b) {
                assert(a.spec_inner().eq_spec(&b.spec_inner()));
                assert(a.spec_inner() == b.spec_inner());
                Refined::<K, R>::lemma_eq_from_inner(a, b);
            }
        }
        assert(obeys_eq::<Refined<K, R>>());
        assert(obeys_concrete_eq::<Refined<K, R>>());
        assert(obeys_cmp_partial_ord::<Refined<K, R>>());
        assert(obeys_cmp_ord::<Refined<K, R>>());
        assert(obeys_partial_cmp_spec_properties::<Refined<K, R>>());
        assert(obeys_cmp::<Refined<K, R>>());
        assert forall|a: Refined<K, R>, b: Refined<K, R>| #[trigger]
            a.cmp_spec(&b) == Ordering::Less <==> Refined::<K, R>::spec_lt(
                a.model(),
                b.model(),
            ) by {
            a.lemma_model_eq_inner();
            b.lemma_model_eq_inner();
            assert(a.spec_inner().cmp_spec(&b.spec_inner()) == Ordering::Less <==> K::spec_lt(
                a.spec_inner().model(),
                b.spec_inner().model(),
            ));
        }
        assert forall|a: Refined<K, R>, b: Refined<K, R>| #[trigger]
            a.cmp_spec(&b) == Ordering::Equal <==> (a.model() == b.model()) by {
            a.lemma_model_eq_inner();
            b.lemma_model_eq_inner();
            assert(a.spec_inner().cmp_spec(&b.spec_inner()) == Ordering::Equal
                <==> a.spec_inner().model() == b.spec_inner().model());
        }
        assert forall|a: Refined<K, R>, b: Refined<K, R>| #[trigger]
            a.cmp_spec(&b) == Ordering::Greater <==> Refined::<K, R>::spec_lt(
                b.model(),
                a.model(),
            ) by {
            a.lemma_model_eq_inner();
            b.lemma_model_eq_inner();
            assert(a.spec_inner().cmp_spec(&b.spec_inner()) == Ordering::Greater <==> K::spec_lt(
                b.spec_inner().model(),
                a.spec_inner().model(),
            ));
        }
    }
}

} // verus!

macro_rules! impl_int_btree_key {
    ($($ty:ty),+ $(,)?) => {
        verus! {
        $(
            impl VerifiedBTreeKey for $ty {
                proof fn lemma_ord_matches_verified_ord() {
                    broadcast use group_laws_cmp, group_laws_eq;

                    assert(obeys_cmp::<$ty>());
                    assert(obeys_concrete_eq::<$ty>());
                }
            }
        )+
        }
    };
}

impl_int_btree_key!(i8, i16, i32, i64, i128, isize, u8, u16, u32, u64, usize);

macro_rules! impl_tuple_btree_key {
    ($(($K:ident : $idx:tt)),+ $(,)?) => {
        verus! {
        impl<$($K: VerifiedBTreeKey),+> VerifiedBTreeKey for ($($K,)+) {
            proof fn lemma_ord_matches_verified_ord() {
                broadcast use group_laws_cmp, group_laws_eq;
                $(
                    $K::lemma_ord_matches_verified_ord();
                )+
                assert(obeys_cmp::<($($K,)+)>());
                assert(obeys_concrete_eq::<($($K,)+)>());
                assert forall|a: ($($K,)+), b: ($($K,)+)|
                    #![trigger a.cmp_spec(&b)]
                    {
                        &&& (a.cmp_spec(&b) == Ordering::Less) <==> <($($K,)+) as VerifiedOrd>::spec_lt(
                            a.model(),
                            b.model(),
                        )
                        &&& (a.cmp_spec(&b) == Ordering::Equal) <==> (a.model() == b.model())
                        &&& (a.cmp_spec(&b) == Ordering::Greater) <==> <($($K,)+) as VerifiedOrd>::spec_lt(
                            b.model(),
                            a.model(),
                        )
                    } by {
                    $(
                        assert(
                            (a.$idx.cmp_spec(&b.$idx) == Ordering::Less)
                                <==> $K::spec_lt(a.$idx.model(), b.$idx.model())
                        );
                        assert(
                            (a.$idx.cmp_spec(&b.$idx) == Ordering::Equal)
                                <==> (a.$idx.model() == b.$idx.model())
                        );
                        assert(
                            (a.$idx.cmp_spec(&b.$idx) == Ordering::Greater)
                                <==> $K::spec_lt(b.$idx.model(), a.$idx.model())
                        );
                        $K::lemma_ord_irreflexive(a.$idx.model());
                    )+
                }
            }
        }
        }
    };
}

impl_tuple_btree_key!((K0: 0), (K1: 1));
impl_tuple_btree_key!((K0: 0), (K1: 1), (K2: 2));
impl_tuple_btree_key!((K0: 0), (K1: 1), (K2: 2), (K3: 3));
impl_tuple_btree_key!((K0: 0), (K1: 1), (K2: 2), (K3: 3), (K4: 4));
impl_tuple_btree_key!((K0: 0), (K1: 1), (K2: 2), (K3: 3), (K4: 4), (K5: 5));
impl_tuple_btree_key!((K0: 0), (K1: 1), (K2: 2), (K3: 3), (K4: 4), (K5: 5), (K6: 6));
impl_tuple_btree_key!((K0: 0), (K1: 1), (K2: 2), (K3: 3), (K4: 4), (K5: 5), (K6: 6), (K7: 7));

verus! {

// ─── Sorted key & entry sequence existence and uniqueness ───────────────────
/// Predicate asserting that `ks` enumerates `dom` in strictly ascending
/// `K::spec_lt` order.
pub open spec fn is_sorted_keys<K: VerifiedOrd>(ks: Seq<K::M>, dom: Set<K::M>) -> bool {
    &&& ks.to_set() == dom
    &&& forall|i: int, j: int|
        0 <= i < j < ks.len() ==> K::spec_lt(#[trigger] ks[i], #[trigger] ks[j])
}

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

/// Fundamental properties of [`spec_sorted_keys`].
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

/// Canonical sorted `(K::M, V::M)` entry sequence for a mathematical map.
pub open spec fn spec_sorted_entries<K: VerifiedOrd, V: Model>(m: Map<K::M, V::M>) -> Seq<
    (K::M, V::M),
> {
    let ks = spec_sorted_keys::<K>(m.dom());
    Seq::new(ks.len(), |i: int| (ks[i], m[ks[i]]))
}

/// Lexicographical strict comparison on a single `(K::M, V::M)` entry pair.
pub open spec fn spec_entry_lt<K: VerifiedOrd, V: VerifiedOrd>(
    a: (K::M, V::M),
    b: (K::M, V::M),
) -> bool {
    K::spec_lt(a.0, b.0) || (a.0 == b.0 && V::spec_lt(a.1, b.1))
}

/// Lexicographical strict comparison on sorted `(K::M, V::M)` entry sequences
/// starting from index `idx`.
pub open spec fn spec_entries_lt_from<K: VerifiedOrd, V: VerifiedOrd>(
    sa: Seq<(K::M, V::M)>,
    sb: Seq<(K::M, V::M)>,
    idx: int,
) -> bool
    decreases
            (if sa.len() >= idx {
                (sa.len() - idx) as nat
            } else {
                0nat
            }),
{
    if idx < 0 || idx > sa.len() || idx > sb.len() {
        false
    } else if idx == sa.len() {
        idx < sb.len()
    } else if idx == sb.len() {
        false
    } else if sa[idx] == sb[idx] {
        spec_entries_lt_from::<K, V>(sa, sb, idx + 1)
    } else {
        spec_entry_lt::<K, V>(sa[idx], sb[idx])
    }
}

/// Lexicographical strict comparison on sorted `(K::M, V::M)` entry sequences.
pub open spec fn spec_entries_lt<K: VerifiedOrd, V: VerifiedOrd>(
    sa: Seq<(K::M, V::M)>,
    sb: Seq<(K::M, V::M)>,
) -> bool {
    spec_entries_lt_from::<K, V>(sa, sb, 0)
}

proof fn lemma_entry_lt_irreflexive<K: VerifiedOrd, V: VerifiedOrd>(a: (K::M, V::M))
    ensures
        !spec_entry_lt::<K, V>(a, a),
{
    K::lemma_ord_irreflexive(a.0);
    V::lemma_ord_irreflexive(a.1);
}

proof fn lemma_entry_lt_transitive<K: VerifiedOrd, V: VerifiedOrd>(
    a: (K::M, V::M),
    b: (K::M, V::M),
    c: (K::M, V::M),
)
    requires
        spec_entry_lt::<K, V>(a, b),
        spec_entry_lt::<K, V>(b, c),
    ensures
        spec_entry_lt::<K, V>(a, c),
{
    if K::spec_lt(a.0, b.0) && K::spec_lt(b.0, c.0) {
        K::lemma_ord_transitive(a.0, b.0, c.0);
    } else if a.0 == b.0 && b.0 == c.0 {
        V::lemma_ord_transitive(a.1, b.1, c.1);
    }
}

proof fn lemma_entry_lt_total<K: VerifiedOrd, V: VerifiedOrd>(a: (K::M, V::M), b: (K::M, V::M))
    ensures
        spec_entry_lt::<K, V>(a, b) || a == b || spec_entry_lt::<K, V>(b, a),
{
    K::lemma_ord_total(a.0, b.0);
    V::lemma_ord_total(a.1, b.1);
}

proof fn lemma_sorted_entries_injective<K: VerifiedOrd, V: Model>(
    a: Map<K::M, V::M>,
    b: Map<K::M, V::M>,
)
    requires
        spec_sorted_entries::<K, V>(a) == spec_sorted_entries::<K, V>(b),
    ensures
        a == b,
{
    lemma_spec_sorted_keys::<K>(a.dom());
    lemma_spec_sorted_keys::<K>(b.dom());
    let ka = spec_sorted_keys::<K>(a.dom());
    let kb = spec_sorted_keys::<K>(b.dom());
    let sa = spec_sorted_entries::<K, V>(a);
    let sb = spec_sorted_entries::<K, V>(b);
    assert(sa.len() == sb.len());
    assert(ka.len() == kb.len());
    assert forall|i: int| 0 <= i < ka.len() implies ka[i] == kb[i] by {
        assert(sa[i] == sb[i]);
    }
    assert(ka =~= kb);
    assert(a.dom() =~= b.dom());
    assert forall|k: K::M| #[trigger] a.contains_key(k) implies a[k] == b[k] by {
        assert(ka.to_set().contains(k));
        let idx = choose|idx: int| 0 <= idx < ka.len() && ka[idx] == k;
        assert(sa[idx] == sb[idx]);
    }
    assert(a =~= b);
}

proof fn lemma_entries_lt_irreflexive_from<K: VerifiedOrd, V: VerifiedOrd>(
    sa: Seq<(K::M, V::M)>,
    idx: int,
)
    requires
        0 <= idx <= sa.len(),
    ensures
        !spec_entries_lt_from::<K, V>(sa, sa, idx),
    decreases sa.len() - idx,
{
    if idx < sa.len() {
        lemma_entries_lt_irreflexive_from::<K, V>(sa, idx + 1);
    }
}

proof fn lemma_entries_lt_irreflexive<K: VerifiedOrd, V: VerifiedOrd>(sa: Seq<(K::M, V::M)>)
    ensures
        !spec_entries_lt::<K, V>(sa, sa),
{
    lemma_entries_lt_irreflexive_from::<K, V>(sa, 0);
}

proof fn lemma_entries_lt_transitive_from<K: VerifiedOrd, V: VerifiedOrd>(
    sa: Seq<(K::M, V::M)>,
    sb: Seq<(K::M, V::M)>,
    sc: Seq<(K::M, V::M)>,
    idx: int,
)
    requires
        0 <= idx <= sa.len(),
        0 <= idx <= sb.len(),
        0 <= idx <= sc.len(),
        spec_entries_lt_from::<K, V>(sa, sb, idx),
        spec_entries_lt_from::<K, V>(sb, sc, idx),
    ensures
        spec_entries_lt_from::<K, V>(sa, sc, idx),
    decreases sa.len() - idx,
{
    if idx == sa.len() {
        assert(idx < sb.len());
        assert(idx < sc.len());
    } else if sa[idx] == sb[idx] {
        if sb[idx] == sc[idx] {
            lemma_entries_lt_transitive_from::<K, V>(sa, sb, sc, idx + 1);
        } else {
            assert(spec_entry_lt::<K, V>(sa[idx], sc[idx]));
        }
    } else if sb[idx] == sc[idx] {
        assert(spec_entry_lt::<K, V>(sa[idx], sc[idx]));
    } else {
        lemma_entry_lt_transitive::<K, V>(sa[idx], sb[idx], sc[idx]);
        if sa[idx] == sc[idx] {
            lemma_entry_lt_irreflexive::<K, V>(sa[idx]);
        }
    }
}

proof fn lemma_entries_lt_transitive<K: VerifiedOrd, V: VerifiedOrd>(
    sa: Seq<(K::M, V::M)>,
    sb: Seq<(K::M, V::M)>,
    sc: Seq<(K::M, V::M)>,
)
    requires
        spec_entries_lt::<K, V>(sa, sb),
        spec_entries_lt::<K, V>(sb, sc),
    ensures
        spec_entries_lt::<K, V>(sa, sc),
{
    lemma_entries_lt_transitive_from::<K, V>(sa, sb, sc, 0);
}

proof fn lemma_entries_lt_total_from<K: VerifiedOrd, V: VerifiedOrd>(
    sa: Seq<(K::M, V::M)>,
    sb: Seq<(K::M, V::M)>,
    idx: int,
)
    requires
        0 <= idx <= sa.len(),
        0 <= idx <= sb.len(),
        forall|j: int| 0 <= j < idx ==> #[trigger] sa[j] == sb[j],
    ensures
        spec_entries_lt_from::<K, V>(sa, sb, idx) || sa == sb || spec_entries_lt_from::<K, V>(
            sb,
            sa,
            idx,
        ),
    decreases sa.len() - idx,
{
    if idx == sa.len() {
        if idx == sb.len() {
            assert(sa =~= sb);
        }
    } else if idx == sb.len() {
    } else if sa[idx] == sb[idx] {
        lemma_entries_lt_total_from::<K, V>(sa, sb, idx + 1);
    } else {
        lemma_entry_lt_total::<K, V>(sa[idx], sb[idx]);
    }
}

/// Connect `BTreeMap::iter(&m)`'s initial remaining sequence to
/// `spec_sorted_entries::<K, V>(m.model())`.
proof fn lemma_iter_matches_sorted_entries<K: VerifiedBTreeKey, V: Model>(
    m: BTreeMap<K, V>,
    rem: Seq<(&K, &V)>,
)
    requires
        rem.len() == m@.dom().len(),
        forall|i: int|
            #![trigger m@.contains_key(*rem[i].0)]
            #![trigger m@[*rem[i].0]]
            0 <= i < rem.len() ==> m@.contains_key(*rem[i].0) && m@[*rem[i].0] == *rem[i].1,
        forall|k: K| #[trigger] m@.contains_key(k) ==> rem.contains((&k, &m@[k])),
        forall|i: int, j: int| 0 <= i < j < rem.len() ==> (*rem[i].0).cmp_spec(rem[j].0) is Less,
    ensures
        rem.len() == spec_sorted_entries::<K, V>(m.model()).len(),
        forall|i: int|
            0 <= i < rem.len() ==> ((#[trigger] rem[i]).0.model(), rem[i].1.model())
                == spec_sorted_entries::<K, V>(m.model())[i],
{
    K::lemma_ord_matches_verified_ord();
    lemma_btree_map_model_properties::<K, V>(m);
    let ks_models = Seq::new(rem.len(), |i: int| (*rem[i].0).model());
    assert forall|i: int, j: int| 0 <= i < j < ks_models.len() implies K::spec_lt(
        #[trigger] ks_models[i],
        #[trigger] ks_models[j],
    ) by {
        assert((*rem[i].0).cmp_spec(rem[j].0) == Ordering::Less);
    }
    assert(ks_models.to_set() =~= m.model().dom()) by {
        assert forall|mk: K::M|
            #![auto]
            ks_models.to_set().contains(mk) <==> m.model().dom().contains(mk) by {
            if ks_models.to_set().contains(mk) {
                let idx = choose|idx: int| 0 <= idx < ks_models.len() && ks_models[idx] == mk;
                let k = *rem[idx].0;
                assert(m@.contains_key(k));
                assert(m.model().contains_key(k.model()));
            }
            if m.model().dom().contains(mk) {
                let k = choose|k: K| k.model() == mk && #[trigger] m@.contains_key(k);
                assert(rem.contains((&k, &m@[k])));
                let idx = choose|idx: int| 0 <= idx < rem.len() && rem[idx] == (&k, &m@[k]);
                assert(ks_models[idx] == mk);
            }
        }
    }
    lemma_spec_sorted_keys_eq::<K>(ks_models, m.model().dom());
    let entries = spec_sorted_entries::<K, V>(m.model());
    assert forall|i: int| 0 <= i < rem.len() implies (
        (#[trigger] rem[i]).0.model(),
        rem[i].1.model(),
    ) == entries[i] by {
        let k = *rem[i].0;
        let v = *rem[i].1;
        assert(m@.contains_key(k) && m@[k] == v);
        assert(m.model()[k.model()] == v.model());
        assert(ks_models[i] == k.model());
    }
}

/// Helper proof: derive `lemma_iter_matches_sorted_entries` directly from
/// `BTreeMap::iter`'s `vstd` postconditions (`increasing_seq`).
proof fn lemma_btree_iter_sorted_entries<K: VerifiedBTreeKey, V: Model>(
    m: BTreeMap<K, V>,
    rem: Seq<(&K, &V)>,
)
    requires
        rem.len() == m@.dom().len(),
        forall|i: int|
            #![trigger m@.contains_key(*rem[i].0)]
            #![trigger m@[*rem[i].0]]
            0 <= i < rem.len() ==> m@.contains_key(*rem[i].0) && m@[*rem[i].0] == *rem[i].1,
        forall|k: K| #[trigger] m@.contains_key(k) ==> rem.contains((&k, &m@[k])),
        vstd::std_specs::btree::increasing_seq(rem.map_values(|kv: (&K, &V)| *kv.0)),
    ensures
        rem.len() == spec_sorted_entries::<K, V>(m.model()).len(),
        forall|i: int|
            0 <= i < rem.len() ==> ((#[trigger] rem[i]).0.model(), rem[i].1.model())
                == spec_sorted_entries::<K, V>(m.model())[i],
{
    broadcast use group_btree_axioms;

    K::lemma_ord_matches_verified_ord();
    let keys = rem.map_values(|kv: (&K, &V)| *kv.0);
    assert forall|i: int, j: int| 0 <= i < j < rem.len() implies (*rem[i].0).cmp_spec(
        rem[j].0,
    ) is Less by {
        assert(keys[i] == *rem[i].0);
        assert(keys[j] == *rem[j].0);
    }
    lemma_iter_matches_sorted_entries::<K, V>(m, rem);
}

/// Helper proof: if `a < b` under `BTreeMap::spec_lt`, then `a != b` and `!(b < a)`.
proof fn lemma_btree_lt_asymmetric<K: VerifiedBTreeKey, V: VerifiedOrd>(
    a: Map<K::M, V::M>,
    b: Map<K::M, V::M>,
)
    requires
        <BTreeMap<K, V> as VerifiedOrd>::spec_lt(a, b),
    ensures
        a != b,
        !<BTreeMap<K, V> as VerifiedOrd>::spec_lt(b, a),
{
    if <BTreeMap<K, V> as VerifiedOrd>::spec_lt(b, a) {
        <BTreeMap<K, V> as VerifiedOrd>::lemma_ord_transitive(a, b, a);
        <BTreeMap<K, V> as VerifiedOrd>::lemma_ord_irreflexive(a);
    }
    if a == b {
        <BTreeMap<K, V> as VerifiedOrd>::lemma_ord_irreflexive(a);
    }
}

// ─── VerifiedEq and VerifiedOrd for BTreeMap<K, V> (zero Clone bounds) ──────
impl<K: VerifiedBTreeKey, V: VerifiedEq> VerifiedEq for BTreeMap<K, V> {
    #[expect(
        clippy::semicolon_if_nothing_returned,
        reason = "Verus proof block at end of loop branch erases cleanly without trailing semicolon"
    )]
    fn verified_eq(&self, other: &Self) -> (eq: bool) {
        proof {
            broadcast use group_btree_axioms;

            K::lemma_ord_matches_verified_ord();
            lemma_btree_map_model_properties::<K, V>(*self);
            lemma_btree_map_model_properties::<K, V>(*other);
            lemma_btree_map_model_len::<K, V>(*self);
            lemma_btree_map_model_len::<K, V>(*other);
        }

        if self.len() != other.len() {
            return false;
        }
        let mut it_a = self.iter();
        let mut it_b = other.iter();
        let ghost sa = spec_sorted_entries::<K, V>(self.model());
        let ghost sb = spec_sorted_entries::<K, V>(other.model());
        let ghost init_a = it_a.remaining();
        let ghost init_b = it_b.remaining();

        proof {
            lemma_btree_iter_sorted_entries::<K, V>(*self, init_a);
            lemma_btree_iter_sorted_entries::<K, V>(*other, init_b);
        }

        let ghost mut idx: int = 0;
        loop
            invariant
                sa == spec_sorted_entries::<K, V>(self.model()),
                sb == spec_sorted_entries::<K, V>(other.model()),
                sa.len() == sb.len(),
                0 <= idx <= sa.len(),
                it_a.obeys_prophetic_iter_laws(),
                it_b.obeys_prophetic_iter_laws(),
                it_a.remaining() == init_a.subrange(idx, init_a.len() as int),
                it_b.remaining() == init_b.subrange(idx, init_b.len() as int),
                init_a.len() == sa.len(),
                init_b.len() == sb.len(),
                forall|i: int|
                    0 <= i < init_a.len() ==> (
                        (#[trigger] init_a[i]).0.model(),
                        init_a[i].1.model(),
                    ) == sa[i],
                forall|i: int|
                    0 <= i < init_b.len() ==> (
                        (#[trigger] init_b[i]).0.model(),
                        init_b[i].1.model(),
                    ) == sb[i],
                forall|j: int| 0 <= j < idx ==> #[trigger] sa[j] == sb[j],
            decreases sa.len() - idx,
        {
            if let Some((ka, va)) = it_a.next() {
                let (kb, vb) = unwrap_proved_some(it_b.next());
                proof {
                    assert(init_a[idx] == (ka, va));
                    assert(init_b[idx] == (kb, vb));
                    assert(sa[idx] == (ka.model(), va.model()));
                    assert(sb[idx] == (kb.model(), vb.model()));
                }
                if !ka.verified_eq(kb) || !va.verified_eq(vb) {
                    proof {
                        assert(sa[idx] != sb[idx]);
                        if self.model() == other.model() {
                            assert(sa == sb);
                        }
                    }
                    return false;
                }
                proof {
                    assert(sa[idx] == sb[idx]);
                    assert(it_a.remaining() =~= init_a.subrange(idx + 1, init_a.len() as int));
                    assert(it_b.remaining() =~= init_b.subrange(idx + 1, init_b.len() as int));
                    idx = idx + 1;
                }
            } else {
                proof {
                    assert(idx == sa.len());
                    assert(sa =~= sb);
                    lemma_sorted_entries_injective::<K, V>(self.model(), other.model());
                }
                return true;
            }
        }
    }
}

impl<K: VerifiedBTreeKey, V: VerifiedOrd> VerifiedOrd for BTreeMap<K, V> {
    open spec fn spec_lt(a: Map<K::M, V::M>, b: Map<K::M, V::M>) -> bool {
        spec_entries_lt::<K, V>(spec_sorted_entries::<K, V>(a), spec_sorted_entries::<K, V>(b))
    }

    proof fn lemma_ord_irreflexive(a: Map<K::M, V::M>) {
        lemma_entries_lt_irreflexive::<K, V>(spec_sorted_entries::<K, V>(a));
    }

    proof fn lemma_ord_transitive(a: Map<K::M, V::M>, b: Map<K::M, V::M>, c: Map<K::M, V::M>) {
        lemma_entries_lt_transitive::<K, V>(
            spec_sorted_entries::<K, V>(a),
            spec_sorted_entries::<K, V>(b),
            spec_sorted_entries::<K, V>(c),
        );
    }

    proof fn lemma_ord_total(a: Map<K::M, V::M>, b: Map<K::M, V::M>) {
        let sa = spec_sorted_entries::<K, V>(a);
        let sb = spec_sorted_entries::<K, V>(b);
        lemma_entries_lt_total_from::<K, V>(sa, sb, 0);
        if sa == sb {
            lemma_sorted_entries_injective::<K, V>(a, b);
        }
    }

    #[expect(
        clippy::semicolon_if_nothing_returned,
        clippy::too_many_lines,
        reason = "Verus loop invariant and proof blocks expand the body beyond 100 lines"
    )]
    fn verified_cmp(&self, other: &Self) -> (ord: Ordering) {
        proof {
            broadcast use group_btree_axioms;

            K::lemma_ord_matches_verified_ord();
        }

        let mut it_a = self.iter();
        let mut it_b = other.iter();
        let ghost sa = spec_sorted_entries::<K, V>(self.model());
        let ghost sb = spec_sorted_entries::<K, V>(other.model());
        let ghost init_a = it_a.remaining();
        let ghost init_b = it_b.remaining();

        proof {
            lemma_btree_iter_sorted_entries::<K, V>(*self, init_a);
            lemma_btree_iter_sorted_entries::<K, V>(*other, init_b);
        }

        let ghost mut idx: int = 0;
        loop
            invariant
                sa == spec_sorted_entries::<K, V>(self.model()),
                sb == spec_sorted_entries::<K, V>(other.model()),
                0 <= idx <= sa.len(),
                0 <= idx <= sb.len(),
                spec_entries_lt::<K, V>(sa, sb) <==> spec_entries_lt_from::<K, V>(sa, sb, idx),
                spec_entries_lt::<K, V>(sb, sa) <==> spec_entries_lt_from::<K, V>(sb, sa, idx),
                it_a.obeys_prophetic_iter_laws(),
                it_b.obeys_prophetic_iter_laws(),
                it_a.remaining() == init_a.subrange(idx, init_a.len() as int),
                it_b.remaining() == init_b.subrange(idx, init_b.len() as int),
                init_a.len() == sa.len(),
                init_b.len() == sb.len(),
                forall|i: int|
                    0 <= i < init_a.len() ==> (
                        (#[trigger] init_a[i]).0.model(),
                        init_a[i].1.model(),
                    ) == sa[i],
                forall|i: int|
                    0 <= i < init_b.len() ==> (
                        (#[trigger] init_b[i]).0.model(),
                        init_b[i].1.model(),
                    ) == sb[i],
                forall|j: int| 0 <= j < idx ==> #[trigger] sa[j] == sb[j],
            decreases sa.len() - idx,
        {
            match (it_a.next(), it_b.next()) {
                (None, None) => {
                    proof {
                        assert(idx == sa.len() && idx == sb.len());
                        assert(sa =~= sb);
                        lemma_sorted_entries_injective::<K, V>(self.model(), other.model());
                        Self::lemma_ord_irreflexive(self.model());
                    }
                    return Ordering::Equal;
                },
                (None, Some(_)) => {
                    proof {
                        assert(idx == sa.len() && idx < sb.len());
                        assert(Self::spec_lt(self.model(), other.model()));
                        lemma_btree_lt_asymmetric::<K, V>(self.model(), other.model());
                    }
                    return Ordering::Less;
                },
                (Some(_), None) => {
                    proof {
                        assert(idx == sb.len() && idx < sa.len());
                        assert(Self::spec_lt(other.model(), self.model()));
                        lemma_btree_lt_asymmetric::<K, V>(other.model(), self.model());
                    }
                    return Ordering::Greater;
                },
                (Some((ka, va)), Some((kb, vb))) => {
                    proof {
                        assert(init_a[idx] == (ka, va));
                        assert(init_b[idx] == (kb, vb));
                        assert(sa[idx] == (ka.model(), va.model()));
                        assert(sb[idx] == (kb.model(), vb.model()));
                    }
                    let entry_ord = match ka.verified_cmp(kb) {
                        Ordering::Equal => va.verified_cmp(vb),
                        non_eq @ (Ordering::Less | Ordering::Greater) => non_eq,
                    };
                    match entry_ord {
                        Ordering::Equal => {
                            proof {
                                assert(sa[idx] == sb[idx]);
                                assert(it_a.remaining() =~= init_a.subrange(
                                    idx + 1,
                                    init_a.len() as int,
                                ));
                                assert(it_b.remaining() =~= init_b.subrange(
                                    idx + 1,
                                    init_b.len() as int,
                                ));
                                idx = idx + 1;
                            }
                        },
                        Ordering::Less => {
                            proof {
                                assert(spec_entry_lt::<K, V>(sa[idx], sb[idx]));
                                assert(Self::spec_lt(self.model(), other.model()));
                                lemma_btree_lt_asymmetric::<K, V>(self.model(), other.model());
                            }
                            return Ordering::Less;
                        },
                        Ordering::Greater => {
                            proof {
                                assert(spec_entry_lt::<K, V>(sb[idx], sa[idx]));
                                assert(Self::spec_lt(other.model(), self.model()));
                                lemma_btree_lt_asymmetric::<K, V>(other.model(), self.model());
                            }
                            return Ordering::Greater;
                        },
                    }
                },
            }
        }
    }
}

// ─── MapError and coherence-safe ErrorLift markers (`ARC-L1-03`, `ARC-L1-05`) ─
/// Structured rejection error for `BTreeMap` rules (`ARC-L1-03`).
///
/// Carries injective [`Model`], preserving exact variants and payloads. Type
/// parameters default to [`Infallible`] so cardinality-only, key-only, and
/// value-only rules keep uninhabited branches statically empty, while
/// [`MapLenLift`], [`MapKeyLift`], and [`MapValLift`] lift them cleanly into a
/// unified `MapError<EK, EV>` without Rust trait-coherence conflicts even when
/// `EK` or `EV` instantiates to [`Infallible`].
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
#[verifier::allow(autoderive_clone_without_spec)]
#[allow(inconsistent_fields)]
pub enum MapError<EK = Infallible, EV = Infallible> {
    /// Entry count fell outside `[MIN, MAX]`.
    LenOutOfRange {
        /// Exact observed number of entries in the map.
        actual: usize,
    },
    /// Key at 0-based ascending sorted-key `index` failed key refinement.
    BadKey {
        /// 0-based index in ascending `K` order.
        index: usize,
        /// Exact key error returned by the key rule.
        source: EK,
    },
    /// Value at 0-based ascending sorted-key `index` failed value refinement.
    BadValue {
        /// 0-based index in ascending `K` order.
        index: usize,
        /// Exact value error returned by the value rule.
        source: EV,
    },
}

impl<EK: Model, EV: Model> Model for MapError<EK, EV> {
    type M = MapError<EK::M, EV::M>;

    open spec fn model(&self) -> MapError<EK::M, EV::M> {
        match self {
            Self::LenOutOfRange { actual } => MapError::LenOutOfRange { actual: *actual },
            Self::BadKey { index, source } => MapError::BadKey {
                index: *index,
                source: source.model(),
            },
            Self::BadValue { index, source } => MapError::BadValue {
                index: *index,
                source: source.model(),
            },
        }
    }
}

impl<EK: StableModel, EV: StableModel> StableModel for MapError<EK, EV> {

}

impl<EK: VerifiedClone, EV: VerifiedClone> VerifiedClone for MapError<EK, EV> {
    #[inline]
    fn verified_clone(&self) -> (out: Self) {
        match self {
            Self::LenOutOfRange { actual } => Self::LenOutOfRange { actual: *actual },
            Self::BadKey { index, source } => Self::BadKey {
                index: *index,
                source: source.verified_clone(),
            },
            Self::BadValue { index, source } => Self::BadValue {
                index: *index,
                source: source.verified_clone(),
            },
        }
    }
}

impl<EK: VerifiedEq, EV: VerifiedEq> VerifiedEq for MapError<EK, EV> {
    #[expect(
        clippy::rest_pattern_accessible_field,
        reason = "mismatched variant pairs return false without inspecting payload fields"
    )]
    #[inline]
    fn verified_eq(&self, other: &Self) -> (eq: bool) {
        match (self, other) {
            (Self::LenOutOfRange { actual: a1 }, Self::LenOutOfRange { actual: a2 }) => *a1 == *a2,
            (Self::BadKey { index: i1, source: s1 }, Self::BadKey { index: i2, source: s2 }) => *i1
                == *i2 && s1.verified_eq(s2),
            (
                Self::BadValue { index: i1, source: s1 },
                Self::BadValue { index: i2, source: s2 },
            ) => *i1 == *i2 && s1.verified_eq(s2),
            (Self::LenOutOfRange { .. }, Self::BadKey { .. } | Self::BadValue { .. })
            | (Self::BadKey { .. }, Self::LenOutOfRange { .. } | Self::BadValue { .. })
            | (Self::BadValue { .. }, Self::LenOutOfRange { .. } | Self::BadKey { .. }) => false,
        }
    }
}

/// Zero-sized [`ErrorLift`] marker lifting `MapError<Infallible, Infallible>`
/// into `MapError<EK, EV>` for any `EK`, `EV` (including `Infallible`,
/// without overlapping [`crate::IdLift`], `ARC-L1-05`).
pub struct MapLenLift;

impl<EK: Model, EV: Model> ErrorLift<
    MapError<Infallible, Infallible>,
    MapError<EK, EV>,
> for MapLenLift {
    open spec fn spec_lift(src: MapError<Infallible, Infallible>) -> MapError<EK::M, EV::M> {
        match src {
            MapError::LenOutOfRange { actual } => MapError::LenOutOfRange { actual },
            MapError::BadKey { .. } | MapError::BadValue { .. } => arbitrary(),
        }
    }

    #[inline]
    fn lift(src: MapError<Infallible, Infallible>) -> (dst: MapError<EK, EV>) {
        proof {
            match src {
                MapError::BadKey { source, .. } | MapError::BadValue { source, .. } => {
                    lemma_infallible_absurd(source)
                },
                _ => {},
            }
        }
        match src {
            MapError::LenOutOfRange { actual } => MapError::LenOutOfRange { actual },
        }
    }
}

/// Zero-sized [`ErrorLift`] marker lifting `MapError<EK, Infallible>` into
/// `MapError<EK, EV>` for any `EK`, `EV` (including `Infallible`, `ARC-L1-05`).
pub struct MapKeyLift;

impl<EK: Model, EV: Model> ErrorLift<MapError<EK, Infallible>, MapError<EK, EV>> for MapKeyLift {
    open spec fn spec_lift(src: MapError<EK::M, Infallible>) -> MapError<EK::M, EV::M> {
        match src {
            MapError::LenOutOfRange { actual } => MapError::LenOutOfRange { actual },
            MapError::BadKey { index, source } => MapError::BadKey { index, source },
            MapError::BadValue { .. } => arbitrary(),
        }
    }

    #[inline]
    fn lift(src: MapError<EK, Infallible>) -> (dst: MapError<EK, EV>) {
        proof {
            match src {
                MapError::BadValue { source, .. } => lemma_infallible_absurd(source),
                _ => {},
            }
        }
        match src {
            MapError::LenOutOfRange { actual } => MapError::LenOutOfRange { actual },
            MapError::BadKey { index, source } => MapError::BadKey { index, source },
        }
    }
}

/// Zero-sized [`ErrorLift`] marker lifting `MapError<Infallible, EV>` into
/// `MapError<EK, EV>` for any `EK`, `EV` (including `Infallible`, `ARC-L1-05`).
pub struct MapValLift;

impl<EK: Model, EV: Model> ErrorLift<MapError<Infallible, EV>, MapError<EK, EV>> for MapValLift {
    open spec fn spec_lift(src: MapError<Infallible, EV::M>) -> MapError<EK::M, EV::M> {
        match src {
            MapError::LenOutOfRange { actual } => MapError::LenOutOfRange { actual },
            MapError::BadKey { .. } => arbitrary(),
            MapError::BadValue { index, source } => MapError::BadValue { index, source },
        }
    }

    #[inline]
    fn lift(src: MapError<Infallible, EV>) -> (dst: MapError<EK, EV>) {
        proof {
            match src {
                MapError::BadKey { source, .. } => lemma_infallible_absurd(source),
                _ => {},
            }
        }
        match src {
            MapError::LenOutOfRange { actual } => MapError::LenOutOfRange { actual },
            MapError::BadValue { index, source } => MapError::BadValue { index, source },
        }
    }
}

// ─── LenEntries<MIN, MAX> ───────────────────────────────────────────────────
/// Pure cardinality rule enforcing `MIN <= map.len() <= MAX` on `BTreeMap<K, V>`
/// (`ARC-L1-03`, `VS-PRIM-04`).
///
/// Enforces `MIN <= MAX` at monomorphisation in ordinary Rust via the sealed
/// compile-time [`BoundOrderGate<MIN, MAX>`] and in Verus via `rule_wf()`.
///
/// # Examples
///
/// ```
/// use std::collections::BTreeMap;
/// use vs_core::{LenEntries, MapError, Refined};
///
/// let mut map = BTreeMap::new();
/// map.insert(1_i32, "a");
/// map.insert(2_i32, "b");
/// let refined = Refined::<BTreeMap<i32, &str>, LenEntries<1, 2>>::try_new(map)
///     .expect("2 entries fit in 1..=2");
/// assert_eq!(refined.as_inner().len(), 2);
///
/// let empty: BTreeMap<i32, &str> = BTreeMap::new();
/// assert_eq!(
///     Refined::<BTreeMap<i32, &str>, LenEntries<1, 2>>::try_new(empty)
///         .expect_err("empty map violates MIN = 1"),
///     MapError::LenOutOfRange { actual: 0 },
/// );
/// ```
///
/// Inverted bounds (`MIN > MAX`) are rejected at compile time during
/// monomorphisation (`E0080`):
///
/// ```compile_fail,E0080
/// use std::collections::BTreeMap;
/// use vs_core::{LenEntries, Refined};
///
/// let map: BTreeMap<i32, i32> = BTreeMap::new();
/// let _ = Refined::<BTreeMap<i32, i32>, LenEntries<5, 2>>::try_new(map);
/// ```
pub struct LenEntries<const MIN: usize, const MAX: usize>;

impl<const MIN: usize, const MAX: usize, K: VerifiedBTreeKey, V: StableModel> SpecRule<
    BTreeMap<K, V>,
> for LenEntries<MIN, MAX> {
    type Error = MapError;

    open spec fn rule_wf() -> bool {
        MIN <= MAX
    }

    open spec fn is_pure_filter() -> bool {
        true
    }

    open spec fn spec_admits(raw: Map<K::M, V::M>) -> bool {
        (MIN as nat) <= raw.len() && raw.len() <= (MAX as nat)
    }

    open spec fn spec_canon(raw: Map<K::M, V::M>) -> Map<K::M, V::M> {
        raw
    }

    open spec fn spec_carried(val: Map<K::M, V::M>) -> bool {
        (MIN as nat) <= val.len() && val.len() <= (MAX as nat)
    }

    open spec fn spec_error(raw: Map<K::M, V::M>) -> MapError<Infallible, Infallible> {
        MapError::LenOutOfRange { actual: raw.len() as usize }
    }

    proof fn lemma_canon_carried(raw: Map<K::M, V::M>) {
    }

    proof fn lemma_carried_admits(val: Map<K::M, V::M>) {
    }

    proof fn lemma_carried_idempotent(val: Map<K::M, V::M>) {
    }
}

impl<const MIN: usize, const MAX: usize, K: VerifiedBTreeKey, V: StableModel> Rule<
    BTreeMap<K, V>,
> for LenEntries<MIN, MAX> {
    #[inline]
    fn refine(raw: BTreeMap<K, V>) -> (res: Result<BTreeMap<K, V>, MapError>) {
        force_gate::<BoundOrderGate<MIN, MAX>>();
        proof {
            broadcast use group_btree_axioms;

            K::lemma_ord_matches_verified_ord();
            lemma_btree_map_model_len::<K, V>(raw);
        }
        let len = raw.len();
        if len < MIN || len > MAX {
            Err(MapError::LenOutOfRange { actual: len })
        } else {
            Ok(raw)
        }
    }
}

impl<const MIN: usize, const MAX: usize, K: VerifiedBTreeKey, V: StableModel> PureSealed<
    BTreeMap<K, V>,
> for LenEntries<MIN, MAX> {

}

impl<const MIN: usize, const MAX: usize, K: VerifiedBTreeKey, V: StableModel> PureFilter<
    BTreeMap<K, V>,
> for LenEntries<MIN, MAX> {
    proof fn lemma_pure_filter(x: Map<K::M, V::M>) {
    }
}

// ─── Shared split-order helper for sorted first-failing-index proofs ────────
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

// ─── AllKeys<R: PureFilter<K>> ──────────────────────────────────────────────
/// Predicate: `idx` is the exact 0-based first index in `ks` whose key fails
/// `R::spec_admits`.
pub open spec fn is_first_bad_key_index<K: StableModel, R: SpecRule<K>>(
    ks: Seq<K::M>,
    idx: int,
) -> bool {
    &&& 0 <= idx < ks.len()
    &&& !R::spec_admits(ks[idx])
    &&& forall|j: int| 0 <= j < idx ==> R::spec_admits(#[trigger] ks[j])
}

/// Exact 0-based first failing key index in ascending `K::spec_lt` order.
pub open spec fn spec_first_bad_key_index<K: VerifiedOrd + StableModel, R: SpecRule<K>>(
    dom: Set<K::M>,
) -> int {
    let ks = spec_sorted_keys::<K>(dom);
    choose|idx: int| is_first_bad_key_index::<K, R>(ks, idx)
}

/// Uniqueness of the first failing key index in `spec_sorted_keys(dom)`.
pub proof fn lemma_first_bad_key_index_eq<K: VerifiedOrd + StableModel, R: SpecRule<K>>(
    dom: Set<K::M>,
    idx: int,
)
    requires
        is_first_bad_key_index::<K, R>(spec_sorted_keys::<K>(dom), idx),
    ensures
        spec_first_bad_key_index::<K, R>(dom) == idx,
{
    let ks = spec_sorted_keys::<K>(dom);
    let chosen = spec_first_bad_key_index::<K, R>(dom);
    assert(is_first_bad_key_index::<K, R>(ks, chosen));
    if chosen < idx {
        assert(R::spec_admits(ks[chosen]));
    } else if idx < chosen {
        assert(R::spec_admits(ks[idx]));
    }
}

/// Pure key-refinement rule checking every key in `BTreeMap<K, V>` in ascending
/// sorted order (`ARC-L1-03`, `VS-PRIM-04`).
///
/// Restricted to `R: PureFilter<K>` so key canonicalisation can never collide
/// distinct keys and silently drop entries. Requires zero `Clone` bounds on
/// `K` or `V`.
#[verifier::reject_recursive_types(R)]
pub struct AllKeys<R>(RuleMarker<R>);

impl<K: VerifiedBTreeKey, V: StableModel, R: PureFilter<K>> SpecRule<BTreeMap<K, V>> for AllKeys<
    R,
> {
    type Error = MapError<R::Error, Infallible>;

    open spec fn rule_wf() -> bool {
        R::rule_wf()
    }

    open spec fn is_pure_filter() -> bool {
        true
    }

    open spec fn spec_admits(raw: Map<K::M, V::M>) -> bool {
        forall|k: K::M| #[trigger] raw.contains_key(k) ==> R::spec_admits(k)
    }

    open spec fn spec_canon(raw: Map<K::M, V::M>) -> Map<K::M, V::M> {
        raw
    }

    open spec fn spec_carried(val: Map<K::M, V::M>) -> bool {
        forall|k: K::M| #[trigger] val.contains_key(k) ==> R::spec_admits(k)
    }

    open spec fn spec_error(raw: Map<K::M, V::M>) -> MapError<<R::Error as Model>::M, Infallible> {
        let ks = spec_sorted_keys::<K>(raw.dom());
        let idx = spec_first_bad_key_index::<K, R>(raw.dom());
        MapError::BadKey { index: idx as usize, source: R::spec_error(ks[idx]) }
    }

    proof fn lemma_canon_carried(raw: Map<K::M, V::M>) {
    }

    proof fn lemma_carried_admits(val: Map<K::M, V::M>) {
    }

    proof fn lemma_carried_idempotent(val: Map<K::M, V::M>) {
    }
}

proof fn lemma_all_keys_step_ok<K: VerifiedBTreeKey, V: StableModel, R: PureFilter<K>>(
    orig_map: Map<K, V>,
    old_visited: Seq<K>,
    pre_raw_dom: Set<K>,
    rem_raw: Map<K, V>,
    old_out: Map<K, V>,
    new_out: Map<K, V>,
    k: K,
    v: V,
)
    requires
        R::rule_wf(),
        old_out.dom() == old_visited.to_set(),
        old_visited.to_set().union(pre_raw_dom) == orig_map.dom(),
        old_visited.to_set().disjoint(pre_raw_dom),
        pre_raw_dom.contains(k),
        rem_raw.dom() == pre_raw_dom.remove(k),
        new_out == old_out.insert(k, v),
        orig_map.contains_key(k),
        orig_map[k] == v,
        R::spec_admits(k.model()),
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
            old_out.contains_key(k0) ==> orig_map.contains_key(k0) && R::spec_admits(k0.model())
                && old_out[k0] == orig_map[k0],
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
                new_out.contains_key(k0) ==> orig_map.contains_key(k0) && R::spec_admits(k0.model())
                    && new_out[k0] == orig_map[k0]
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
        && R::spec_admits(k0.model()) && new_out[k0] == orig_map[k0] by {
        if k0 == k {
            assert(new_out[k] == v);
        } else {
            assert(old_visited.to_set().contains(k0));
        }
    }
}

proof fn lemma_all_keys_step_err<K: VerifiedBTreeKey, V: StableModel, R: PureFilter<K>>(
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
        !R::spec_admits(k.model()),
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
            out_map.contains_key(k0) ==> orig@.contains_key(k0) && R::spec_admits(k0.model()),
    ensures
        !<AllKeys<R> as SpecRule<BTreeMap<K, V>>>::spec_admits(orig.model()),
        spec_first_bad_key_index::<K, R>(orig.model().dom()) == idx as int,
        spec_sorted_keys::<K>(orig.model().dom())[idx as int] == k.model(),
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
    assert(orig_model.contains_key(k.model()));
    assert(!<AllKeys<R> as SpecRule<BTreeMap<K, V>>>::spec_admits(orig_model));
    assert forall|j: int| 0 <= j < idx as int implies R::spec_admits(#[trigger] ks[j]) by {
        assert(ks[j] == visited_models[j]);
        assert(visited.to_set().contains(visited[j]));
        assert(out_map.contains_key(visited[j]));
    }
    assert(is_first_bad_key_index::<K, R>(ks, idx as int));
    lemma_first_bad_key_index_eq::<K, R>(orig_model.dom(), idx as int);
}

spec fn all_keys_loop_inv<K: VerifiedBTreeKey, V: StableModel, R: PureFilter<K>>(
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
        out@.contains_key(k0) ==> orig_map.contains_key(k0) && R::spec_admits(k0.model())
            && out@[k0] == orig_map[k0]
}

impl<K: VerifiedBTreeKey, V: StableModel, R: PureFilter<K>> Rule<BTreeMap<K, V>> for AllKeys<R> {
    #[expect(
        clippy::arithmetic_side_effects,
        clippy::too_many_lines,
        reason = "Verus loop invariant proves idx < orig_len <= usize::MAX and embeds inline proof blocks"
    )]
    fn refine(raw: BTreeMap<K, V>) -> (res: Result<
        BTreeMap<K, V>,
        MapError<R::Error, Infallible>,
    >) {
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
                all_keys_loop_inv::<K, V, R>(orig, rem, out, visited, idx, total_len),
            ensures
                out@.dom() == orig@.dom(),
                forall|k0: K| #[trigger]
                    out@.contains_key(k0) ==> orig@.contains_key(k0) && R::spec_admits(k0.model())
                        && out@[k0] == orig@[k0],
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
                        R::lemma_pure_filter(k.model());
                    }

                    match R::refine(k) {
                        Ok(k_ok) => {
                            let ghost old_out = out@;
                            let _replaced: Option<V> = out.insert(k_ok, v);
                            proof {
                                assert(k_ok == k);
                                lemma_all_keys_step_ok::<K, V, R>(
                                    orig@,
                                    visited,
                                    pre_rem.dom(),
                                    rem@,
                                    old_out,
                                    out@,
                                    k,
                                    v,
                                );
                                visited = visited.push(k);
                            }
                            idx += 1;
                        },
                        Err(err) => {
                            proof {
                                lemma_all_keys_step_err::<K, V, R>(
                                    orig,
                                    visited,
                                    rem@,
                                    out@,
                                    k,
                                    idx,
                                );
                            }
                            return Err(MapError::BadKey { index: idx, source: err });
                        },
                    }
                },
            }
        }

        proof {
            assert(out@ =~= orig@);
            lemma_btree_map_ext_eq::<K, V>(out, orig);
            lemma_btree_map_model_properties::<K, V>(orig);
            assert forall|mk: K::M| #[trigger] orig.model().contains_key(mk) implies R::spec_admits(
                mk,
            ) by {
                let ok = choose|ok: K| ok.model() == mk && #[trigger] orig@.contains_key(ok);
                assert(out@.contains_key(ok));
            }
        }
        Ok(out)
    }
}

impl<K: VerifiedBTreeKey, V: StableModel, R: PureFilter<K>> PureSealed<BTreeMap<K, V>> for AllKeys<
    R,
> {

}

impl<K: VerifiedBTreeKey, V: StableModel, R: PureFilter<K>> PureFilter<BTreeMap<K, V>> for AllKeys<
    R,
> {
    proof fn lemma_pure_filter(x: Map<K::M, V::M>) {
    }
}

// ─── AllValues<R: Rule<V>> ──────────────────────────────────────────────────
/// Predicate: `idx` is the exact 0-based first index in `ks` whose value in
/// `raw` fails `R::spec_admits`.
pub open spec fn is_first_bad_value_index<K: Model, V: StableModel, R: SpecRule<V>>(
    raw: Map<K::M, V::M>,
    ks: Seq<K::M>,
    idx: int,
) -> bool {
    &&& 0 <= idx < ks.len()
    &&& !R::spec_admits(raw[ks[idx]])
    &&& forall|j: int| 0 <= j < idx ==> R::spec_admits(raw[#[trigger] ks[j]])
}

/// Exact 0-based first failing value index in ascending `K::spec_lt` order.
pub open spec fn spec_first_bad_value_index<K: VerifiedOrd, V: StableModel, R: SpecRule<V>>(
    raw: Map<K::M, V::M>,
) -> int {
    let ks = spec_sorted_keys::<K>(raw.dom());
    choose|idx: int| is_first_bad_value_index::<K, V, R>(raw, ks, idx)
}

/// Uniqueness of the first failing value index in `spec_sorted_keys(raw.dom())`.
pub proof fn lemma_first_bad_value_index_eq<K: VerifiedOrd, V: StableModel, R: SpecRule<V>>(
    raw: Map<K::M, V::M>,
    idx: int,
)
    requires
        is_first_bad_value_index::<K, V, R>(raw, spec_sorted_keys::<K>(raw.dom()), idx),
    ensures
        spec_first_bad_value_index::<K, V, R>(raw) == idx,
{
    let ks = spec_sorted_keys::<K>(raw.dom());
    let chosen = spec_first_bad_value_index::<K, V, R>(raw);
    assert(is_first_bad_value_index::<K, V, R>(raw, ks, chosen));
    if chosen < idx {
        assert(R::spec_admits(raw[ks[chosen]]));
    } else if idx < chosen {
        assert(R::spec_admits(raw[ks[idx]]));
    }
}

/// Pointwise value canonicalisation over `Map<K::M, V::M>` preserving exact
/// key set `raw.dom()`.
pub open spec fn spec_map_values_canon<K: Model, V: StableModel, R: SpecRule<V>>(
    raw: Map<K::M, V::M>,
) -> Map<K::M, V::M> {
    Map::new(raw.dom(), |k: K::M| R::spec_canon(raw[k]))
}

/// Value-refinement and pointwise value-canonicalisation rule over
/// `BTreeMap<K, V>` (`ARC-L1-03`, `VS-PRIM-04`).
///
/// Consumes entries in ascending `K` order via
/// `trusted_std::btree_map_pop_first` without requiring `K: Clone` or
/// `V: Clone`, preserving the exact key set, canonicalising each value via
/// `R::refine`, and reporting the exact 0-based ascending sorted-key index of
/// the first failing value. Implements [`PureFilter`] whenever
/// `R: PureFilter<V>`.
#[verifier::reject_recursive_types(R)]
pub struct AllValues<R>(RuleMarker<R>);

impl<K: VerifiedBTreeKey, V: StableModel, R: SpecRule<V>> SpecRule<BTreeMap<K, V>> for AllValues<
    R,
> {
    type Error = MapError<Infallible, R::Error>;

    open spec fn rule_wf() -> bool {
        R::rule_wf()
    }

    open spec fn is_pure_filter() -> bool {
        R::is_pure_filter()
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

    open spec fn spec_error(raw: Map<K::M, V::M>) -> MapError<Infallible, <R::Error as Model>::M> {
        let ks = spec_sorted_keys::<K>(raw.dom());
        let idx = spec_first_bad_value_index::<K, V, R>(raw);
        MapError::BadValue { index: idx as usize, source: R::spec_error(raw[ks[idx]]) }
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
        R::is_pure_filter() ==> canon_v == orig_map[k],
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
            ) && (R::is_pure_filter() ==> old_out[k0] == orig_map[k0]),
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
                ) && (R::is_pure_filter() ==> new_out[k0] == orig_map[k0])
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
    ) && R::spec_carried(new_out[k0].model()) && (R::is_pure_filter() ==> new_out[k0]
        == orig_map[k0]) by {
        if k0 == k {
            assert(new_out[k] == canon_v);
        } else {
            assert(old_visited.to_set().contains(k0));
        }
    }
}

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
        !<AllValues<R> as SpecRule<BTreeMap<K, V>>>::spec_admits(orig.model()),
        spec_first_bad_value_index::<K, V, R>(orig.model()) == idx as int,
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
    assert(!<AllValues<R> as SpecRule<BTreeMap<K, V>>>::spec_admits(orig_model));
    assert forall|j: int| 0 <= j < idx as int implies R::spec_admits(
        orig_model[#[trigger] ks[j]],
    ) by {
        assert(ks[j] == visited_models[j]);
        assert(visited.to_set().contains(visited[j]));
        assert(out_map.contains_key(visited[j]));
        assert(orig_model[visited[j].model()] == orig_map[visited[j]].model());
    }
    assert(is_first_bad_value_index::<K, V, R>(orig_model, ks, idx as int));
    lemma_first_bad_value_index_eq::<K, V, R>(orig_model, idx as int);
}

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
            ) && (R::is_pure_filter() ==> out@[k0] == orig@[k0]),
    ensures
        <AllValues<R> as SpecRule<BTreeMap<K, V>>>::spec_admits(orig.model()),
        out.model() == <AllValues<R> as SpecRule<BTreeMap<K, V>>>::spec_canon(orig.model()),
        <AllValues<R> as SpecRule<BTreeMap<K, V>>>::spec_carried(out.model()),
        R::is_pure_filter() ==> out == orig,
{
    K::lemma_ord_matches_verified_ord();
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
    assert(<AllValues<R> as SpecRule<BTreeMap<K, V>>>::spec_admits(orig_model));
    assert(out.model() =~= <AllValues<R> as SpecRule<BTreeMap<K, V>>>::spec_canon(orig_model));
    assert(<AllValues<R> as SpecRule<BTreeMap<K, V>>>::spec_carried(out.model()));
    if R::is_pure_filter() {
        assert(out@ =~= orig@);
        lemma_btree_map_ext_eq::<K, V>(out, orig);
    }
}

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
        ) && (R::is_pure_filter() ==> out@[k0] == orig_map[k0])
}

impl<K: VerifiedBTreeKey, V: StableModel, R: Rule<V>> Rule<BTreeMap<K, V>> for AllValues<R> {
    #[expect(
        clippy::arithmetic_side_effects,
        reason = "Verus loop invariant proves idx < orig_len <= usize::MAX before incrementing"
    )]
    fn refine(raw: BTreeMap<K, V>) -> (res: Result<
        BTreeMap<K, V>,
        MapError<Infallible, R::Error>,
    >) {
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
                    ) && (R::is_pure_filter() ==> out@[k0] == orig@[k0]),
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
                            return Err(MapError::BadValue { index: idx, source: err });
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

impl<K: VerifiedBTreeKey, V: StableModel, R: PureFilter<V>> PureSealed<
    BTreeMap<K, V>,
> for AllValues<R> {

}

impl<K: VerifiedBTreeKey, V: StableModel, R: PureFilter<V>> PureFilter<
    BTreeMap<K, V>,
> for AllValues<R> {
    proof fn lemma_pure_filter(x: Map<K::M, V::M>) {
        assert forall|k: K::M| #[trigger] x.contains_key(k) implies {
            &&& R::is_pure_filter()
            &&& (R::spec_admits(x[k]) ==> R::spec_canon(x[k]) == x[k])
            &&& (R::spec_carried(x[k]) <==> R::spec_admits(x[k]))
        } by {
            R::lemma_pure_filter(x[k]);
        }
        if !x.is_empty() {
            let k = x.dom().choose();
            R::lemma_pure_filter(x[k]);
        } else {
            let dummy: V::M = arbitrary();
            R::lemma_pure_filter(dummy);
        }
        if <AllValues<R> as SpecRule<BTreeMap<K, V>>>::spec_admits(x) {
            assert(spec_map_values_canon::<K, V, R>(x) =~= x);
        }
    }
}

// ─── AllMap<TUPLE>: ergonomic heterogeneous map composition (`ARC-L1-05`) ───
/// Ergonomic heterogeneous map composition lifting [`LenEntries`], [`AllKeys`],
/// and [`AllValues`] into a single unified [`MapError<EK, EV>`] with zero lift
/// boilerplate (`ARC-L1-05`, `VS-API-01`).
///
/// Supports:
/// - `AllMap<(LenEntries<MIN, MAX>, AllKeys<KR>, AllValues<VR>)>`
/// - `AllMap<(LenEntries<MIN, MAX>, AllKeys<KR>)>`
/// - `AllMap<(LenEntries<MIN, MAX>, AllValues<VR>)>`
/// - `AllMap<(AllKeys<KR>, AllValues<VR>)>`
///
/// Works for both pure AND canonicalising value rules `VR` because
/// [`AllValues<VR>`] preserves the exact key set (`dom()`), leaving both
/// [`LenEntries`] and [`AllKeys`] invariant and preserving whole-pipeline
/// idempotence (`VS-CORE-01`).
#[verifier::reject_recursive_types(TUPLE)]
pub struct AllMap<TUPLE>(RuleMarker<TUPLE>);

// 1. AllMap<(LenEntries<MIN, MAX>, AllKeys<KR>, AllValues<VR>)>
impl<
    const MIN: usize,
    const MAX: usize,
    K: VerifiedBTreeKey,
    V: StableModel,
    KR: PureFilter<K>,
    VR: SpecRule<V>,
> SpecRule<BTreeMap<K, V>> for AllMap<(LenEntries<MIN, MAX>, AllKeys<KR>, AllValues<VR>)> {
    type Error = MapError<KR::Error, VR::Error>;

    open spec fn rule_wf() -> bool {
        <LenEntries<MIN, MAX> as SpecRule<BTreeMap<K, V>>>::rule_wf() && <AllKeys<KR> as SpecRule<
            BTreeMap<K, V>,
        >>::rule_wf() && <AllValues<VR> as SpecRule<BTreeMap<K, V>>>::rule_wf()
    }

    open spec fn is_pure_filter() -> bool {
        VR::is_pure_filter()
    }

    open spec fn spec_admits(raw: Map<K::M, V::M>) -> bool {
        <LenEntries<MIN, MAX> as SpecRule<BTreeMap<K, V>>>::spec_admits(raw) && <AllKeys<
            KR,
        > as SpecRule<BTreeMap<K, V>>>::spec_admits(raw) && <AllValues<VR> as SpecRule<
            BTreeMap<K, V>,
        >>::spec_admits(raw)
    }

    open spec fn spec_canon(raw: Map<K::M, V::M>) -> Map<K::M, V::M> {
        <AllValues<VR> as SpecRule<BTreeMap<K, V>>>::spec_canon(raw)
    }

    open spec fn spec_carried(val: Map<K::M, V::M>) -> bool {
        <LenEntries<MIN, MAX> as SpecRule<BTreeMap<K, V>>>::spec_carried(val) && <AllKeys<
            KR,
        > as SpecRule<BTreeMap<K, V>>>::spec_carried(val) && <AllValues<VR> as SpecRule<
            BTreeMap<K, V>,
        >>::spec_carried(val)
    }

    open spec fn spec_error(raw: Map<K::M, V::M>) -> MapError<
        <KR::Error as Model>::M,
        <VR::Error as Model>::M,
    > {
        if !<LenEntries<MIN, MAX> as SpecRule<BTreeMap<K, V>>>::spec_admits(raw) {
            <MapLenLift as ErrorLift<MapError, MapError<KR::Error, VR::Error>>>::spec_lift(
                <LenEntries<MIN, MAX> as SpecRule<BTreeMap<K, V>>>::spec_error(raw),
            )
        } else if !<AllKeys<KR> as SpecRule<BTreeMap<K, V>>>::spec_admits(raw) {
            <MapKeyLift as ErrorLift<
                MapError<KR::Error, Infallible>,
                MapError<KR::Error, VR::Error>,
            >>::spec_lift(<AllKeys<KR> as SpecRule<BTreeMap<K, V>>>::spec_error(raw))
        } else {
            <MapValLift as ErrorLift<
                MapError<Infallible, VR::Error>,
                MapError<KR::Error, VR::Error>,
            >>::spec_lift(<AllValues<VR> as SpecRule<BTreeMap<K, V>>>::spec_error(raw))
        }
    }

    proof fn lemma_canon_carried(raw: Map<K::M, V::M>) {
        let out = <AllValues<VR> as SpecRule<BTreeMap<K, V>>>::spec_canon(raw);
        assert(out.dom() =~= raw.dom());
        <AllValues<VR> as SpecRule<BTreeMap<K, V>>>::lemma_canon_carried(raw);
    }

    proof fn lemma_carried_admits(val: Map<K::M, V::M>) {
        <AllValues<VR> as SpecRule<BTreeMap<K, V>>>::lemma_carried_admits(val);
    }

    proof fn lemma_carried_idempotent(val: Map<K::M, V::M>) {
        <AllValues<VR> as SpecRule<BTreeMap<K, V>>>::lemma_carried_idempotent(val);
    }
}

impl<
    const MIN: usize,
    const MAX: usize,
    K: VerifiedBTreeKey,
    V: StableModel,
    KR: PureFilter<K>,
    VR: Rule<V>,
> Rule<BTreeMap<K, V>> for AllMap<(LenEntries<MIN, MAX>, AllKeys<KR>, AllValues<VR>)> {
    #[inline]
    fn refine(raw: BTreeMap<K, V>) -> (res: Result<
        BTreeMap<K, V>,
        MapError<KR::Error, VR::Error>,
    >) {
        let mid1 = match <LenEntries<MIN, MAX> as Rule<BTreeMap<K, V>>>::refine(raw) {
            Ok(ok) => ok,
            Err(err) => return Err(MapLenLift::lift(err)),
        };
        let mid2 = match <AllKeys<KR> as Rule<BTreeMap<K, V>>>::refine(mid1) {
            Ok(ok) => ok,
            Err(err) => return Err(MapKeyLift::lift(err)),
        };
        match <AllValues<VR> as Rule<BTreeMap<K, V>>>::refine(mid2) {
            Ok(out) => {
                proof {
                    assert(out.model().dom() =~= mid2.model().dom());
                }
                Ok(out)
            },
            Err(err) => Err(MapValLift::lift(err)),
        }
    }
}

impl<const MIN: usize, const MAX: usize, KR, VR> AllMap<
    (LenEntries<MIN, MAX>, AllKeys<KR>, AllValues<VR>),
> {
    /// Continue a verified 3-stage [`AllMap`] pipeline from an already refined
    /// [`LenEntries`] carrier without re-checking cardinality (`ARC-L1-05`,
    /// `ARC-L4-01`).
    ///
    /// # Errors
    ///
    /// Returns [`MapError::BadKey`] if any key fails `KR`, or
    /// [`MapError::BadValue`] if any value fails `VR`.
    #[expect(
        clippy::type_complexity,
        reason = "Refined<BTreeMap<K, V>, Self> paired with MapError<KR::Error, VR::Error> is the canonical rule result type"
    )]
    #[inline]
    pub fn refine_after_len<K: VerifiedBTreeKey, V: StableModel>(
        left: Refined<BTreeMap<K, V>, LenEntries<MIN, MAX>>,
    ) -> (res: Result<Refined<BTreeMap<K, V>, Self>, MapError<KR::Error, VR::Error>>) where
        KR: PureFilter<K>,
        VR: Rule<V>,

        requires
            <Self as SpecRule<BTreeMap<K, V>>>::rule_wf(),
        ensures
            match res {
                Ok(v) => <Self as SpecRule<BTreeMap<K, V>>>::spec_carried(v.model()),
                Err(_) => true,
            },
    {
        let raw = left.into_inner();
        let mid = match <AllKeys<KR> as Rule<BTreeMap<K, V>>>::refine(raw) {
            Ok(ok) => ok,
            Err(err) => return Err(MapKeyLift::lift(err)),
        };
        match <AllValues<VR> as Rule<BTreeMap<K, V>>>::refine(mid) {
            Ok(out) => {
                proof {
                    assert(out.model().dom() =~= mid.model().dom());
                }
                Ok(Refined::<BTreeMap<K, V>, Self>::from_proven(out))
            },
            Err(err) => Err(MapValLift::lift(err)),
        }
    }
}

impl<
    const MIN: usize,
    const MAX: usize,
    K: VerifiedBTreeKey,
    V: StableModel,
    KR: PureFilter<K>,
    VR: PureFilter<V>,
> PureSealed<BTreeMap<K, V>> for AllMap<(LenEntries<MIN, MAX>, AllKeys<KR>, AllValues<VR>)> {

}

impl<
    const MIN: usize,
    const MAX: usize,
    K: VerifiedBTreeKey,
    V: StableModel,
    KR: PureFilter<K>,
    VR: PureFilter<V>,
> PureFilter<BTreeMap<K, V>> for AllMap<(LenEntries<MIN, MAX>, AllKeys<KR>, AllValues<VR>)> {
    proof fn lemma_pure_filter(x: Map<K::M, V::M>) {
        <AllValues<VR> as PureFilter<BTreeMap<K, V>>>::lemma_pure_filter(x);
    }
}

// 2. AllMap<(LenEntries<MIN, MAX>, AllKeys<KR>)>
impl<
    const MIN: usize,
    const MAX: usize,
    K: VerifiedBTreeKey,
    V: StableModel,
    KR: PureFilter<K>,
> SpecRule<BTreeMap<K, V>> for AllMap<(LenEntries<MIN, MAX>, AllKeys<KR>)> {
    type Error = MapError<KR::Error, Infallible>;

    open spec fn rule_wf() -> bool {
        <LenEntries<MIN, MAX> as SpecRule<BTreeMap<K, V>>>::rule_wf() && <AllKeys<KR> as SpecRule<
            BTreeMap<K, V>,
        >>::rule_wf()
    }

    open spec fn is_pure_filter() -> bool {
        true
    }

    open spec fn spec_admits(raw: Map<K::M, V::M>) -> bool {
        <LenEntries<MIN, MAX> as SpecRule<BTreeMap<K, V>>>::spec_admits(raw) && <AllKeys<
            KR,
        > as SpecRule<BTreeMap<K, V>>>::spec_admits(raw)
    }

    open spec fn spec_canon(raw: Map<K::M, V::M>) -> Map<K::M, V::M> {
        raw
    }

    open spec fn spec_carried(val: Map<K::M, V::M>) -> bool {
        <LenEntries<MIN, MAX> as SpecRule<BTreeMap<K, V>>>::spec_carried(val) && <AllKeys<
            KR,
        > as SpecRule<BTreeMap<K, V>>>::spec_carried(val)
    }

    open spec fn spec_error(raw: Map<K::M, V::M>) -> MapError<<KR::Error as Model>::M, Infallible> {
        if !<LenEntries<MIN, MAX> as SpecRule<BTreeMap<K, V>>>::spec_admits(raw) {
            <MapLenLift as ErrorLift<MapError, MapError<KR::Error, Infallible>>>::spec_lift(
                <LenEntries<MIN, MAX> as SpecRule<BTreeMap<K, V>>>::spec_error(raw),
            )
        } else {
            <MapKeyLift as ErrorLift<
                MapError<KR::Error, Infallible>,
                MapError<KR::Error, Infallible>,
            >>::spec_lift(<AllKeys<KR> as SpecRule<BTreeMap<K, V>>>::spec_error(raw))
        }
    }

    proof fn lemma_canon_carried(raw: Map<K::M, V::M>) {
    }

    proof fn lemma_carried_admits(val: Map<K::M, V::M>) {
    }

    proof fn lemma_carried_idempotent(val: Map<K::M, V::M>) {
    }
}

impl<
    const MIN: usize,
    const MAX: usize,
    K: VerifiedBTreeKey,
    V: StableModel,
    KR: PureFilter<K>,
> Rule<BTreeMap<K, V>> for AllMap<(LenEntries<MIN, MAX>, AllKeys<KR>)> {
    #[inline]
    fn refine(raw: BTreeMap<K, V>) -> (res: Result<
        BTreeMap<K, V>,
        MapError<KR::Error, Infallible>,
    >) {
        let mid = match <LenEntries<MIN, MAX> as Rule<BTreeMap<K, V>>>::refine(raw) {
            Ok(ok) => ok,
            Err(err) => return Err(MapLenLift::lift(err)),
        };
        match <AllKeys<KR> as Rule<BTreeMap<K, V>>>::refine(mid) {
            Ok(out) => Ok(out),
            Err(err) => Err(MapKeyLift::lift(err)),
        }
    }
}

impl<const MIN: usize, const MAX: usize, KR> AllMap<(LenEntries<MIN, MAX>, AllKeys<KR>)> {
    /// Continue a verified 2-stage [`AllMap`] `(LenEntries, AllKeys)` pipeline
    /// from an already refined [`LenEntries`] carrier (`ARC-L1-05`, `ARC-L4-01`).
    ///
    /// # Errors
    ///
    /// Returns [`MapError::BadKey`] if any key fails `KR`.
    #[expect(
        clippy::type_complexity,
        reason = "Refined<BTreeMap<K, V>, Self> paired with MapError<KR::Error, Infallible> is the canonical rule result type"
    )]
    #[inline]
    pub fn refine_after_len<K: VerifiedBTreeKey, V: StableModel>(
        left: Refined<BTreeMap<K, V>, LenEntries<MIN, MAX>>,
    ) -> (res: Result<Refined<BTreeMap<K, V>, Self>, MapError<KR::Error, Infallible>>) where
        KR: PureFilter<K>,

        requires
            <Self as SpecRule<BTreeMap<K, V>>>::rule_wf(),
        ensures
            match res {
                Ok(v) => <Self as SpecRule<BTreeMap<K, V>>>::spec_carried(v.model()),
                Err(_) => true,
            },
    {
        let raw = left.into_inner();
        match <AllKeys<KR> as Rule<BTreeMap<K, V>>>::refine(raw) {
            Ok(out) => Ok(Refined::<BTreeMap<K, V>, Self>::from_proven(out)),
            Err(err) => Err(MapKeyLift::lift(err)),
        }
    }
}

impl<
    const MIN: usize,
    const MAX: usize,
    K: VerifiedBTreeKey,
    V: StableModel,
    KR: PureFilter<K>,
> PureSealed<BTreeMap<K, V>> for AllMap<(LenEntries<MIN, MAX>, AllKeys<KR>)> {

}

impl<
    const MIN: usize,
    const MAX: usize,
    K: VerifiedBTreeKey,
    V: StableModel,
    KR: PureFilter<K>,
> PureFilter<BTreeMap<K, V>> for AllMap<(LenEntries<MIN, MAX>, AllKeys<KR>)> {
    proof fn lemma_pure_filter(x: Map<K::M, V::M>) {
    }
}

// 3. AllMap<(LenEntries<MIN, MAX>, AllValues<VR>)>
impl<
    const MIN: usize,
    const MAX: usize,
    K: VerifiedBTreeKey,
    V: StableModel,
    VR: SpecRule<V>,
> SpecRule<BTreeMap<K, V>> for AllMap<(LenEntries<MIN, MAX>, AllValues<VR>)> {
    type Error = MapError<Infallible, VR::Error>;

    open spec fn rule_wf() -> bool {
        <LenEntries<MIN, MAX> as SpecRule<BTreeMap<K, V>>>::rule_wf() && <AllValues<VR> as SpecRule<
            BTreeMap<K, V>,
        >>::rule_wf()
    }

    open spec fn is_pure_filter() -> bool {
        VR::is_pure_filter()
    }

    open spec fn spec_admits(raw: Map<K::M, V::M>) -> bool {
        <LenEntries<MIN, MAX> as SpecRule<BTreeMap<K, V>>>::spec_admits(raw) && <AllValues<
            VR,
        > as SpecRule<BTreeMap<K, V>>>::spec_admits(raw)
    }

    open spec fn spec_canon(raw: Map<K::M, V::M>) -> Map<K::M, V::M> {
        <AllValues<VR> as SpecRule<BTreeMap<K, V>>>::spec_canon(raw)
    }

    open spec fn spec_carried(val: Map<K::M, V::M>) -> bool {
        <LenEntries<MIN, MAX> as SpecRule<BTreeMap<K, V>>>::spec_carried(val) && <AllValues<
            VR,
        > as SpecRule<BTreeMap<K, V>>>::spec_carried(val)
    }

    open spec fn spec_error(raw: Map<K::M, V::M>) -> MapError<Infallible, <VR::Error as Model>::M> {
        if !<LenEntries<MIN, MAX> as SpecRule<BTreeMap<K, V>>>::spec_admits(raw) {
            <MapLenLift as ErrorLift<MapError, MapError<Infallible, VR::Error>>>::spec_lift(
                <LenEntries<MIN, MAX> as SpecRule<BTreeMap<K, V>>>::spec_error(raw),
            )
        } else {
            <MapValLift as ErrorLift<
                MapError<Infallible, VR::Error>,
                MapError<Infallible, VR::Error>,
            >>::spec_lift(<AllValues<VR> as SpecRule<BTreeMap<K, V>>>::spec_error(raw))
        }
    }

    proof fn lemma_canon_carried(raw: Map<K::M, V::M>) {
        let out = <AllValues<VR> as SpecRule<BTreeMap<K, V>>>::spec_canon(raw);
        assert(out.dom() =~= raw.dom());
        <AllValues<VR> as SpecRule<BTreeMap<K, V>>>::lemma_canon_carried(raw);
    }

    proof fn lemma_carried_admits(val: Map<K::M, V::M>) {
        <AllValues<VR> as SpecRule<BTreeMap<K, V>>>::lemma_carried_admits(val);
    }

    proof fn lemma_carried_idempotent(val: Map<K::M, V::M>) {
        <AllValues<VR> as SpecRule<BTreeMap<K, V>>>::lemma_carried_idempotent(val);
    }
}

impl<const MIN: usize, const MAX: usize, K: VerifiedBTreeKey, V: StableModel, VR: Rule<V>> Rule<
    BTreeMap<K, V>,
> for AllMap<(LenEntries<MIN, MAX>, AllValues<VR>)> {
    #[inline]
    fn refine(raw: BTreeMap<K, V>) -> (res: Result<
        BTreeMap<K, V>,
        MapError<Infallible, VR::Error>,
    >) {
        let mid = match <LenEntries<MIN, MAX> as Rule<BTreeMap<K, V>>>::refine(raw) {
            Ok(ok) => ok,
            Err(err) => return Err(MapLenLift::lift(err)),
        };
        match <AllValues<VR> as Rule<BTreeMap<K, V>>>::refine(mid) {
            Ok(out) => {
                proof {
                    assert(out.model().dom() =~= mid.model().dom());
                }
                Ok(out)
            },
            Err(err) => Err(MapValLift::lift(err)),
        }
    }
}

impl<const MIN: usize, const MAX: usize, VR> AllMap<(LenEntries<MIN, MAX>, AllValues<VR>)> {
    /// Continue a verified 2-stage [`AllMap`] `(LenEntries, AllValues)`
    /// pipeline from an already refined [`LenEntries`] carrier (`ARC-L1-05`,
    /// `ARC-L4-01`).
    ///
    /// # Errors
    ///
    /// Returns [`MapError::BadValue`] if any value fails `VR`.
    #[expect(
        clippy::type_complexity,
        reason = "Refined<BTreeMap<K, V>, Self> paired with MapError<Infallible, VR::Error> is the canonical rule result type"
    )]
    #[inline]
    pub fn refine_after_len<K: VerifiedBTreeKey, V: StableModel>(
        left: Refined<BTreeMap<K, V>, LenEntries<MIN, MAX>>,
    ) -> (res: Result<Refined<BTreeMap<K, V>, Self>, MapError<Infallible, VR::Error>>) where
        VR: Rule<V>,

        requires
            <Self as SpecRule<BTreeMap<K, V>>>::rule_wf(),
        ensures
            match res {
                Ok(v) => <Self as SpecRule<BTreeMap<K, V>>>::spec_carried(v.model()),
                Err(_) => true,
            },
    {
        let raw = left.into_inner();
        match <AllValues<VR> as Rule<BTreeMap<K, V>>>::refine(raw) {
            Ok(out) => {
                proof {
                    assert(out.model().dom() =~= raw.model().dom());
                }
                Ok(Refined::<BTreeMap<K, V>, Self>::from_proven(out))
            },
            Err(err) => Err(MapValLift::lift(err)),
        }
    }
}

impl<
    const MIN: usize,
    const MAX: usize,
    K: VerifiedBTreeKey,
    V: StableModel,
    VR: PureFilter<V>,
> PureSealed<BTreeMap<K, V>> for AllMap<(LenEntries<MIN, MAX>, AllValues<VR>)> {

}

impl<
    const MIN: usize,
    const MAX: usize,
    K: VerifiedBTreeKey,
    V: StableModel,
    VR: PureFilter<V>,
> PureFilter<BTreeMap<K, V>> for AllMap<(LenEntries<MIN, MAX>, AllValues<VR>)> {
    proof fn lemma_pure_filter(x: Map<K::M, V::M>) {
        <AllValues<VR> as PureFilter<BTreeMap<K, V>>>::lemma_pure_filter(x);
    }
}

// 4. AllMap<(AllKeys<KR>, AllValues<VR>)>
impl<K: VerifiedBTreeKey, V: StableModel, KR: PureFilter<K>, VR: SpecRule<V>> SpecRule<
    BTreeMap<K, V>,
> for AllMap<(AllKeys<KR>, AllValues<VR>)> {
    type Error = MapError<KR::Error, VR::Error>;

    open spec fn rule_wf() -> bool {
        <AllKeys<KR> as SpecRule<BTreeMap<K, V>>>::rule_wf() && <AllValues<VR> as SpecRule<
            BTreeMap<K, V>,
        >>::rule_wf()
    }

    open spec fn is_pure_filter() -> bool {
        VR::is_pure_filter()
    }

    open spec fn spec_admits(raw: Map<K::M, V::M>) -> bool {
        <AllKeys<KR> as SpecRule<BTreeMap<K, V>>>::spec_admits(raw) && <AllValues<VR> as SpecRule<
            BTreeMap<K, V>,
        >>::spec_admits(raw)
    }

    open spec fn spec_canon(raw: Map<K::M, V::M>) -> Map<K::M, V::M> {
        <AllValues<VR> as SpecRule<BTreeMap<K, V>>>::spec_canon(raw)
    }

    open spec fn spec_carried(val: Map<K::M, V::M>) -> bool {
        <AllKeys<KR> as SpecRule<BTreeMap<K, V>>>::spec_carried(val) && <AllValues<VR> as SpecRule<
            BTreeMap<K, V>,
        >>::spec_carried(val)
    }

    open spec fn spec_error(raw: Map<K::M, V::M>) -> MapError<
        <KR::Error as Model>::M,
        <VR::Error as Model>::M,
    > {
        if !<AllKeys<KR> as SpecRule<BTreeMap<K, V>>>::spec_admits(raw) {
            <MapKeyLift as ErrorLift<
                MapError<KR::Error, Infallible>,
                MapError<KR::Error, VR::Error>,
            >>::spec_lift(<AllKeys<KR> as SpecRule<BTreeMap<K, V>>>::spec_error(raw))
        } else {
            <MapValLift as ErrorLift<
                MapError<Infallible, VR::Error>,
                MapError<KR::Error, VR::Error>,
            >>::spec_lift(<AllValues<VR> as SpecRule<BTreeMap<K, V>>>::spec_error(raw))
        }
    }

    proof fn lemma_canon_carried(raw: Map<K::M, V::M>) {
        let out = <AllValues<VR> as SpecRule<BTreeMap<K, V>>>::spec_canon(raw);
        assert(out.dom() =~= raw.dom());
        <AllValues<VR> as SpecRule<BTreeMap<K, V>>>::lemma_canon_carried(raw);
    }

    proof fn lemma_carried_admits(val: Map<K::M, V::M>) {
        <AllValues<VR> as SpecRule<BTreeMap<K, V>>>::lemma_carried_admits(val);
    }

    proof fn lemma_carried_idempotent(val: Map<K::M, V::M>) {
        <AllValues<VR> as SpecRule<BTreeMap<K, V>>>::lemma_carried_idempotent(val);
    }
}

impl<K: VerifiedBTreeKey, V: StableModel, KR: PureFilter<K>, VR: Rule<V>> Rule<
    BTreeMap<K, V>,
> for AllMap<(AllKeys<KR>, AllValues<VR>)> {
    #[inline]
    fn refine(raw: BTreeMap<K, V>) -> (res: Result<
        BTreeMap<K, V>,
        MapError<KR::Error, VR::Error>,
    >) {
        let mid = match <AllKeys<KR> as Rule<BTreeMap<K, V>>>::refine(raw) {
            Ok(ok) => ok,
            Err(err) => return Err(MapKeyLift::lift(err)),
        };
        match <AllValues<VR> as Rule<BTreeMap<K, V>>>::refine(mid) {
            Ok(out) => {
                proof {
                    assert(out.model().dom() =~= mid.model().dom());
                }
                Ok(out)
            },
            Err(err) => Err(MapValLift::lift(err)),
        }
    }
}

impl<K: VerifiedBTreeKey, V: StableModel, KR: PureFilter<K>, VR: PureFilter<V>> PureSealed<
    BTreeMap<K, V>,
> for AllMap<(AllKeys<KR>, AllValues<VR>)> {

}

impl<K: VerifiedBTreeKey, V: StableModel, KR: PureFilter<K>, VR: PureFilter<V>> PureFilter<
    BTreeMap<K, V>,
> for AllMap<(AllKeys<KR>, AllValues<VR>)> {
    proof fn lemma_pure_filter(x: Map<K::M, V::M>) {
        <AllValues<VR> as PureFilter<BTreeMap<K, V>>>::lemma_pure_filter(x);
    }
}

} // verus!
impl<EK: Display, EV: Display> Display for MapError<EK, EV> {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        match self {
            Self::LenOutOfRange { actual } => write!(f, "map length {actual} out of range"),
            Self::BadKey { index, source } => {
                write!(f, "invalid map key at index {index}: {source}")
            }
            Self::BadValue { index, source } => {
                write!(f, "invalid map value at index {index}: {source}")
            }
        }
    }
}

impl<EK: Error + 'static, EV: Error + 'static> Error for MapError<EK, EV> {
    #[expect(
        clippy::rest_pattern_accessible_field,
        reason = "Error::source inspects only the nested source error field"
    )]
    fn source(&self) -> Option<&(dyn Error + 'static)> {
        match self {
            Self::LenOutOfRange { .. } => None,
            Self::BadKey { source, .. } => Some(source),
            Self::BadValue { source, .. } => Some(source),
        }
    }
}
