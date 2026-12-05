//! Layer 2 self-hosted [`TotalMap`] and [`TotalMapError`] over verified
//! [`ClosedSet`] keys (`ARC-L2-03`, `ARC-MIG-01`, `VS-SELF-03`, `VS-PRIM-06`,
//! `VS-CORE-05`, `VS-VERUS-04`).
//!
//! [`TotalMap<K, V>`] stores exactly one `V` per member of `K` in
//! [`ClosedSet::members`] declaration order, enforcing the cardinality
//! invariant `self.values@.len() == K::spec_members().len()` via Verus's
//! `#[verifier::type_invariant]` and private storage:
//!
//! - [`TotalMap::get`] and [`core::ops::Index`] perform `O(1)` lookup via
//!   [`ClosedSet::index_of`], statically proved panic-free under a verified
//!   [`ClosedSet`] contract.
//! - [`TotalMap::try_get`] defends specifically against a faulty hand-written
//!   [`ClosedSet::index_of`] implementation by scanning [`ClosedSet::members`]
//!   directly and bounds-checking against `self.values` (requiring
//!   deterministic, non-panicking [`ClosedSet::members`] preserving stable
//!   key-to-slot order across construction and lookup, plus faithful,
//!   non-panicking [`PartialEq`] on `K`).
//! - [`TotalMap::try_new`] validates entries in a single bounded pass
//!   (`O(|K|)` storage, rejecting duplicates immediately — even on infinite
//!   iterators — and reporting the first missing key in declaration order).
//! - [`TotalMap::from_fn`], [`TotalMap::map`], and [`TotalMap::zip`] preserve
//!   totality without revalidation.
//! - [`PartialOrd`] and [`TotalMap::pointwise_cmp`] implement the pointwise
//!   product partial order (no [`Ord`] impl exists because the product order
//!   is partial when `|K| >= 2`); [`VerifiedOrd`] provides a separate total
//!   lexicographical order in declaration order.

use crate::kernel::laws::unwrap_proved_some;
use crate::kernel::traits::{Model, StableModel, VerifiedClone, VerifiedEq, VerifiedOrd};
use crate::primitive::closed_set_core::ClosedSet;
use crate::trusted_std::RuleMarker;
use alloc::vec::Vec;
use core::cmp::Ordering;
use core::fmt::{self, Debug, Display, Formatter};
use core::iter::{FusedIterator, Zip};
use core::ops::Index;
use core::slice;
#[cfg(verus_only)]
use vstd::laws_eq::obeys_concrete_eq;
use vstd::prelude::*;
#[cfg(verus_only)]
use vstd::std_specs::cmp::{PartialEqSpec, PartialEqSpecImpl, PartialOrdSpec, PartialOrdSpecImpl};
#[cfg(verus_only)]
use vstd::std_specs::core::IndexSpecImpl;
#[cfg(verus_only)]
use vstd::std_specs::iter::IteratorSpec;

verus! {

/// Structured construction error returned by [`TotalMap::try_new`] (`VS-CORE-05`,
/// `VS-PRIM-06`, `ARC-L2-03`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[verifier::allow(autoderive_clone_without_spec)]
pub enum TotalMapError<K> {
    /// A member of the closed key set had no value.
    MissingKey {
        /// The first absent key in [`ClosedSet::members`] declaration order.
        key: K,
    },
    /// A member of the closed key set appeared more than once.
    DuplicateKey {
        /// The first duplicated key encountered in input order.
        key: K,
    },
}

impl<K: Copy> Model for TotalMapError<K> {
    type M = Self;

    open spec fn model(&self) -> Self {
        *self
    }
}

impl<K: Copy> StableModel for TotalMapError<K> {

}

/// Specification predicate: `key` appears among `entries`.
pub open spec fn spec_has_key<K, V>(entries: Seq<(K, V)>, key: K) -> bool {
    exists|j: int| 0 <= j < entries.len() && (#[trigger] entries[j]).0 == key
}

/// Specification predicate: no key appears twice in `entries`.
pub open spec fn spec_no_dup_keys<K, V>(entries: Seq<(K, V)>) -> bool {
    forall|a: int, b: int|
        0 <= a < b < entries.len() ==> (#[trigger] entries[a]).0 != (#[trigger] entries[b]).0
}

/// Specification predicate: `entries` contains every member of `K` at least once.
pub open spec fn spec_covers_all_keys<K: ClosedSet, V>(entries: Seq<(K, V)>) -> bool {
    forall|i: int|
        0 <= i < K::spec_members().len() ==> spec_has_key(
            entries,
            (#[trigger] K::spec_members()[i]).1,
        )
}

/// Specification predicate: `dup_idx` is the first index in `entries` whose
/// key already appeared at an earlier index `a < dup_idx`.
pub open spec fn spec_is_first_dup_index<K, V>(entries: Seq<(K, V)>, dup_idx: int) -> bool {
    0 <= dup_idx < entries.len() && spec_no_dup_keys(entries.subrange(0, dup_idx)) && exists|a: int|

        0 <= a < dup_idx && (#[trigger] entries[a]).0 == entries[dup_idx].0
}

/// Count of `Some` slots in a `Seq<Option<V>>`.
spec fn spec_count_some<V>(s: Seq<Option<V>>) -> nat
    decreases s.len(),
{
    if s.len() == 0 {
        0
    } else {
        spec_count_some(s.drop_last()) + if s.last() is Some {
            1nat
        } else {
            0nat
        }
    }
}

proof fn lemma_count_some_all_none<V>(s: Seq<Option<V>>)
    requires
        forall|i: int| 0 <= i < s.len() ==> (#[trigger] s[i]) is None,
    ensures
        spec_count_some(s) == 0,
    decreases s.len(),
{
    if s.len() > 0 {
        let init = s.drop_last();
        assert forall|i: int| 0 <= i < init.len() implies (#[trigger] init[i]) is None by {
            assert(init[i] == s[i]);
        }
        lemma_count_some_all_none(init);
        assert(s.last() == s[s.len() - 1]);
    }
}

proof fn lemma_count_some_le_len<V>(s: Seq<Option<V>>)
    ensures
        spec_count_some(s) <= s.len(),
    decreases s.len(),
{
    if s.len() > 0 {
        lemma_count_some_le_len(s.drop_last());
    }
}

proof fn lemma_count_some_lt_when_none<V>(s: Seq<Option<V>>, idx: int)
    requires
        0 <= idx < s.len(),
        s[idx] is None,
    ensures
        spec_count_some(s) < s.len(),
    decreases s.len(),
{
    if idx == s.len() - 1 {
        assert(s.last() == s[idx]);
        lemma_count_some_le_len(s.drop_last());
    } else {
        let init = s.drop_last();
        assert(init[idx] == s[idx]);
        lemma_count_some_lt_when_none(init, idx);
    }
}

proof fn lemma_count_some_update_none_to_some<V>(s: Seq<Option<V>>, idx: int, val: V)
    requires
        0 <= idx < s.len(),
        s[idx] is None,
    ensures
        spec_count_some(s.update(idx, Some(val))) == spec_count_some(s) + 1,
    decreases s.len(),
{
    let s2 = s.update(idx, Some(val));
    if idx == s.len() - 1 {
        assert(s2.drop_last() =~= s.drop_last());
        assert(s.last() == s[idx]);
        assert(s2.last() == Some(val));
    } else {
        let init = s.drop_last();
        assert(init[idx] == s[idx]);
        assert(s2.drop_last() =~= init.update(idx, Some(val)));
        assert(s2.last() == s.last());
        lemma_count_some_update_none_to_some(init, idx, val);
    }
}

/// Mathematical combination step for the pointwise product partial order.
pub open spec fn spec_combine_ordering(combined: Ordering, next: Option<Ordering>) -> Option<
    Ordering,
> {
    match next {
        None => None,
        Some(Ordering::Equal) => Some(combined),
        Some(Ordering::Less) => match combined {
            Ordering::Greater => None,
            Ordering::Less | Ordering::Equal => Some(Ordering::Less),
        },
        Some(Ordering::Greater) => match combined {
            Ordering::Less => None,
            Ordering::Greater | Ordering::Equal => Some(Ordering::Greater),
        },
    }
}

/// Strict pointwise product partial order on equal-length model sequences:
/// every coordinate satisfies `a[i] <= b[i]` and at least one satisfies
/// `a[i] < b[i]`.
pub open spec fn spec_pointwise_lt<V: VerifiedOrd>(a: Seq<V::M>, b: Seq<V::M>) -> bool {
    a.len() == b.len() && (forall|i: int|
        #![auto]
        0 <= i < a.len() ==> a[i] == b[i] || V::spec_lt(a[i], b[i])) && (exists|i: int|
        #![auto]
        0 <= i < a.len() && V::spec_lt(a[i], b[i]))
}

/// Prefix fold of `spec_combine_ordering` over two `PartialOrd` value slices.
#[cfg(verus_only)]
pub open spec fn spec_partial_cmp_prefix<V: PartialOrd>(a: Seq<V>, b: Seq<V>, len: int) -> Option<
    Ordering,
>
    decreases len,
{
    if len <= 0 {
        Some(Ordering::Equal)
    } else {
        match spec_partial_cmp_prefix(a, b, len - 1) {
            None => None,
            Some(prev) => spec_combine_ordering(prev, a[len - 1].partial_cmp_spec(&b[len - 1])),
        }
    }
}

/// Combine an accumulated product ordering with the next coordinate's
/// comparison outcome.
#[inline]
const fn combine_ordering(combined: Ordering, next: Option<Ordering>) -> (res: Option<Ordering>)
    ensures
        res == spec_combine_ordering(combined, next),
{
    match next {
        None => None,
        Some(Ordering::Equal) => Some(combined),
        Some(Ordering::Less) => match combined {
            Ordering::Greater => None,
            Ordering::Less | Ordering::Equal => Some(Ordering::Less),
        },
        Some(Ordering::Greater) => match combined {
            Ordering::Less => None,
            Ordering::Greater | Ordering::Equal => Some(Ordering::Greater),
        },
    }
}

/// Self-hosted total map storing exactly one `V` for every member of a
/// [`ClosedSet`] `K` in [`ClosedSet::members`] declaration order (`ARC-L2-03`,
/// `VS-SELF-03`, `VS-PRIM-06`).
///
/// External callers cannot bypass totality via struct literals:
///
/// ```compile_fail
/// use vs_core::{ClosedSet, TotalMap};
///
/// #[derive(Debug, Clone, Copy, PartialEq, Eq)]
/// enum Bit {
///     Zero,
///     One,
/// }
///
/// impl ClosedSet for Bit {
///     fn members() -> &'static [(&'static str, Self)] {
///         &[("zero", Self::Zero), ("one", Self::One)]
///     }
///
///     fn index_of(self) -> usize {
///         match self {
///             Self::Zero => 0,
///             Self::One => 1,
///         }
///     }
///
///     fn as_str(self) -> &'static str {
///         match self {
///             Self::Zero => "zero",
///             Self::One => "one",
///         }
///     }
/// }
///
/// let _bypass: TotalMap<Bit, u8> = TotalMap {
///     values: Vec::new(),
///     key: core::marker::PhantomData,
/// };
/// ```
#[verifier::reject_recursive_types(K)]
#[repr(transparent)]
pub struct TotalMap<K: ClosedSet, V> {
    values: Vec<V>,
    key: RuleMarker<K>,
}

impl<K: ClosedSet, V: Model> Model for TotalMap<K, V> {
    type M = Seq<V::M>;

    closed spec fn model(&self) -> Seq<V::M> {
        self.values.model()
    }
}

impl<K: ClosedSet, V: StableModel> StableModel for TotalMap<K, V> {

}

impl<K: ClosedSet, V: VerifiedClone> VerifiedClone for TotalMap<K, V> {
    #[inline]
    fn verified_clone(&self) -> (out: Self) {
        proof {
            use_type_invariant(self);
        }
        let cloned = self.values.verified_clone();
        proof {
            assert(self.values.model().len() == self.values@.len());
            assert(cloned.model().len() == cloned@.len());
        }
        Self::from_proven_values(cloned)
    }
}

impl<K: ClosedSet, V: VerifiedEq> VerifiedEq for TotalMap<K, V> {
    #[inline]
    fn verified_eq(&self, other: &Self) -> (eq: bool) {
        self.values.verified_eq(&other.values)
    }
}

/// Verified total lexicographical ordering in [`ClosedSet::members`]
/// declaration order.
///
/// Distinct from [`PartialOrd`], which implements the pointwise product
/// partial order (incomparable maps return `None` in `PartialOrd`, whereas
/// `VerifiedOrd` provides a strict total order suitable for sorting and
/// deterministic canonicalisation).
impl<K: ClosedSet, V: VerifiedOrd> VerifiedOrd for TotalMap<K, V> {
    open spec fn spec_lt(a: Seq<V::M>, b: Seq<V::M>) -> bool {
        <Vec<V> as VerifiedOrd>::spec_lt(a, b)
    }

    proof fn lemma_ord_irreflexive(a: Seq<V::M>) {
        <Vec<V> as VerifiedOrd>::lemma_ord_irreflexive(a);
    }

    proof fn lemma_ord_transitive(a: Seq<V::M>, b: Seq<V::M>, c: Seq<V::M>) {
        <Vec<V> as VerifiedOrd>::lemma_ord_transitive(a, b, c);
    }

    proof fn lemma_ord_total(a: Seq<V::M>, b: Seq<V::M>) {
        <Vec<V> as VerifiedOrd>::lemma_ord_total(a, b);
    }

    #[inline]
    fn verified_cmp(&self, other: &Self) -> (ord: Ordering) {
        self.values.verified_cmp(&other.values)
    }
}

impl<K: ClosedSet, V> TotalMap<K, V> {
    /// Type invariant enforcing exact key-set cardinality (`ARC-L2-03`).
    #[verifier::type_invariant]
    closed spec fn wf(self) -> bool {
        self.values@.len() == K::spec_members().len()
    }

    /// Ghost sequence of stored values in [`ClosedSet::members`] declaration order.
    pub closed spec fn spec_values(self) -> Seq<V> {
        self.values@
    }

    /// Ghost total lookup returning the exact stored value for `key`.
    pub open spec fn spec_get(self, key: K) -> V {
        self.spec_values()[K::spec_index(key)]
    }

    /// Ghost total lookup projecting the stored value for `key` through [`Model`].
    pub open spec fn spec_lookup(self, key: K) -> V::M where V: Model {
        self.model()[K::spec_index(key)]
    }

    /// Relate `self.model()` directly to `self.spec_values()` elementwise.
    pub proof fn lemma_model_spec(self) where V: Model
        ensures
            self.model().len() == self.spec_values().len(),
            forall|i: int|
                0 <= i < self.spec_values().len() ==> (#[trigger] self.model()[i])
                    == self.spec_values()[i].model(),
    {
    }

    /// Expose the carried exact-cardinality and non-emptiness invariants in
    /// Verus proof mode.
    pub proof fn lemma_wf(tracked &self)
        ensures
            self.spec_values().len() == K::spec_members().len(),
            self.spec_values().len() > 0,
    {
        use_type_invariant(self);
        K::lemma_table_wf();
    }

    /// Single internal proof-carrying constructor enforcing `TotalMap::wf`.
    #[inline]
    const fn from_proven_values(values: Vec<V>) -> (out: Self)
        requires
            values@.len() == K::spec_members().len(),
        ensures
            out.spec_values() == values@,
    {
        Self { values, key: RuleMarker::new() }
    }

    /// Drain validated `slots` in declaration order into a verified `TotalMap`,
    /// reporting the first `None` slot as [`TotalMapError::MissingKey`].
    #[expect(
        clippy::too_many_lines,
        clippy::arithmetic_side_effects,
        reason = "Verus loop invariants account for line count and prove `idx < len <= usize::MAX`"
    )]
    #[cfg_attr(
        not(verus_only),
        expect(
            clippy::semicolon_if_nothing_returned,
            reason = "trailing Verus proof block erases in ordinary cargo"
        )
    )]
    fn drain_slots(
        slots: Vec<Option<V>>,
        members: &'static [(&'static str, K)],
        Ghost(consumed): Ghost<Seq<(K, V)>>,
    ) -> (res: Result<Self, TotalMapError<K>>)
        requires
            members@.len() == K::spec_members().len(),
            slots@.len() == members@.len(),
            forall|i: int|
                #![trigger members@[i]]
                #![trigger K::spec_members()[i]]
                0 <= i < members@.len() ==> members@[i].0@ == K::spec_members()[i].0
                    && members@[i].1 == K::spec_members()[i].1,
            spec_no_dup_keys(consumed),
            forall|j: int|
                0 <= j < consumed.len() ==> 0 <= K::spec_index((#[trigger] consumed[j]).0)
                    < slots@.len() && slots@[K::spec_index(consumed[j].0)] == Some(consumed[j].1),
            forall|s: int|
                0 <= s < slots@.len() ==> match #[trigger] slots@[s] {
                    Some(v) => exists|j: int|
                        0 <= j < consumed.len() && (#[trigger] consumed[j]).0
                            == K::spec_members()[s].1 && consumed[j].1 == v,
                    None => forall|j: int|
                        0 <= j < consumed.len() ==> (#[trigger] consumed[j]).0
                            != K::spec_members()[s].1,
                },
        ensures
            match res {
                Ok(map) => {
                    &&& map.spec_values().len() == K::spec_members().len()
                    &&& spec_covers_all_keys::<K, V>(consumed)
                    &&& forall|j: int|
                        0 <= j < consumed.len() ==> map.spec_get((#[trigger] consumed[j]).0)
                            == consumed[j].1
                },
                Err(TotalMapError::MissingKey { key }) => {
                    &&& !spec_has_key(consumed, key)
                    &&& forall|m: int|
                        0 <= m < K::spec_index(key) ==> spec_has_key(
                            consumed,
                            (#[trigger] K::spec_members()[m]).1,
                        )
                },
                Err(TotalMapError::DuplicateKey { .. }) => false,
            },
    {
        let len = members.len();
        let ghost slots_final = slots@;
        let mut values: Vec<V> = Vec::with_capacity(len);
        let mut slot_iter = slots.into_iter();
        let mut idx: usize = 0;

        loop
            invariant
                0 <= idx <= len,
                len == members@.len(),
                members@.len() == K::spec_members().len(),
                slots_final.len() == len,
                slot_iter.obeys_prophetic_iter_laws(),
                slot_iter.remaining() == slots_final.subrange(idx as int, len as int),
                values@.len() == idx as int,
                forall|i: int|
                    #![trigger members@[i]]
                    #![trigger K::spec_members()[i]]
                    0 <= i < members@.len() ==> members@[i].0@ == K::spec_members()[i].0
                        && members@[i].1 == K::spec_members()[i].1,
                forall|j: int| 0 <= j < idx ==> slots_final[j] == Some(#[trigger] values@[j]),
                forall|s: int|
                    0 <= s < len ==> match #[trigger] slots_final[s] {
                        Some(v) => exists|j: int|
                            0 <= j < consumed.len() && (#[trigger] consumed[j]).0
                                == K::spec_members()[s].1 && consumed[j].1 == v,
                        None => forall|j: int|
                            0 <= j < consumed.len() ==> (#[trigger] consumed[j]).0
                                != K::spec_members()[s].1,
                    },
                forall|j: int|
                    0 <= j < consumed.len() ==> 0 <= K::spec_index((#[trigger] consumed[j]).0) < len
                        && slots_final[K::spec_index(consumed[j].0)] == Some(consumed[j].1),
            decreases len - idx,
        {
            if let Some(slot) = slot_iter.next() {
                if let Some(v) = slot {
                    proof {
                        assert(slots_final[idx as int] == Some(v));
                    }
                    values.push(v);
                    idx += 1;
                    proof {
                        assert(slot_iter.remaining() =~= slots_final.subrange(
                            idx as int,
                            len as int,
                        ));
                    }
                } else {
                    #[expect(
                        clippy::indexing_slicing,
                        reason = "non-empty remaining subrange proves `idx < len == members.len()`"
                    )]
                    let missing = members[idx].1;
                    proof {
                        assert(slots_final[idx as int] is None);
                        assert(missing == K::spec_members()[idx as int].1);
                        K::lemma_table_wf();
                        K::lemma_bijection(missing);
                        let mi = K::spec_index(missing);
                        if mi != idx as int {
                            if mi < idx as int {
                                assert(K::spec_members()[mi].1 != K::spec_members()[idx as int].1);
                            } else {
                                assert(K::spec_members()[idx as int].1 != K::spec_members()[mi].1);
                            }
                            assert(false);
                        }
                        assert(mi == idx as int);
                        assert(!spec_has_key(consumed, missing));
                        assert forall|m: int| 0 <= m < K::spec_index(missing) implies spec_has_key(
                            consumed,
                            (#[trigger] K::spec_members()[m]).1,
                        ) by {
                            assert(slots_final[m] == Some(values@[m]));
                            let j = choose|j: int|
                                0 <= j < consumed.len() && (#[trigger] consumed[j]).0
                                    == K::spec_members()[m].1;
                            assert(consumed[j].0 == K::spec_members()[m].1);
                        }
                    }
                    return Err(TotalMapError::MissingKey { key: missing });
                }
            } else {
                proof {
                    assert(slot_iter.remaining().len() == 0);
                    assert(idx == len);
                    assert(values@.len() == K::spec_members().len());
                    assert forall|i: int| 0 <= i < K::spec_members().len() implies spec_has_key(
                        consumed,
                        (#[trigger] K::spec_members()[i]).1,
                    ) by {
                        assert(slots_final[i] == Some(values@[i]));
                        let j = choose|j: int|
                            0 <= j < consumed.len() && (#[trigger] consumed[j]).0
                                == K::spec_members()[i].1;
                        assert(consumed[j].0 == K::spec_members()[i].1);
                    }
                    assert forall|j: int| 0 <= j < consumed.len() implies values@[K::spec_index(
                        (#[trigger] consumed[j]).0,
                    )] == consumed[j].1 by {
                        let kj = consumed[j].0;
                        K::lemma_bijection(kj);
                        let si = K::spec_index(kj);
                        assert(slots_final[si] == Some(consumed[j].1));
                        assert(slots_final[si] == Some(values@[si]));
                    }
                }
                return Ok(Self::from_proven_values(values));
            }
        }
    }

    /// Construct a total map from `(K, V)` entries in a single bounded pass
    /// (`ARC-L2-03`, `VS-PRIM-06`).
    ///
    /// Input order does not matter; stored values are normalized into
    /// [`ClosedSet::members`] declaration order. At most `K::members().len()`
    /// slots are buffered, so duplicate-heavy (or even infinite) iterators
    /// terminate in at most `K::members().len() + 1` steps.
    ///
    /// # Errors
    ///
    /// - Returns [`TotalMapError::DuplicateKey`] immediately upon encountering
    ///   the first repeated key in input order.
    /// - Returns [`TotalMapError::MissingKey`] for the first absent member in
    ///   [`ClosedSet::members`] declaration order when the iterator finishes
    ///   without duplicates.
    #[expect(
        clippy::too_many_lines,
        clippy::indexing_slicing,
        reason = "Verus loop invariants account for line count and prove `idx < slots.len()`"
    )]
    #[cfg_attr(
        not(verus_only),
        expect(
            clippy::semicolon_if_nothing_returned,
            clippy::unreachable,
            reason = "Verus proof blocks and Ghost(...) erase via unreachable!() in ordinary cargo"
        )
    )]
    pub fn try_new<I: IntoIterator<Item = (K, V)>>(entries: I) -> (res: Result<
        Self,
        TotalMapError<K>,
    >)
        ensures
            match res {
                Ok(map) => map.spec_values().len() == K::spec_members().len(),
                Err(_) => true,
            },
            exists|it: I::IntoIter| #[trigger]
                call_ensures(I::into_iter, (entries,), it) && (it.obeys_prophetic_iter_laws() ==> ({
                    let seq = it.remaining();
                    match res {
                        Ok(map) => {
                            &&& spec_no_dup_keys(seq)
                            &&& spec_covers_all_keys::<K, V>(seq)
                            &&& forall|j: int|
                                0 <= j < seq.len() ==> map.spec_get((#[trigger] seq[j]).0)
                                    == seq[j].1
                        },
                        Err(TotalMapError::DuplicateKey { key }) => exists|dup_idx: int| #[trigger]
                            spec_is_first_dup_index(seq, dup_idx) && seq[dup_idx].0 == key,
                        Err(TotalMapError::MissingKey { key }) => {
                            &&& spec_no_dup_keys(seq)
                            &&& !spec_has_key(seq, key)
                            &&& forall|m: int|
                                0 <= m < K::spec_index(key) ==> spec_has_key(
                                    seq,
                                    (#[trigger] K::spec_members()[m]).1,
                                )
                        },
                    }
                })),
    {
        proof {
            K::lemma_table_wf();
        }
        let members = K::members();
        let len = members.len();
        let mut slots: Vec<Option<V>> = Vec::with_capacity(len);
        let mut init_idx: usize = 0;
        while init_idx < len
            invariant
                0 <= init_idx <= len,
                len == members@.len(),
                slots@.len() == init_idx as int,
                forall|s: int| 0 <= s < slots@.len() ==> (#[trigger] slots@[s]) is None,
            decreases len - init_idx,
        {
            slots.push(None);
            #[expect(
                clippy::arithmetic_side_effects,
                reason = "loop guard `init_idx < len` proves no overflow"
            )]
            {
                init_idx += 1;
            }
        }

        proof {
            lemma_count_some_all_none(slots@);
        }

        let mut iter = entries.into_iter();
        let ghost init_iter = iter;
        let ghost init_rem = init_iter.remaining();
        let ghost mut consumed: Seq<(K, V)> = Seq::empty();
        let ghost mut filled: nat = 0;

        loop
            invariant
                call_ensures(I::into_iter, (entries,), init_iter),
                init_rem == init_iter.remaining(),
                len == members@.len(),
                members@.len() == K::spec_members().len(),
                forall|i: int|
                    #![trigger members@[i]]
                    #![trigger K::spec_members()[i]]
                    0 <= i < members@.len() ==> members@[i].0@ == K::spec_members()[i].0
                        && members@[i].1 == K::spec_members()[i].1,
                slots@.len() == len,
                filled <= len,
                spec_count_some(slots@) == filled,
                filled as int == consumed.len(),
                spec_no_dup_keys(consumed),
                init_iter.obeys_prophetic_iter_laws() ==> (iter.obeys_prophetic_iter_laws()
                    && consumed + iter.remaining() == init_rem),
                forall|j: int|
                    0 <= j < consumed.len() ==> 0 <= K::spec_index((#[trigger] consumed[j]).0) < len
                        && slots@[K::spec_index(consumed[j].0)] == Some(consumed[j].1),
                forall|s: int|
                    0 <= s < len ==> match #[trigger] slots@[s] {
                        Some(v) => exists|j: int|
                            0 <= j < consumed.len() && (#[trigger] consumed[j]).0
                                == K::spec_members()[s].1 && consumed[j].1 == v,
                        None => forall|j: int|
                            0 <= j < consumed.len() ==> (#[trigger] consumed[j]).0
                                != K::spec_members()[s].1,
                    },
            decreases (len as int) + 1 - (filled as int),
        {
            if let Some((key, value)) = iter.next() {
                let idx = key.index_of();
                proof {
                    K::lemma_bijection(key);
                }
                if slots[idx].is_some() {
                    proof {
                        let s = idx as int;
                        assert(K::spec_members()[s].1 == key);
                        let prev_j = choose|j: int|
                            0 <= j < consumed.len() && (#[trigger] consumed[j]).0
                                == K::spec_members()[s].1;
                        if init_iter.obeys_prophetic_iter_laws() {
                            let dup_idx = consumed.len() as int;
                            assert(init_rem.subrange(0, dup_idx) =~= consumed);
                            assert(init_rem[dup_idx] == (key, value));
                            assert(init_rem[prev_j].0 == key);
                            assert(spec_is_first_dup_index(init_rem, dup_idx));
                        }
                    }
                    return Err(TotalMapError::DuplicateKey { key });
                }
                proof {
                    lemma_count_some_lt_when_none(slots@, idx as int);
                    lemma_count_some_update_none_to_some(slots@, idx as int, value);
                }
                slots[idx] = Some(value);
                proof {
                    filled = filled + 1;
                    let old_consumed = consumed;
                    consumed = old_consumed.push((key, value));
                    K::lemma_bijection(key);
                    assert(spec_no_dup_keys(consumed)) by {
                        assert forall|a: int, b: int| 0 <= a < b < consumed.len() implies (
                        #[trigger] consumed[a]).0 != (#[trigger] consumed[b]).0 by {
                            if b < old_consumed.len() {
                                assert(consumed[a] == old_consumed[a]);
                                assert(consumed[b] == old_consumed[b]);
                            } else {
                                assert(consumed[a] == old_consumed[a]);
                                assert(consumed[b] == (key, value));
                                assert(old_consumed[a].0 != K::spec_members()[idx as int].1);
                            }
                        }
                    }
                    if init_iter.obeys_prophetic_iter_laws() {
                        assert(consumed + iter.remaining() =~= init_rem);
                    }
                    assert forall|j: int| 0 <= j < consumed.len() implies 0 <= K::spec_index(
                        (#[trigger] consumed[j]).0,
                    ) < len && slots@[K::spec_index(consumed[j].0)] == Some(consumed[j].1) by {
                        if j < old_consumed.len() {
                            let kj = old_consumed[j].0;
                            K::lemma_bijection(kj);
                            assert(kj != key);
                            assert(K::spec_index(kj) != idx as int);
                        } else {
                            assert(consumed[j] == (key, value));
                        }
                    }
                    assert forall|s: int| 0 <= s < len implies match #[trigger] slots@[s] {
                        Some(v) => exists|j: int|
                            0 <= j < consumed.len() && (#[trigger] consumed[j]).0
                                == K::spec_members()[s].1 && consumed[j].1 == v,
                        None => forall|j: int|
                            0 <= j < consumed.len() ==> (#[trigger] consumed[j]).0
                                != K::spec_members()[s].1,
                    } by {
                        if s == idx as int {
                            let last_j = old_consumed.len() as int;
                            assert(consumed[last_j] == (key, value));
                            assert(K::spec_members()[s].1 == key);
                        } else {
                            match slots@[s] {
                                Some(v) => {
                                    let prev_j = choose|j: int|
                                        0 <= j < old_consumed.len() && (
                                        #[trigger] old_consumed[j]).0 == K::spec_members()[s].1
                                            && old_consumed[j].1 == v;
                                    assert(consumed[prev_j] == old_consumed[prev_j]);
                                },
                                None => {
                                    assert forall|j: int| 0 <= j < consumed.len() implies (
                                    #[trigger] consumed[j]).0 != K::spec_members()[s].1 by {
                                        if j < old_consumed.len() {
                                            assert(consumed[j] == old_consumed[j]);
                                        } else {
                                            assert(consumed[j] == (key, value));
                                            K::lemma_table_wf();
                                            if s < idx as int {
                                                assert(K::spec_members()[s].1
                                                    != K::spec_members()[idx as int].1);
                                            } else {
                                                assert(K::spec_members()[idx as int].1
                                                    != K::spec_members()[s].1);
                                            }
                                        }
                                    }
                                },
                            }
                        }
                    }
                }
            } else {
                proof {
                    if init_iter.obeys_prophetic_iter_laws() {
                        assert(iter.remaining().len() == 0);
                        assert(consumed =~= init_rem);
                    }
                }
                return Self::drain_slots(slots, members, Ghost(consumed));
            }
        }
    }

    /// Construct a total map by evaluating `value_for` once for each key in
    /// [`ClosedSet::members`] declaration order (`ARC-L2-03`, `VS-PRIM-06`).
    ///
    /// Does not invoke [`ClosedSet::index_of`].
    #[must_use]
    pub fn from_fn<F: Fn(K) -> V>(value_for: F) -> (out: Self)
        requires
            forall|k: K| value_for.requires((k,)),
        ensures
            out.spec_values().len() == K::spec_members().len(),
            forall|i: int|
                0 <= i < K::spec_members().len() ==> value_for.ensures(
                    (K::spec_members()[i].1,),
                    #[trigger] out.spec_values()[i],
                ),
    {
        let members = K::members();
        let len = members.len();
        let mut values: Vec<V> = Vec::with_capacity(len);
        let mut idx: usize = 0;

        while idx < len
            invariant
                0 <= idx <= len,
                len == members@.len(),
                members@.len() == K::spec_members().len(),
                forall|i: int|
                    #![trigger members@[i]]
                    #![trigger K::spec_members()[i]]
                    0 <= i < members@.len() ==> members@[i].0@ == K::spec_members()[i].0
                        && members@[i].1 == K::spec_members()[i].1,
                forall|k: K| value_for.requires((k,)),
                values@.len() == idx as int,
                forall|i: int|
                    0 <= i < idx ==> value_for.ensures(
                        (K::spec_members()[i].1,),
                        #[trigger] values@[i],
                    ),
            decreases len - idx,
        {
            #[expect(
                clippy::indexing_slicing,
                reason = "loop guard `idx < len` proves `idx < members.len()`"
            )]
            let key = members[idx].1;
            let val = value_for(key);
            values.push(val);
            #[expect(
                clippy::arithmetic_side_effects,
                reason = "loop guard `idx < len` proves no overflow"
            )]
            {
                idx += 1;
            }
        }
        Self::from_proven_values(values)
    }

    /// Number of entries in this total map (always equal to
    /// `K::members().len() > 0`).
    #[expect(
        clippy::len_without_is_empty,
        reason = "ClosedSet is proved non-empty so TotalMap is never empty"
    )]
    #[inline]
    #[must_use]
    pub const fn len(&self) -> (n: usize)
        ensures
            n as int == self.spec_values().len(),
            n as int == K::spec_members().len(),
            n > 0,
    {
        proof {
            use_type_invariant(self);
            K::lemma_table_wf();
        }
        self.values.len()
    }

    /// Borrow all stored values in [`ClosedSet::members`] declaration order.
    #[inline]
    #[must_use]
    pub const fn values(&self) -> (ret: &[V])
        ensures
            ret@ == self.spec_values(),
            ret@.len() == K::spec_members().len(),
    {
        proof {
            use_type_invariant(self);
        }
        self.values.as_slice()
    }

    /// Consume the map and return its stored values in [`ClosedSet::members`]
    /// declaration order.
    #[inline]
    #[must_use]
    pub fn into_values(self) -> (out: Vec<V>)
        ensures
            out@ == self.spec_values(),
            out@.len() == K::spec_members().len(),
    {
        proof {
            use_type_invariant(&self);
        }
        self.values
    }

    /// `O(1)` verified total lookup using [`ClosedSet::index_of`] (`ARC-L2-03`,
    /// `VS-SELF-03`, `VS-PRIM-06`).
    ///
    /// Statically proved panic-free for every Verus-verified [`ClosedSet`]
    /// (including `closed_set!` enums). For unverified hand-written
    /// [`ClosedSet`] implementations whose [`ClosedSet::index_of`] may be
    /// faulty, prefer [`Self::try_get`].
    #[inline]
    #[must_use]
    pub fn get(&self, key: K) -> (ret: &V)
        ensures
            *ret == self.spec_get(key),
    {
        proof {
            use_type_invariant(self);
            K::lemma_bijection(key);
        }
        let idx = key.index_of();
        #[expect(
            clippy::indexing_slicing,
            reason = "Verus proves `idx < K::spec_members().len() == self.values.len()`"
        )]
        &self.values[idx]
    }

    /// Checked lookup defending specifically against a faulty hand-written
    /// [`ClosedSet::index_of`] callback (`ARC-L2-03`, `VS-SELF-03`,
    /// `VS-PRIM-06`).
    ///
    /// Locates `key` directly by scanning [`ClosedSet::members`] and
    /// bounds-checking the resulting slot against `self.values` without ever
    /// calling [`ClosedSet::index_of`].
    ///
    /// # Remaining Obligations
    ///
    /// Correctness for unverified hand-written [`ClosedSet`] implementations
    /// still relies on deterministic, non-panicking [`ClosedSet::members`]
    /// preserving the same key-to-slot order across construction, wire
    /// ingress, and lookup, plus faithful, non-panicking [`PartialEq`] on `K`.
    /// Under Verus with concrete equality (`obeys_concrete_eq::<K>()`), this
    /// method is proved to always return `Some(self.get(key))`.
    #[must_use]
    pub fn try_get(&self, key: K) -> (ret: Option<&V>)
        ensures
            obeys_concrete_eq::<K>() ==> match ret {
                Some(v) => *v == self.spec_get(key),
                None => false,
            },
            match ret {
                Some(v) => exists|i: int|
                    0 <= i < self.spec_values().len() && *v == (#[trigger] self.spec_values()[i]),
                None => true,
            },
    {
        proof {
            use_type_invariant(self);
            K::lemma_table_wf();
            K::lemma_bijection(key);
        }
        let members = K::members();
        let len = members.len();
        let mut idx: usize = 0;

        while idx < len
            invariant
                0 <= idx <= len,
                len == members@.len(),
                members@.len() == K::spec_members().len(),
                self.values@.len() == K::spec_members().len(),
                forall|i: int|
                    #![trigger members@[i]]
                    #![trigger K::spec_members()[i]]
                    0 <= i < members@.len() ==> members@[i].0@ == K::spec_members()[i].0
                        && members@[i].1 == K::spec_members()[i].1,
                obeys_concrete_eq::<K>() ==> forall|j: int|
                    0 <= j < idx ==> (#[trigger] K::spec_members()[j]).1 != key,
            decreases len - idx,
        {
            #[expect(
                clippy::indexing_slicing,
                reason = "loop guard `idx < len` proves `idx < members.len()`"
            )]
            let candidate = members[idx].1;
            if candidate == key {
                proof {
                    if obeys_concrete_eq::<K>() {
                        reveal(obeys_concrete_eq);
                        assert(candidate == key);
                        K::lemma_table_wf();
                        K::lemma_bijection(key);
                        let ki = K::spec_index(key);
                        if ki != idx as int {
                            if ki < idx as int {
                                assert(K::spec_members()[ki].1 != K::spec_members()[idx as int].1);
                            } else {
                                assert(K::spec_members()[idx as int].1 != K::spec_members()[ki].1);
                            }
                            assert(false);
                        }
                        assert(ki == idx as int);
                    }
                }
                let found = self.values.as_slice().get(idx);
                proof {
                    assert(idx < self.values@.len());
                    assert(found is Some);
                    let v = found->0;
                    assert(*v == self.spec_values()[idx as int]);
                }
                return found;
            }
            proof {
                if obeys_concrete_eq::<K>() {
                    reveal(obeys_concrete_eq);
                    assert(K::spec_members()[idx as int].1 != key);
                }
            }
            #[expect(
                clippy::arithmetic_side_effects,
                reason = "loop guard `idx < len` proves no overflow"
            )]
            {
                idx += 1;
            }
        }

        proof {
            if obeys_concrete_eq::<K>() {
                K::lemma_bijection(key);
                let ki = K::spec_index(key);
                assert(K::spec_members()[ki].1 == key);
                assert(K::spec_members()[ki].1 != key);
                assert(false);
            }
        }
        None
    }

    /// Transform every value in [`ClosedSet::members`] declaration order while
    /// preserving the exact total key set without revalidation (`ARC-L2-03`,
    /// `VS-PRIM-06`).
    #[expect(
        clippy::arithmetic_side_effects,
        reason = "non-empty remaining subrange proves `idx < len <= usize::MAX`"
    )]
    #[cfg_attr(
        not(verus_only),
        expect(
            clippy::semicolon_if_nothing_returned,
            reason = "trailing Verus proof block erases in ordinary cargo"
        )
    )]
    #[must_use]
    pub fn map<U, F: Fn(K, V) -> U>(self, f: F) -> (out: TotalMap<K, U>)
        requires
            forall|k: K, v: V| f.requires((k, v)),
        ensures
            out.spec_values().len() == K::spec_members().len(),
            forall|i: int|
                0 <= i < K::spec_members().len() ==> f.ensures(
                    (K::spec_members()[i].1, self.spec_values()[i]),
                    #[trigger] out.spec_values()[i],
                ),
    {
        proof {
            use_type_invariant(&self);
        }
        let members = K::members();
        let len = members.len();
        let ghost orig_vals = self.values@;
        let mut out_values: Vec<U> = Vec::with_capacity(len);
        let mut iter = self.values.into_iter();
        let mut idx: usize = 0;

        loop
            invariant
                0 <= idx <= len,
                len == members@.len(),
                members@.len() == K::spec_members().len(),
                orig_vals == self.spec_values(),
                orig_vals.len() == len,
                iter.obeys_prophetic_iter_laws(),
                iter.remaining() == orig_vals.subrange(idx as int, len as int),
                forall|i: int|
                    #![trigger members@[i]]
                    #![trigger K::spec_members()[i]]
                    0 <= i < members@.len() ==> members@[i].0@ == K::spec_members()[i].0
                        && members@[i].1 == K::spec_members()[i].1,
                forall|k: K, v: V| f.requires((k, v)),
                out_values@.len() == idx as int,
                forall|i: int|
                    0 <= i < idx ==> f.ensures(
                        (K::spec_members()[i].1, orig_vals[i]),
                        #[trigger] out_values@[i],
                    ),
            decreases len - idx,
        {
            if let Some(val) = iter.next() {
                #[expect(
                    clippy::indexing_slicing,
                    reason = "non-empty remaining subrange proves `idx < len == members.len()`"
                )]
                let key = members[idx].1;
                let mapped = f(key, val);
                out_values.push(mapped);
                idx += 1;
                proof {
                    assert(iter.remaining() =~= orig_vals.subrange(idx as int, len as int));
                }
            } else {
                proof {
                    assert(iter.remaining().len() == 0);
                    assert(idx == len);
                }
                return TotalMap::<K, U>::from_proven_values(out_values);
            }
        }
    }

    /// Zip two total maps pointwise in [`ClosedSet::members`] declaration
    /// order without revalidation (`ARC-L2-03`, `VS-PRIM-06`).
    #[cfg_attr(
        not(verus_only),
        expect(
            clippy::branches_sharing_code,
            clippy::semicolon_if_nothing_returned,
            reason = "Verus proof blocks erase in ordinary cargo"
        )
    )]
    #[must_use]
    pub fn zip<U>(self, other: TotalMap<K, U>) -> (out: TotalMap<K, (V, U)>)
        ensures
            out.spec_values().len() == K::spec_members().len(),
            forall|i: int|
                0 <= i < K::spec_members().len() ==> (#[trigger] out.spec_values()[i]) == (
                    self.spec_values()[i],
                    other.spec_values()[i],
                ),
            forall|k: K|
                #![trigger out.spec_get(k)]
                out.spec_get(k) == (self.spec_get(k), other.spec_get(k)),
    {
        proof {
            use_type_invariant(&self);
            use_type_invariant(&other);
        }
        let len = self.values.len();
        let ghost left_orig = self.values@;
        let ghost right_orig = other.values@;
        let mut out_values: Vec<(V, U)> = Vec::with_capacity(len);
        let mut left_iter = self.values.into_iter();
        let mut right_iter = other.values.into_iter();
        let ghost mut idx: int = 0;

        loop
            invariant
                0 <= idx <= len,
                len == K::spec_members().len(),
                left_orig == self.spec_values(),
                right_orig == other.spec_values(),
                left_orig.len() == len,
                right_orig.len() == len,
                left_iter.obeys_prophetic_iter_laws(),
                right_iter.obeys_prophetic_iter_laws(),
                left_iter.remaining() == left_orig.subrange(idx, len as int),
                right_iter.remaining() == right_orig.subrange(idx, len as int),
                out_values@.len() == idx,
                forall|i: int|
                    0 <= i < idx ==> (#[trigger] out_values@[i]) == (left_orig[i], right_orig[i]),
            decreases len - idx,
        {
            if let Some(left_val) = left_iter.next() {
                proof {
                    assert(right_iter.remaining().len() > 0);
                }
                let right_val = unwrap_proved_some(right_iter.next());
                out_values.push((left_val, right_val));
                proof {
                    assert(left_val == left_orig[idx]);
                    assert(right_val == right_orig[idx]);
                    idx = idx + 1;
                    assert(left_iter.remaining() =~= left_orig.subrange(idx, len as int));
                    assert(right_iter.remaining() =~= right_orig.subrange(idx, len as int));
                }
            } else {
                proof {
                    assert(left_iter.remaining().len() == 0);
                    assert(idx == len);
                    assert forall|k: K| #[trigger]
                        out_values@[K::spec_index(k)] == (
                            left_orig[K::spec_index(k)],
                            right_orig[K::spec_index(k)],
                        ) by {
                        K::lemma_bijection(k);
                    }
                }
                return TotalMap::<K, (V, U)>::from_proven_values(out_values);
            }
        }
    }

    /// Verified pointwise product partial comparison over [`VerifiedOrd`]
    /// values (`ARC-L2-03`, `VS-PRIM-06`).
    ///
    /// Returns:
    /// - `Some(Ordering::Equal)` iff every key maps to an equal value;
    /// - `Some(Ordering::Less)` iff every coordinate is `<=` and at least one
    ///   is `<`;
    /// - `Some(Ordering::Greater)` iff every coordinate is `>=` and at least
    ///   one is `>`;
    /// - `None` iff one key is strictly less and another key is strictly
    ///   greater.
    #[expect(
        clippy::too_many_lines,
        reason = "Verus loop invariants and proof blocks account for line count"
    )]
    #[cfg_attr(
        not(verus_only),
        expect(
            clippy::branches_sharing_code,
            reason = "Verus proof blocks erase to identical empty blocks in ordinary cargo"
        )
    )]
    #[must_use]
    pub fn pointwise_cmp(&self, other: &Self) -> (ord: Option<Ordering>) where V: VerifiedOrd
        ensures
            (ord == Some(Ordering::Equal)) <==> (self.model() == other.model()),
            (ord == Some(Ordering::Less)) <==> spec_pointwise_lt::<V>(self.model(), other.model()),
            (ord == Some(Ordering::Greater)) <==> spec_pointwise_lt::<V>(
                other.model(),
                self.model(),
            ),
            (ord is None) <==> (!spec_pointwise_lt::<V>(self.model(), other.model()) && self.model()
                != other.model() && !spec_pointwise_lt::<V>(other.model(), self.model())),
    {
        proof {
            use_type_invariant(self);
            use_type_invariant(other);
        }
        let len = self.values.len();
        let mut combined = Ordering::Equal;
        let mut idx: usize = 0;

        while idx < len
            invariant
                0 <= idx <= len,
                len == self.values@.len(),
                len == other.values@.len(),
                self.model().len() == len,
                other.model().len() == len,
                forall|j: int|
                    0 <= j < len ==> (#[trigger] self.model()[j]) == self.values@[j].model() && (
                    #[trigger] other.model()[j]) == other.values@[j].model(),
                combined == Ordering::Equal ==> forall|j: int|
                    #![auto]
                    0 <= j < idx ==> self.model()[j] == other.model()[j],
                combined == Ordering::Less ==> (forall|j: int|
                    #![auto]
                    0 <= j < idx ==> self.model()[j] == other.model()[j] || V::spec_lt(
                        self.model()[j],
                        other.model()[j],
                    )) && (exists|j: int|
                    #![auto]
                    0 <= j < idx && V::spec_lt(self.model()[j], other.model()[j])),
                combined == Ordering::Greater ==> (forall|j: int|
                    #![auto]
                    0 <= j < idx ==> self.model()[j] == other.model()[j] || V::spec_lt(
                        other.model()[j],
                        self.model()[j],
                    )) && (exists|j: int|
                    #![auto]
                    0 <= j < idx && V::spec_lt(other.model()[j], self.model()[j])),
            decreases len - idx,
        {
            #[expect(
                clippy::indexing_slicing,
                reason = "Verus proves `idx < len == self.values.len() == other.values.len()`"
            )]
            let step = self.values[idx].verified_cmp(&other.values[idx]);
            if let Some(next) = combine_ordering(combined, Some(step)) {
                proof {
                    if next == Ordering::Equal {
                        assert(combined == Ordering::Equal && step == Ordering::Equal);
                        assert(self.model()[idx as int] == other.model()[idx as int]);
                    } else if next == Ordering::Less {
                        if step == Ordering::Less {
                            assert(V::spec_lt(self.model()[idx as int], other.model()[idx as int]));
                        }
                    } else if step == Ordering::Greater {
                        assert(V::spec_lt(other.model()[idx as int], self.model()[idx as int]));
                    }
                }
                combined = next;
            } else {
                proof {
                    // One index has self < other and another has other < self,
                    // so neither pointwise <= nor equality can hold.
                    if combined == Ordering::Less {
                        let lt_j = choose|j: int|
                            #![auto]
                            0 <= j < idx && V::spec_lt(self.model()[j], other.model()[j]);
                        assert(V::spec_lt(other.model()[idx as int], self.model()[idx as int]));
                        V::lemma_ord_irreflexive(self.model()[idx as int]);
                        V::lemma_ord_irreflexive(self.model()[lt_j]);
                        if spec_pointwise_lt::<V>(self.model(), other.model()) {
                            if V::spec_lt(self.model()[idx as int], other.model()[idx as int]) {
                                V::lemma_ord_transitive(
                                    self.model()[idx as int],
                                    other.model()[idx as int],
                                    self.model()[idx as int],
                                );
                            }
                            assert(false);
                        }
                        if spec_pointwise_lt::<V>(other.model(), self.model()) {
                            if V::spec_lt(other.model()[lt_j], self.model()[lt_j]) {
                                V::lemma_ord_transitive(
                                    self.model()[lt_j],
                                    other.model()[lt_j],
                                    self.model()[lt_j],
                                );
                            }
                            assert(false);
                        }
                        assert(self.model()[lt_j] != other.model()[lt_j]);
                        assert(self.model() != other.model());
                    } else {
                        let gt_j = choose|j: int|
                            #![auto]
                            0 <= j < idx && V::spec_lt(other.model()[j], self.model()[j]);
                        assert(V::spec_lt(self.model()[idx as int], other.model()[idx as int]));
                        V::lemma_ord_irreflexive(self.model()[idx as int]);
                        V::lemma_ord_irreflexive(self.model()[gt_j]);
                        if spec_pointwise_lt::<V>(self.model(), other.model()) {
                            if V::spec_lt(self.model()[gt_j], other.model()[gt_j]) {
                                V::lemma_ord_transitive(
                                    self.model()[gt_j],
                                    other.model()[gt_j],
                                    self.model()[gt_j],
                                );
                            }
                            assert(false);
                        }
                        if spec_pointwise_lt::<V>(other.model(), self.model()) {
                            if V::spec_lt(other.model()[idx as int], self.model()[idx as int]) {
                                V::lemma_ord_transitive(
                                    self.model()[idx as int],
                                    other.model()[idx as int],
                                    self.model()[idx as int],
                                );
                            }
                            assert(false);
                        }
                        assert(self.model()[gt_j] != other.model()[gt_j]);
                        assert(self.model() != other.model());
                    }
                }
                return None;
            }
            #[expect(
                clippy::arithmetic_side_effects,
                reason = "loop guard `idx < len` proves no overflow"
            )]
            {
                idx += 1;
            }
        }

        proof {
            if combined == Ordering::Equal {
                assert(self.model() =~= other.model());
                if spec_pointwise_lt::<V>(self.model(), other.model()) {
                    let k = choose|i: int|
                        #![auto]
                        0 <= i < len && V::spec_lt(self.model()[i], other.model()[i]);
                    V::lemma_ord_irreflexive(self.model()[k]);
                    assert(false);
                }
            } else if combined == Ordering::Less {
                let k = choose|j: int|
                    #![auto]
                    0 <= j < len && V::spec_lt(self.model()[j], other.model()[j]);
                V::lemma_ord_irreflexive(self.model()[k]);
                assert(self.model()[k] != other.model()[k]);
                assert(self.model() != other.model());
                if spec_pointwise_lt::<V>(other.model(), self.model()) {
                    if V::spec_lt(other.model()[k], self.model()[k]) {
                        V::lemma_ord_transitive(self.model()[k], other.model()[k], self.model()[k]);
                    }
                    assert(false);
                }
            } else {
                let k = choose|j: int|
                    #![auto]
                    0 <= j < len && V::spec_lt(other.model()[j], self.model()[j]);
                V::lemma_ord_irreflexive(self.model()[k]);
                assert(self.model()[k] != other.model()[k]);
                assert(self.model() != other.model());
                if spec_pointwise_lt::<V>(self.model(), other.model()) {
                    if V::spec_lt(self.model()[k], other.model()[k]) {
                        V::lemma_ord_transitive(self.model()[k], other.model()[k], self.model()[k]);
                    }
                    assert(false);
                }
            }
        }
        Some(combined)
    }
}

#[cfg(verus_only)]
impl<K: ClosedSet, V> IndexSpecImpl<K> for TotalMap<K, V> {
    open spec fn index_req(&self, _index: &K) -> bool {
        true
    }
}

impl<K: ClosedSet, V> Index<K> for TotalMap<K, V> {
    type Output = V;

    #[inline]
    fn index(&self, key: K) -> (output: &Self::Output)
        ensures
            *output == self.spec_get(key),
    {
        self.get(key)
    }
}

impl<K: ClosedSet, V: Clone> Clone for TotalMap<K, V> {
    #[inline]
    fn clone(&self) -> (out: Self)
        ensures
            out.spec_values().len() == self.spec_values().len(),
    {
        proof {
            use_type_invariant(self);
        }
        Self::from_proven_values(self.values.clone())
    }
}

#[cfg(verus_only)]
impl<K: ClosedSet, V: PartialEq + PartialEqSpec> PartialEqSpecImpl for TotalMap<K, V> {
    open spec fn obeys_eq_spec() -> bool {
        <Vec<V> as PartialEqSpec>::obeys_eq_spec()
    }

    closed spec fn eq_spec(&self, other: &Self) -> bool {
        <Vec<V> as PartialEqSpec>::eq_spec(&self.values, &other.values)
    }
}

impl<K: ClosedSet, V: PartialEq> PartialEq for TotalMap<K, V> {
    #[inline]
    fn eq(&self, other: &Self) -> (eq: bool) {
        self.values == other.values
    }
}

impl<K: ClosedSet, V: Eq> Eq for TotalMap<K, V> {

}

#[cfg(verus_only)]
impl<K: ClosedSet, V: PartialOrd + PartialOrdSpec> PartialOrdSpecImpl for TotalMap<K, V> {
    open spec fn obeys_partial_cmp_spec() -> bool {
        V::obeys_partial_cmp_spec()
    }

    open spec fn partial_cmp_spec(&self, other: &Self) -> Option<Ordering> {
        spec_partial_cmp_prefix(
            self.spec_values(),
            other.spec_values(),
            self.spec_values().len() as int,
        )
    }
}

/// Pointwise product partial order over [`ClosedSet::members`] (`ARC-L2-03`,
/// `VS-PRIM-06`).
///
/// Returns `None` whenever one key's value is strictly less while another
/// key's value is strictly greater, or whenever any value pair itself compares
/// as `None` (such as floating-point `NaN`). Intentionally does NOT implement
/// [`Ord`] because the product order is partial for `|K| >= 2`.
impl<K: ClosedSet, V: PartialOrd> PartialOrd for TotalMap<K, V> {
    fn partial_cmp(&self, other: &Self) -> (res: Option<Ordering>) {
        proof {
            use_type_invariant(self);
            use_type_invariant(other);
        }
        let len = self.values.len();
        let mut combined = Ordering::Equal;
        let mut idx: usize = 0;

        while idx < len
            invariant
                0 <= idx <= len,
                len == self.values@.len(),
                len == other.values@.len(),
                V::obeys_partial_cmp_spec() ==> spec_partial_cmp_prefix(
                    self.values@,
                    other.values@,
                    idx as int,
                ) == Some(combined),
            decreases len - idx,
        {
            #[expect(
                clippy::indexing_slicing,
                reason = "Verus proves `idx < len == self.values.len() == other.values.len()`"
            )]
            let cmp = self.values[idx].partial_cmp(&other.values[idx]);
            if let Some(next) = combine_ordering(combined, cmp) {
                combined = next;
            } else {
                proof {
                    if V::obeys_partial_cmp_spec() {
                        lemma_partial_cmp_prefix_none_sticky(
                            self.values@,
                            other.values@,
                            idx as int + 1,
                            len as int,
                        );
                    }
                }
                return None;
            }
            #[expect(
                clippy::arithmetic_side_effects,
                reason = "loop guard `idx < len` proves no overflow"
            )]
            {
                idx += 1;
            }
        }
        Some(combined)
    }
}

#[cfg(verus_only)]
proof fn lemma_partial_cmp_prefix_none_sticky<V: PartialOrd>(
    a: Seq<V>,
    b: Seq<V>,
    at: int,
    end: int,
)
    requires
        0 <= at <= end,
        spec_partial_cmp_prefix(a, b, at) is None,
    ensures
        spec_partial_cmp_prefix(a, b, end) is None,
    decreases end - at,
{
    if at < end {
        lemma_partial_cmp_prefix_none_sticky(a, b, at, end - 1);
    }
}

} // verus!
/// Borrowed entry iterator over a [`TotalMap`] yielding `(K, &V)` pairs in
/// [`ClosedSet::members`] declaration order.
#[derive(Debug, Clone)]
pub struct TotalMapIter<'map, K: ClosedSet, V> {
    inner: Zip<slice::Iter<'static, (&'static str, K)>, slice::Iter<'map, V>>,
}

impl<'map, K: ClosedSet, V> Iterator for TotalMapIter<'map, K, V> {
    type Item = (K, &'map V);

    #[inline]
    fn next(&mut self) -> Option<Self::Item> {
        self.inner.next().map(|(&(_, key), value)| (key, value))
    }

    #[inline]
    fn size_hint(&self) -> (usize, Option<usize>) {
        self.inner.size_hint()
    }
}

impl<K: ClosedSet, V> ExactSizeIterator for TotalMapIter<'_, K, V> {}

impl<K: ClosedSet, V> FusedIterator for TotalMapIter<'_, K, V> {}

#[expect(
    clippy::multiple_inherent_impl,
    reason = "iterator adapter returning slice::Iter lives outside verus! while verified core stays inside verus!"
)]
impl<K: ClosedSet, V> TotalMap<K, V> {
    /// Iterate over `(key, &value)` entries in [`ClosedSet::members`]
    /// declaration order.
    #[inline]
    #[must_use]
    pub fn iter(&self) -> TotalMapIter<'_, K, V> {
        TotalMapIter {
            inner: K::members().iter().zip(self.values.iter()),
        }
    }
}

impl<'map, K: ClosedSet, V> IntoIterator for &'map TotalMap<K, V> {
    type Item = (K, &'map V);
    type IntoIter = TotalMapIter<'map, K, V>;

    #[inline]
    fn into_iter(self) -> Self::IntoIter {
        self.iter()
    }
}

impl<K: ClosedSet> Display for TotalMapError<K> {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        match *self {
            Self::MissingKey { key } => write!(f, "missing value for key \"{}\"", key.as_str()),
            Self::DuplicateKey { key } => {
                write!(f, "duplicate value for key \"{}\"", key.as_str())
            }
        }
    }
}

impl<K: ClosedSet + Debug> core::error::Error for TotalMapError<K> {}

impl<K: ClosedSet, V: Debug> Debug for TotalMap<K, V> {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        f.debug_map()
            .entries(K::members().iter().map(|&(wire, _)| wire).zip(&self.values))
            .finish()
    }
}

#[cfg(any(test, verus_only))]
verus! {

use crate::primitive::closed_set_witnesses::WitnessStatus;

/// Helper for [`witness_total_map_algebra`] so both branches of the overflow
/// guard are exercised in unit tests while proving total `Fn` admissibility.
const fn witness_double_capped(_k: WitnessStatus, v: u32) -> (r: u32)
    ensures
        r == if v <= 100 {
            (v + v) as u32
        } else {
            v
        },
{
    if v <= 100 {
        #[expect(clippy::arithmetic_side_effects, reason = "guarded by `v <= 100`")]
        let out = v + v;
        out
    } else {
        v
    }
}

/// Proof witness: `TotalMap::try_new` on a valid permutation recovers exact
/// per-key values via both `get` / `Index` and `try_get`.
#[expect(
    clippy::vec_init_then_push,
    reason = "Verus verifies Vec::new + push directly without vec! macro"
)]
fn witness_total_map_try_new_and_lookup() -> (res: Result<
    TotalMap<WitnessStatus, u32>,
    TotalMapError<WitnessStatus>,
>)
    ensures
        match res {
            Ok(map) => {
                &&& map.spec_values().len() == 3
                &&& map.spec_get(WitnessStatus::Active) == 10
                &&& map.spec_get(WitnessStatus::Pending) == 20
                &&& map.spec_get(WitnessStatus::Closed) == 30
            },
            Err(_) => false,
        },
{
    let mut entries: Vec<(WitnessStatus, u32)> = Vec::new();
    entries.push((WitnessStatus::Closed, 30));
    entries.push((WitnessStatus::Active, 10));
    entries.push((WitnessStatus::Pending, 20));
    let ghost entries_ghost = entries;
    let res = TotalMap::<WitnessStatus, u32>::try_new(entries);
    proof {
        WitnessStatus::lemma_table_wf();
        let it = choose|it: alloc::vec::IntoIter<(WitnessStatus, u32)>| #[trigger]
            call_ensures(
                <Vec<(WitnessStatus, u32)> as IntoIterator>::into_iter,
                (entries_ghost,),
                it,
            );
        assert(it.obeys_prophetic_iter_laws());
        let seq = it.remaining();
        assert(seq =~= seq![
            (WitnessStatus::Closed, 30u32),
            (WitnessStatus::Active, 10u32),
            (WitnessStatus::Pending, 20u32),
        ]);
        assert(spec_no_dup_keys(seq));
        assert(seq[1].0 == WitnessStatus::Active);
        assert(seq[2].0 == WitnessStatus::Pending);
        assert(seq[0].0 == WitnessStatus::Closed);
        assert(spec_covers_all_keys::<WitnessStatus, u32>(seq));
        match res {
            Ok(ref m) => {
                m.lemma_wf();
                m.lemma_model_spec();
                assert(m.spec_get(seq[1].0) == seq[1].1);
                assert(m.spec_get(seq[2].0) == seq[2].1);
                assert(m.spec_get(seq[0].0) == seq[0].1);
            },
            Err(TotalMapError::DuplicateKey { .. }) => {
                assert(false);
            },
            Err(TotalMapError::MissingKey { key }) => {
                WitnessStatus::lemma_bijection(key);
                assert(spec_has_key(
                    seq,
                    WitnessStatus::spec_members()[WitnessStatus::spec_index(key)].1,
                ));
                assert(false);
            },
        }
    }
    res
}

/// Proof witness: `from_fn`, `map`, `zip`, and `pointwise_cmp` preserve
/// totality and exact pointwise semantics.
fn witness_total_map_algebra() -> (pair: (TotalMap<WitnessStatus, (u32, u32)>, Option<Ordering>))
    ensures
        pair.0.spec_get(WitnessStatus::Active) == (1u32, 2u32),
        pair.0.spec_get(WitnessStatus::Pending) == (2u32, 4u32),
        pair.0.spec_get(WitnessStatus::Closed) == (3u32, 6u32),
        pair.1 == Some(Ordering::Less),
{
    let base = TotalMap::<WitnessStatus, u32>::from_fn(
        |k: WitnessStatus| -> (r: u32)
            ensures
                r == match k {
                    WitnessStatus::Active => 1u32,
                    WitnessStatus::Pending => 2u32,
                    WitnessStatus::Closed => 3u32,
                },
            {
                match k {
                    WitnessStatus::Active => 1_u32,
                    WitnessStatus::Pending => 2_u32,
                    WitnessStatus::Closed => 3_u32,
                }
            },
    );
    let cloned = base.verified_clone();
    proof {
        base.lemma_model_spec();
        cloned.lemma_model_spec();
        assert(base.spec_values()[0] == 1u32);
        assert(base.spec_values()[1] == 2u32);
        assert(base.spec_values()[2] == 3u32);
        assert(cloned.model()[0] == base.model()[0]);
        assert(cloned.model()[1] == base.model()[1]);
        assert(cloned.model()[2] == base.model()[2]);
        assert(cloned.spec_values()[0] == 1u32);
        assert(cloned.spec_values()[1] == 2u32);
        assert(cloned.spec_values()[2] == 3u32);
    }
    let doubled = cloned.map(witness_double_capped);
    proof {
        assert(doubled.spec_values()[0] == 2u32);
        assert(doubled.spec_values()[1] == 4u32);
        assert(doubled.spec_values()[2] == 6u32);
        base.lemma_model_spec();
        doubled.lemma_model_spec();
        assert(spec_pointwise_lt::<u32>(base.model(), doubled.model())) by {
            assert(<u32 as VerifiedOrd>::spec_lt(base.model()[0], doubled.model()[0]));
        }
    }
    let ord = base.pointwise_cmp(&doubled);
    let zipped = base.zip(doubled);
    (zipped, ord)
}

} // verus!
#[cfg(test)]
mod tests {
    use alloc::format;
    use alloc::string::ToString;
    use alloc::vec::Vec;
    use core::cmp::Ordering;
    use core::fmt::{self, Write as _};

    use super::{
        TotalMap, TotalMapError, witness_double_capped, witness_total_map_algebra,
        witness_total_map_try_new_and_lookup,
    };
    use crate::kernel::traits::{Model, StableModel, VerifiedClone, VerifiedEq, VerifiedOrd};
    use crate::primitive::closed_set_core::{ClosedSet, ClosedSetTableError, verify_table};
    use crate::primitive::closed_set_witnesses::WitnessStatus;

    fn assert_stable<T: Model + StableModel>() {}
    fn assert_error<E: core::error::Error>() {}

    struct FailingWriter;

    impl fmt::Write for FailingWriter {
        fn write_str(&mut self, _s: &str) -> fmt::Result {
            Err(fmt::Error)
        }
    }

    /// Handwritten `ClosedSet` whose `index_of` returns an out-of-bounds slot.
    #[derive(Debug, Clone, Copy, PartialEq, Eq)]
    enum FaultyOobIndex {
        Alpha,
        Beta,
    }

    const FAULTY_OOB_MEMBERS: [(&str, FaultyOobIndex); 2] = [
        ("alpha", FaultyOobIndex::Alpha),
        ("beta", FaultyOobIndex::Beta),
    ];

    impl ClosedSet for FaultyOobIndex {
        fn members() -> &'static [(&'static str, Self)] {
            &FAULTY_OOB_MEMBERS
        }

        fn index_of(self) -> usize {
            match self {
                Self::Alpha => 0,
                Self::Beta => 99,
            }
        }

        fn as_str(self) -> &'static str {
            match self {
                Self::Alpha => "alpha",
                Self::Beta => "beta",
            }
        }
    }

    /// Handwritten `ClosedSet` whose `index_of` collides both variants onto slot 0.
    #[derive(Debug, Clone, Copy, PartialEq, Eq)]
    enum FaultySwappedIndex {
        Left,
        Right,
    }

    const FAULTY_SWAPPED_MEMBERS: [(&str, FaultySwappedIndex); 2] = [
        ("left", FaultySwappedIndex::Left),
        ("right", FaultySwappedIndex::Right),
    ];

    impl ClosedSet for FaultySwappedIndex {
        fn members() -> &'static [(&'static str, Self)] {
            &FAULTY_SWAPPED_MEMBERS
        }

        fn index_of(self) -> usize {
            0
        }

        fn as_str(self) -> &'static str {
            match self {
                Self::Left => "left",
                Self::Right => "right",
            }
        }
    }

    /// Handwritten `ClosedSet` omitting a variant from `members()` to exercise
    /// `try_get`'s `None` path without panicking.
    #[derive(Debug, Clone, Copy, PartialEq, Eq)]
    enum OmittedVariant {
        Present,
        Absent,
    }

    const OMITTED_MEMBERS: [(&str, OmittedVariant); 1] = [("present", OmittedVariant::Present)];

    impl ClosedSet for OmittedVariant {
        fn members() -> &'static [(&'static str, Self)] {
            &OMITTED_MEMBERS
        }

        fn index_of(self) -> usize {
            0
        }

        fn as_str(self) -> &'static str {
            match self {
                Self::Present => "present",
                Self::Absent => "absent",
            }
        }
    }

    #[test]
    fn try_new_admits_permutations_and_rejects_duplicates_missing_and_infinite_streams() {
        assert_stable::<TotalMap<WitnessStatus, u32>>();
        assert_stable::<TotalMapError<WitnessStatus>>();
        assert_error::<TotalMapError<WitnessStatus>>();

        let map = witness_total_map_try_new_and_lookup().expect("valid permutation must succeed");
        assert_eq!(map.len(), 3);
        assert_eq!(map.values(), &[10, 20, 30]);
        assert_eq!(*map.get(WitnessStatus::Active), 10);
        assert_eq!(map[WitnessStatus::Pending], 20);
        assert_eq!(map.try_get(WitnessStatus::Closed), Some(&30));
        assert_eq!(
            format!("{map:?}"),
            r#"{"active": 10, "pending": 20, "closed": 30}"#
        );

        let entries: Vec<(WitnessStatus, u32)> = map.iter().map(|(k, &v)| (k, v)).collect();
        assert_eq!(
            entries,
            alloc::vec![
                (WitnessStatus::Active, 10),
                (WitnessStatus::Pending, 20),
                (WitnessStatus::Closed, 30),
            ]
        );
        let mut iter = (&map).into_iter();
        let iter_clone = iter.clone();
        assert_eq!(iter_clone.len(), 3);
        assert!(format!("{iter:?}").contains("TotalMapIter"));
        assert_eq!(iter.len(), 3);
        assert_eq!(iter.size_hint(), (3, Some(3)));
        assert_eq!(iter.next(), Some((WitnessStatus::Active, &10)));
        assert_eq!(iter.len(), 2);

        let moved = map.clone().into_values();
        assert_eq!(moved, alloc::vec![10, 20, 30]);

        // Duplicate key rejected immediately even with missing keys remaining.
        let dup = TotalMap::try_new([(WitnessStatus::Pending, 1_u32), (WitnessStatus::Pending, 2)])
            .expect_err("duplicate key must fail");
        assert_eq!(
            dup,
            TotalMapError::DuplicateKey {
                key: WitnessStatus::Pending
            }
        );
        assert_eq!(dup.to_string(), r#"duplicate value for key "pending""#);

        // Infinite iterator terminates immediately on first duplicate.
        let inf_dup = TotalMap::try_new(core::iter::repeat((WitnessStatus::Active, 7_u32)))
            .expect_err("infinite duplicate iterator must terminate and reject");
        assert_eq!(
            inf_dup,
            TotalMapError::DuplicateKey {
                key: WitnessStatus::Active
            }
        );

        // Missing key reported in declaration order (Active before Closed).
        let miss_first = TotalMap::try_new([(WitnessStatus::Pending, 2_u32)])
            .expect_err("missing keys must fail");
        assert_eq!(
            miss_first,
            TotalMapError::MissingKey {
                key: WitnessStatus::Active
            }
        );
        assert_eq!(miss_first.to_string(), r#"missing value for key "active""#);

        let miss_last =
            TotalMap::try_new([(WitnessStatus::Active, 1_u32), (WitnessStatus::Pending, 2)])
                .expect_err("missing final key must fail");
        assert_eq!(
            miss_last,
            TotalMapError::MissingKey {
                key: WitnessStatus::Closed
            }
        );

        // Formatter error propagation for Debug and both Display variants.
        assert_eq!(write!(FailingWriter, "{map:?}"), Err(fmt::Error));
        assert_eq!(write!(FailingWriter, "{dup}"), Err(fmt::Error));
        assert_eq!(write!(FailingWriter, "{miss_first}"), Err(fmt::Error));
    }

    #[test]
    fn from_fn_map_zip_and_declaration_order() {
        let seen = core::cell::RefCell::new(Vec::new());
        let ordered = TotalMap::<WitnessStatus, usize>::from_fn(|k| {
            let mut list = seen.borrow_mut();
            list.push(k);
            list.len()
        });
        assert_eq!(
            seen.into_inner(),
            alloc::vec![
                WitnessStatus::Active,
                WitnessStatus::Pending,
                WitnessStatus::Closed,
            ]
        );
        assert_eq!(ordered.values(), &[1, 2, 3]);

        let (zipped, ord) = witness_total_map_algebra();
        assert_eq!(zipped[WitnessStatus::Active], (1, 2));
        assert_eq!(zipped[WitnessStatus::Pending], (2, 4));
        assert_eq!(zipped[WitnessStatus::Closed], (3, 6));
        assert_eq!(ord, Some(Ordering::Less));

        let high = TotalMap::<WitnessStatus, u32>::from_fn(|_| 200);
        let mapped_high = high.map(witness_double_capped);
        assert_eq!(mapped_high.values(), &[200, 200, 200]);
    }

    #[test]
    fn try_get_defends_against_faulty_index_of_and_omitted_variants() {
        // Confirm verify_table flags both faulty handwritten ClosedSet impls.
        assert_eq!(
            verify_table::<FaultyOobIndex>(),
            Err(ClosedSetTableError::IndexOutOfBounds {
                index: 1,
                reported: 99,
                len: 2,
            })
        );
        assert_eq!(
            verify_table::<FaultySwappedIndex>(),
            Err(ClosedSetTableError::IndexMismatch {
                index: 1,
                reported: 0,
            })
        );

        // 1. Faulty OOB index_of: from_fn constructs cleanly, and try_get
        // locates every key via members() without panicking.
        let oob_map = TotalMap::<FaultyOobIndex, u32>::from_fn(|k| match k {
            FaultyOobIndex::Alpha => 10,
            FaultyOobIndex::Beta => 20,
        });
        assert_eq!(oob_map.try_get(FaultyOobIndex::Alpha), Some(&10));
        assert_eq!(oob_map.try_get(FaultyOobIndex::Beta), Some(&20));

        // 2. Faulty swapped/colliding index_of: get(Right) returns slot 0 (wrong!),
        // whereas try_get(Right) locates Right at slot 1 via members().
        let swap_map = TotalMap::<FaultySwappedIndex, u32>::from_fn(|k| match k {
            FaultySwappedIndex::Left => 100,
            FaultySwappedIndex::Right => 200,
        });
        assert_eq!(*swap_map.get(FaultySwappedIndex::Right), 100);
        assert_eq!(swap_map.try_get(FaultySwappedIndex::Left), Some(&100));
        assert_eq!(swap_map.try_get(FaultySwappedIndex::Right), Some(&200));

        // 3. Variant omitted from members(): `verify_table` cannot discover
        // omitted variants via reflection, and `try_get` returns None cleanly.
        assert_eq!(verify_table::<OmittedVariant>(), Ok(()));
        assert_eq!(OmittedVariant::Absent.as_str(), "absent");
        let omitted_map = TotalMap::<OmittedVariant, u32>::from_fn(|_| 42);
        assert_eq!(omitted_map.try_get(OmittedVariant::Present), Some(&42));
        assert_eq!(omitted_map.try_get(OmittedVariant::Absent), None);
    }

    #[test]
    fn partial_ord_pointwise_cmp_and_verified_eq_ord() {
        let low = TotalMap::try_new([
            (WitnessStatus::Active, 1_u32),
            (WitnessStatus::Pending, 2),
            (WitnessStatus::Closed, 3),
        ])
        .expect("complete map");
        let high = TotalMap::try_new([
            (WitnessStatus::Active, 2_u32),
            (WitnessStatus::Pending, 2),
            (WitnessStatus::Closed, 4),
        ])
        .expect("complete map");
        let mixed_lt_gt = TotalMap::try_new([
            (WitnessStatus::Active, 1_u32),
            (WitnessStatus::Pending, 5),
            (WitnessStatus::Closed, 3),
        ])
        .expect("complete map");
        let mixed_gt_lt = TotalMap::try_new([
            (WitnessStatus::Active, 3_u32),
            (WitnessStatus::Pending, 1),
            (WitnessStatus::Closed, 4),
        ])
        .expect("complete map");

        // Equal, Less, Greater, and both mixed-direction incomparable cases.
        assert_eq!(low.partial_cmp(&low), Some(Ordering::Equal));
        assert_eq!(low.pointwise_cmp(&low), Some(Ordering::Equal));

        assert_eq!(low.partial_cmp(&high), Some(Ordering::Less));
        assert_eq!(low.pointwise_cmp(&high), Some(Ordering::Less));

        assert_eq!(high.partial_cmp(&low), Some(Ordering::Greater));
        assert_eq!(high.pointwise_cmp(&low), Some(Ordering::Greater));

        assert_eq!(low.partial_cmp(&mixed_gt_lt), None);
        assert_eq!(low.pointwise_cmp(&mixed_gt_lt), None);

        assert_eq!(mixed_gt_lt.partial_cmp(&low), None);
        assert_eq!(mixed_gt_lt.pointwise_cmp(&low), None);

        assert_eq!(mixed_lt_gt.partial_cmp(&high), None);
        assert_eq!(mixed_lt_gt.pointwise_cmp(&high), None);

        assert_eq!(high.partial_cmp(&mixed_lt_gt), None);
        assert_eq!(high.pointwise_cmp(&mixed_lt_gt), None);

        // Incomparable float elements (NaN) yield None in PartialOrd.
        let nan_map = TotalMap::<WitnessStatus, f64>::from_fn(|_| f64::NAN);
        let zero_map = TotalMap::<WitnessStatus, f64>::from_fn(|_| 0.0);
        assert_eq!(nan_map.partial_cmp(&zero_map), None);
        assert_eq!(zero_map.partial_cmp(&zero_map), Some(Ordering::Equal));

        // VerifiedEq / PartialEq / Eq and lexicographical VerifiedOrd.
        assert_eq!(low, low.clone());
        assert_ne!(low, high);
        assert!(low.verified_eq(&low.verified_clone()));
        assert!(!low.verified_eq(&high));

        assert_eq!(low.verified_cmp(&low), Ordering::Equal);
        assert_eq!(low.verified_cmp(&high), Ordering::Less);
        assert_eq!(high.verified_cmp(&low), Ordering::Greater);
        // Lexicographical VerifiedOrd orders mixed_lt_gt < high at index 0 (1 < 2)
        // even though pointwise PartialOrd returns None.
        assert_eq!(mixed_lt_gt.verified_cmp(&high), Ordering::Less);
    }
}
