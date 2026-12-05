//! Layer 0 zero-overhead verified carrier `Refined<T, R>` (`ARC-L0-01`,
//! `VS-CORE-02`, `VS-CORE-03`, `VS-CORE-04`, `VS-API-02`, `VS-API-03`).
use crate::kernel::laws::Implies;
use crate::kernel::traits::{
    Model, Rule, SpecRule, StableModel, VerifiedClone, VerifiedEq, VerifiedOrd,
};
#[cfg(verus_only)]
use crate::trusted_std::spec_capacity;
use crate::trusted_std::{RuleMarker, force_gate, vec_push_within_capacity, vec_try_reserve};
use alloc::collections::TryReserveError;
use alloc::vec::Vec;
use core::cmp::Ordering;
use core::fmt::{self, Debug, Display, Formatter};
use core::hash::{Hash, Hasher};
use vstd::prelude::*;
#[cfg(verus_only)]
use vstd::std_specs::cmp::{
    OrdSpec, OrdSpecImpl, PartialEqSpec, PartialEqSpecImpl, PartialOrdSpec, PartialOrdSpecImpl,
};

verus! {

/// Zero-overhead verified refinement carrier (`VS-CORE-03`).
///
/// Wraps an inner value `T` together with a zero-sized, variance-neutral
/// `RuleMarker<R>` behind `#[repr(transparent)]`, inheriting `T`'s exact size,
/// alignment, niche optimizations, drop-check, and auto-traits (`Send`, `Sync`,
/// `Unpin`).
///
/// Inside `vs-core`, the single audited raw constructor is
/// `Refined::from_proven`, which requires `R::rule_wf()` and
/// `R::spec_carried(inner.model())`. Public callers construct values via
/// [`Refined::try_new`], [`Refined::weaken`], [`Refined::try_weaken`], or
/// [`Refined::try_map`]. Legacy `from_inner`, `as_inner_mut`, and blanket
/// `TryFrom<T>` are intentionally omitted (`ARC-L0-01`, `ARC-MIG-01`).
#[verifier::reject_recursive_types(R)]
#[repr(transparent)]
pub struct Refined<T: StableModel, R: SpecRule<T>> {
    inner: T,
    rule: RuleMarker<R>,
}

impl<T: StableModel, R: SpecRule<T>> Model for Refined<T, R> {
    type M = T::M;

    closed spec fn model(&self) -> T::M {
        self.inner.model()
    }
}

impl<T: StableModel, R: SpecRule<T>> StableModel for Refined<T, R> {

}

impl<T: StableModel + VerifiedClone, R: SpecRule<T>> VerifiedClone for Refined<T, R> {
    #[inline]
    fn verified_clone(&self) -> (out: Self) {
        let cloned = self.as_inner().verified_clone();
        Self::from_proven(cloned)
    }
}

impl<T: StableModel + VerifiedEq, R: SpecRule<T>> VerifiedEq for Refined<T, R> {
    #[inline]
    fn verified_eq(&self, other: &Self) -> (eq: bool) {
        self.as_inner().verified_eq(other.as_inner())
    }
}

impl<T: StableModel + VerifiedOrd, R: SpecRule<T>> VerifiedOrd for Refined<T, R> {
    open spec fn spec_lt(a: Self::M, b: Self::M) -> bool {
        T::spec_lt(a, b)
    }

    proof fn lemma_ord_irreflexive(a: Self::M) {
        T::lemma_ord_irreflexive(a);
    }

    proof fn lemma_ord_transitive(a: Self::M, b: Self::M, c: Self::M) {
        T::lemma_ord_transitive(a, b, c);
    }

    proof fn lemma_ord_total(a: Self::M, b: Self::M) {
        T::lemma_ord_total(a, b);
    }

    #[inline]
    fn verified_cmp(&self, other: &Self) -> (ord: Ordering) {
        proof {
            assert(Self::spec_lt(self.model(), other.model()) == T::spec_lt(
                self.model(),
                other.model(),
            ));
            assert(Self::spec_lt(other.model(), self.model()) == T::spec_lt(
                other.model(),
                self.model(),
            ));
        }
        self.as_inner().verified_cmp(other.as_inner())
    }
}

impl<T: StableModel, R: SpecRule<T>> Refined<T, R> {
    /// Ghost accessor for the underlying `T` value.
    pub closed spec fn spec_inner(self) -> T {
        self.inner
    }

    /// Structural equality from inner equality (via unit-type `RuleMarker<R>`).
    pub(crate) proof fn lemma_eq_from_inner(a: Self, b: Self)
        requires
            a.spec_inner() == b.spec_inner(),
        ensures
            a == b,
    {
        crate::trusted_std::lemma_rule_marker_unique::<R>(a.rule, b.rule);
    }

    /// Relate a `Refined<T, R>`'s closed `Model` directly to its `spec_inner().model()`.
    pub(crate) proof fn lemma_model_eq_inner(self)
        ensures
            self.model() == self.spec_inner().model(),
    {
    }

    /// Type invariant establishing rule well-formedness and carried membership.
    #[verifier::type_invariant]
    closed spec fn wf(self) -> bool {
        R::rule_wf() && R::spec_carried(self.inner.model())
    }

    /// Surface `R::rule_wf()` and `R::spec_carried(self.model())` in proof mode
    /// from `Refined`'s sealed type invariant.
    pub proof fn lemma_carried(tracked &self)
        ensures
            R::rule_wf(),
            R::spec_carried(self.model()),
    {
        use_type_invariant(self);
    }

    /// Single crate-internal proof-carrying constructor (`ARC-L0-01`).
    #[inline]
    pub(crate) const fn from_proven(inner: T) -> (out: Self)
        requires
            R::rule_wf(),
            R::spec_carried(inner.model()),
        ensures
            out.spec_inner() == inner,
            out.model() == inner.model(),
    {
        Self { inner, rule: RuleMarker::new() }
    }

    /// Narrow `raw` according to `R` and wrap the canonicalised output.
    ///
    /// # Errors
    ///
    /// Returns `R::Error` when `raw` is not admissible under `R`.
    #[inline]
    pub fn try_new(raw: T) -> (res: Result<Self, R::Error>) where R: Rule<T>
        requires
            R::rule_wf(),
        ensures
            res.is_ok() <==> R::spec_admits(raw.model()),
            match res {
                Ok(v) => v.model() == R::spec_canon(raw.model()) && R::spec_carried(v.model()),
                Err(e) => e.model() == R::spec_error(raw.model()),
            },
    {
        match R::refine(raw) {
            Ok(inner) => Ok(Self::from_proven(inner)),
            Err(err) => Err(err),
        }
    }

    /// Const-compatible, proof-carrying shared borrow of the inner value.
    #[inline]
    #[must_use]
    pub const fn as_inner(&self) -> (ret: &T)
        ensures
            *ret == self.spec_inner(),
            ret.model() == self.model(),
            R::rule_wf(),
            R::spec_carried(ret.model()),
    {
        proof {
            use_type_invariant(self);
        }
        &self.inner
    }

    /// Move the inner value out of the refinement carrier.
    ///
    /// In ordinary Rust this erases the type-level proof; in Verus the caller
    /// retains `R::rule_wf()` and `R::spec_carried(ret.model())`.
    #[inline]
    #[must_use]
    pub fn into_inner(self) -> (ret: T)
        ensures
            ret == self.spec_inner(),
            ret.model() == self.model(),
            R::rule_wf(),
            R::spec_carried(ret.model()),
    {
        proof {
            use_type_invariant(&self);
        }
        self.inner
    }

    /// Zero-check weakening along a sealed library [`Implies`] edge (`VS-API-02`).
    ///
    /// Forces `R::EdgeGate::VALID` at compile time in ordinary Rust and proves
    /// `W::rule_wf()` and `W::spec_carried(out.model())` in Verus.
    #[inline]
    #[must_use]
    pub fn weaken<W: SpecRule<T>>(self) -> (out: Refined<T, W>) where R: Implies<T, W>
        ensures
            out.spec_inner() == self.spec_inner(),
            out.model() == self.model(),
            W::rule_wf(),
            W::spec_carried(out.model()),
    {
        force_gate::<R::EdgeGate>();
        let inner = self.into_inner();
        proof {
            R::lemma_gate_implies_edge();
            R::lemma_implies_wf();
            R::lemma_implies_carried(inner.model());
        }
        Refined::<T, W>::from_proven(inner)
    }

    /// Checked weakening for arbitrary target rules, including custom user rules
    /// (`VS-API-02`).
    ///
    /// Re-validates `W::refine` in ordinary Rust; Verus callers holding a custom
    /// implication lemma from `R::spec_carried` to `W::spec_admits` can prove
    /// `res.is_ok()` statically.
    ///
    /// # Errors
    ///
    /// Returns `W::Error` if the inner value is not admissible under `W`.
    #[inline]
    pub fn try_weaken<W: Rule<T>>(self) -> (res: Result<Refined<T, W>, W::Error>)
        requires
            W::rule_wf(),
        ensures
            R::rule_wf(),
            R::spec_carried(self.model()),
            res.is_ok() <==> W::spec_admits(self.model()),
            match res {
                Ok(v) => v.model() == W::spec_canon(self.model()) && W::spec_carried(v.model()),
                Err(e) => e.model() == W::spec_error(self.model()),
            },
    {
        let inner = self.into_inner();
        Refined::<T, W>::try_new(inner)
    }

    /// Transform the inner value with `f` and re-establish rule `S` (`VS-API-03`,
    /// `VS-CORE-04`). Carries no `T: 'static` bound.
    ///
    /// # Errors
    ///
    /// Returns `S::Error` if `f(inner)` is not admissible under `S`.
    #[inline]
    pub fn try_map<U: StableModel, S: Rule<U>, F: FnOnce(T) -> U>(self, f: F) -> (res: Result<
        Refined<U, S>,
        S::Error,
    >)
        requires
            S::rule_wf(),
            forall|x: T| #[trigger] R::spec_carried(x.model()) ==> f.requires((x,)),
        ensures
            self.spec_inner().model() == self.model(),
            exists|u: U|
                f.ensures((self.spec_inner(),), u) && match res {
                    Ok(v) => S::spec_admits(u.model()) && v.model() == S::spec_canon(u.model())
                        && S::spec_carried(v.model()),
                    Err(e) => !S::spec_admits(u.model()) && e.model() == S::spec_error(u.model()),
                },
    {
        let inner = self.into_inner();
        let u = f(inner);
        Refined::<U, S>::try_new(u)
    }
}

impl<T: StableModel, R: SpecRule<Vec<T>>> Refined<Vec<T>, R> {
    /// Crate-internal unwind-safe capacity reservation preserving `self`'s
    /// logical model and carried invariant on both `Ok` and `Err` (`ARC-L1-03`).
    #[inline]
    pub(crate) fn try_reserve_vec(&mut self, additional: usize) -> (res: Result<
        (),
        TryReserveError,
    >)
        ensures
            final(self).spec_inner()@ == old(self).spec_inner()@,
            final(self).model() == old(self).model(),
            R::rule_wf(),
            R::spec_carried(final(self).model()),
            res.is_ok() ==> spec_capacity(&final(self).spec_inner()) >= old(
                self,
            ).spec_inner()@.len() + additional,
    {
        proof {
            use_type_invariant(&*self);
        }
        let res = vec_try_reserve(&mut self.inner, additional);
        proof {
            assert(self.inner.model() =~= old(self).inner.model());
        }
        res
    }

    /// Crate-internal unwind-safe push into pre-reserved spare capacity,
    /// requiring proof that the extended sequence stays carried under `R`
    /// (`ARC-L1-03`).
    #[inline]
    pub(crate) fn push_vec_within_capacity(&mut self, item: T)
        requires
            spec_capacity(&old(self).spec_inner()) >= old(self).spec_inner()@.len() + 1,
            R::spec_carried(old(self).model().push(item.model())),
        ensures
            final(self).spec_inner()@ == old(self).spec_inner()@.push(item),
            final(self).model() == old(self).model().push(item.model()),
            spec_capacity(&final(self).spec_inner()) >= spec_capacity(&old(self).spec_inner()),
            R::rule_wf(),
            R::spec_carried(final(self).model()),
    {
        proof {
            use_type_invariant(&*self);
            let pushed = self.inner@.push(item);
            assert(Seq::new(pushed.len(), |i: int| pushed[i].model()) =~= self.inner.model().push(
                item.model(),
            ));
        }
        vec_push_within_capacity(&mut self.inner, item);
        proof {
            assert(self.inner.model() =~= old(self).inner.model().push(item.model()));
        }
        ;
    }
}

impl<T: StableModel + VerifiedClone, R: SpecRule<T>> Clone for Refined<T, R> {
    #[inline]
    fn clone(&self) -> Self {
        self.verified_clone()
    }
}

impl<T: StableModel + Copy + VerifiedClone, R: SpecRule<T>> Copy for Refined<T, R> {

}

impl<T: StableModel, R: SpecRule<T>> AsRef<T> for Refined<T, R> {
    #[inline]
    fn as_ref(&self) -> &T {
        self.as_inner()
    }
}

#[cfg(verus_only)]
impl<T: StableModel + PartialEq + PartialEqSpec, R: SpecRule<T>> PartialEqSpecImpl for Refined<
    T,
    R,
> {
    open spec fn obeys_eq_spec() -> bool {
        T::obeys_eq_spec()
    }

    open spec fn eq_spec(&self, other: &Self) -> bool {
        self.spec_inner().eq_spec(&other.spec_inner())
    }
}

impl<T: StableModel + PartialEq, R: SpecRule<T>> PartialEq for Refined<T, R> {
    #[inline]
    fn eq(&self, other: &Self) -> (r: bool) {
        self.as_inner() == other.as_inner()
    }
}

impl<T: StableModel + Eq, R: SpecRule<T>> Eq for Refined<T, R> {

}

#[cfg(verus_only)]
impl<T: StableModel + PartialOrd + PartialOrdSpec, R: SpecRule<T>> PartialOrdSpecImpl for Refined<
    T,
    R,
> {
    open spec fn obeys_partial_cmp_spec() -> bool {
        T::obeys_partial_cmp_spec()
    }

    open spec fn partial_cmp_spec(&self, other: &Self) -> Option<Ordering> {
        self.spec_inner().partial_cmp_spec(&other.spec_inner())
    }
}

impl<T: StableModel + PartialOrd, R: SpecRule<T>> PartialOrd for Refined<T, R> {
    #[inline]
    fn partial_cmp(&self, other: &Self) -> (r: Option<Ordering>) {
        self.as_inner().partial_cmp(other.as_inner())
    }
}

#[cfg(verus_only)]
impl<T: StableModel + Ord + OrdSpec, R: SpecRule<T>> OrdSpecImpl for Refined<T, R> {
    open spec fn obeys_cmp_spec() -> bool {
        T::obeys_cmp_spec()
    }

    open spec fn cmp_spec(&self, other: &Self) -> Ordering {
        self.spec_inner().cmp_spec(&other.spec_inner())
    }
}

impl<T: StableModel + Ord, R: SpecRule<T>> Ord for Refined<T, R> {
    #[inline]
    fn cmp(&self, other: &Self) -> (r: Ordering) {
        self.as_inner().cmp(other.as_inner())
    }
}

} // verus!
impl<T: StableModel + Debug, R: SpecRule<T>> Debug for Refined<T, R> {
    #[inline]
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        Debug::fmt(self.as_inner(), f)
    }
}

impl<T: StableModel + Display, R: SpecRule<T>> Display for Refined<T, R> {
    #[inline]
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        Display::fmt(self.as_inner(), f)
    }
}

impl<T: StableModel + Hash, R: SpecRule<T>> Hash for Refined<T, R> {
    #[inline]
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.as_inner().hash(state);
    }
}
