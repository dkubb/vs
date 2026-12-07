//! Layer 0 modeling, persistence, foreign-carrier wrapper, and rule traits
//! (`ARC-L0-01`, `ARC-L0-02`).

use crate::trusted_std::RuleMarker;
use core::cmp::Ordering;
use vstd::prelude::*;

verus! {

/// Logical specification model of a value (`ARC-L0-01`).
///
/// Local to `vs-core`, avoiding `vstd::View`'s orphan-rule and shallow
/// container limitations. All integer carriers model uniformly as `int`, and
/// containers such as `Vec<T: Model>` model deeply as `Seq<T::M>`.
pub trait Model {
    /// Abstract mathematical representation of `Self`.
    type M;

    /// Project a runtime value into its abstract mathematical model.
    spec fn model(&self) -> Self::M;
}

/// Persistence marker for carriers whose logical model cannot change through
/// a shared reference `&self` (`VS-CORE-02`).
///
/// Built-in scalar and container carriers enforce immutability-through-`&self`
/// structurally (modulo generic element types), while [`Opaque<T>`] requires
/// `T: Copy` to block owned interior-mutability types (callers must still not
/// wrap shared references to interior-mutable state such as `&Cell<T>` or
/// `&Atomic*`). Unsealed so consumer structs may implement it under the
/// documented conditional persistence contract (never wrapping
/// interior-mutability types such as `Cell` or `RefCell`).
pub trait StableModel: Model {

}

/// Verified value-preserving clone (`VS-CORE-02`).
pub trait VerifiedClone: Model + Sized {
    /// Clone `self` while proving logical model equality.
    #[must_use]
    fn verified_clone(&self) -> (out: Self)
        ensures
            out.model() == self.model(),
    ;
}

/// Verified model-faithful equality (`VS-VERUS-02`).
pub trait VerifiedEq: Model {
    /// Test equality with logical equivalence to model equality.
    fn verified_eq(&self, other: &Self) -> (eq: bool)
        ensures
            eq <==> (self.model() == other.model()),
    ;
}

/// Verified strict total ordering agreeing with [`Model`] (`VS-VERUS-02`).
pub trait VerifiedOrd: VerifiedEq {
    /// Strict mathematical order on the abstract model.
    spec fn spec_lt(a: Self::M, b: Self::M) -> bool;

    /// Irreflexivity: no value is strictly less than itself.
    proof fn lemma_ord_irreflexive(a: Self::M)
        ensures
            !Self::spec_lt(a, a),
    ;

    /// Transitivity of the strict order.
    proof fn lemma_ord_transitive(a: Self::M, b: Self::M, c: Self::M)
        requires
            Self::spec_lt(a, b),
            Self::spec_lt(b, c),
        ensures
            Self::spec_lt(a, c),
    ;

    /// Trichotomy / totality with respect to model equality.
    proof fn lemma_ord_total(a: Self::M, b: Self::M)
        ensures
            Self::spec_lt(a, b) || a == b || Self::spec_lt(b, a),
    ;

    /// Compare two values with exact correspondence to `Self::spec_lt`.
    fn verified_cmp(&self, other: &Self) -> (ord: Ordering)
        ensures
            (ord == Ordering::Less) <==> Self::spec_lt(self.model(), other.model()),
            (ord == Ordering::Equal) <==> (self.model() == other.model()),
            (ord == Ordering::Greater) <==> Self::spec_lt(other.model(), self.model()),
    ;
}

/// Zero-cost transparent wrapper enabling consumers to refine third-party
/// foreign types (such as `uuid::Uuid`) without hitting Rust's orphan rule
/// (`VS-CORE-04`).
///
/// Supplies [`StableModel`] and [`VerifiedClone`] ONLY when `T: Copy`: Rust
/// structurally forbids [`Copy`] on owned interior-mutability types
/// (`UnsafeCell`, `Cell`, `RefCell`, `Mutex`, atomics), while bitwise `Copy`
/// preserves exact identity. Because shared references are `Copy` and stable
/// Rust has no `Freeze` trait, callers must still uphold [`StableModel`]'s
/// immutability-through-`&self` contract by not wrapping shared references to
/// interior-mutable state (such as `&Cell<T>` or `&Atomic*`). Non-`Copy`
/// foreign types needing verified persistence, cloning, equality, or ordering
/// should use a local newtype with per-type evidence.
///
/// Owned interior-mutability types (such as [`core::cell::Cell`]) cannot
/// implement [`Copy`], so wrapping them in `Opaque` fails to satisfy
/// [`StableModel`] at compile time:
///
/// ```compile_fail
/// use core::cell::Cell;
/// use vs_core::{Check, Filter, Model, Opaque, Refined};
///
/// #[derive(Debug, PartialEq, Eq)]
/// struct BadErr;
/// impl Model for BadErr { type M = Self; }
///
/// struct Positive;
/// impl Check<Opaque<Cell<i32>>> for Positive {
///     type Error = BadErr;
///     fn check(v: &Opaque<Cell<i32>>) -> Result<(), BadErr> {
///         if v.0.get() > 0 { Ok(()) } else { Err(BadErr) }
///     }
/// }
///
/// let _ = Refined::<Opaque<Cell<i32>>, Filter<Positive>>::try_new(Opaque(Cell::new(1)));
/// ```
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[verifier::allow(autoderive_clone_without_spec)]
#[repr(transparent)]
pub struct Opaque<T>(pub T);

impl<T> Model for Opaque<T> {
    type M = T;

    open spec fn model(&self) -> T {
        self.0
    }
}

impl<T: Copy> StableModel for Opaque<T> {

}

impl<T: Copy> VerifiedClone for Opaque<T> {
    #[inline]
    fn verified_clone(&self) -> (out: Self) {
        *self
    }
}

/// Mathematical specification of a narrowing rule (`VS-CORE-01`, `VS-VERUS-02`).
///
/// Carries NO `'static` bound (`VS-CORE-04`) so borrowed carriers such as
/// `&str` and `Vec<&str>` are first-class.
pub trait SpecRule<T: StableModel>: Sized {
    /// Structured typed rejection error carrying an injective [`Model`].
    type Error: Model;

    /// Rule-level well-formedness (e.g., `MIN <= MAX` and carrier-width fit).
    spec fn rule_wf() -> bool;

    /// `true` iff this rule is a pure identity-preserving filter (`out == raw`).
    open spec fn is_pure_filter() -> bool {
        false
    }

    /// Admissible raw-input predicate `adm(Self)`.
    spec fn spec_admits(raw: T::M) -> bool;

    /// Deterministic canonicalisation function on raw inputs.
    spec fn spec_canon(raw: T::M) -> T::M;

    /// Exact carried-set predicate `carried(Self)` (fixed points of `spec_canon`
    /// within `spec_admits`).
    spec fn spec_carried(val: T::M) -> bool;

    /// Deterministic rejection error model for inadmissible inputs.
    spec fn spec_error(raw: T::M) -> <Self::Error as Model>::M;

    /// Soundness: canonicalising any admissible input lands in `carried(Self)`.
    proof fn lemma_canon_carried(raw: T::M)
        requires
            Self::rule_wf(),
            Self::spec_admits(raw),
        ensures
            Self::spec_carried(Self::spec_canon(raw)),
    ;

    /// Containment: every carried value is admissible (`carried ⊆ adm`).
    proof fn lemma_carried_admits(val: T::M)
        requires
            Self::rule_wf(),
            Self::spec_carried(val),
        ensures
            Self::spec_admits(val),
    ;

    /// Idempotence: carried values are fixed points of `spec_canon`.
    proof fn lemma_carried_idempotent(val: T::M)
        requires
            Self::rule_wf(),
            Self::spec_carried(val),
        ensures
            Self::spec_canon(val) == val,
    ;
}

/// Executable narrowing morphism paired with its [`SpecRule`] contract
/// (`VS-CORE-01`, `VS-VERUS-02`).
pub trait Rule<T: StableModel>: SpecRule<T> {
    /// Narrow `raw` into `carried(Self)` or return the deterministic typed error.
    ///
    /// # Errors
    ///
    /// Returns `Self::Error` when `raw` is not admissible under this rule.
    fn refine(raw: T) -> (res: Result<T, Self::Error>)
        requires
            Self::rule_wf(),
        ensures
            res.is_ok() <==> Self::spec_admits(raw.model()),
            match res {
                Ok(out) => out.model() == Self::spec_canon(raw.model()) && Self::spec_carried(
                    out.model(),
                ) && (Self::is_pure_filter() ==> out == raw),
                Err(e) => e.model() == Self::spec_error(raw.model()),
            },
    ;

    /// By-value boolean projection of [`Self::refine`].
    #[inline]
    fn accepts(raw: T) -> (ok: bool)
        requires
            Self::rule_wf(),
        ensures
            ok <==> Self::spec_admits(raw.model()),
    {
        Self::refine(raw).is_ok()
    }
}

/// Borrowed-predicate escape hatch for consumer custom filters and `record!`
/// (`ARC-L0-02`).
///
/// Because [`Check::check`] only borrows `&T`, the library-owned [`Filter<P>`]
/// adapter returns `Ok(raw)` verbatim, guaranteeing [`crate::kernel::laws::PureFilter`]
/// purity by construction even in ordinary non-Verus Rust builds.
pub trait Check<T: StableModel>: Sized {
    /// Structured typed rejection error carrying an injective [`Model`].
    type Error: Model;

    /// Predicate well-formedness.
    spec fn rule_wf() -> bool;

    /// Admissible input predicate.
    spec fn spec_admits(raw: T::M) -> bool;

    /// Deterministic rejection error model for inadmissible inputs.
    spec fn spec_error(raw: T::M) -> <Self::Error as Model>::M;

    /// Validate `v` by shared borrow without mutating or canonicalising it.
    ///
    /// # Errors
    ///
    /// Returns `Self::Error` when `v` violates the predicate.
    fn check(v: &T) -> (res: Result<(), Self::Error>)
        requires
            Self::rule_wf(),
        ensures
            res.is_ok() <==> Self::spec_admits(v.model()),
            match res {
                Ok(()) => true,
                Err(e) => e.model() == Self::spec_error(v.model()),
            },
    ;
}

/// Library-owned adapter turning any `P: Check<T>` into a verified
/// [`Rule<T>`] and sealed [`crate::kernel::laws::PureFilter<T>`].
#[verifier::reject_recursive_types(P)]
pub struct Filter<P>(RuleMarker<P>);

impl<T: StableModel, P: Check<T>> SpecRule<T> for Filter<P> {
    type Error = P::Error;

    open spec fn rule_wf() -> bool {
        P::rule_wf()
    }

    open spec fn is_pure_filter() -> bool {
        true
    }

    open spec fn spec_admits(raw: T::M) -> bool {
        P::spec_admits(raw)
    }

    open spec fn spec_canon(raw: T::M) -> T::M {
        raw
    }

    open spec fn spec_carried(val: T::M) -> bool {
        P::spec_admits(val)
    }

    open spec fn spec_error(raw: T::M) -> <P::Error as Model>::M {
        P::spec_error(raw)
    }

    proof fn lemma_canon_carried(raw: T::M) {
    }

    proof fn lemma_carried_admits(val: T::M) {
    }

    proof fn lemma_carried_idempotent(val: T::M) {
    }
}

impl<T: StableModel, P: Check<T>> Rule<T> for Filter<P> {
    #[inline]
    fn refine(value: T) -> (res: Result<T, P::Error>) {
        match P::check(&value) {
            Ok(()) => Ok(value),
            Err(err) => Err(err),
        }
    }
}

} // verus!
