//! Layer 1 core generic composition operators, whole-pipeline idempotence
//! compatibility traits, and coherence-safe error lifts (`ARC-L1-05`,
//! `VS-CORE-01`, `VS-API-01`, `VS-VERUS-02`, `VS-VERUS-04`, `VS-VERUS-05`).
//!
//! This module provides:
//!
//! - Homogeneous conjunction and disjunction: [`And`], [`Or`], and n-ary
//!   tuple forms [`All`] and [`Any`] (arities `2..=8`).
//! - Whole-pipeline idempotence guards: sealed [`PipelineCompatible`] (with a
//!   blanket proved impl whenever the right operand is a [`PureFilter`]) and
//!   sealed [`OrCompatible`] (with a blanket proved impl whenever the left
//!   operand is a [`PureFilter`]).
//! - Proof-carrying error mapping: [`MapErr`], which constructs
//!   [`Rejected`] exclusively upon `Err` from the inner [`Rule::refine`].
//! - Coherence-safe heterogeneous error lifting: [`ErrorLift`], [`IdLift`],
//!   [`LiftErr`], [`AndLift`], and n-ary [`AllLift`] (arities `2..=8`),
//!   avoiding overlapping blanket `From` conflicts when error type parameters
//!   instantiate to `Infallible`.

use crate::kernel::carrier::Refined;
use crate::kernel::laws::{PureFilter, Rejected, VerifiedErrorMapper};
use crate::kernel::sealed::PureSealed;
use crate::kernel::traits::{Model, Rule, SpecRule, StableModel, VerifiedClone};
pub use crate::primitive::numeric::{Not, Xor};
use crate::trusted_std::RuleMarker;
use core::convert::Infallible;
use vstd::prelude::*;

verus! {

pub(crate) mod sealed {
    use crate::kernel::traits::{SpecRule, StableModel};

    /// Sealed supertrait across `(Self, T, B)` for [`super::PipelineCompatible`].
    pub trait PipelineSealed<T: StableModel, B: SpecRule<T>> {

    }

    /// Sealed supertrait across `(Self, T, B)` for [`super::OrCompatible`].
    pub trait OrSealed<T: StableModel, B: SpecRule<T>> {

    }

}

// ─── Injective Models for error plumbing (`[E; N]` and `Infallible`) ────────
impl<E: Model, const N: usize> Model for [E; N] {
    type M = Seq<E::M>;

    open spec fn model(&self) -> Seq<E::M> {
        Seq::new(self@.len(), |i: int| self@[i].model())
    }
}

impl Model for Infallible {
    type M = Self;

    open spec fn model(&self) -> Self {
        *self
    }
}

// ─── Sealed compatibility traits ─────────────────────────────────────────────
/// Sealed whole-pipeline idempotence contract for sequential composition
/// `Self` followed by `B` over carrier `T` (`VS-CORE-01`, `ARC-L1-05`).
///
/// Proves that whenever `mid` is carried by `Self` and admitted by `B`, the
/// canonicalised output `y = B::spec_canon(mid)` remains a fixed point of BOTH
/// stages (`Self::spec_carried(y)` and `B::spec_carried(y)`).
///
/// Implemented automatically whenever `B: PureFilter<T>` for any
/// `Self: SpecRule<T>`. Compositions that could break whole-pipeline
/// idempotence (such as a length check followed by a length-changing
/// canonicaliser) have no implementation and are rejected at compile time.
///
/// Sealed across the full `(Self, T, B)` triple so external crates cannot
/// forge unsound sequential compositions in ordinary non-Verus Rust builds:
///
/// ```compile_fail
/// use vs_core::{Check, Filter, Model, PipelineCompatible, Rule, SpecRule};
///
/// #[derive(Debug, PartialEq, Eq)]
/// struct ErrTag;
/// impl Model for ErrTag { type M = Self; }
///
/// struct Canon;
/// impl SpecRule<i32> for Canon { type Error = ErrTag; }
/// impl Rule<i32> for Canon {
///     fn refine(raw: i32) -> Result<i32, ErrTag> { Ok(raw.abs()) }
/// }
///
/// struct Pos;
/// impl Check<i32> for Pos {
///     type Error = ErrTag;
///     fn check(v: &i32) -> Result<(), ErrTag> {
///         if *v > 0 { Ok(()) } else { Err(ErrTag) }
///     }
/// }
///
/// impl PipelineCompatible<i32, Canon> for Filter<Pos> {}
/// ```
pub trait PipelineCompatible<T: StableModel, B: SpecRule<T>>: SpecRule<T> + sealed::PipelineSealed<
    T,
    B,
> {
    /// Proves that canonicalising a `Self`-carried, `B`-admitted value through
    /// `B` preserves `Self::spec_carried` and leaves a fixed point of both stages.
    proof fn lemma_pipeline_compatible(mid: T::M)
        requires
            Self::rule_wf(),
            B::rule_wf(),
            Self::spec_carried(mid),
            B::spec_admits(mid),
        ensures
            Self::spec_carried(B::spec_canon(mid)),
            Self::spec_admits(B::spec_canon(mid)),
            Self::spec_canon(B::spec_canon(mid)) == B::spec_canon(mid),
            B::spec_carried(B::spec_canon(mid)),
            B::spec_admits(B::spec_canon(mid)),
            B::spec_canon(B::spec_canon(mid)) == B::spec_canon(mid),
    ;
}

impl<T: StableModel, A: SpecRule<T>, B: PureFilter<T>> sealed::PipelineSealed<T, B> for A {

}

impl<T: StableModel, A: SpecRule<T>, B: PureFilter<T>> PipelineCompatible<T, B> for A {
    proof fn lemma_pipeline_compatible(mid: T::M) {
        B::lemma_pure_filter(mid);
        A::lemma_carried_admits(mid);
        A::lemma_carried_idempotent(mid);
    }
}

/// Sealed disjunction idempotence contract for `Self` tried before `B` over
/// carrier `T` (`VS-CORE-01`, `ARC-L1-05`).
///
/// Proves that any value carried by `B` which also falls inside
/// `Self::spec_admits` is already a fixed point of `Self::spec_canon`, so
/// re-running `Or<Self, B>` on a `B`-canonicalised value never alters it even
/// if the canonicalised output crosses into `Self`'s admissible set.
///
/// Implemented automatically whenever `Self: PureFilter<T>` for any
/// `B: SpecRule<T>` (including canonicalising right-hand operands).
///
/// Sealed across the full `(Self, T, B)` triple so external crates cannot
/// forge unsound disjunctions in ordinary non-Verus Rust builds:
///
/// ```compile_fail
/// use vs_core::{Check, Filter, Model, OrCompatible, Rule, SpecRule};
///
/// #[derive(Debug, PartialEq, Eq)]
/// struct ErrTag;
/// impl Model for ErrTag { type M = Self; }
///
/// struct Canon;
/// impl SpecRule<i32> for Canon { type Error = ErrTag; }
/// impl Rule<i32> for Canon {
///     fn refine(raw: i32) -> Result<i32, ErrTag> { Ok(raw.abs()) }
/// }
///
/// struct Pos;
/// impl Check<i32> for Pos {
///     type Error = ErrTag;
///     fn check(v: &i32) -> Result<(), ErrTag> {
///         if *v > 0 { Ok(()) } else { Err(ErrTag) }
///     }
/// }
///
/// impl OrCompatible<i32, Filter<Pos>> for Canon {}
/// ```
pub trait OrCompatible<T: StableModel + VerifiedClone, B: SpecRule<T>>: Rule<T> + sealed::OrSealed<
    T,
    B,
> {
    /// Proves that any value carried by `B` and admitted by `Self` is a fixed
    /// point of `Self::spec_canon`.
    proof fn lemma_or_compatible(val: T::M)
        requires
            Self::rule_wf(),
            B::rule_wf(),
            B::spec_carried(val),
            Self::spec_admits(val),
        ensures
            Self::spec_canon(val) == val,
    ;

    /// Attempt `Self::refine` while preserving the exact original `raw` on
    /// rejection (and returning `raw` unchanged when `Self` is a pure filter),
    /// enabling `Or` and `Any` to prove `out == raw` for pure compositions
    /// without requiring structural equality from [`VerifiedClone`].
    ///
    /// # Errors
    ///
    /// Returns `(Self::Error, raw)` when `Self` rejects `raw`.
    fn try_left(raw: T) -> (res: Result<T, (Self::Error, T)>)
        requires
            Self::rule_wf(),
        ensures
            res.is_ok() <==> Self::spec_admits(raw.model()),
            match res {
                Ok(out) => out.model() == Self::spec_canon(raw.model()) && Self::spec_carried(
                    out.model(),
                ) && (Self::is_pure_filter() ==> out == raw),
                Err((e, orig)) => e.model() == Self::spec_error(raw.model()) && orig == raw,
            },
    ;
}

impl<T: StableModel + VerifiedClone, A: PureFilter<T>, B: SpecRule<T>> sealed::OrSealed<
    T,
    B,
> for A {

}

impl<T: StableModel + VerifiedClone, A: PureFilter<T>, B: SpecRule<T>> OrCompatible<T, B> for A {
    proof fn lemma_or_compatible(val: T::M) {
        A::lemma_pure_filter(val);
    }

    #[inline]
    fn try_left(raw: T) -> (res: Result<T, (A::Error, T)>) {
        let snapshot = raw.verified_clone();
        match A::refine(snapshot) {
            Ok(_accepted) => {
                proof {
                    A::lemma_pure_filter(raw.model());
                }
                Ok(raw)
            },
            Err(err) => Err((err, raw)),
        }
    }
}

// ─── Binary `And<A, B>` ──────────────────────────────────────────────────────
/// Sequential conjunction: `A` runs first, and on success its (possibly
/// canonicalised) output is passed to `B` (`VS-CORE-01`, `VS-API-01`).
///
/// Requires `A: PipelineCompatible<T, B>` so the composed pipeline is proved
/// idempotent on every carried output. Both operands share `Error = E`,
/// keeping the error surface flat.
///
/// # Examples
///
/// A canonicalising rule followed by a pure filter (`Filter<P>`) compiles and
/// executes cleanly:
///
/// ```
/// use vs_core::{And, Check, Filter, Model, Refined, Rule, SpecRule};
///
/// #[derive(Debug, PartialEq, Eq)]
/// enum NumErr { Zero, TooLarge }
/// impl Model for NumErr { type M = Self; }
///
/// struct AbsNonZero;
/// impl SpecRule<i32> for AbsNonZero { type Error = NumErr; }
/// impl Rule<i32> for AbsNonZero {
///     fn refine(raw: i32) -> Result<i32, NumErr> {
///         if raw == 0 || raw == i32::MIN { Err(NumErr::Zero) } else { Ok(raw.abs()) }
///     }
/// }
///
/// struct AtMostTen;
/// impl Check<i32> for AtMostTen {
///     type Error = NumErr;
///     fn check(v: &i32) -> Result<(), NumErr> {
///         if *v <= 10 { Ok(()) } else { Err(NumErr::TooLarge) }
///     }
/// }
///
/// type Clamped = And<AbsNonZero, Filter<AtMostTen>>;
/// let ok = Refined::<i32, Clamped>::try_new(-7).unwrap();
/// assert_eq!(*ok.as_inner(), 7);
/// assert_eq!(Refined::<i32, Clamped>::try_new(-20).unwrap_err(), NumErr::TooLarge);
/// ```
///
/// Reversing the order (placing a non-pure canonicaliser on the right) is
/// rejected at compile time because no [`PipelineCompatible`] impl exists:
///
/// ```compile_fail
/// use vs_core::{And, Check, Filter, Model, Refined, Rule, SpecRule};
///
/// #[derive(Debug, PartialEq, Eq)]
/// enum NumErr { Zero, TooLarge }
/// impl Model for NumErr { type M = Self; }
///
/// struct AbsNonZero;
/// impl SpecRule<i32> for AbsNonZero { type Error = NumErr; }
/// impl Rule<i32> for AbsNonZero {
///     fn refine(raw: i32) -> Result<i32, NumErr> {
///         if raw == 0 || raw == i32::MIN { Err(NumErr::Zero) } else { Ok(raw.abs()) }
///     }
/// }
///
/// struct AtMostTen;
/// impl Check<i32> for AtMostTen {
///     type Error = NumErr;
///     fn check(v: &i32) -> Result<(), NumErr> {
///         if *v <= 10 { Ok(()) } else { Err(NumErr::TooLarge) }
///     }
/// }
///
/// type Invalid = And<Filter<AtMostTen>, AbsNonZero>;
/// let _ = Refined::<i32, Invalid>::try_new(-7);
/// ```
#[verifier::reject_recursive_types(A)]
#[verifier::reject_recursive_types(B)]
pub struct And<A, B>(RuleMarker<(A, B)>);

impl<
    T: StableModel,
    A: SpecRule<T> + PipelineCompatible<T, B>,
    B: SpecRule<T, Error = <A as SpecRule<T>>::Error>,
> SpecRule<T> for And<A, B> {
    type Error = <A as SpecRule<T>>::Error;

    open spec fn rule_wf() -> bool {
        A::rule_wf() && B::rule_wf()
    }

    open spec fn is_pure_filter() -> bool {
        A::is_pure_filter() && B::is_pure_filter()
    }

    open spec fn spec_admits(raw: T::M) -> bool {
        A::spec_admits(raw) && B::spec_admits(A::spec_canon(raw))
    }

    open spec fn spec_canon(raw: T::M) -> T::M {
        B::spec_canon(A::spec_canon(raw))
    }

    open spec fn spec_carried(val: T::M) -> bool {
        A::spec_carried(val) && B::spec_carried(val)
    }

    open spec fn spec_error(raw: T::M) -> <<A as SpecRule<T>>::Error as Model>::M {
        if !A::spec_admits(raw) {
            A::spec_error(raw)
        } else {
            B::spec_error(A::spec_canon(raw))
        }
    }

    proof fn lemma_canon_carried(raw: T::M) {
        let mid = A::spec_canon(raw);
        A::lemma_canon_carried(raw);
        <A as PipelineCompatible<T, B>>::lemma_pipeline_compatible(mid);
    }

    proof fn lemma_carried_admits(val: T::M) {
        A::lemma_carried_admits(val);
        A::lemma_carried_idempotent(val);
        B::lemma_carried_admits(val);
    }

    proof fn lemma_carried_idempotent(val: T::M) {
        A::lemma_carried_idempotent(val);
        B::lemma_carried_idempotent(val);
    }
}

impl<
    T: StableModel,
    A: Rule<T> + PipelineCompatible<T, B>,
    B: Rule<T, Error = <A as SpecRule<T>>::Error>,
> Rule<T> for And<A, B> {
    #[inline]
    fn refine(raw: T) -> (res: Result<T, <A as SpecRule<T>>::Error>) {
        match A::refine(raw) {
            Ok(mid) => match B::refine(mid) {
                Ok(out) => {
                    proof {
                        <A as PipelineCompatible<T, B>>::lemma_pipeline_compatible(mid.model());
                    }
                    Ok(out)
                },
                Err(err) => Err(err),
            },
            Err(err) => Err(err),
        }
    }
}

impl<A, B> And<A, B> {
    /// Continue a verified [`And<A, B>`] pipeline from an already refined `A`
    /// carrier without re-running `A::refine` (`ARC-L1-05`, `ARC-L4-01`).
    ///
    /// # Errors
    ///
    /// Returns `B`'s error when `left` is rejected by `B::refine`.
    #[inline]
    pub fn refine_after_first<T: StableModel, E: Model>(left: Refined<T, A>) -> (res: Result<
        Refined<T, Self>,
        E,
    >) where A: SpecRule<T, Error = E> + PipelineCompatible<T, B>, B: Rule<T, Error = E>
        requires
            B::rule_wf(),
        ensures
            res.is_ok() <==> B::spec_admits(left.model()),
            match res {
                Ok(v) => v.model() == B::spec_canon(left.model()) && Self::spec_carried(v.model()),
                Err(e) => e.model() == B::spec_error(left.model()),
            },
    {
        let mid = left.into_inner();
        match B::refine(mid) {
            Ok(out) => {
                proof {
                    <A as PipelineCompatible<T, B>>::lemma_pipeline_compatible(mid.model());
                }
                Ok(Refined::<T, Self>::from_proven(out))
            },
            Err(err) => Err(err),
        }
    }
}

impl<
    T: StableModel,
    A: PureFilter<T>,
    B: PureFilter<T, Error = <A as SpecRule<T>>::Error>,
> PureSealed<T> for And<A, B> {

}

impl<
    T: StableModel,
    A: PureFilter<T>,
    B: PureFilter<T, Error = <A as SpecRule<T>>::Error>,
> PureFilter<T> for And<A, B> {
    proof fn lemma_pure_filter(x: T::M) {
        A::lemma_pure_filter(x);
        B::lemma_pure_filter(x);
    }
}

/// Whole-pipeline idempotence theorem for [`And<A, B>`] (`VS-CORE-01`).
///
/// Proves that for any admissible `raw`, the canonical output
/// `y = And::<A, B>::spec_canon(raw)` is carried, admitted, and a fixed point
/// of `And<A, B>`, `A`, and `B`.
pub proof fn lemma_and_whole_pipeline_idempotent<
    T: StableModel,
    E: Model,
    A: SpecRule<T, Error = E> + PipelineCompatible<T, B>,
    B: SpecRule<T, Error = E>,
>(raw: T::M)
    requires
        And::<A, B>::rule_wf(),
        And::<A, B>::spec_admits(raw),
    ensures
        And::<A, B>::spec_carried(And::<A, B>::spec_canon(raw)),
        And::<A, B>::spec_admits(And::<A, B>::spec_canon(raw)),
        And::<A, B>::spec_canon(And::<A, B>::spec_canon(raw)) == And::<A, B>::spec_canon(raw),
        A::spec_carried(And::<A, B>::spec_canon(raw)),
        A::spec_admits(And::<A, B>::spec_canon(raw)),
        A::spec_canon(And::<A, B>::spec_canon(raw)) == And::<A, B>::spec_canon(raw),
        B::spec_carried(And::<A, B>::spec_canon(raw)),
        B::spec_admits(And::<A, B>::spec_canon(raw)),
        B::spec_canon(And::<A, B>::spec_canon(raw)) == And::<A, B>::spec_canon(raw),
{
    let mid = A::spec_canon(raw);
    let y = B::spec_canon(mid);
    A::lemma_canon_carried(raw);
    <A as PipelineCompatible<T, B>>::lemma_pipeline_compatible(mid);
    And::<A, B>::lemma_carried_admits(y);
    And::<A, B>::lemma_carried_idempotent(y);
}

// ─── Binary `Or<A, B>` ───────────────────────────────────────────────────────
/// Ordered disjunction: `A` is tried first, and if `A` rejects, `B` is tried
/// on the original input (`VS-CORE-01`, `VS-API-01`).
///
/// Requires `T: VerifiedClone` and `A: OrCompatible<T, B>` (automatically
/// satisfied whenever `A: PureFilter<T>`, even when `B` canonicalises). When
/// both operands reject, returns `[E; 2]` with `[left, right]` in order.
///
/// # Examples
///
/// A pure filter on the left combined with a canonicalising right operand
/// compiles and preserves idempotence even when the right operand's output
/// crosses into the left operand's admissible set:
///
/// ```
/// use vs_core::{Check, Filter, Model, Or, Refined, Rule, SpecRule};
///
/// #[derive(Debug, PartialEq, Eq)]
/// enum NumErr { OutOfRange, Zero }
/// impl Model for NumErr { type M = Self; }
///
/// struct ZeroToTen;
/// impl Check<i32> for ZeroToTen {
///     type Error = NumErr;
///     fn check(v: &i32) -> Result<(), NumErr> {
///         if *v >= 0 && *v <= 10 { Ok(()) } else { Err(NumErr::OutOfRange) }
///     }
/// }
///
/// struct AbsNonZero;
/// impl SpecRule<i32> for AbsNonZero { type Error = NumErr; }
/// impl Rule<i32> for AbsNonZero {
///     fn refine(raw: i32) -> Result<i32, NumErr> {
///         if raw == 0 || raw == i32::MIN { Err(NumErr::Zero) } else { Ok(raw.abs()) }
///     }
/// }
///
/// type Either = Or<Filter<ZeroToTen>, AbsNonZero>;
/// // `-5` fails left, is canonicalised by right to `5`, and re-running hits left cleanly:
/// let first = Refined::<i32, Either>::try_new(-5).unwrap();
/// assert_eq!(*first.as_inner(), 5);
/// let second = Refined::<i32, Either>::try_new(*first.as_inner()).unwrap();
/// assert_eq!(*second.as_inner(), 5);
/// ```
///
/// Placing a non-pure canonicaliser on the left is rejected at compile time:
///
/// ```compile_fail
/// use vs_core::{Check, Filter, Model, Or, Refined, Rule, SpecRule};
///
/// #[derive(Debug, PartialEq, Eq)]
/// enum NumErr { OutOfRange, Zero }
/// impl Model for NumErr { type M = Self; }
///
/// struct ZeroToTen;
/// impl Check<i32> for ZeroToTen {
///     type Error = NumErr;
///     fn check(v: &i32) -> Result<(), NumErr> {
///         if *v >= 0 && *v <= 10 { Ok(()) } else { Err(NumErr::OutOfRange) }
///     }
/// }
///
/// struct AbsNonZero;
/// impl SpecRule<i32> for AbsNonZero { type Error = NumErr; }
/// impl Rule<i32> for AbsNonZero {
///     fn refine(raw: i32) -> Result<i32, NumErr> {
///         if raw == 0 || raw == i32::MIN { Err(NumErr::Zero) } else { Ok(raw.abs()) }
///     }
/// }
///
/// type Invalid = Or<AbsNonZero, Filter<ZeroToTen>>;
/// let _ = Refined::<i32, Invalid>::try_new(-5);
/// ```
#[verifier::reject_recursive_types(A)]
#[verifier::reject_recursive_types(B)]
pub struct Or<A, B>(RuleMarker<(A, B)>);

impl<
    T: StableModel + VerifiedClone,
    A: OrCompatible<T, B>,
    B: SpecRule<T, Error = <A as SpecRule<T>>::Error>,
> SpecRule<T> for Or<A, B> {
    type Error = [<A as SpecRule<T>>::Error; 2];

    open spec fn rule_wf() -> bool {
        A::rule_wf() && B::rule_wf()
    }

    open spec fn is_pure_filter() -> bool {
        A::is_pure_filter() && B::is_pure_filter()
    }

    open spec fn spec_admits(raw: T::M) -> bool {
        A::spec_admits(raw) || B::spec_admits(raw)
    }

    open spec fn spec_canon(raw: T::M) -> T::M {
        if A::spec_admits(raw) {
            A::spec_canon(raw)
        } else {
            B::spec_canon(raw)
        }
    }

    open spec fn spec_carried(val: T::M) -> bool {
        A::spec_carried(val) || B::spec_carried(val)
    }

    open spec fn spec_error(raw: T::M) -> Seq<<<A as SpecRule<T>>::Error as Model>::M> {
        seq![A::spec_error(raw), B::spec_error(raw)]
    }

    proof fn lemma_canon_carried(raw: T::M) {
        if A::spec_admits(raw) {
            A::lemma_canon_carried(raw);
        } else {
            B::lemma_canon_carried(raw);
        }
    }

    proof fn lemma_carried_admits(val: T::M) {
        if A::spec_carried(val) {
            A::lemma_carried_admits(val);
        } else {
            B::lemma_carried_admits(val);
        }
    }

    proof fn lemma_carried_idempotent(val: T::M) {
        if A::spec_carried(val) {
            A::lemma_carried_admits(val);
            A::lemma_carried_idempotent(val);
        } else if A::spec_admits(val) {
            <A as OrCompatible<T, B>>::lemma_or_compatible(val);
        } else {
            B::lemma_carried_idempotent(val);
        }
    }
}

impl<
    T: StableModel + VerifiedClone,
    A: OrCompatible<T, B>,
    B: Rule<T, Error = <A as SpecRule<T>>::Error>,
> Rule<T> for Or<A, B> {
    #[inline]
    fn refine(raw: T) -> (res: Result<T, [<A as SpecRule<T>>::Error; 2]>) {
        let ghost raw_m = raw.model();
        match <A as OrCompatible<T, B>>::try_left(raw) {
            Ok(out) => Ok(out),
            Err((left, orig)) => match B::refine(orig) {
                Ok(out) => Ok(out),
                Err(right) => {
                    let errs = [left, right];
                    proof {
                        assert(errs.model() =~= seq![A::spec_error(raw_m), B::spec_error(raw_m)]);
                    }
                    Err(errs)
                },
            },
        }
    }
}

impl<
    T: StableModel + VerifiedClone,
    A: PureFilter<T>,
    B: PureFilter<T, Error = <A as SpecRule<T>>::Error>,
> PureSealed<T> for Or<A, B> {

}

impl<
    T: StableModel + VerifiedClone,
    A: PureFilter<T>,
    B: PureFilter<T, Error = <A as SpecRule<T>>::Error>,
> PureFilter<T> for Or<A, B> {
    proof fn lemma_pure_filter(x: T::M) {
        A::lemma_pure_filter(x);
        B::lemma_pure_filter(x);
    }
}

// ─── N-ary `All<TUPLE>` and `Any<TUPLE>` markers (arities 2..=8) ─────────────
/// N-ary sequential conjunction over a tuple of rules (arities `2..=8`,
/// `VS-API-01`, `VS-CORE-01`).
///
/// Every operand shares `Error = E`; operands run left-to-right, each
/// receiving the previous operand's canonicalised output under inductively
/// checked [`PipelineCompatible`] bounds.
#[verifier::reject_recursive_types(TUPLE)]
pub struct All<TUPLE>(RuleMarker<TUPLE>);

/// N-ary ordered disjunction over a tuple of rules (arities `2..=8`,
/// `VS-API-01`, `VS-CORE-01`).
///
/// Operands are tried left-to-right against the original input under
/// inductively checked [`OrCompatible`] bounds; the first acceptance wins.
/// If all `N` operands reject, returns `[E; N]` in operand order.
#[verifier::reject_recursive_types(TUPLE)]
pub struct Any<TUPLE>(RuleMarker<TUPLE>);

// ─── Proof-carrying `MapErr<R, M>` ───────────────────────────────────────────
/// Preserve a rule's admissible and carried sets while mapping rejections
/// through a proof-carrying [`VerifiedErrorMapper`] (`VS-VERUS-05`).
///
/// Constructs [`Rejected<T, R>`] exclusively when `R::refine` returns `Err`,
/// binding the error payload to the rejected raw input model so partial error
/// mappers can prove excluded variants unreachable under Verus.
#[verifier::reject_recursive_types(R)]
#[verifier::reject_recursive_types(M)]
pub struct MapErr<R, M>(RuleMarker<(R, M)>);

impl<T: StableModel, R: SpecRule<T>, M: VerifiedErrorMapper<T, R>> SpecRule<T> for MapErr<R, M> {
    type Error = M::Error;

    open spec fn rule_wf() -> bool {
        R::rule_wf()
    }

    open spec fn is_pure_filter() -> bool {
        R::is_pure_filter()
    }

    open spec fn spec_admits(raw: T::M) -> bool {
        R::spec_admits(raw)
    }

    open spec fn spec_canon(raw: T::M) -> T::M {
        R::spec_canon(raw)
    }

    open spec fn spec_carried(val: T::M) -> bool {
        R::spec_carried(val)
    }

    open spec fn spec_error(raw: T::M) -> <M::Error as Model>::M {
        M::spec_map_error(R::spec_error(raw))
    }

    proof fn lemma_canon_carried(raw: T::M) {
        R::lemma_canon_carried(raw);
    }

    proof fn lemma_carried_admits(val: T::M) {
        R::lemma_carried_admits(val);
    }

    proof fn lemma_carried_idempotent(val: T::M) {
        R::lemma_carried_idempotent(val);
    }
}

impl<T: StableModel, R: Rule<T>, M: VerifiedErrorMapper<T, R>> Rule<T> for MapErr<R, M> {
    #[cfg_attr(
        not(verus_only),
        expect(
            clippy::unreachable,
            reason = "Verus Ghost(...) constructor erases via unreachable!() in ordinary cargo"
        )
    )]
    #[inline]
    fn refine(raw: T) -> (res: Result<T, M::Error>) {
        let ghost raw_m = raw.model();
        match R::refine(raw) {
            Ok(out) => Ok(out),
            Err(err) => Err(M::map_error(Rejected::new(err, Ghost(raw_m)))),
        }
    }
}

impl<T: StableModel, R: PureFilter<T>, M: VerifiedErrorMapper<T, R>> PureSealed<T> for MapErr<
    R,
    M,
> {

}

impl<T: StableModel, R: PureFilter<T>, M: VerifiedErrorMapper<T, R>> PureFilter<T> for MapErr<
    R,
    M,
> {
    proof fn lemma_pure_filter(x: T::M) {
        R::lemma_pure_filter(x);
    }
}

impl<R, M> MapErr<R, M> {
    /// Narrow `raw` through `R` into `Refined<T, R>`, mapping any rejection
    /// through `M` via a proof-carrying [`Rejected`] witness (`VS-VERUS-05`,
    /// `ARC-L3-01`).
    ///
    /// Returns the unwrapped `Refined<T, R>` directly on success (preserving
    /// rule-specific methods and sealed `Implies` weakening) while proving
    /// that every error originates from a genuine `R::Error` value matching
    /// `R::spec_error(raw.model())`.
    ///
    /// # Errors
    ///
    /// Returns `M::Error` produced by `M::map_error` when `R` rejects `raw`.
    #[cfg_attr(
        not(verus_only),
        expect(
            clippy::unreachable,
            reason = "Verus Ghost(...) constructor erases via unreachable!() in ordinary cargo"
        )
    )]
    #[inline]
    pub fn try_new_refined<T: StableModel>(raw: T) -> (res: Result<Refined<T, R>, M::Error>) where
        R: Rule<T>,
        M: VerifiedErrorMapper<T, R>,

        requires
            R::rule_wf(),
        ensures
            res.is_ok() <==> R::spec_admits(raw.model()),
            match res {
                Ok(v) => v.model() == R::spec_canon(raw.model()) && R::spec_carried(v.model()),
                Err(e) => e.model() == M::spec_map_error(R::spec_error(raw.model())) && exists|
                    src_err: R::Error,
                |
                    src_err.model() == R::spec_error(raw.model()),
            },
    {
        let ghost raw_m = raw.model();
        match R::refine(raw) {
            Ok(inner) => Ok(Refined::from_proven(inner)),
            Err(src_err) => Err(M::map_error(Rejected::new(src_err, Ghost(raw_m)))),
        }
    }
}

// ─── Coherence-safe heterogeneous error lifting (`VS-API-01`, `ARC-L1-05`) ───
/// Explicit zero-sized error lift marker converting `Src` into `Dst`
/// (`VS-API-01`, `ARC-L1-05`).
///
/// Using explicit lift markers avoids overlapping blanket `From` coherence
/// conflicts when generic error parameters instantiate to `Infallible` (for
/// example, lifting `CollectionError<Infallible>` into `CollectionError<E>`
/// alongside identity lifts when `E = Infallible`).
pub trait ErrorLift<Src: Model, Dst: Model>: Sized {
    /// Deterministic specification-level error lift.
    spec fn spec_lift(src: Src::M) -> Dst::M;

    /// Lift `src` into `Dst` while preserving `Self::spec_lift`.
    #[must_use]
    fn lift(src: Src) -> (dst: Dst)
        ensures
            dst.model() == Self::spec_lift(src.model()),
    ;
}

/// Identity [`ErrorLift`] marker (`E -> E`, `ARC-L1-05`).
///
/// Coexists cleanly with concrete error lifts even when a target error's
/// generic parameter instantiates to `Infallible`.
pub struct IdLift;

impl<E: Model> ErrorLift<E, E> for IdLift {
    open spec fn spec_lift(src: E::M) -> E::M {
        src
    }

    #[inline]
    fn lift(src: E) -> (dst: E) {
        src
    }
}

/// Lift a single rule's error type into `E` via marker `L: ErrorLift<R::Error, E>`
/// (`ARC-L1-05`).
#[verifier::reject_recursive_types(R)]
#[verifier::reject_recursive_types(L)]
#[verifier::reject_recursive_types(E)]
pub struct LiftErr<R, L, E>(RuleMarker<(R, L, E)>);

impl<T: StableModel, E: Model, R: SpecRule<T>, L: ErrorLift<R::Error, E>> SpecRule<T> for LiftErr<
    R,
    L,
    E,
> {
    type Error = E;

    open spec fn rule_wf() -> bool {
        R::rule_wf()
    }

    open spec fn is_pure_filter() -> bool {
        R::is_pure_filter()
    }

    open spec fn spec_admits(raw: T::M) -> bool {
        R::spec_admits(raw)
    }

    open spec fn spec_canon(raw: T::M) -> T::M {
        R::spec_canon(raw)
    }

    open spec fn spec_carried(val: T::M) -> bool {
        R::spec_carried(val)
    }

    open spec fn spec_error(raw: T::M) -> E::M {
        L::spec_lift(R::spec_error(raw))
    }

    proof fn lemma_canon_carried(raw: T::M) {
        R::lemma_canon_carried(raw);
    }

    proof fn lemma_carried_admits(val: T::M) {
        R::lemma_carried_admits(val);
    }

    proof fn lemma_carried_idempotent(val: T::M) {
        R::lemma_carried_idempotent(val);
    }
}

impl<T: StableModel, E: Model, R: Rule<T>, L: ErrorLift<R::Error, E>> Rule<T> for LiftErr<R, L, E> {
    #[inline]
    fn refine(raw: T) -> (res: Result<T, E>) {
        match R::refine(raw) {
            Ok(out) => Ok(out),
            Err(err) => Err(L::lift(err)),
        }
    }
}

impl<R, L, E: Model> LiftErr<R, L, E> {
    /// Re-tag an already refined `R` carrier under `LiftErr<R, L, E>` without
    /// re-running `R::refine` (`ARC-L1-05`, `ARC-L4-01`).
    #[inline]
    #[must_use]
    pub fn from_inner_refined<T: StableModel>(inner: Refined<T, R>) -> (out: Refined<
        T,
        Self,
    >) where R: SpecRule<T>, L: ErrorLift<R::Error, E>
        ensures
            out.model() == inner.model(),
    {
        let raw = inner.into_inner();
        Refined::<T, Self>::from_proven(raw)
    }
}

impl<T: StableModel, E: Model, R: PureFilter<T>, L: ErrorLift<R::Error, E>> PureSealed<
    T,
> for LiftErr<R, L, E> {

}

impl<T: StableModel, E: Model, R: PureFilter<T>, L: ErrorLift<R::Error, E>> PureFilter<
    T,
> for LiftErr<R, L, E> {
    proof fn lemma_pure_filter(x: T::M) {
        R::lemma_pure_filter(x);
    }
}

/// Heterogeneous binary conjunction composing `A` (lifted via `LA`) followed
/// by `B` (lifted via `LB`) into a unified error type `E` (`VS-API-01`,
/// `ARC-L1-05`).
///
/// Requires `A: PipelineCompatible<T, B>` for whole-pipeline idempotence.
///
/// # Examples
///
/// ```
/// use vs_core::{AndLift, Check, ErrorLift, Filter, IdLift, Model, Refined};
///
/// #[derive(Debug, PartialEq, Eq)]
/// struct LeftErr;
/// impl Model for LeftErr { type M = Self; }
///
/// #[derive(Debug, PartialEq, Eq)]
/// enum CombinedErr { Left, Right }
/// impl Model for CombinedErr { type M = Self; }
///
/// struct LeftToCombined;
/// impl ErrorLift<LeftErr, CombinedErr> for LeftToCombined {
///     fn lift(_: LeftErr) -> CombinedErr { CombinedErr::Left }
/// }
///
/// struct Positive;
/// impl Check<i32> for Positive {
///     type Error = LeftErr;
///     fn check(v: &i32) -> Result<(), LeftErr> {
///         if *v > 0 { Ok(()) } else { Err(LeftErr) }
///     }
/// }
///
/// struct Small;
/// impl Check<i32> for Small {
///     type Error = CombinedErr;
///     fn check(v: &i32) -> Result<(), CombinedErr> {
///         if *v <= 10 { Ok(()) } else { Err(CombinedErr::Right) }
///     }
/// }
///
/// type Rule = AndLift<Filter<Positive>, LeftToCombined, Filter<Small>, IdLift, CombinedErr>;
/// assert_eq!(*Refined::<i32, Rule>::try_new(5).unwrap().as_inner(), 5);
/// assert_eq!(Refined::<i32, Rule>::try_new(0).unwrap_err(), CombinedErr::Left);
/// assert_eq!(Refined::<i32, Rule>::try_new(20).unwrap_err(), CombinedErr::Right);
/// ```
#[verifier::reject_recursive_types(A)]
#[verifier::reject_recursive_types(LA)]
#[verifier::reject_recursive_types(B)]
#[verifier::reject_recursive_types(LB)]
#[verifier::reject_recursive_types(E)]
pub struct AndLift<A, LA, B, LB, E>(RuleMarker<(A, LA, B, LB, E)>);

impl<
    T: StableModel,
    E: Model,
    A: SpecRule<T> + PipelineCompatible<T, B>,
    LA: ErrorLift<A::Error, E>,
    B: SpecRule<T>,
    LB: ErrorLift<B::Error, E>,
> SpecRule<T> for AndLift<A, LA, B, LB, E> {
    type Error = E;

    open spec fn rule_wf() -> bool {
        A::rule_wf() && B::rule_wf()
    }

    open spec fn is_pure_filter() -> bool {
        A::is_pure_filter() && B::is_pure_filter()
    }

    open spec fn spec_admits(raw: T::M) -> bool {
        A::spec_admits(raw) && B::spec_admits(A::spec_canon(raw))
    }

    open spec fn spec_canon(raw: T::M) -> T::M {
        B::spec_canon(A::spec_canon(raw))
    }

    open spec fn spec_carried(val: T::M) -> bool {
        A::spec_carried(val) && B::spec_carried(val)
    }

    open spec fn spec_error(raw: T::M) -> E::M {
        if !A::spec_admits(raw) {
            LA::spec_lift(A::spec_error(raw))
        } else {
            LB::spec_lift(B::spec_error(A::spec_canon(raw)))
        }
    }

    proof fn lemma_canon_carried(raw: T::M) {
        let mid = A::spec_canon(raw);
        A::lemma_canon_carried(raw);
        <A as PipelineCompatible<T, B>>::lemma_pipeline_compatible(mid);
    }

    proof fn lemma_carried_admits(val: T::M) {
        A::lemma_carried_admits(val);
        A::lemma_carried_idempotent(val);
        B::lemma_carried_admits(val);
    }

    proof fn lemma_carried_idempotent(val: T::M) {
        A::lemma_carried_idempotent(val);
        B::lemma_carried_idempotent(val);
    }
}

impl<
    T: StableModel,
    E: Model,
    A: Rule<T> + PipelineCompatible<T, B>,
    LA: ErrorLift<A::Error, E>,
    B: Rule<T>,
    LB: ErrorLift<B::Error, E>,
> Rule<T> for AndLift<A, LA, B, LB, E> {
    #[inline]
    fn refine(raw: T) -> (res: Result<T, E>) {
        match A::refine(raw) {
            Ok(mid) => match B::refine(mid) {
                Ok(out) => {
                    proof {
                        <A as PipelineCompatible<T, B>>::lemma_pipeline_compatible(mid.model());
                    }
                    Ok(out)
                },
                Err(err) => Err(LB::lift(err)),
            },
            Err(err) => Err(LA::lift(err)),
        }
    }
}

impl<A, LA, B, LB, E: Model> AndLift<A, LA, B, LB, E> {
    /// Continue a verified [`AndLift`] pipeline from an already refined `A`
    /// carrier without re-running `A::refine`, lifting any `B` rejection via
    /// `LB` (`ARC-L1-05`, `ARC-L4-01`).
    ///
    /// # Errors
    ///
    /// Returns `LB::lift(err)` when `left` is rejected by `B::refine`.
    #[inline]
    pub fn refine_after_first<T: StableModel>(left: Refined<T, A>) -> (res: Result<
        Refined<T, Self>,
        E,
    >) where
        A: SpecRule<T> + PipelineCompatible<T, B>,
        LA: ErrorLift<A::Error, E>,
        B: Rule<T>,
        LB: ErrorLift<B::Error, E>,

        requires
            B::rule_wf(),
        ensures
            res.is_ok() <==> B::spec_admits(left.model()),
            match res {
                Ok(v) => v.model() == B::spec_canon(left.model()) && Self::spec_carried(v.model()),
                Err(e) => e.model() == LB::spec_lift(B::spec_error(left.model())),
            },
    {
        let mid = left.into_inner();
        match B::refine(mid) {
            Ok(out) => {
                proof {
                    <A as PipelineCompatible<T, B>>::lemma_pipeline_compatible(mid.model());
                }
                Ok(Refined::<T, Self>::from_proven(out))
            },
            Err(err) => Err(LB::lift(err)),
        }
    }
}

impl<
    T: StableModel,
    E: Model,
    A: PureFilter<T>,
    LA: ErrorLift<A::Error, E>,
    B: PureFilter<T>,
    LB: ErrorLift<B::Error, E>,
> PureSealed<T> for AndLift<A, LA, B, LB, E> {

}

impl<
    T: StableModel,
    E: Model,
    A: PureFilter<T>,
    LA: ErrorLift<A::Error, E>,
    B: PureFilter<T>,
    LB: ErrorLift<B::Error, E>,
> PureFilter<T> for AndLift<A, LA, B, LB, E> {
    proof fn lemma_pure_filter(x: T::M) {
        A::lemma_pure_filter(x);
        B::lemma_pure_filter(x);
    }
}

/// N-ary heterogeneous sequential conjunction over a tuple of `(Rule, Lift)`
/// pairs targeting a unified error type `E` (arities `2..=8`, `VS-API-01`,
/// `ARC-L1-05`).
///
/// Written `AllLift<((R1, L1), (R2, L2), ...), E>`.
#[verifier::reject_recursive_types(PAIRS)]
#[verifier::reject_recursive_types(E)]
pub struct AllLift<PAIRS, E>(RuleMarker<(PAIRS, E)>);

// ─── Base arity 2 for `All`, `Any`, and `AllLift` ───────────────────────────
impl<
    T: StableModel,
    R1: SpecRule<T> + PipelineCompatible<T, R2>,
    R2: SpecRule<T, Error = <R1 as SpecRule<T>>::Error>,
> SpecRule<T> for All<(R1, R2)> {
    type Error = <R1 as SpecRule<T>>::Error;

    open spec fn rule_wf() -> bool {
        R1::rule_wf() && R2::rule_wf()
    }

    open spec fn is_pure_filter() -> bool {
        R1::is_pure_filter() && R2::is_pure_filter()
    }

    open spec fn spec_admits(raw: T::M) -> bool {
        R1::spec_admits(raw) && R2::spec_admits(R1::spec_canon(raw))
    }

    open spec fn spec_canon(raw: T::M) -> T::M {
        R2::spec_canon(R1::spec_canon(raw))
    }

    open spec fn spec_carried(val: T::M) -> bool {
        R1::spec_carried(val) && R2::spec_carried(val)
    }

    open spec fn spec_error(raw: T::M) -> <<R1 as SpecRule<T>>::Error as Model>::M {
        if !R1::spec_admits(raw) {
            R1::spec_error(raw)
        } else {
            R2::spec_error(R1::spec_canon(raw))
        }
    }

    proof fn lemma_canon_carried(raw: T::M) {
        let mid = R1::spec_canon(raw);
        R1::lemma_canon_carried(raw);
        <R1 as PipelineCompatible<T, R2>>::lemma_pipeline_compatible(mid);
    }

    proof fn lemma_carried_admits(val: T::M) {
        R1::lemma_carried_admits(val);
        R1::lemma_carried_idempotent(val);
        R2::lemma_carried_admits(val);
    }

    proof fn lemma_carried_idempotent(val: T::M) {
        R1::lemma_carried_idempotent(val);
        R2::lemma_carried_idempotent(val);
    }
}

impl<
    T: StableModel,
    R1: Rule<T> + PipelineCompatible<T, R2>,
    R2: Rule<T, Error = <R1 as SpecRule<T>>::Error>,
> Rule<T> for All<(R1, R2)> {
    #[inline]
    fn refine(raw: T) -> (res: Result<T, <R1 as SpecRule<T>>::Error>) {
        match R1::refine(raw) {
            Ok(mid) => match R2::refine(mid) {
                Ok(out) => {
                    proof {
                        <R1 as PipelineCompatible<T, R2>>::lemma_pipeline_compatible(mid.model());
                    }
                    Ok(out)
                },
                Err(err) => Err(err),
            },
            Err(err) => Err(err),
        }
    }
}

impl<R1, R2> All<(R1, R2)> {
    /// Continue a verified 2-ary [`All`] pipeline from an already refined `R1`
    /// carrier without re-running `R1::refine` (`ARC-L1-05`, `ARC-L4-01`).
    ///
    /// # Errors
    ///
    /// Returns `R2`'s error when `first` is rejected by `R2::refine`.
    #[inline]
    pub fn refine_after_first<T: StableModel, E: Model>(first: Refined<T, R1>) -> (res: Result<
        Refined<T, Self>,
        E,
    >) where R1: SpecRule<T, Error = E> + PipelineCompatible<T, R2>, R2: Rule<T, Error = E>
        requires
            Self::rule_wf(),
        ensures
            res.is_ok() <==> R2::spec_admits(first.model()),
            match res {
                Ok(v) => v.model() == R2::spec_canon(first.model()) && Self::spec_carried(
                    v.model(),
                ),
                Err(e) => e.model() == R2::spec_error(first.model()),
            },
    {
        let mid = first.into_inner();
        match R2::refine(mid) {
            Ok(out) => {
                proof {
                    <R1 as PipelineCompatible<T, R2>>::lemma_pipeline_compatible(mid.model());
                }
                Ok(Refined::<T, Self>::from_proven(out))
            },
            Err(err) => Err(err),
        }
    }
}

impl<
    T: StableModel,
    R1: PureFilter<T>,
    R2: PureFilter<T, Error = <R1 as SpecRule<T>>::Error>,
> PureSealed<T> for All<(R1, R2)> {

}

impl<
    T: StableModel,
    R1: PureFilter<T>,
    R2: PureFilter<T, Error = <R1 as SpecRule<T>>::Error>,
> PureFilter<T> for All<(R1, R2)> {
    proof fn lemma_pure_filter(x: T::M) {
        R1::lemma_pure_filter(x);
        R2::lemma_pure_filter(x);
    }
}

impl<
    T: StableModel + VerifiedClone,
    R1: OrCompatible<T, R2>,
    R2: SpecRule<T, Error = <R1 as SpecRule<T>>::Error>,
> SpecRule<T> for Any<(R1, R2)> {
    type Error = [<R1 as SpecRule<T>>::Error; 2];

    open spec fn rule_wf() -> bool {
        R1::rule_wf() && R2::rule_wf()
    }

    open spec fn is_pure_filter() -> bool {
        R1::is_pure_filter() && R2::is_pure_filter()
    }

    open spec fn spec_admits(raw: T::M) -> bool {
        R1::spec_admits(raw) || R2::spec_admits(raw)
    }

    open spec fn spec_canon(raw: T::M) -> T::M {
        if R1::spec_admits(raw) {
            R1::spec_canon(raw)
        } else {
            R2::spec_canon(raw)
        }
    }

    open spec fn spec_carried(val: T::M) -> bool {
        R1::spec_carried(val) || R2::spec_carried(val)
    }

    open spec fn spec_error(raw: T::M) -> Seq<<<R1 as SpecRule<T>>::Error as Model>::M> {
        seq![R1::spec_error(raw), R2::spec_error(raw)]
    }

    proof fn lemma_canon_carried(raw: T::M) {
        if R1::spec_admits(raw) {
            R1::lemma_canon_carried(raw);
        } else {
            R2::lemma_canon_carried(raw);
        }
    }

    proof fn lemma_carried_admits(val: T::M) {
        if R1::spec_carried(val) {
            R1::lemma_carried_admits(val);
        } else {
            R2::lemma_carried_admits(val);
        }
    }

    proof fn lemma_carried_idempotent(val: T::M) {
        if R1::spec_carried(val) {
            R1::lemma_carried_admits(val);
            R1::lemma_carried_idempotent(val);
        } else if R1::spec_admits(val) {
            <R1 as OrCompatible<T, R2>>::lemma_or_compatible(val);
        } else {
            R2::lemma_carried_idempotent(val);
        }
    }
}

impl<
    T: StableModel + VerifiedClone,
    R1: OrCompatible<T, R2>,
    R2: Rule<T, Error = <R1 as SpecRule<T>>::Error>,
> Rule<T> for Any<(R1, R2)> {
    #[inline]
    fn refine(raw: T) -> (res: Result<T, [<R1 as SpecRule<T>>::Error; 2]>) {
        let ghost raw_m = raw.model();
        match <R1 as OrCompatible<T, R2>>::try_left(raw) {
            Ok(out) => Ok(out),
            Err((e1, orig)) => match R2::refine(orig) {
                Ok(out) => Ok(out),
                Err(e2) => {
                    let errs = [e1, e2];
                    proof {
                        assert(errs.model() =~= seq![R1::spec_error(raw_m), R2::spec_error(raw_m)]);
                    }
                    Err(errs)
                },
            },
        }
    }
}

impl<
    T: StableModel + VerifiedClone,
    R1: PureFilter<T>,
    R2: PureFilter<T, Error = <R1 as SpecRule<T>>::Error>,
> PureSealed<T> for Any<(R1, R2)> {

}

impl<
    T: StableModel + VerifiedClone,
    R1: PureFilter<T>,
    R2: PureFilter<T, Error = <R1 as SpecRule<T>>::Error>,
> PureFilter<T> for Any<(R1, R2)> {
    proof fn lemma_pure_filter(x: T::M) {
        R1::lemma_pure_filter(x);
        R2::lemma_pure_filter(x);
    }
}

impl<
    T: StableModel,
    E: Model,
    R1: SpecRule<T> + PipelineCompatible<T, R2>,
    L1: ErrorLift<R1::Error, E>,
    R2: SpecRule<T>,
    L2: ErrorLift<R2::Error, E>,
> SpecRule<T> for AllLift<((R1, L1), (R2, L2)), E> {
    type Error = E;

    open spec fn rule_wf() -> bool {
        R1::rule_wf() && R2::rule_wf()
    }

    open spec fn is_pure_filter() -> bool {
        R1::is_pure_filter() && R2::is_pure_filter()
    }

    open spec fn spec_admits(raw: T::M) -> bool {
        R1::spec_admits(raw) && R2::spec_admits(R1::spec_canon(raw))
    }

    open spec fn spec_canon(raw: T::M) -> T::M {
        R2::spec_canon(R1::spec_canon(raw))
    }

    open spec fn spec_carried(val: T::M) -> bool {
        R1::spec_carried(val) && R2::spec_carried(val)
    }

    open spec fn spec_error(raw: T::M) -> E::M {
        if !R1::spec_admits(raw) {
            L1::spec_lift(R1::spec_error(raw))
        } else {
            L2::spec_lift(R2::spec_error(R1::spec_canon(raw)))
        }
    }

    proof fn lemma_canon_carried(raw: T::M) {
        let mid = R1::spec_canon(raw);
        R1::lemma_canon_carried(raw);
        <R1 as PipelineCompatible<T, R2>>::lemma_pipeline_compatible(mid);
    }

    proof fn lemma_carried_admits(val: T::M) {
        R1::lemma_carried_admits(val);
        R1::lemma_carried_idempotent(val);
        R2::lemma_carried_admits(val);
    }

    proof fn lemma_carried_idempotent(val: T::M) {
        R1::lemma_carried_idempotent(val);
        R2::lemma_carried_idempotent(val);
    }
}

impl<
    T: StableModel,
    E: Model,
    R1: Rule<T> + PipelineCompatible<T, R2>,
    L1: ErrorLift<R1::Error, E>,
    R2: Rule<T>,
    L2: ErrorLift<R2::Error, E>,
> Rule<T> for AllLift<((R1, L1), (R2, L2)), E> {
    #[inline]
    fn refine(raw: T) -> (res: Result<T, E>) {
        match R1::refine(raw) {
            Ok(mid) => match R2::refine(mid) {
                Ok(out) => {
                    proof {
                        <R1 as PipelineCompatible<T, R2>>::lemma_pipeline_compatible(mid.model());
                    }
                    Ok(out)
                },
                Err(err) => Err(L2::lift(err)),
            },
            Err(err) => Err(L1::lift(err)),
        }
    }
}

impl<R1, L1, R2, L2, E: Model> AllLift<((R1, L1), (R2, L2)), E> {
    /// Continue a verified 2-ary [`AllLift`] pipeline from an already refined
    /// `R1` carrier without re-running `R1::refine` (`ARC-L1-05`, `ARC-L4-01`).
    ///
    /// # Errors
    ///
    /// Returns `L2::lift(err)` when `first` is rejected by `R2::refine`.
    #[inline]
    pub fn refine_after_first<T: StableModel>(first: Refined<T, R1>) -> (res: Result<
        Refined<T, Self>,
        E,
    >) where
        R1: SpecRule<T> + PipelineCompatible<T, R2>,
        L1: ErrorLift<R1::Error, E>,
        R2: Rule<T>,
        L2: ErrorLift<R2::Error, E>,

        requires
            Self::rule_wf(),
        ensures
            res.is_ok() <==> R2::spec_admits(first.model()),
            match res {
                Ok(v) => v.model() == R2::spec_canon(first.model()) && Self::spec_carried(
                    v.model(),
                ),
                Err(e) => e.model() == L2::spec_lift(R2::spec_error(first.model())),
            },
    {
        let mid = first.into_inner();
        match R2::refine(mid) {
            Ok(out) => {
                proof {
                    <R1 as PipelineCompatible<T, R2>>::lemma_pipeline_compatible(mid.model());
                }
                Ok(Refined::<T, Self>::from_proven(out))
            },
            Err(err) => Err(L2::lift(err)),
        }
    }
}

impl<
    T: StableModel,
    E: Model,
    R1: PureFilter<T>,
    L1: ErrorLift<R1::Error, E>,
    R2: PureFilter<T>,
    L2: ErrorLift<R2::Error, E>,
> PureSealed<T> for AllLift<((R1, L1), (R2, L2)), E> {

}

impl<
    T: StableModel,
    E: Model,
    R1: PureFilter<T>,
    L1: ErrorLift<R1::Error, E>,
    R2: PureFilter<T>,
    L2: ErrorLift<R2::Error, E>,
> PureFilter<T> for AllLift<((R1, L1), (R2, L2)), E> {
    proof fn lemma_pure_filter(x: T::M) {
        R1::lemma_pure_filter(x);
        R2::lemma_pure_filter(x);
    }
}

} // verus!

// ─── Inductive n-ary impls (arities 3..=8) ──────────────────────────────────
macro_rules! impl_all_step {
    (
        prev: ($First:ident $(, $P:ident)*);
        last: $Last:ident;
        base: ($B1:ident, $B2:ident);
        compat: [$(($CL:ty, $CR:ident)),+ $(,)?];
    ) => {
        verus! {
        impl<
            T: StableModel,
            $First: SpecRule<T>,
            $($P: SpecRule<T>,)*
            $Last: SpecRule<T>,
        > SpecRule<T> for All<($First, $($P,)* $Last)>
        where
            $($P: SpecRule<T, Error = <$First as SpecRule<T>>::Error>,)*
            $Last: SpecRule<T, Error = <$First as SpecRule<T>>::Error>,
            $B1: PipelineCompatible<T, $B2>,
            $($CL: PipelineCompatible<T, $CR, Error = <$First as SpecRule<T>>::Error>,)+
        {
            type Error = <$First as SpecRule<T>>::Error;

            open spec fn rule_wf() -> bool {
                All::<($First, $($P,)*)>::rule_wf() && $Last::rule_wf()
            }

            open spec fn is_pure_filter() -> bool {
                All::<($First, $($P,)*)>::is_pure_filter() && $Last::is_pure_filter()
            }

            open spec fn spec_admits(raw: T::M) -> bool {
                All::<($First, $($P,)*)>::spec_admits(raw)
                    && $Last::spec_admits(All::<($First, $($P,)*)>::spec_canon(raw))
            }

            open spec fn spec_canon(raw: T::M) -> T::M {
                $Last::spec_canon(All::<($First, $($P,)*)>::spec_canon(raw))
            }

            open spec fn spec_carried(val: T::M) -> bool {
                All::<($First, $($P,)*)>::spec_carried(val) && $Last::spec_carried(val)
            }

            open spec fn spec_error(raw: T::M) -> <<$First as SpecRule<T>>::Error as Model>::M {
                if !All::<($First, $($P,)*)>::spec_admits(raw) {
                    All::<($First, $($P,)*)>::spec_error(raw)
                } else {
                    $Last::spec_error(All::<($First, $($P,)*)>::spec_canon(raw))
                }
            }

            proof fn lemma_canon_carried(raw: T::M) {
                let mid = All::<($First, $($P,)*)>::spec_canon(raw);
                All::<($First, $($P,)*)>::lemma_canon_carried(raw);
                <All<($First, $($P,)*)> as PipelineCompatible<T, $Last>>::lemma_pipeline_compatible(mid);
            }

            proof fn lemma_carried_admits(val: T::M) {
                All::<($First, $($P,)*)>::lemma_carried_admits(val);
                All::<($First, $($P,)*)>::lemma_carried_idempotent(val);
                $Last::lemma_carried_admits(val);
            }

            proof fn lemma_carried_idempotent(val: T::M) {
                All::<($First, $($P,)*)>::lemma_carried_idempotent(val);
                $Last::lemma_carried_idempotent(val);
            }
        }

        impl<
            T: StableModel,
            $First: Rule<T>,
            $($P: Rule<T>,)*
            $Last: Rule<T>,
        > Rule<T> for All<($First, $($P,)* $Last)>
        where
            $($P: SpecRule<T, Error = <$First as SpecRule<T>>::Error>,)*
            $Last: SpecRule<T, Error = <$First as SpecRule<T>>::Error>,
            $B1: PipelineCompatible<T, $B2>,
            $($CL: PipelineCompatible<T, $CR, Error = <$First as SpecRule<T>>::Error>,)+
        {
            #[inline]
            fn refine(raw: T) -> (res: Result<T, <$First as SpecRule<T>>::Error>) {
                match <All<($First, $($P,)*)> as Rule<T>>::refine(raw) {
                    Ok(mid) => match $Last::refine(mid) {
                        Ok(out) => {
                            proof {
                                <All<($First, $($P,)*)> as PipelineCompatible<T, $Last>>::lemma_pipeline_compatible(
                                    mid.model(),
                                );
                            }
                            Ok(out)
                        },
                        Err(err) => Err(err),
                    },
                    Err(err) => Err(err),
                }
            }
        }

        impl<$First, $($P,)* $Last> All<($First, $($P,)* $Last)> {
            /// Continue a verified n-ary [`All`] pipeline from an already refined
            /// leading operand without re-running it (`ARC-L1-05`, `ARC-L4-01`).
            ///
            /// # Errors
            ///
            /// Returns the first failing subsequent operand's error.
            #[inline]
            pub fn refine_after_first<T: StableModel, E: Model>(
                first: Refined<T, $First>,
            ) -> (res: Result<Refined<T, Self>, E>)
            where
                $First: SpecRule<T, Error = E>,
                $($P: Rule<T, Error = E>,)*
                $Last: Rule<T, Error = E>,
                $B1: PipelineCompatible<T, $B2, Error = E>,
                $($CL: PipelineCompatible<T, $CR, Error = E>,)+
                requires
                    Self::rule_wf(),
                ensures
                    match res {
                        Ok(v) => Self::spec_carried(v.model()),
                        Err(_) => true,
                    },
            {
                match All::<($First, $($P,)*)>::refine_after_first(first) {
                    Ok(prev) => {
                        let mid = prev.into_inner();
                        match $Last::refine(mid) {
                            Ok(out) => {
                                proof {
                                    <All<($First, $($P,)*)> as PipelineCompatible<T, $Last>>::lemma_pipeline_compatible(
                                        mid.model(),
                                    );
                                }
                                Ok(Refined::<T, Self>::from_proven(out))
                            },
                            Err(err) => Err(err),
                        }
                    },
                    Err(err) => Err(err),
                }
            }
        }

        impl<
            T: StableModel,
            $First: PureFilter<T>,
            $($P: PureFilter<T>,)*
            $Last: PureFilter<T>,
        > PureSealed<T> for All<($First, $($P,)* $Last)>
        where
            $($P: SpecRule<T, Error = <$First as SpecRule<T>>::Error>,)*
            $Last: SpecRule<T, Error = <$First as SpecRule<T>>::Error>,
        {}

        impl<
            T: StableModel,
            $First: PureFilter<T>,
            $($P: PureFilter<T>,)*
            $Last: PureFilter<T>,
        > PureFilter<T> for All<($First, $($P,)* $Last)>
        where
            $($P: SpecRule<T, Error = <$First as SpecRule<T>>::Error>,)*
            $Last: SpecRule<T, Error = <$First as SpecRule<T>>::Error>,
        {
            proof fn lemma_pure_filter(x: T::M) {
                All::<($First, $($P,)*)>::lemma_pure_filter(x);
                $Last::lemma_pure_filter(x);
            }
        }
        }
    };
}

impl_all_step!(
    prev: (R1, R2);
    last: R3;
    base: (R1, R2);
    compat: [(All<(R1, R2)>, R3)];
);
impl_all_step!(
    prev: (R1, R2, R3);
    last: R4;
    base: (R1, R2);
    compat: [(All<(R1, R2)>, R3), (All<(R1, R2, R3)>, R4)];
);
impl_all_step!(
    prev: (R1, R2, R3, R4);
    last: R5;
    base: (R1, R2);
    compat: [
        (All<(R1, R2)>, R3),
        (All<(R1, R2, R3)>, R4),
        (All<(R1, R2, R3, R4)>, R5),
    ];
);
impl_all_step!(
    prev: (R1, R2, R3, R4, R5);
    last: R6;
    base: (R1, R2);
    compat: [
        (All<(R1, R2)>, R3),
        (All<(R1, R2, R3)>, R4),
        (All<(R1, R2, R3, R4)>, R5),
        (All<(R1, R2, R3, R4, R5)>, R6),
    ];
);
impl_all_step!(
    prev: (R1, R2, R3, R4, R5, R6);
    last: R7;
    base: (R1, R2);
    compat: [
        (All<(R1, R2)>, R3),
        (All<(R1, R2, R3)>, R4),
        (All<(R1, R2, R3, R4)>, R5),
        (All<(R1, R2, R3, R4, R5)>, R6),
        (All<(R1, R2, R3, R4, R5, R6)>, R7),
    ];
);
impl_all_step!(
    prev: (R1, R2, R3, R4, R5, R6, R7);
    last: R8;
    base: (R1, R2);
    compat: [
        (All<(R1, R2)>, R3),
        (All<(R1, R2, R3)>, R4),
        (All<(R1, R2, R3, R4)>, R5),
        (All<(R1, R2, R3, R4, R5)>, R6),
        (All<(R1, R2, R3, R4, R5, R6)>, R7),
        (All<(R1, R2, R3, R4, R5, R6, R7)>, R8),
    ];
);

macro_rules! impl_any_step {
    (
        n: $N:literal;
        head: $Head:ident => $ehead:ident;
        tail: ($($Tail:ident),+);
        prefixes: [($HeadPre:ident => $eheadpre:ident, $HeadRest:ty) $(, ($Pre:ident => $epre:ident, $RestTy:ty))* $(,)?];
        last: $Last:ident => $elast:ident;
    ) => {
        verus! {
        impl<
            T: StableModel + VerifiedClone,
            $HeadPre: OrCompatible<T, $HeadRest>,
            $($Pre: OrCompatible<T, $RestTy>,)*
            $Last: SpecRule<T>,
        > SpecRule<T> for Any<($Head, $($Tail,)+)>
        where
            $($Pre: SpecRule<T, Error = <$HeadPre as SpecRule<T>>::Error>,)*
            $Last: SpecRule<T, Error = <$HeadPre as SpecRule<T>>::Error>,
        {
            type Error = [<$HeadPre as SpecRule<T>>::Error; $N];

            open spec fn rule_wf() -> bool {
                $Head::rule_wf() && Any::<($($Tail,)+)>::rule_wf()
            }

            open spec fn is_pure_filter() -> bool {
                $Head::is_pure_filter() && Any::<($($Tail,)+)>::is_pure_filter()
            }

            open spec fn spec_admits(raw: T::M) -> bool {
                $Head::spec_admits(raw) || Any::<($($Tail,)+)>::spec_admits(raw)
            }

            open spec fn spec_canon(raw: T::M) -> T::M {
                if $Head::spec_admits(raw) {
                    $Head::spec_canon(raw)
                } else {
                    Any::<($($Tail,)+)>::spec_canon(raw)
                }
            }

            open spec fn spec_carried(val: T::M) -> bool {
                $Head::spec_carried(val) || Any::<($($Tail,)+)>::spec_carried(val)
            }

            open spec fn spec_error(raw: T::M) -> Seq<<<$HeadPre as SpecRule<T>>::Error as Model>::M> {
                seq![$HeadPre::spec_error(raw), $($Pre::spec_error(raw),)* $Last::spec_error(raw)]
            }

            proof fn lemma_canon_carried(raw: T::M) {
                if $Head::spec_admits(raw) {
                    $Head::lemma_canon_carried(raw);
                } else {
                    Any::<($($Tail,)+)>::lemma_canon_carried(raw);
                }
            }

            proof fn lemma_carried_admits(val: T::M) {
                if $Head::spec_carried(val) {
                    $Head::lemma_carried_admits(val);
                } else {
                    Any::<($($Tail,)+)>::lemma_carried_admits(val);
                }
            }

            proof fn lemma_carried_idempotent(val: T::M) {
                if $Head::spec_carried(val) {
                    $Head::lemma_carried_admits(val);
                    $Head::lemma_carried_idempotent(val);
                } else if $Head::spec_admits(val) {
                    <$Head as OrCompatible<T, Any<($($Tail,)+)>>>::lemma_or_compatible(val);
                } else {
                    Any::<($($Tail,)+)>::lemma_carried_idempotent(val);
                }
            }
        }

        impl<
            T: StableModel + VerifiedClone,
            $HeadPre: OrCompatible<T, $HeadRest>,
            $($Pre: OrCompatible<T, $RestTy>,)*
            $Last: Rule<T>,
        > Rule<T> for Any<($Head, $($Tail,)+)>
        where
            $($Pre: SpecRule<T, Error = <$HeadPre as SpecRule<T>>::Error>,)*
            $Last: SpecRule<T, Error = <$HeadPre as SpecRule<T>>::Error>,
        {
            #[inline]
            fn refine(raw: T) -> (res: Result<T, [<$HeadPre as SpecRule<T>>::Error; $N]>) {
                let ghost raw_m = raw.model();
                let ($eheadpre, raw) = match <$HeadPre as OrCompatible<T, $HeadRest>>::try_left(raw) {
                    Ok(out) => return Ok(out),
                    Err(pair) => pair,
                };
                $(
                    let ($epre, raw) = match <$Pre as OrCompatible<T, $RestTy>>::try_left(raw) {
                        Ok(out) => return Ok(out),
                        Err(pair) => pair,
                    };
                )*
                match $Last::refine(raw) {
                    Ok(out) => Ok(out),
                    Err($elast) => {
                        let errs = [$eheadpre, $($epre,)* $elast];
                        proof {
                            assert(errs.model() =~= seq![$HeadPre::spec_error(raw_m), $($Pre::spec_error(raw_m),)* $Last::spec_error(raw_m)]);
                        }
                        Err(errs)
                    },
                }
            }
        }

        impl<
            T: StableModel + VerifiedClone,
            $HeadPre: PureFilter<T>,
            $($Pre: PureFilter<T>,)*
            $Last: PureFilter<T>,
        > PureSealed<T> for Any<($Head, $($Tail,)+)>
        where
            $($Pre: SpecRule<T, Error = <$HeadPre as SpecRule<T>>::Error>,)*
            $Last: SpecRule<T, Error = <$HeadPre as SpecRule<T>>::Error>,
        {}

        impl<
            T: StableModel + VerifiedClone,
            $HeadPre: PureFilter<T>,
            $($Pre: PureFilter<T>,)*
            $Last: PureFilter<T>,
        > PureFilter<T> for Any<($Head, $($Tail,)+)>
        where
            $($Pre: SpecRule<T, Error = <$HeadPre as SpecRule<T>>::Error>,)*
            $Last: SpecRule<T, Error = <$HeadPre as SpecRule<T>>::Error>,
        {
            proof fn lemma_pure_filter(x: T::M) {
                $Head::lemma_pure_filter(x);
                Any::<($($Tail,)+)>::lemma_pure_filter(x);
            }
        }
        }
    };
}

impl_any_step!(
    n: 3;
    head: R1 => e1;
    tail: (R2, R3);
    prefixes: [(R1 => e1, Any<(R2, R3)>), (R2 => e2, R3)];
    last: R3 => e3;
);
impl_any_step!(
    n: 4;
    head: R1 => e1;
    tail: (R2, R3, R4);
    prefixes: [
        (R1 => e1, Any<(R2, R3, R4)>),
        (R2 => e2, Any<(R3, R4)>),
        (R3 => e3, R4),
    ];
    last: R4 => e4;
);
impl_any_step!(
    n: 5;
    head: R1 => e1;
    tail: (R2, R3, R4, R5);
    prefixes: [
        (R1 => e1, Any<(R2, R3, R4, R5)>),
        (R2 => e2, Any<(R3, R4, R5)>),
        (R3 => e3, Any<(R4, R5)>),
        (R4 => e4, R5),
    ];
    last: R5 => e5;
);
impl_any_step!(
    n: 6;
    head: R1 => e1;
    tail: (R2, R3, R4, R5, R6);
    prefixes: [
        (R1 => e1, Any<(R2, R3, R4, R5, R6)>),
        (R2 => e2, Any<(R3, R4, R5, R6)>),
        (R3 => e3, Any<(R4, R5, R6)>),
        (R4 => e4, Any<(R5, R6)>),
        (R5 => e5, R6),
    ];
    last: R6 => e6;
);
impl_any_step!(
    n: 7;
    head: R1 => e1;
    tail: (R2, R3, R4, R5, R6, R7);
    prefixes: [
        (R1 => e1, Any<(R2, R3, R4, R5, R6, R7)>),
        (R2 => e2, Any<(R3, R4, R5, R6, R7)>),
        (R3 => e3, Any<(R4, R5, R6, R7)>),
        (R4 => e4, Any<(R5, R6, R7)>),
        (R5 => e5, Any<(R6, R7)>),
        (R6 => e6, R7),
    ];
    last: R7 => e7;
);
impl_any_step!(
    n: 8;
    head: R1 => e1;
    tail: (R2, R3, R4, R5, R6, R7, R8);
    prefixes: [
        (R1 => e1, Any<(R2, R3, R4, R5, R6, R7, R8)>),
        (R2 => e2, Any<(R3, R4, R5, R6, R7, R8)>),
        (R3 => e3, Any<(R4, R5, R6, R7, R8)>),
        (R4 => e4, Any<(R5, R6, R7, R8)>),
        (R5 => e5, Any<(R6, R7, R8)>),
        (R6 => e6, Any<(R7, R8)>),
        (R7 => e7, R8),
    ];
    last: R8 => e8;
);

macro_rules! impl_all_lift_step {
    (
        prev: (($First:ident, $FirstLift:ident) $(, ($P:ident, $PL:ident))*);
        last: ($Last:ident, $LastLift:ident);
        base: ($B1:ident, $B2:ident);
        steps: [$(($CL:ty, $CR:ident)),+ $(,)?];
    ) => {
        verus! {
        impl<
            T: StableModel,
            E: Model,
            $First: SpecRule<T>,
            $FirstLift: ErrorLift<$First::Error, E>,
            $($P: SpecRule<T>, $PL: ErrorLift<$P::Error, E>,)*
            $Last: SpecRule<T>,
            $LastLift: ErrorLift<$Last::Error, E>,
        > SpecRule<T> for AllLift<(($First, $FirstLift), $(($P, $PL),)* ($Last, $LastLift)), E>
        where
            $B1: PipelineCompatible<T, $B2>,
            $($CL: PipelineCompatible<T, $CR, Error = E>,)+
        {
            type Error = E;

            open spec fn rule_wf() -> bool {
                AllLift::<(($First, $FirstLift), $(($P, $PL),)*), E>::rule_wf() && $Last::rule_wf()
            }

            open spec fn is_pure_filter() -> bool {
                AllLift::<(($First, $FirstLift), $(($P, $PL),)*), E>::is_pure_filter()
                    && $Last::is_pure_filter()
            }

            open spec fn spec_admits(raw: T::M) -> bool {
                AllLift::<(($First, $FirstLift), $(($P, $PL),)*), E>::spec_admits(raw)
                    && $Last::spec_admits(
                        AllLift::<(($First, $FirstLift), $(($P, $PL),)*), E>::spec_canon(raw),
                    )
            }

            open spec fn spec_canon(raw: T::M) -> T::M {
                $Last::spec_canon(
                    AllLift::<(($First, $FirstLift), $(($P, $PL),)*), E>::spec_canon(raw),
                )
            }

            open spec fn spec_carried(val: T::M) -> bool {
                AllLift::<(($First, $FirstLift), $(($P, $PL),)*), E>::spec_carried(val)
                    && $Last::spec_carried(val)
            }

            open spec fn spec_error(raw: T::M) -> E::M {
                if !AllLift::<(($First, $FirstLift), $(($P, $PL),)*), E>::spec_admits(raw) {
                    AllLift::<(($First, $FirstLift), $(($P, $PL),)*), E>::spec_error(raw)
                } else {
                    $LastLift::spec_lift(
                        $Last::spec_error(
                            AllLift::<(($First, $FirstLift), $(($P, $PL),)*), E>::spec_canon(raw),
                        ),
                    )
                }
            }

            proof fn lemma_canon_carried(raw: T::M) {
                let mid = AllLift::<(($First, $FirstLift), $(($P, $PL),)*), E>::spec_canon(raw);
                AllLift::<(($First, $FirstLift), $(($P, $PL),)*), E>::lemma_canon_carried(raw);
                <AllLift<(($First, $FirstLift), $(($P, $PL),)*), E> as PipelineCompatible<T, $Last>>::lemma_pipeline_compatible(
                    mid,
                );
            }

            proof fn lemma_carried_admits(val: T::M) {
                AllLift::<(($First, $FirstLift), $(($P, $PL),)*), E>::lemma_carried_admits(val);
                AllLift::<(($First, $FirstLift), $(($P, $PL),)*), E>::lemma_carried_idempotent(val);
                $Last::lemma_carried_admits(val);
            }

            proof fn lemma_carried_idempotent(val: T::M) {
                AllLift::<(($First, $FirstLift), $(($P, $PL),)*), E>::lemma_carried_idempotent(val);
                $Last::lemma_carried_idempotent(val);
            }
        }

        impl<
            T: StableModel,
            E: Model,
            $First: Rule<T>,
            $FirstLift: ErrorLift<$First::Error, E>,
            $($P: Rule<T>, $PL: ErrorLift<$P::Error, E>,)*
            $Last: Rule<T>,
            $LastLift: ErrorLift<$Last::Error, E>,
        > Rule<T> for AllLift<(($First, $FirstLift), $(($P, $PL),)* ($Last, $LastLift)), E>
        where
            $B1: PipelineCompatible<T, $B2>,
            $($CL: PipelineCompatible<T, $CR, Error = E>,)+
        {
            #[inline]
            fn refine(raw: T) -> (res: Result<T, E>) {
                match <AllLift<(($First, $FirstLift), $(($P, $PL),)*), E> as Rule<T>>::refine(raw) {
                    Ok(mid) => match $Last::refine(mid) {
                        Ok(out) => {
                            proof {
                                <AllLift<(($First, $FirstLift), $(($P, $PL),)*), E> as PipelineCompatible<T, $Last>>::lemma_pipeline_compatible(
                                    mid.model(),
                                );
                            }
                            Ok(out)
                        },
                        Err(err) => Err($LastLift::lift(err)),
                    },
                    Err(err) => Err(err),
                }
            }
        }

        impl<
            $First,
            $FirstLift,
            $($P, $PL,)*
            $Last,
            $LastLift,
            E: Model,
        > AllLift<(($First, $FirstLift), $(($P, $PL),)* ($Last, $LastLift)), E> {
            /// Continue a verified n-ary [`AllLift`] pipeline from an already
            /// refined leading operand without re-running it (`ARC-L1-05`,
            /// `ARC-L4-01`).
            ///
            /// # Errors
            ///
            /// Returns the first failing subsequent operand's lifted error.
            #[inline]
            pub fn refine_after_first<T: StableModel>(
                first: Refined<T, $First>,
            ) -> (res: Result<Refined<T, Self>, E>)
            where
                $First: SpecRule<T>,
                $FirstLift: ErrorLift<$First::Error, E>,
                $($P: Rule<T>, $PL: ErrorLift<$P::Error, E>,)*
                $Last: Rule<T>,
                $LastLift: ErrorLift<$Last::Error, E>,
                $B1: PipelineCompatible<T, $B2>,
                $($CL: PipelineCompatible<T, $CR, Error = E>,)+
                requires
                    Self::rule_wf(),
                ensures
                    match res {
                        Ok(v) => Self::spec_carried(v.model()),
                        Err(_) => true,
                    },
            {
                match AllLift::<(($First, $FirstLift), $(($P, $PL),)*), E>::refine_after_first(first) {
                    Ok(prev) => {
                        let mid = prev.into_inner();
                        match $Last::refine(mid) {
                            Ok(out) => {
                                proof {
                                    <AllLift<(($First, $FirstLift), $(($P, $PL),)*), E> as PipelineCompatible<T, $Last>>::lemma_pipeline_compatible(
                                        mid.model(),
                                    );
                                }
                                Ok(Refined::<T, Self>::from_proven(out))
                            },
                            Err(err) => Err($LastLift::lift(err)),
                        }
                    },
                    Err(err) => Err(err),
                }
            }
        }

        impl<
            T: StableModel,
            E: Model,
            $First: PureFilter<T>,
            $FirstLift: ErrorLift<$First::Error, E>,
            $($P: PureFilter<T>, $PL: ErrorLift<$P::Error, E>,)*
            $Last: PureFilter<T>,
            $LastLift: ErrorLift<$Last::Error, E>,
        > PureSealed<T> for AllLift<(($First, $FirstLift), $(($P, $PL),)* ($Last, $LastLift)), E> {}

        impl<
            T: StableModel,
            E: Model,
            $First: PureFilter<T>,
            $FirstLift: ErrorLift<$First::Error, E>,
            $($P: PureFilter<T>, $PL: ErrorLift<$P::Error, E>,)*
            $Last: PureFilter<T>,
            $LastLift: ErrorLift<$Last::Error, E>,
        > PureFilter<T> for AllLift<(($First, $FirstLift), $(($P, $PL),)* ($Last, $LastLift)), E> {
            proof fn lemma_pure_filter(x: T::M) {
                AllLift::<(($First, $FirstLift), $(($P, $PL),)*), E>::lemma_pure_filter(x);
                $Last::lemma_pure_filter(x);
            }
        }
        }
    };
}

impl_all_lift_step!(
    prev: ((R1, L1), (R2, L2));
    last: (R3, L3);
    base: (R1, R2);
    steps: [
        (AllLift<((R1, L1), (R2, L2)), E>, R3),
    ];
);
impl_all_lift_step!(
    prev: ((R1, L1), (R2, L2), (R3, L3));
    last: (R4, L4);
    base: (R1, R2);
    steps: [
        (AllLift<((R1, L1), (R2, L2)), E>, R3),
        (AllLift<((R1, L1), (R2, L2), (R3, L3)), E>, R4),
    ];
);
impl_all_lift_step!(
    prev: ((R1, L1), (R2, L2), (R3, L3), (R4, L4));
    last: (R5, L5);
    base: (R1, R2);
    steps: [
        (AllLift<((R1, L1), (R2, L2)), E>, R3),
        (AllLift<((R1, L1), (R2, L2), (R3, L3)), E>, R4),
        (AllLift<((R1, L1), (R2, L2), (R3, L3), (R4, L4)), E>, R5),
    ];
);
impl_all_lift_step!(
    prev: ((R1, L1), (R2, L2), (R3, L3), (R4, L4), (R5, L5));
    last: (R6, L6);
    base: (R1, R2);
    steps: [
        (AllLift<((R1, L1), (R2, L2)), E>, R3),
        (AllLift<((R1, L1), (R2, L2), (R3, L3)), E>, R4),
        (AllLift<((R1, L1), (R2, L2), (R3, L3), (R4, L4)), E>, R5),
        (AllLift<((R1, L1), (R2, L2), (R3, L3), (R4, L4), (R5, L5)), E>, R6),
    ];
);
impl_all_lift_step!(
    prev: ((R1, L1), (R2, L2), (R3, L3), (R4, L4), (R5, L5), (R6, L6));
    last: (R7, L7);
    base: (R1, R2);
    steps: [
        (AllLift<((R1, L1), (R2, L2)), E>, R3),
        (AllLift<((R1, L1), (R2, L2), (R3, L3)), E>, R4),
        (AllLift<((R1, L1), (R2, L2), (R3, L3), (R4, L4)), E>, R5),
        (AllLift<((R1, L1), (R2, L2), (R3, L3), (R4, L4), (R5, L5)), E>, R6),
        (AllLift<((R1, L1), (R2, L2), (R3, L3), (R4, L4), (R5, L5), (R6, L6)), E>, R7),
    ];
);
impl_all_lift_step!(
    prev: ((R1, L1), (R2, L2), (R3, L3), (R4, L4), (R5, L5), (R6, L6), (R7, L7));
    last: (R8, L8);
    base: (R1, R2);
    steps: [
        (AllLift<((R1, L1), (R2, L2)), E>, R3),
        (AllLift<((R1, L1), (R2, L2), (R3, L3)), E>, R4),
        (AllLift<((R1, L1), (R2, L2), (R3, L3), (R4, L4)), E>, R5),
        (AllLift<((R1, L1), (R2, L2), (R3, L3), (R4, L4), (R5, L5)), E>, R6),
        (AllLift<((R1, L1), (R2, L2), (R3, L3), (R4, L4), (R5, L5), (R6, L6)), E>, R7),
        (AllLift<((R1, L1), (R2, L2), (R3, L3), (R4, L4), (R5, L5), (R6, L6), (R7, L7)), E>, R8),
    ];
);
