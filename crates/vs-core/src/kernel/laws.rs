//! Layer 0 machine-checked algebraic law traits, `Rejected<T, R>`,
//! `VerifiedErrorMapper`, and the single audited proved-dead unwrap helper
//! (`ARC-L0-02`, `VS-VERUS-02`, `VS-VERUS-05`).

use crate::kernel::sealed::{EdgeSealed, PureSealed};
use crate::kernel::traits::{Check, Filter, Model, Rule, SpecRule, StableModel};
use crate::trusted_std::Gate;
use vstd::prelude::*;

verus! {

/// Sealed pure-filter capability (`VS-CORE-01`, `VS-VERUS-02`).
///
/// Implemented solely inside `vs-core` (for built-in pure rules and
/// [`Filter<P>`]). Generic callers invoke `PureFilter::lemma_pure_filter`
/// to obtain `Self::is_pure_filter() == true`, proving `out == raw` directly
/// on [`Rule::refine`].
pub trait PureFilter<T: StableModel>: Rule<T> + PureSealed<T> {
    /// Proves identity canonicalisation and `carried == adm`.
    proof fn lemma_pure_filter(x: T::M)
        requires
            Self::rule_wf(),
        ensures
            Self::is_pure_filter(),
            Self::spec_admits(x) ==> Self::spec_canon(x) == x,
            Self::spec_carried(x) <==> Self::spec_admits(x),
    ;
}

impl<T: StableModel, P: Check<T>> PureSealed<T> for Filter<P> {

}

impl<T: StableModel, P: Check<T>> PureFilter<T> for Filter<P> {
    proof fn lemma_pure_filter(x: T::M) {
    }
}

/// Sealed implication edge across the full `(Self, T, W)` triple
/// (`VS-API-02`, `VS-VERUS-02`).
///
/// Because `EdgeSealed` is sealed inside `vs-core`, downstream crates cannot
/// forge bogus zero-check upcasts in ordinary non-Verus Rust builds.
pub trait Implies<T: StableModel, W: SpecRule<T>>: SpecRule<T> + EdgeSealed<T, W> {
    /// Sealed compile-time gate enforcing edge side conditions in ordinary Rust.
    type EdgeGate: Gate;

    /// Logical side condition under which `Self` implies `W`.
    spec fn edge_valid() -> bool;

    /// Connects [`Self::EdgeGate`] to [`Self::edge_valid`].
    proof fn lemma_gate_implies_edge()
        requires
            <Self::EdgeGate as Gate>::gate_wf(),
        ensures
            Self::edge_valid(),
    ;

    /// Proves target well-formedness whenever the source and edge are valid.
    proof fn lemma_implies_wf()
        requires
            Self::rule_wf(),
            Self::edge_valid(),
        ensures
            W::rule_wf(),
    ;

    /// Property 1: `adm(Self) ⊆ adm(W)`.
    proof fn lemma_implies_admits(x: T::M)
        requires
            Self::rule_wf(),
            Self::edge_valid(),
            Self::spec_admits(x),
        ensures
            W::spec_admits(x),
    ;

    /// Properties 2 & 3: `carried(Self) ⊆ carried(W)` and `W` is a fixed point.
    proof fn lemma_implies_carried(x: T::M)
        requires
            Self::rule_wf(),
            Self::edge_valid(),
            Self::spec_carried(x),
        ensures
            W::spec_carried(x) && W::spec_canon(x) == x,
    ;
}

/// Owns the actual rejection produced by `R::refine`, binding the error
/// payload to the ghost raw input (`VS-VERUS-05`, `ARC-L0-02`).
///
/// Constructible solely inside `vs-core` (`MapErr::refine`) immediately upon
/// `R::refine` returning `Err(err)`, so callers cannot pass forged source
/// errors into a partial [`VerifiedErrorMapper`].
pub struct Rejected<T: StableModel, R: SpecRule<T>> {
    err: R::Error,
    #[cfg_attr(not(verus_only), expect(dead_code, reason = "ghost field read in Verus spec_raw and type_invariant"))]
    raw: Ghost<T::M>,
}

impl<T: StableModel, R: SpecRule<T>> Rejected<T, R> {
    /// Ghost raw input that caused this rejection.
    pub closed spec fn spec_raw(self) -> T::M {
        self.raw@
    }

    /// Type invariant binding `err` to `!R::spec_admits(raw)` and
    /// `R::spec_error(raw)`.
    #[verifier::type_invariant]
    closed spec fn wf(self) -> bool {
        R::rule_wf() && !R::spec_admits(self.raw@) && self.err.model() == R::spec_error(self.raw@)
    }

    /// Crate-internal proof-carrying constructor called exclusively on `Err`
    /// from `R::refine`.
    #[cfg_attr(not(test), expect(dead_code, reason = "consumed by MapErr in L1-00"))]
    #[inline]
    pub(crate) const fn new(err: R::Error, raw: Ghost<T::M>) -> (out: Self)
        requires
            R::rule_wf(),
            !R::spec_admits(raw@),
            err.model() == R::spec_error(raw@),
        ensures
            out.spec_raw() == raw@,
    {
        Self { err, raw }
    }

    /// Consume the rejection and return the underlying error while preserving
    /// its exact link to `self.spec_raw()`.
    #[inline]
    #[must_use]
    pub fn into_err(self) -> (err: R::Error)
        ensures
            R::rule_wf(),
            !R::spec_admits(self.spec_raw()),
            err.model() == R::spec_error(self.spec_raw()),
    {
        proof {
            use_type_invariant(&self);
        }
        self.err
    }
}

/// Verified error mapper consuming a proof-carrying [`Rejected<T, R>`]
/// (`VS-VERUS-05`).
pub trait VerifiedErrorMapper<T: StableModel, R: SpecRule<T>>: Sized {
    /// Target domain error type carrying an injective [`Model`].
    type Error: Model;

    /// Deterministic specification mapping of source error models.
    spec fn spec_map_error(src: <R::Error as Model>::M) -> <Self::Error as Model>::M;

    /// Map a genuine rejection from `R::refine` into the target error.
    fn map_error(rejected: Rejected<T, R>) -> (out: Self::Error)
        ensures
            out.model() == Self::spec_map_error(R::spec_error(rejected.spec_raw())),
    ;
}

/// Unwrap an `Option<T>` statically proved `Some` by Verus (`SPIKE-05`,
/// `VS-VERUS-05`).
///
/// This is the single audited `#[cfg_attr(coverage_nightly, coverage(off))]`
/// dead-arm helper in Layer 0: reachable mapping/classification logic stays
/// 100% instrumented and covered while the Verus-proved `None => assert(false)`
/// branch incurs zero uncovered regions under `cargo llvm-cov`.
#[cfg_attr(coverage_nightly, coverage(off))]
#[expect(
    clippy::unreachable,
    clippy::single_match_else,
    clippy::option_if_let_else,
    reason = "Verus precondition `opt.is_some()` proves `None` is dead code"
)]
#[inline]
#[must_use]
pub fn unwrap_proved_some<T>(opt: Option<T>) -> (val: T)
    requires
        opt.is_some(),
    ensures
        opt == Some(val),
{
    match opt {
        Some(v) => v,
        None => {
            proof {
                assert(false);
            }
            unreachable!("proved unreachable by Verus precondition `opt.is_some()`")
        },
    }
}

} // verus!
