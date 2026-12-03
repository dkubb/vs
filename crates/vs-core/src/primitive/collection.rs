//! Layer 1 `Vec<T>` collection rules, verified vector ordering, unwind-safe
//! checked mutations, total non-empty accessors, and collection error lifting.
//!
//! Satisfies `ARC-L1-03`, `ARC-L1-05`, `ARC-MIG-01`, `VS-PRIM-04`,
//! `VS-CORE-04`, `VS-API-01`, `VS-VERUS-02`, and `VS-VERUS-04`.
//!
//! No rule, helper trait, or operation in this module imposes a `T: 'static`
//! bound (`VS-CORE-04`), so borrowed collections such as `Refined<Vec<&'a str>,
//! LenItems<1, 8>>`, `Refined<Vec<&'a str>, Sorted<K>>`, and
//! `Refined<Vec<&'a str>, Distinct>` compile and verify cleanly.

use crate::composition::sealed::PipelineSealed;
use crate::composition::{And, AndLift, ErrorLift, IdLift, LiftErr, MapErr, PipelineCompatible};
use crate::kernel::carrier::Refined;
use crate::kernel::laws::{PureFilter, VerifiedErrorMapper, unwrap_proved_some};
use crate::kernel::sealed::PureSealed;
use crate::kernel::traits::{Model, Rule, SpecRule, StableModel, VerifiedEq, VerifiedOrd};
#[cfg(verus_only)]
use crate::trusted_std::absurd_infallible;
use crate::trusted_std::sealed::GateSealed;
#[cfg(verus_only)]
use crate::trusted_std::spec_capacity;
use crate::trusted_std::{
    AlwaysValidGate, Gate, RuleMarker, force_gate, vec_push_within_capacity, vec_try_reserve,
};
use alloc::vec::Vec;
use core::cmp::Ordering;
use core::convert::Infallible;
use core::fmt::{self, Debug, Display, Formatter};
use core::num::NonZeroUsize;
use vstd::prelude::*;
#[cfg(verus_only)]
use vstd::std_specs::iter::IteratorSpec;

verus! {

pub(crate) mod sealed {
    use crate::kernel::traits::StableModel;

    /// Sealed supertrait for [`super::StableUnderElementMap`].
    pub trait StableUnderElementMapSealed<T: StableModel, U: StableModel> {

    }

    /// Sealed supertrait for [`super::NonEmptyCollection`].
    pub trait NonEmptyCollectionSealed<T: StableModel> {

    }

}

// ─── VerifiedEq & VerifiedOrd for Vec<T> (NO T: 'static!) ───────────────────
/// Witness predicate that `a` is lexicographically less than `b` at first
/// differing index `i`.
pub open spec fn spec_seq_lt_at<T: VerifiedOrd>(a: Seq<T::M>, b: Seq<T::M>, i: int) -> bool {
    0 <= i <= a.len() && i <= b.len() && (forall|j: int| 0 <= j < i ==> #[trigger] a[j] == b[j])
        && ((i == a.len() && i < b.len()) || (i < a.len() && i < b.len() && T::spec_lt(a[i], b[i])))
}

/// Strict lexicographical ordering over `Seq<T::M>` agreeing with `T::spec_lt`
/// (`VS-VERUS-02`, `VS-CORE-04`).
pub open spec fn spec_seq_lt<T: VerifiedOrd>(a: Seq<T::M>, b: Seq<T::M>) -> bool {
    exists|i: int| #[trigger] spec_seq_lt_at::<T>(a, b, i)
}

proof fn lemma_seq_lt_irreflexive<T: VerifiedOrd>(a: Seq<T::M>)
    ensures
        !spec_seq_lt::<T>(a, a),
{
    if spec_seq_lt::<T>(a, a) {
        let i = choose|i: int| spec_seq_lt_at::<T>(a, a, i);
        T::lemma_ord_irreflexive(a[i]);
    }
}

proof fn lemma_seq_lt_transitive<T: VerifiedOrd>(a: Seq<T::M>, b: Seq<T::M>, c: Seq<T::M>)
    requires
        spec_seq_lt::<T>(a, b),
        spec_seq_lt::<T>(b, c),
    ensures
        spec_seq_lt::<T>(a, c),
{
    let i = choose|i: int| spec_seq_lt_at::<T>(a, b, i);
    let k = choose|k: int| spec_seq_lt_at::<T>(b, c, k);

    if i < k {
        assert forall|j: int| 0 <= j < i implies #[trigger] a[j] == c[j] by {
            assert(a[j] == b[j]);
            assert(b[j] == c[j]);
        }
        if i == a.len() {
            assert(i == a.len() && i < c.len());
        } else {
            assert(b[i] == c[i]);
            assert(T::spec_lt(a[i], c[i]));
        }
        assert(spec_seq_lt_at::<T>(a, c, i));
    } else if k < i {
        assert forall|j: int| 0 <= j < k implies #[trigger] a[j] == c[j] by {
            assert(a[j] == b[j]);
            assert(b[j] == c[j]);
        }
        assert(k < a.len());
        assert(k < b.len());
        assert(a[k] == b[k]);
        assert(k < c.len() && T::spec_lt(b[k], c[k]));
        assert(T::spec_lt(a[k], c[k]));
        assert(spec_seq_lt_at::<T>(a, c, k));
    } else {
        assert(i == k);
        assert forall|j: int| 0 <= j < i implies #[trigger] a[j] == c[j] by {
            assert(a[j] == b[j]);
            assert(b[j] == c[j]);
        }
        if i == a.len() {
            assert(i < b.len());
            assert(i < c.len());
        } else {
            assert(i < b.len());
            assert(i < c.len());
            T::lemma_ord_transitive(a[i], b[i], c[i]);
        }
        assert(spec_seq_lt_at::<T>(a, c, i));
    }
}

proof fn lemma_seq_lt_asymmetric<T: VerifiedOrd>(a: Seq<T::M>, b: Seq<T::M>)
    requires
        spec_seq_lt::<T>(a, b),
    ensures
        !spec_seq_lt::<T>(b, a),
        a != b,
{
    if spec_seq_lt::<T>(b, a) {
        lemma_seq_lt_transitive::<T>(a, b, a);
        lemma_seq_lt_irreflexive::<T>(a);
    }
    if a == b {
        lemma_seq_lt_irreflexive::<T>(a);
    }
}

proof fn lemma_seq_total_from<T: VerifiedOrd>(a: Seq<T::M>, b: Seq<T::M>, from: int)
    requires
        0 <= from <= a.len(),
        0 <= from <= b.len(),
        forall|j: int| 0 <= j < from ==> #[trigger] a[j] == b[j],
    ensures
        spec_seq_lt::<T>(a, b) || a == b || spec_seq_lt::<T>(b, a),
    decreases a.len() - from,
{
    if from == a.len() && from == b.len() {
        assert(a =~= b);
    } else if from == a.len() {
        assert(spec_seq_lt_at::<T>(a, b, from));
    } else if from == b.len() {
        assert forall|j: int| 0 <= j < from implies #[trigger] b[j] == a[j] by {
            assert(a[j] == b[j]);
        }
        assert(spec_seq_lt_at::<T>(b, a, from));
    } else if a[from] == b[from] {
        lemma_seq_total_from::<T>(a, b, from + 1);
    } else {
        T::lemma_ord_total(a[from], b[from]);
        if T::spec_lt(a[from], b[from]) {
            assert(spec_seq_lt_at::<T>(a, b, from));
        } else {
            assert(T::spec_lt(b[from], a[from]));
            assert forall|j: int| 0 <= j < from implies #[trigger] b[j] == a[j] by {
                assert(a[j] == b[j]);
            }
            assert(spec_seq_lt_at::<T>(b, a, from));
        }
    }
}

impl<T: VerifiedEq> VerifiedEq for Vec<T> {
    #[expect(
        clippy::arithmetic_side_effects,
        clippy::indexing_slicing,
        reason = "Verus loop invariant proves 0 <= idx < len == self.len() == other.len()"
    )]
    fn verified_eq(&self, other: &Self) -> (eq: bool) {
        let len = self.len();
        if len != other.len() {
            return false;
        }
        let mut idx: usize = 0;
        while idx < len
            invariant
                len == self@.len(),
                len == other@.len(),
                0 <= idx <= len,
                forall|j: int| 0 <= j < idx ==> (#[trigger] self@[j]).model() == other@[j].model(),
            decreases len - idx,
        {
            if !self[idx].verified_eq(&other[idx]) {
                proof {
                    assert(self.model()[idx as int] != other.model()[idx as int]);
                }
                return false;
            }
            idx += 1;
        }
        proof {
            assert(self.model() =~= other.model());
        }
        true
    }
}

impl<T: VerifiedOrd> VerifiedOrd for Vec<T> {
    open spec fn spec_lt(a: Seq<T::M>, b: Seq<T::M>) -> bool {
        spec_seq_lt::<T>(a, b)
    }

    proof fn lemma_ord_irreflexive(a: Seq<T::M>) {
        lemma_seq_lt_irreflexive::<T>(a);
    }

    proof fn lemma_ord_transitive(a: Seq<T::M>, b: Seq<T::M>, c: Seq<T::M>) {
        lemma_seq_lt_transitive::<T>(a, b, c);
    }

    proof fn lemma_ord_total(a: Seq<T::M>, b: Seq<T::M>) {
        lemma_seq_total_from::<T>(a, b, 0);
    }

    #[expect(
        clippy::arithmetic_side_effects,
        clippy::branches_sharing_code,
        clippy::comparison_chain,
        clippy::indexing_slicing,
        reason = "Verus proves idx < self.len() and idx < other.len(), and verifies explicit length branches and proof blocks"
    )]
    fn verified_cmp(&self, other: &Self) -> (ord: Ordering) {
        let lhs_len = self.len();
        let rhs_len = other.len();
        let mut idx: usize = 0;
        while idx < lhs_len && idx < rhs_len
            invariant
                lhs_len == self@.len(),
                rhs_len == other@.len(),
                0 <= idx <= lhs_len,
                0 <= idx <= rhs_len,
                forall|j: int| 0 <= j < idx ==> (#[trigger] self.model()[j]) == other.model()[j],
            decreases lhs_len - idx,
        {
            match self[idx].verified_cmp(&other[idx]) {
                Ordering::Less => {
                    proof {
                        assert(spec_seq_lt_at::<T>(self.model(), other.model(), idx as int));
                        lemma_seq_lt_asymmetric::<T>(self.model(), other.model());
                    }
                    return Ordering::Less;
                },
                Ordering::Greater => {
                    proof {
                        assert forall|j: int|
                            0 <= j < idx as int implies #[trigger] other.model()[j]
                            == self.model()[j] by {
                            assert(self.model()[j] == other.model()[j]);
                        }
                        assert(spec_seq_lt_at::<T>(other.model(), self.model(), idx as int));
                        lemma_seq_lt_asymmetric::<T>(other.model(), self.model());
                    }
                    return Ordering::Greater;
                },
                Ordering::Equal => {
                    idx += 1;
                },
            }
        }
        if lhs_len < rhs_len {
            proof {
                assert(spec_seq_lt_at::<T>(self.model(), other.model(), idx as int));
                lemma_seq_lt_asymmetric::<T>(self.model(), other.model());
            }
            Ordering::Less
        } else if lhs_len > rhs_len {
            proof {
                assert forall|j: int| 0 <= j < idx as int implies #[trigger] other.model()[j]
                    == self.model()[j] by {
                    assert(self.model()[j] == other.model()[j]);
                }
                assert(spec_seq_lt_at::<T>(other.model(), self.model(), idx as int));
                lemma_seq_lt_asymmetric::<T>(other.model(), self.model());
            }
            Ordering::Greater
        } else {
            proof {
                assert(self.model() =~= other.model());
                lemma_seq_lt_irreflexive::<T>(self.model());
            }
            Ordering::Equal
        }
    }
}

// ─── Structured collection errors & coherence-safe lifting ──────────────────
/// Abstract mathematical model of [`CollectionError`], carrying `int` counts
/// and indices so `SpecRule::spec_error` is total over arbitrary sequences.
pub enum SpecCollectionError<EM> {
    /// Collection length fell outside `[MIN, MAX]`.
    LenOutOfRange {
        /// Actual collection length.
        actual: int,
    },
    /// First element failing an inner element rule under [`AllItems`].
    BadItem {
        /// Zero-based index of the first failing element.
        index: int,
        /// Abstract error model reported by the inner rule.
        source: EM,
    },
    /// First duplicate element or key under [`Distinct`] or [`UniqueByKey`].
    DuplicateKey {
        /// Zero-based index of the first duplicate (`index >= 1`).
        index: int,
    },
    /// First out-of-order element under [`Sorted`].
    Unsorted {
        /// Zero-based index of the first element strictly less than its predecessor (`index >= 1`).
        index: int,
    },
    /// First forbidden element matching `P` under [`NoneOf`].
    ForbiddenItem {
        /// Zero-based index of the first matching element.
        index: int,
    },
    /// No element matched `P` under [`AnyOf`].
    NoneMatched,
}

/// Structured rejection error shared across `Vec<T>` collection rules
/// (`VS-CORE-05`, `ARC-L1-03`).
///
/// Structural rules ([`LenItems`], [`Distinct`], [`UniqueByKey`], [`Sorted`],
/// [`NoneOf`], [`AnyOf`]) use `CollectionError<Infallible>` so [`Self::BadItem`]
/// is uninhabited; [`AllItems<R>`] instantiates `EI = R::Error`. Compose
/// structural and element rules without coherence conflicts via
/// [`CollectionLenLift`] and [`AndCollection`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[verifier::allow(autoderive_clone_without_spec)]
pub enum CollectionError<EI = Infallible> {
    /// Collection length violated the declared `[MIN, MAX]` cardinality bound.
    LenOutOfRange {
        /// Actual number of items present.
        actual: usize,
    },
    /// First element failing an inner item rule under [`AllItems`].
    BadItem {
        /// Zero-based index of the first failing item.
        index: usize,
        /// Inner rule error for that item.
        source: EI,
    },
    /// First element duplicating an earlier key or item under [`UniqueByKey`]
    /// or [`Distinct`].
    DuplicateKey {
        /// Zero-based index of the first duplicate item (`index >= 1`).
        index: usize,
    },
    /// First element breaking non-decreasing key order under [`Sorted`].
    Unsorted {
        /// Zero-based index of the first out-of-order item (`index >= 1`).
        index: usize,
    },
    /// First element satisfying a forbidden predicate under [`NoneOf`].
    ForbiddenItem {
        /// Zero-based index of the first forbidden item.
        index: usize,
    },
    /// No element satisfied the required predicate under [`AnyOf`].
    NoneMatched,
}

impl<EI: Model> Model for CollectionError<EI> {
    type M = SpecCollectionError<EI::M>;

    open spec fn model(&self) -> SpecCollectionError<EI::M> {
        match self {
            Self::LenOutOfRange { actual } => SpecCollectionError::LenOutOfRange {
                actual: *actual as int,
            },
            Self::BadItem { index, source } => SpecCollectionError::BadItem {
                index: *index as int,
                source: source.model(),
            },
            Self::DuplicateKey { index } => SpecCollectionError::DuplicateKey {
                index: *index as int,
            },
            Self::Unsorted { index } => SpecCollectionError::Unsorted { index: *index as int },
            Self::ForbiddenItem { index } => SpecCollectionError::ForbiddenItem {
                index: *index as int,
            },
            Self::NoneMatched => SpecCollectionError::NoneMatched,
        }
    }
}

impl<EI: StableModel> StableModel for CollectionError<EI> {

}

/// Explicit zero-sized [`ErrorLift`] marker lifting
/// `CollectionError<Infallible>` into `CollectionError<E>` (`VS-API-01`,
/// `ARC-L1-05`).
///
/// Avoids Rust's overlapping blanket `From` conflict (`E0119`) when `E`
/// instantiates to `Infallible`, coexisting cleanly with [`IdLift`].
pub struct CollectionLenLift;

impl<E: Model> ErrorLift<CollectionError<Infallible>, CollectionError<E>> for CollectionLenLift {
    open spec fn spec_lift(src: SpecCollectionError<Infallible>) -> SpecCollectionError<E::M> {
        match src {
            SpecCollectionError::LenOutOfRange { actual } => SpecCollectionError::LenOutOfRange {
                actual,
            },
            SpecCollectionError::BadItem { .. } => arbitrary(),
            SpecCollectionError::DuplicateKey { index } => SpecCollectionError::DuplicateKey {
                index,
            },
            SpecCollectionError::Unsorted { index } => SpecCollectionError::Unsorted { index },
            SpecCollectionError::ForbiddenItem { index } => SpecCollectionError::ForbiddenItem {
                index,
            },
            SpecCollectionError::NoneMatched => SpecCollectionError::NoneMatched,
        }
    }

    #[inline]
    fn lift(src: CollectionError<Infallible>) -> (dst: CollectionError<E>) {
        match src {
            CollectionError::LenOutOfRange { actual } => CollectionError::LenOutOfRange { actual },
            #[cfg(verus_only)]
            CollectionError::BadItem { index: _index, source } => absurd_infallible(source),
            CollectionError::DuplicateKey { index } => CollectionError::DuplicateKey { index },
            CollectionError::Unsorted { index } => CollectionError::Unsorted { index },
            CollectionError::ForbiddenItem { index } => CollectionError::ForbiddenItem { index },
            CollectionError::NoneMatched => CollectionError::NoneMatched,
        }
    }
}

/// Heterogeneous collection conjunction lifting `A`'s `CollectionError<Infallible>`
/// into `B`'s `CollectionError<EI>` via [`CollectionLenLift`] (`VS-API-01`).
///
/// Works cleanly for both concrete element errors (`EI = MyItemError`) and the
/// identity case (`EI = Infallible`) with zero trait-coherence conflicts.
///
/// # Examples
///
/// ```
/// use core::convert::Infallible;
/// use vs_core::{AndCollection, CollectionError, Distinct, LenItems, Refined};
///
/// type BoundedDistinct = AndCollection<LenItems<1, 3>, Distinct, Infallible>;
/// let ok = Refined::<Vec<i32>, BoundedDistinct>::try_new(vec![1, 2]).unwrap();
/// assert_eq!(ok.as_inner(), &[1, 2]);
/// assert_eq!(
///     Refined::<Vec<i32>, BoundedDistinct>::try_new(vec![1, 1]).unwrap_err(),
///     CollectionError::DuplicateKey { index: 1 }
/// );
/// ```
///
/// Placing a canonicalising `AllItems<R>` after a content-sensitive rule such
/// as [`Distinct`] is rejected at compile time because canonicalisation could
/// merge distinct items into duplicates:
///
/// ```compile_fail
/// use vs_core::{AllItems, AndCollection, Distinct, Model, Refined, Rule, SpecRule};
///
/// #[derive(Debug, PartialEq, Eq)]
/// struct ErrTag;
/// impl Model for ErrTag { type M = Self; }
///
/// struct AbsNonZero;
/// impl SpecRule<i32> for AbsNonZero { type Error = ErrTag; }
/// impl Rule<i32> for AbsNonZero {
///     fn refine(raw: i32) -> Result<i32, ErrTag> {
///         if raw == 0 || raw == i32::MIN { Err(ErrTag) } else { Ok(raw.abs()) }
///     }
/// }
///
/// type Invalid = AndCollection<Distinct, AllItems<AbsNonZero>, ErrTag>;
/// let _ = Refined::<Vec<i32>, Invalid>::try_new(vec![-1, 1]);
/// ```
pub type AndCollection<A, B, EI = Infallible> = AndLift<
    A,
    CollectionLenLift,
    B,
    IdLift,
    CollectionError<EI>,
>;

// ─── PushError<P> for unwind-safe checked mutations ─────────────────────────
/// Abstract mathematical model of [`PushError`].
pub enum SpecPushError<PM> {
    /// Pushing or extending would exceed `MAX`.
    CapacityFull {
        /// Abstract model of the full rejected payload.
        payload: PM,
        /// Declared maximum item count.
        max: int,
    },
    /// Allocator reported a `try_reserve` failure.
    AllocFailed {
        /// Abstract model of the rejected payload.
        payload: PM,
    },
}

/// Structured error returned by checked in-place [`Refined::try_push`] and
/// [`Refined::try_extend`] on `Refined<Vec<T>, LenItems<MIN, MAX>>`
/// (`VS-PRIM-04`, `ARC-L1-03`, `ARC-MIG-01`).
///
/// Distinguishes domain-bound overflow ([`Self::CapacityFull`]) from
/// allocator-reported `Vec::try_reserve` failure ([`Self::AllocFailed`]) while
/// returning the rejected payload to the caller and leaving `self` unchanged.
#[derive(Debug, Clone, PartialEq, Eq)]
#[verifier::allow(autoderive_clone_without_spec)]
pub enum PushError<P> {
    /// Appending `payload` would exceed the collection's declared `MAX` bound.
    CapacityFull {
        /// Full rejected payload (`T` for `try_push`, staged `Vec<T>` for `try_extend`).
        payload: P,
        /// Declared maximum item count (`MAX`).
        max: usize,
    },
    /// Allocator reported failure while reserving backing memory via `try_reserve`.
    AllocFailed {
        /// Rejected payload (`T` for `try_push`, staged `Vec<T>` for `try_extend`).
        payload: P,
    },
}

impl<P: Model> Model for PushError<P> {
    type M = SpecPushError<P::M>;

    open spec fn model(&self) -> SpecPushError<P::M> {
        match self {
            Self::CapacityFull { payload, max } => SpecPushError::CapacityFull {
                payload: payload.model(),
                max: *max as int,
            },
            Self::AllocFailed { payload } => SpecPushError::AllocFailed {
                payload: payload.model(),
            },
        }
    }
}

impl<P: StableModel> StableModel for PushError<P> {

}

impl<P> PushError<P> {
    /// Borrow the rejected payload without consuming the error.
    #[inline]
    #[must_use]
    pub const fn payload(&self) -> (p: &P)
        ensures
            match self {
                Self::CapacityFull { payload, .. } => p == payload,
                Self::AllocFailed { payload } => p == payload,
            },
    {
        match self {
            Self::CapacityFull { payload, max: _max } => payload,
            Self::AllocFailed { payload } => payload,
        }
    }

    /// Consume the error and recover ownership of the rejected payload.
    #[inline]
    #[must_use]
    pub fn into_payload(self) -> (p: P)
        ensures
            match self {
                Self::CapacityFull { payload, .. } => p == payload,
                Self::AllocFailed { payload } => p == payload,
            },
    {
        match self {
            Self::CapacityFull { payload, max: _max } => payload,
            Self::AllocFailed { payload } => payload,
        }
    }
}

// ─── Sealed compile-time gates ──────────────────────────────────────────────
/// Sealed compile-time gate enforcing `MIN <= MAX` for [`LenItems`]
/// (`VS-PRIM-04`, `ARC-L1-03`).
pub struct LenItemsGate<const MIN: usize, const MAX: usize>;

impl<const MIN: usize, const MAX: usize> GateSealed for LenItemsGate<MIN, MAX> {

}

impl<const MIN: usize, const MAX: usize> Gate for LenItemsGate<MIN, MAX> {
    #[verifier::external_body]
    const VALID: () = assert!(MIN <= MAX, "LenItems: MIN must be <= MAX");

    open spec fn gate_wf() -> bool {
        MIN <= MAX
    }
}

/// Sealed compile-time gate enforcing `MIN >= 1` for total non-empty
/// collection accessors (`first`, `last`, `split_first`) on [`LenItems`].
pub struct NonEmptyMinGate<const MIN: usize>;

impl<const MIN: usize> GateSealed for NonEmptyMinGate<MIN> {

}

impl<const MIN: usize> Gate for NonEmptyMinGate<MIN> {
    #[verifier::external_body]
    const VALID: () = assert!(MIN >= 1, "NonEmptyCollection: MIN must be >= 1");

    open spec fn gate_wf() -> bool {
        MIN >= 1
    }
}

// ─── LenItems<MIN, MAX> & NonEmptyVec<MAX> ──────────────────────────────────
/// Collection cardinality rule requiring `MIN <= vec.len() <= MAX`
/// (`VS-PRIM-04`, `ARC-L1-03`).
///
/// Enforces `MIN <= MAX` at compile time via [`LenItemsGate`] in ordinary Rust
/// and via `SpecRule::rule_wf` under Verus.
///
/// # Examples
///
/// ```
/// use vs_core::{CollectionError, LenItems, Refined};
///
/// let ok = Refined::<Vec<&str>, LenItems<1, 3>>::try_new(vec!["a", "b"]).unwrap();
/// assert_eq!(ok.as_inner(), &["a", "b"]);
///
/// let err = Refined::<Vec<&str>, LenItems<1, 3>>::try_new(vec![]).unwrap_err();
/// assert_eq!(err, CollectionError::LenOutOfRange { actual: 0 });
/// ```
///
/// Inverted bounds (`MIN > MAX`) are rejected at compile time:
///
/// ```compile_fail
/// use vs_core::{LenItems, Refined};
///
/// let _ = Refined::<Vec<i32>, LenItems<5, 2>>::try_new(vec![]);
/// ```
pub struct LenItems<const MIN: usize, const MAX: usize>;

/// Convenience alias for a non-empty bounded collection (`LenItems<1, MAX>`).
pub type NonEmptyVec<const MAX: usize> = LenItems<1, MAX>;

impl<T: StableModel, const MIN: usize, const MAX: usize> SpecRule<Vec<T>> for LenItems<MIN, MAX> {
    type Error = CollectionError<Infallible>;

    open spec fn rule_wf() -> bool {
        MIN <= MAX
    }

    open spec fn is_pure_filter() -> bool {
        true
    }

    open spec fn spec_admits(raw: Seq<T::M>) -> bool {
        MIN as int <= raw.len() && raw.len() <= MAX as int
    }

    open spec fn spec_canon(raw: Seq<T::M>) -> Seq<T::M> {
        raw
    }

    open spec fn spec_carried(val: Seq<T::M>) -> bool {
        MIN as int <= val.len() && val.len() <= MAX as int
    }

    open spec fn spec_error(raw: Seq<T::M>) -> SpecCollectionError<Infallible> {
        SpecCollectionError::LenOutOfRange { actual: raw.len() as int }
    }

    proof fn lemma_canon_carried(raw: Seq<T::M>) {
    }

    proof fn lemma_carried_admits(val: Seq<T::M>) {
    }

    proof fn lemma_carried_idempotent(val: Seq<T::M>) {
    }
}

impl<T: StableModel, const MIN: usize, const MAX: usize> Rule<Vec<T>> for LenItems<MIN, MAX> {
    #[inline]
    fn refine(raw: Vec<T>) -> (res: Result<Vec<T>, CollectionError<Infallible>>) {
        force_gate::<LenItemsGate<MIN, MAX>>();
        let len = raw.len();
        if len < MIN || len > MAX {
            Err(CollectionError::LenOutOfRange { actual: len })
        } else {
            Ok(raw)
        }
    }
}

impl<T: StableModel, const MIN: usize, const MAX: usize> PureSealed<Vec<T>> for LenItems<MIN, MAX> {

}

impl<T: StableModel, const MIN: usize, const MAX: usize> PureFilter<Vec<T>> for LenItems<MIN, MAX> {
    proof fn lemma_pure_filter(x: Seq<T::M>) {
    }
}

// ─── AllItems<R> (deep elementwise canonicalisation + deterministic error) ──
/// Deterministic specification of the first index `>= from` failing `R` in
/// `raw` (or `raw.len()` if all elements from `from` onward are admitted).
pub open spec fn spec_first_bad_item<T: StableModel, R: SpecRule<T>>(
    raw: Seq<T::M>,
    from: int,
) -> int
    decreases raw.len() - from,
{
    if from < 0 || from >= raw.len() {
        raw.len() as int
    } else if !R::spec_admits(raw[from]) {
        from
    } else {
        spec_first_bad_item::<T, R>(raw, from + 1)
    }
}

proof fn lemma_first_bad_item_exact<T: StableModel, R: SpecRule<T>>(
    raw: Seq<T::M>,
    from: int,
    idx: int,
)
    requires
        0 <= from <= idx < raw.len(),
        forall|j: int| from <= j < idx ==> R::spec_admits(#[trigger] raw[j]),
        !R::spec_admits(raw[idx]),
    ensures
        spec_first_bad_item::<T, R>(raw, from) == idx,
    decreases idx - from,
{
    if from < idx {
        assert(R::spec_admits(raw[from]));
        lemma_first_bad_item_exact::<T, R>(raw, from + 1, idx);
    }
}

/// Apply element rule `R` to every item in a `Vec<T>`, canonicalising each
/// element in order and reporting the first failing index on rejection
/// (`VS-PRIM-04`, `ARC-L1-03`).
///
/// # `Refined<Vec<T>, AllItems<R>>` vs `Vec<Refined<T, R>>`
///
/// Choose between the two representations according to how downstream callers
/// consume elements (`VS-PRIM-04`, `ARC-L1-03`):
///
/// - **`Refined<Vec<T>, AllItems<R>>`** stores a flat `Vec<T>` with zero
///   per-element wrapper type. Iterating `as_inner().iter()` yields `&T` (not
///   `&Refined<T, R>`), which integrates directly with slice-based APIs that
///   expect `&[T]` while Verus callers still retain
///   `forall|i| R::spec_carried(v.model()[i])`.
/// - **`Vec<Refined<T, R>>`** carries each element's proof in its element type
///   (with identical memory layout because `Refined<T, R>` is
///   `#[repr(transparent)]`), preserving per-element refinement proofs across
///   iteration, indexing, and extraction in ordinary non-Verus Rust.
///
/// # Purity and `PipelineCompatible`
///
/// Because [`AllItems::refine`] moves elements through `Vec::into_iter()` and
/// builds a fresh `Vec<T>`, it does not claim Layer 0 physical buffer identity
/// (`out == raw` in [`PureFilter`]). Instead:
///
/// - `AllItems<R>` always preserves collection length, so [`LenItems`] is
///   [`PipelineCompatible`] with `AllItems<R>` for **every** `R` (pure or
///   canonicalising), allowing `AndCollection<LenItems<MIN, MAX>, AllItems<R>,
///   R::Error>` to check cardinality first (`VS-TCB-02`).
/// - When `R: PureFilter<T>`, `AllItems<R>` is model-pure
///   (`lemma_all_items_pure_model`), so [`Distinct`], [`UniqueByKey`],
///   [`Sorted`], [`NoneOf`], and [`AnyOf`] are [`PipelineCompatible`] with
///   `AllItems<R>`; canonicalising `R` after content-sensitive rules (such as
///   `AndCollection<Distinct, AllItems<Canonical>, _>`) is rejected at compile
///   time.
#[verifier::reject_recursive_types(R)]
pub struct AllItems<R>(RuleMarker<R>);

impl<T: StableModel, R: SpecRule<T>> SpecRule<Vec<T>> for AllItems<R> {
    type Error = CollectionError<R::Error>;

    open spec fn rule_wf() -> bool {
        R::rule_wf()
    }

    open spec fn spec_admits(raw: Seq<T::M>) -> bool {
        forall|i: int| 0 <= i < raw.len() ==> R::spec_admits(#[trigger] raw[i])
    }

    open spec fn spec_canon(raw: Seq<T::M>) -> Seq<T::M> {
        Seq::new(raw.len(), |i: int| R::spec_canon(raw[i]))
    }

    open spec fn spec_carried(val: Seq<T::M>) -> bool {
        forall|i: int| 0 <= i < val.len() ==> R::spec_carried(#[trigger] val[i])
    }

    open spec fn spec_error(raw: Seq<T::M>) -> SpecCollectionError<<R::Error as Model>::M> {
        let idx = spec_first_bad_item::<T, R>(raw, 0);
        SpecCollectionError::BadItem { index: idx, source: R::spec_error(raw[idx]) }
    }

    proof fn lemma_canon_carried(raw: Seq<T::M>) {
        let canon = Self::spec_canon(raw);
        assert forall|i: int| 0 <= i < canon.len() implies R::spec_carried(#[trigger] canon[i]) by {
            assert(R::spec_admits(raw[i]));
            R::lemma_canon_carried(raw[i]);
        }
    }

    proof fn lemma_carried_admits(val: Seq<T::M>) {
        assert forall|i: int| 0 <= i < val.len() implies R::spec_admits(#[trigger] val[i]) by {
            assert(R::spec_carried(val[i]));
            R::lemma_carried_admits(val[i]);
        }
    }

    proof fn lemma_carried_idempotent(val: Seq<T::M>) {
        let canon = Self::spec_canon(val);
        assert forall|i: int| 0 <= i < val.len() implies canon[i] == val[i] by {
            assert(R::spec_carried(val[i]));
            R::lemma_carried_idempotent(val[i]);
        }
        assert(canon =~= val);
    }
}

impl<T: StableModel, R: Rule<T>> Rule<Vec<T>> for AllItems<R> {
    fn refine(raw: Vec<T>) -> (res: Result<Vec<T>, CollectionError<R::Error>>) {
        let ghost raw_seq = raw@;
        let ghost raw_model = raw.model();
        let len = raw.len();
        let mut out: Vec<T> = Vec::with_capacity(len);
        let mut iter = raw.into_iter();
        let mut idx: usize = 0;

        loop
            invariant
                R::rule_wf(),
                len as int == raw_seq.len(),
                raw_model == raw.model(),
                raw_model == Seq::new(raw_seq.len(), |i: int| raw_seq[i].model()),
                0 <= idx <= len,
                out@.len() == idx,
                iter.obeys_prophetic_iter_laws(),
                iter.remaining() == raw_seq.subrange(idx as int, raw_seq.len() as int),
                forall|j: int| 0 <= j < idx ==> R::spec_admits(#[trigger] raw_model[j]),
                forall|j: int|
                    0 <= j < idx ==> (#[trigger] out@[j]).model() == R::spec_canon(raw_model[j])
                        && R::spec_carried(out@[j].model()),
            decreases len - idx,
        {
            if let Some(item) = iter.next() {
                let item_res = R::refine(item);
                proof {
                    assert(item == raw_seq[idx as int]);
                    assert(item.model() == raw_model[idx as int]);
                }
                match item_res {
                    Ok(canon) => {
                        out.push(canon);
                        #[expect(
                            clippy::arithmetic_side_effects,
                            reason = "Verus proves iter.remaining().len() > 0 so idx < len <= usize::MAX"
                        )]
                        {
                            idx += 1;
                        }
                    },
                    Err(source) => {
                        proof {
                            lemma_first_bad_item_exact::<T, R>(raw_model, 0, idx as int);
                            assert(!Self::spec_admits(raw_model));
                        }
                        return Err(CollectionError::BadItem { index: idx, source });
                    },
                }
            } else {
                proof {
                    assert(idx == len);
                    assert(out.model() =~= Self::spec_canon(raw_model));
                    assert(Self::spec_admits(raw_model));
                    assert(Self::spec_carried(out.model()));
                }
                return Ok(out);
            }
        }
    }
}

/// Proves that whenever `R` is a [`PureFilter`], [`AllItems<R>`] is model-pure
/// (`spec_canon(x) == x` and `spec_carried(x) <==> spec_admits(x)`).
pub proof fn lemma_all_items_pure_model<T: StableModel, R: PureFilter<T>>(x: Seq<T::M>)
    requires
        R::rule_wf(),
    ensures
        AllItems::<R>::spec_admits(x) ==> AllItems::<R>::spec_canon(x) == x,
        AllItems::<R>::spec_carried(x) <==> AllItems::<R>::spec_admits(x),
{
    if AllItems::<R>::spec_admits(x) {
        let canon = AllItems::<R>::spec_canon(x);
        assert forall|i: int| 0 <= i < x.len() implies canon[i] == x[i] by {
            assert(R::spec_admits(x[i]));
            R::lemma_pure_filter(x[i]);
        }
        assert(canon =~= x);
    }
    assert forall|i: int| 0 <= i < x.len() implies (R::spec_carried(#[trigger] x[i])
        <==> R::spec_admits(x[i])) by {
        R::lemma_pure_filter(x[i]);
    }
}

// `LenItems<MIN, MAX>` followed by ANY `AllItems<R>` (pure or canonicalising)
// preserves length and therefore whole-pipeline idempotence!
impl<T: StableModel, const MIN: usize, const MAX: usize, R: SpecRule<T>> PipelineSealed<
    Vec<T>,
    AllItems<R>,
> for LenItems<MIN, MAX> {

}

impl<T: StableModel, const MIN: usize, const MAX: usize, R: SpecRule<T>> PipelineCompatible<
    Vec<T>,
    AllItems<R>,
> for LenItems<MIN, MAX> {
    proof fn lemma_pipeline_compatible(mid: Seq<T::M>) {
        let y = AllItems::<R>::spec_canon(mid);
        assert(y.len() == mid.len());
        AllItems::<R>::lemma_canon_carried(mid);
        AllItems::<R>::lemma_carried_admits(y);
        AllItems::<R>::lemma_carried_idempotent(y);
    }
}

// ─── KeyFn<T>, IdentityKey, UniqueByKey<K>, Distinct, Sorted<K> ─────────────
/// Verified key-projection contract for [`UniqueByKey`] and [`Sorted`]
/// (`VS-PRIM-04`, `VS-CORE-04`, `ARC-L1-03`).
///
/// Operates directly on borrowed `&T` elements without cloning or requiring
/// `T: 'static`, so `Vec<String>`, `Vec<&'a str>`, and non-`Clone` domain
/// carriers work cleanly with [`IdentityKey`] and custom key extractors.
pub trait KeyFn<T: StableModel>: Sized {
    /// Abstract key type carrying an injective [`Model`].
    type Key: Model;

    /// Pure specification-level key projection on `T::M`.
    spec fn spec_key(item: T::M) -> <Self::Key as Model>::M;

    /// Test key equality on two borrowed items when `Self::Key: VerifiedEq`.
    fn keys_eq(a: &T, b: &T) -> (eq: bool) where Self::Key: VerifiedEq
        ensures
            eq <==> (Self::spec_key(a.model()) == Self::spec_key(b.model())),
    ;

    /// Compare keys on two borrowed items when `Self::Key: VerifiedOrd`.
    fn keys_cmp(a: &T, b: &T) -> (ord: Ordering) where Self::Key: VerifiedOrd
        ensures
            (ord == Ordering::Less) <==> <Self::Key as VerifiedOrd>::spec_lt(
                Self::spec_key(a.model()),
                Self::spec_key(b.model()),
            ),
            (ord == Ordering::Equal) <==> (Self::spec_key(a.model()) == Self::spec_key(b.model())),
            (ord == Ordering::Greater) <==> <Self::Key as VerifiedOrd>::spec_lt(
                Self::spec_key(b.model()),
                Self::spec_key(a.model()),
            ),
    ;
}

/// Identity [`KeyFn`] projecting each element to itself (`ARC-L1-03`).
///
/// Works for any `T: StableModel` with zero cloning and no `T: 'static` bound.
pub struct IdentityKey;

impl<T: StableModel> KeyFn<T> for IdentityKey {
    type Key = T;

    open spec fn spec_key(item: T::M) -> T::M {
        item
    }

    #[inline]
    fn keys_eq(a: &T, b: &T) -> (eq: bool) where T: VerifiedEq {
        a.verified_eq(b)
    }

    #[inline]
    fn keys_cmp(a: &T, b: &T) -> (ord: Ordering) where T: VerifiedOrd {
        a.verified_cmp(b)
    }
}

/// Whether `raw[j]` shares a key with some earlier element `raw[i]` (`0 <= i < j`).
pub open spec fn spec_has_earlier_dup_key<T: StableModel, K: KeyFn<T>>(
    raw: Seq<T::M>,
    j: int,
) -> bool {
    exists|i: int| 0 <= i < j && K::spec_key(#[trigger] raw[i]) == K::spec_key(raw[j])
}

/// Deterministic specification of the smallest index `>= from` duplicating an
/// earlier key under `K` (or `raw.len()` when all keys from `from` onward are
/// unique).
pub open spec fn spec_first_dup_key<T: StableModel, K: KeyFn<T>>(raw: Seq<T::M>, from: int) -> int
    decreases raw.len() - from,
{
    if from < 0 || from >= raw.len() {
        raw.len() as int
    } else if spec_has_earlier_dup_key::<T, K>(raw, from) {
        from
    } else {
        spec_first_dup_key::<T, K>(raw, from + 1)
    }
}

proof fn lemma_first_dup_key_exact<T: StableModel, K: KeyFn<T>>(raw: Seq<T::M>, from: int, idx: int)
    requires
        0 <= from <= idx < raw.len(),
        forall|k: int| from <= k < idx ==> !spec_has_earlier_dup_key::<T, K>(raw, k),
        spec_has_earlier_dup_key::<T, K>(raw, idx),
    ensures
        spec_first_dup_key::<T, K>(raw, from) == idx,
    decreases idx - from,
{
    if from < idx {
        assert(!spec_has_earlier_dup_key::<T, K>(raw, from));
        lemma_first_dup_key_exact::<T, K>(raw, from + 1, idx);
    }
}

/// Require all elements of `Vec<T>` to have pairwise-distinct keys under `K`
/// (`VS-PRIM-04`, `VS-CORE-04`, `ARC-L1-03`, `ARC-MIG-01`).
///
/// Drops `T` from the marker struct so borrowed `Vec<&'a T>` works without
/// `T: 'static`. Rejects with [`CollectionError::DuplicateKey`] naming the
/// first duplicate index.
#[verifier::reject_recursive_types(K)]
pub struct UniqueByKey<K>(RuleMarker<K>);

impl<T: StableModel, K: KeyFn<T>> SpecRule<Vec<T>> for UniqueByKey<K> where K::Key: VerifiedEq {
    type Error = CollectionError<Infallible>;

    open spec fn rule_wf() -> bool {
        true
    }

    open spec fn is_pure_filter() -> bool {
        true
    }

    open spec fn spec_admits(raw: Seq<T::M>) -> bool {
        forall|i: int, j: int|
            0 <= i < j < raw.len() ==> K::spec_key(#[trigger] raw[i]) != K::spec_key(
                #[trigger] raw[j],
            )
    }

    open spec fn spec_canon(raw: Seq<T::M>) -> Seq<T::M> {
        raw
    }

    open spec fn spec_carried(val: Seq<T::M>) -> bool {
        <Self as SpecRule<Vec<T>>>::spec_admits(val)
    }

    open spec fn spec_error(raw: Seq<T::M>) -> SpecCollectionError<Infallible> {
        SpecCollectionError::DuplicateKey { index: spec_first_dup_key::<T, K>(raw, 0) }
    }

    proof fn lemma_canon_carried(raw: Seq<T::M>) {
    }

    proof fn lemma_carried_admits(val: Seq<T::M>) {
    }

    proof fn lemma_carried_idempotent(val: Seq<T::M>) {
    }
}

impl<T: StableModel, K: KeyFn<T>> Rule<Vec<T>> for UniqueByKey<K> where K::Key: VerifiedEq {
    #[expect(
        clippy::arithmetic_side_effects,
        clippy::indexing_slicing,
        reason = "Verus loop invariants prove 0 <= i < j < len == raw.len()"
    )]
    fn refine(raw: Vec<T>) -> (res: Result<Vec<T>, CollectionError<Infallible>>) {
        let ghost raw_model = raw.model();
        let len = raw.len();
        let mut j: usize = 1;
        while j < len
            invariant
                len == raw@.len(),
                raw_model == raw.model(),
                1 <= j,
                len == 0 || j <= len,
                forall|a: int, b: int|
                    0 <= a < b < j && b < len ==> K::spec_key(#[trigger] raw_model[a])
                        != K::spec_key(#[trigger] raw_model[b]),
            decreases len - j,
        {
            let mut i: usize = 0;
            while i < j
                invariant
                    len == raw@.len(),
                    raw_model == raw.model(),
                    0 <= i <= j < len,
                    forall|a: int, b: int|
                        0 <= a < b < j ==> K::spec_key(#[trigger] raw_model[a]) != K::spec_key(
                            #[trigger] raw_model[b],
                        ),
                    forall|a: int|
                        0 <= a < i ==> K::spec_key(#[trigger] raw_model[a]) != K::spec_key(
                            raw_model[j as int],
                        ),
                decreases j - i,
            {
                if K::keys_eq(&raw [i], &raw [j]) {
                    proof {
                        assert(K::spec_key(raw_model[i as int]) == K::spec_key(
                            raw_model[j as int],
                        ));
                        assert(spec_has_earlier_dup_key::<T, K>(raw_model, j as int));
                        assert forall|k: int| 0 <= k < j as int implies !spec_has_earlier_dup_key::<
                            T,
                            K,
                        >(raw_model, k) by {
                            if spec_has_earlier_dup_key::<T, K>(raw_model, k) {
                                let a = choose|a: int|
                                    0 <= a < k && K::spec_key(#[trigger] raw_model[a])
                                        == K::spec_key(raw_model[k]);
                                assert(K::spec_key(raw_model[a]) != K::spec_key(raw_model[k]));
                            }
                        }
                        lemma_first_dup_key_exact::<T, K>(raw_model, 0, j as int);
                        assert(!Self::spec_admits(raw_model));
                    }
                    return Err(CollectionError::DuplicateKey { index: j });
                }
                i += 1;
            }
            j += 1;
        }
        Ok(raw)
    }
}

impl<T: StableModel, K: KeyFn<T>> PureSealed<Vec<T>> for UniqueByKey<K> where K::Key: VerifiedEq {

}

impl<T: StableModel, K: KeyFn<T>> PureFilter<Vec<T>> for UniqueByKey<K> where K::Key: VerifiedEq {
    proof fn lemma_pure_filter(x: Seq<T::M>) {
    }
}

impl<T: StableModel, K: KeyFn<T>, R: PureFilter<T>> PipelineSealed<
    Vec<T>,
    AllItems<R>,
> for UniqueByKey<K> where K::Key: VerifiedEq {

}

impl<T: StableModel, K: KeyFn<T>, R: PureFilter<T>> PipelineCompatible<
    Vec<T>,
    AllItems<R>,
> for UniqueByKey<K> where K::Key: VerifiedEq {
    proof fn lemma_pipeline_compatible(mid: Seq<T::M>) {
        lemma_all_items_pure_model::<T, R>(mid);
        AllItems::<R>::lemma_canon_carried(mid);
        AllItems::<R>::lemma_carried_admits(mid);
        AllItems::<R>::lemma_carried_idempotent(mid);
    }
}

// ─── Distinct (pairwise-distinct elements, NO T parameter!) ─────────────────
/// Whether `raw[j]` equals some earlier element `raw[i]` (`0 <= i < j`).
pub open spec fn spec_has_earlier_dup_item<T: StableModel>(raw: Seq<T::M>, j: int) -> bool {
    exists|i: int| 0 <= i < j && #[trigger] raw[i] == raw[j]
}

/// Deterministic specification of the first duplicate index `>= from` in `raw`.
pub open spec fn spec_first_dup_item<T: StableModel>(raw: Seq<T::M>, from: int) -> int
    decreases raw.len() - from,
{
    if from < 0 || from >= raw.len() {
        raw.len() as int
    } else if spec_has_earlier_dup_item::<T>(raw, from) {
        from
    } else {
        spec_first_dup_item::<T>(raw, from + 1)
    }
}

proof fn lemma_first_dup_item_exact<T: StableModel>(raw: Seq<T::M>, from: int, idx: int)
    requires
        0 <= from <= idx < raw.len(),
        forall|k: int| from <= k < idx ==> !spec_has_earlier_dup_item::<T>(raw, k),
        spec_has_earlier_dup_item::<T>(raw, idx),
    ensures
        spec_first_dup_item::<T>(raw, from) == idx,
    decreases idx - from,
{
    if from < idx {
        assert(!spec_has_earlier_dup_item::<T>(raw, from));
        lemma_first_dup_item_exact::<T>(raw, from + 1, idx);
    }
}

/// Require all elements of `Vec<T>` to be pairwise distinct under [`VerifiedEq`]
/// (`VS-PRIM-04`, `VS-CORE-04`, `ARC-L1-03`, `ARC-MIG-01`).
///
/// Drops `T` from the marker struct so borrowed `Vec<&'a T>` works without
/// `T: 'static`. Rejects with [`CollectionError::DuplicateKey`] naming the
/// first duplicate index.
pub struct Distinct;

impl<T: StableModel + VerifiedEq> SpecRule<Vec<T>> for Distinct {
    type Error = CollectionError<Infallible>;

    open spec fn rule_wf() -> bool {
        true
    }

    open spec fn is_pure_filter() -> bool {
        true
    }

    open spec fn spec_admits(raw: Seq<T::M>) -> bool {
        forall|i: int, j: int| 0 <= i < j < raw.len() ==> #[trigger] raw[i] != #[trigger] raw[j]
    }

    open spec fn spec_canon(raw: Seq<T::M>) -> Seq<T::M> {
        raw
    }

    open spec fn spec_carried(val: Seq<T::M>) -> bool {
        <Self as SpecRule<Vec<T>>>::spec_admits(val)
    }

    open spec fn spec_error(raw: Seq<T::M>) -> SpecCollectionError<Infallible> {
        SpecCollectionError::DuplicateKey { index: spec_first_dup_item::<T>(raw, 0) }
    }

    proof fn lemma_canon_carried(raw: Seq<T::M>) {
    }

    proof fn lemma_carried_admits(val: Seq<T::M>) {
    }

    proof fn lemma_carried_idempotent(val: Seq<T::M>) {
    }
}

impl<T: StableModel + VerifiedEq> Rule<Vec<T>> for Distinct {
    #[expect(
        clippy::arithmetic_side_effects,
        clippy::indexing_slicing,
        reason = "Verus loop invariants prove 0 <= i < j < len == raw.len()"
    )]
    fn refine(raw: Vec<T>) -> (res: Result<Vec<T>, CollectionError<Infallible>>) {
        let ghost raw_model = raw.model();
        let len = raw.len();
        let mut j: usize = 1;
        while j < len
            invariant
                len == raw@.len(),
                raw_model == raw.model(),
                1 <= j,
                len == 0 || j <= len,
                forall|a: int, b: int|
                    0 <= a < b < j && b < len ==> #[trigger] raw_model[a]
                        != #[trigger] raw_model[b],
            decreases len - j,
        {
            let mut i: usize = 0;
            while i < j
                invariant
                    len == raw@.len(),
                    raw_model == raw.model(),
                    0 <= i <= j < len,
                    forall|a: int, b: int|
                        0 <= a < b < j ==> #[trigger] raw_model[a] != #[trigger] raw_model[b],
                    forall|a: int| 0 <= a < i ==> #[trigger] raw_model[a] != raw_model[j as int],
                decreases j - i,
            {
                if raw[i].verified_eq(&raw [j]) {
                    proof {
                        assert(raw_model[i as int] == raw_model[j as int]);
                        assert(spec_has_earlier_dup_item::<T>(raw_model, j as int));
                        assert forall|k: int|
                            0 <= k < j as int implies !spec_has_earlier_dup_item::<T>(
                            raw_model,
                            k,
                        ) by {
                            if spec_has_earlier_dup_item::<T>(raw_model, k) {
                                let a = choose|a: int|
                                    0 <= a < k && #[trigger] raw_model[a] == raw_model[k];
                                assert(raw_model[a] != raw_model[k]);
                            }
                        }
                        lemma_first_dup_item_exact::<T>(raw_model, 0, j as int);
                        assert(!<Self as SpecRule<Vec<T>>>::spec_admits(raw_model));
                    }
                    return Err(CollectionError::DuplicateKey { index: j });
                }
                i += 1;
            }
            j += 1;
        }
        Ok(raw)
    }
}

impl<T: StableModel + VerifiedEq> PureSealed<Vec<T>> for Distinct {

}

impl<T: StableModel + VerifiedEq> PureFilter<Vec<T>> for Distinct {
    proof fn lemma_pure_filter(x: Seq<T::M>) {
    }
}

impl<T: StableModel + VerifiedEq, R: PureFilter<T>> PipelineSealed<
    Vec<T>,
    AllItems<R>,
> for Distinct {

}

impl<T: StableModel + VerifiedEq, R: PureFilter<T>> PipelineCompatible<
    Vec<T>,
    AllItems<R>,
> for Distinct {
    proof fn lemma_pipeline_compatible(mid: Seq<T::M>) {
        lemma_all_items_pure_model::<T, R>(mid);
        AllItems::<R>::lemma_canon_carried(mid);
        AllItems::<R>::lemma_carried_admits(mid);
        AllItems::<R>::lemma_carried_idempotent(mid);
    }
}

// ─── Sorted<K = IdentityKey> (non-decreasing key order, NO T parameter!) ────
/// Deterministic specification of the first index `>= from` (`from >= 1`)
/// strictly smaller than its predecessor under `K`.
pub open spec fn spec_first_unsorted<T: StableModel, K: KeyFn<T>>(
    raw: Seq<T::M>,
    from: int,
) -> int where K::Key: VerifiedOrd
    decreases raw.len() - from,
{
    if from < 1 || from >= raw.len() {
        raw.len() as int
    } else if <K::Key as VerifiedOrd>::spec_lt(K::spec_key(raw[from]), K::spec_key(raw[from - 1])) {
        from
    } else {
        spec_first_unsorted::<T, K>(raw, from + 1)
    }
}

proof fn lemma_first_unsorted_exact<T: StableModel, K: KeyFn<T>>(
    raw: Seq<T::M>,
    from: int,
    idx: int,
) where K::Key: VerifiedOrd
    requires
        1 <= from <= idx < raw.len(),
        forall|k: int|
            from <= k < idx ==> !<K::Key as VerifiedOrd>::spec_lt(
                K::spec_key(#[trigger] raw[k]),
                K::spec_key(raw[k - 1]),
            ),
        <K::Key as VerifiedOrd>::spec_lt(K::spec_key(raw[idx]), K::spec_key(raw[idx - 1])),
    ensures
        spec_first_unsorted::<T, K>(raw, from) == idx,
    decreases idx - from,
{
    if from < idx {
        assert(!<K::Key as VerifiedOrd>::spec_lt(
            K::spec_key(raw[from]),
            K::spec_key(raw[from - 1]),
        ));
        lemma_first_unsorted_exact::<T, K>(raw, from + 1, idx);
    }
}

/// Require elements of `Vec<T>` to be sorted in non-decreasing order of their
/// [`KeyFn`] keys (`key(v[i]) <= key(v[i + 1])`) (`VS-PRIM-04`, `VS-CORE-04`,
/// `ARC-L1-03`, `ARC-MIG-01`).
///
/// Drops `T` from the marker struct (and defaults `K = IdentityKey`) so
/// `Refined<Vec<&'a T>, Sorted<IdentityKey>>` and `Refined<Vec<&'a str>,
/// Sorted<CustomKey>>` work cleanly without `T: 'static`.
///
/// Rejects with [`CollectionError::Unsorted`] naming the first index `>= 1`
/// whose key is strictly less than its predecessor's key.
#[verifier::reject_recursive_types(K)]
pub struct Sorted<K = IdentityKey>(RuleMarker<K>);

impl<T: StableModel, K: KeyFn<T>> SpecRule<Vec<T>> for Sorted<K> where K::Key: VerifiedOrd {
    type Error = CollectionError<Infallible>;

    open spec fn rule_wf() -> bool {
        true
    }

    open spec fn is_pure_filter() -> bool {
        true
    }

    open spec fn spec_admits(raw: Seq<T::M>) -> bool {
        forall|i: int|
            1 <= i < raw.len() ==> !<K::Key as VerifiedOrd>::spec_lt(
                K::spec_key(#[trigger] raw[i]),
                K::spec_key(raw[i - 1]),
            )
    }

    open spec fn spec_canon(raw: Seq<T::M>) -> Seq<T::M> {
        raw
    }

    open spec fn spec_carried(val: Seq<T::M>) -> bool {
        <Self as SpecRule<Vec<T>>>::spec_admits(val)
    }

    open spec fn spec_error(raw: Seq<T::M>) -> SpecCollectionError<Infallible> {
        SpecCollectionError::Unsorted { index: spec_first_unsorted::<T, K>(raw, 1) }
    }

    proof fn lemma_canon_carried(raw: Seq<T::M>) {
    }

    proof fn lemma_carried_admits(val: Seq<T::M>) {
    }

    proof fn lemma_carried_idempotent(val: Seq<T::M>) {
    }
}

impl<T: StableModel, K: KeyFn<T>> Rule<Vec<T>> for Sorted<K> where K::Key: VerifiedOrd {
    #[expect(
        clippy::arithmetic_side_effects,
        clippy::indexing_slicing,
        reason = "Verus loop invariant proves 1 <= idx < len == raw.len()"
    )]
    fn refine(raw: Vec<T>) -> (res: Result<Vec<T>, CollectionError<Infallible>>) {
        let ghost raw_model = raw.model();
        let len = raw.len();
        let mut idx: usize = 1;
        while idx < len
            invariant
                len == raw@.len(),
                raw_model == raw.model(),
                1 <= idx,
                len == 0 || idx <= len,
                forall|k: int|
                    1 <= k < idx && k < len ==> !<K::Key as VerifiedOrd>::spec_lt(
                        K::spec_key(#[trigger] raw_model[k]),
                        K::spec_key(raw_model[k - 1]),
                    ),
            decreases len - idx,
        {
            if matches!(K::keys_cmp(&raw[idx - 1], &raw[idx]), Ordering::Greater) {
                proof {
                    assert(<K::Key as VerifiedOrd>::spec_lt(
                        K::spec_key(raw_model[idx as int]),
                        K::spec_key(raw_model[idx as int - 1]),
                    ));
                    lemma_first_unsorted_exact::<T, K>(raw_model, 1, idx as int);
                    assert(!Self::spec_admits(raw_model));
                }
                return Err(CollectionError::Unsorted { index: idx });
            }
            idx += 1;
        }
        Ok(raw)
    }
}

impl<T: StableModel, K: KeyFn<T>> PureSealed<Vec<T>> for Sorted<K> where K::Key: VerifiedOrd {

}

impl<T: StableModel, K: KeyFn<T>> PureFilter<Vec<T>> for Sorted<K> where K::Key: VerifiedOrd {
    proof fn lemma_pure_filter(x: Seq<T::M>) {
    }
}

impl<T: StableModel, K: KeyFn<T>, R: PureFilter<T>> PipelineSealed<Vec<T>, AllItems<R>> for Sorted<
    K,
> where K::Key: VerifiedOrd {

}

impl<T: StableModel, K: KeyFn<T>, R: PureFilter<T>> PipelineCompatible<
    Vec<T>,
    AllItems<R>,
> for Sorted<K> where K::Key: VerifiedOrd {
    proof fn lemma_pipeline_compatible(mid: Seq<T::M>) {
        lemma_all_items_pure_model::<T, R>(mid);
        AllItems::<R>::lemma_canon_carried(mid);
        AllItems::<R>::lemma_carried_admits(mid);
        AllItems::<R>::lemma_carried_idempotent(mid);
    }
}

/// Global pairwise consequence of [`Sorted`]: whenever a sequence satisfies
/// `Sorted<K>::spec_carried`, every earlier index `i < j` satisfies
/// `key(val[i]) <= key(val[j])` (i.e., `!spec_lt(key(val[j]), key(val[i]))`).
pub proof fn lemma_sorted_pairwise<T: StableModel, K: KeyFn<T>>(
    val: Seq<T::M>,
    i: int,
    j: int,
) where K::Key: VerifiedOrd
    requires
        <Sorted<K> as SpecRule<Vec<T>>>::spec_carried(val),
        0 <= i < j < val.len(),
    ensures
        !<K::Key as VerifiedOrd>::spec_lt(K::spec_key(val[j]), K::spec_key(val[i])),
    decreases j - i,
{
    if j == i + 1 {
        assert(!<K::Key as VerifiedOrd>::spec_lt(K::spec_key(val[j]), K::spec_key(val[j - 1])));
    } else {
        lemma_sorted_pairwise::<T, K>(val, i, j - 1);
        let ki = K::spec_key(val[i]);
        let km = K::spec_key(val[j - 1]);
        let kj = K::spec_key(val[j]);
        assert(!<K::Key as VerifiedOrd>::spec_lt(km, ki));
        assert(!<K::Key as VerifiedOrd>::spec_lt(kj, km));
        <K::Key as VerifiedOrd>::lemma_ord_total(ki, km);
        <K::Key as VerifiedOrd>::lemma_ord_total(km, kj);
        if <K::Key as VerifiedOrd>::spec_lt(kj, ki) {
            if ki == km {
                assert(<K::Key as VerifiedOrd>::spec_lt(kj, km));
            } else {
                <K::Key as VerifiedOrd>::lemma_ord_transitive(kj, ki, km);
            }
        }
    }
}

// ─── ItemPredicate<T>, NoneOf<P>, AnyOf<P> ──────────────────────────────────
/// Verified element predicate for [`NoneOf`] and [`AnyOf`] (`VS-PRIM-04`,
/// `VS-CORE-04`, `ARC-L1-03`).
///
/// Carries no `T: 'static` bound so borrowed elements such as `&'a str` are
/// first-class.
pub trait ItemPredicate<T: StableModel>: Sized {
    /// Abstract mathematical predicate on `T::M`.
    spec fn spec_matches(item: T::M) -> bool;

    /// Test whether `item` satisfies `Self::spec_matches`.
    fn matches(item: &T) -> (matched: bool)
        ensures
            matched <==> Self::spec_matches(item.model()),
    ;
}

/// Deterministic specification of the first index `>= from` matching `P`.
pub open spec fn spec_first_matching_item<T: StableModel, P: ItemPredicate<T>>(
    raw: Seq<T::M>,
    from: int,
) -> int
    decreases raw.len() - from,
{
    if from < 0 || from >= raw.len() {
        raw.len() as int
    } else if P::spec_matches(raw[from]) {
        from
    } else {
        spec_first_matching_item::<T, P>(raw, from + 1)
    }
}

proof fn lemma_first_matching_item_exact<T: StableModel, P: ItemPredicate<T>>(
    raw: Seq<T::M>,
    from: int,
    idx: int,
)
    requires
        0 <= from <= idx < raw.len(),
        forall|k: int| from <= k < idx ==> !P::spec_matches(#[trigger] raw[k]),
        P::spec_matches(raw[idx]),
    ensures
        spec_first_matching_item::<T, P>(raw, from) == idx,
    decreases idx - from,
{
    if from < idx {
        assert(!P::spec_matches(raw[from]));
        lemma_first_matching_item_exact::<T, P>(raw, from + 1, idx);
    }
}

/// Reject any `Vec<T>` containing an element matching `P` (`VS-PRIM-04`,
/// `ARC-L1-03`).
///
/// Empty collections are admitted. Rejects with
/// [`CollectionError::ForbiddenItem`] naming the first matching index.
#[verifier::reject_recursive_types(P)]
pub struct NoneOf<P>(RuleMarker<P>);

impl<T: StableModel, P: ItemPredicate<T>> SpecRule<Vec<T>> for NoneOf<P> {
    type Error = CollectionError<Infallible>;

    open spec fn rule_wf() -> bool {
        true
    }

    open spec fn is_pure_filter() -> bool {
        true
    }

    open spec fn spec_admits(raw: Seq<T::M>) -> bool {
        forall|i: int| 0 <= i < raw.len() ==> !P::spec_matches(#[trigger] raw[i])
    }

    open spec fn spec_canon(raw: Seq<T::M>) -> Seq<T::M> {
        raw
    }

    open spec fn spec_carried(val: Seq<T::M>) -> bool {
        <Self as SpecRule<Vec<T>>>::spec_admits(val)
    }

    open spec fn spec_error(raw: Seq<T::M>) -> SpecCollectionError<Infallible> {
        SpecCollectionError::ForbiddenItem { index: spec_first_matching_item::<T, P>(raw, 0) }
    }

    proof fn lemma_canon_carried(raw: Seq<T::M>) {
    }

    proof fn lemma_carried_admits(val: Seq<T::M>) {
    }

    proof fn lemma_carried_idempotent(val: Seq<T::M>) {
    }
}

impl<T: StableModel, P: ItemPredicate<T>> Rule<Vec<T>> for NoneOf<P> {
    #[expect(
        clippy::arithmetic_side_effects,
        clippy::indexing_slicing,
        reason = "Verus loop invariant proves 0 <= idx < len == raw.len()"
    )]
    fn refine(raw: Vec<T>) -> (res: Result<Vec<T>, CollectionError<Infallible>>) {
        let ghost raw_model = raw.model();
        let len = raw.len();
        let mut idx: usize = 0;
        while idx < len
            invariant
                len == raw@.len(),
                raw_model == raw.model(),
                0 <= idx <= len,
                forall|k: int| 0 <= k < idx ==> !P::spec_matches(#[trigger] raw_model[k]),
            decreases len - idx,
        {
            if P::matches(&raw [idx]) {
                proof {
                    assert(P::spec_matches(raw_model[idx as int]));
                    lemma_first_matching_item_exact::<T, P>(raw_model, 0, idx as int);
                    assert(!<Self as SpecRule<Vec<T>>>::spec_admits(raw_model));
                }
                return Err(CollectionError::ForbiddenItem { index: idx });
            }
            idx += 1;
        }
        Ok(raw)
    }
}

impl<T: StableModel, P: ItemPredicate<T>> PureSealed<Vec<T>> for NoneOf<P> {

}

impl<T: StableModel, P: ItemPredicate<T>> PureFilter<Vec<T>> for NoneOf<P> {
    proof fn lemma_pure_filter(x: Seq<T::M>) {
    }
}

impl<T: StableModel, P: ItemPredicate<T>, R: PureFilter<T>> PipelineSealed<
    Vec<T>,
    AllItems<R>,
> for NoneOf<P> {

}

impl<T: StableModel, P: ItemPredicate<T>, R: PureFilter<T>> PipelineCompatible<
    Vec<T>,
    AllItems<R>,
> for NoneOf<P> {
    proof fn lemma_pipeline_compatible(mid: Seq<T::M>) {
        lemma_all_items_pure_model::<T, R>(mid);
        AllItems::<R>::lemma_canon_carried(mid);
        AllItems::<R>::lemma_carried_admits(mid);
        AllItems::<R>::lemma_carried_idempotent(mid);
    }
}

/// Require at least one element of `Vec<T>` to satisfy `P` (`VS-PRIM-04`,
/// `ARC-L1-03`).
///
/// Always implies non-emptiness (`NonEmptyCollection`), enabling total
/// [`Refined::first`], [`Refined::last`], and [`Refined::split_first`].
/// Rejects with [`CollectionError::NoneMatched`] when no element matches.
#[verifier::reject_recursive_types(P)]
pub struct AnyOf<P>(RuleMarker<P>);

impl<T: StableModel, P: ItemPredicate<T>> SpecRule<Vec<T>> for AnyOf<P> {
    type Error = CollectionError<Infallible>;

    open spec fn rule_wf() -> bool {
        true
    }

    open spec fn is_pure_filter() -> bool {
        true
    }

    open spec fn spec_admits(raw: Seq<T::M>) -> bool {
        exists|i: int| 0 <= i < raw.len() && P::spec_matches(#[trigger] raw[i])
    }

    open spec fn spec_canon(raw: Seq<T::M>) -> Seq<T::M> {
        raw
    }

    open spec fn spec_carried(val: Seq<T::M>) -> bool {
        <Self as SpecRule<Vec<T>>>::spec_admits(val)
    }

    open spec fn spec_error(_raw: Seq<T::M>) -> SpecCollectionError<Infallible> {
        SpecCollectionError::NoneMatched
    }

    proof fn lemma_canon_carried(raw: Seq<T::M>) {
    }

    proof fn lemma_carried_admits(val: Seq<T::M>) {
    }

    proof fn lemma_carried_idempotent(val: Seq<T::M>) {
    }
}

impl<T: StableModel, P: ItemPredicate<T>> Rule<Vec<T>> for AnyOf<P> {
    #[expect(
        clippy::arithmetic_side_effects,
        clippy::indexing_slicing,
        reason = "Verus loop invariant proves 0 <= idx < len == raw.len()"
    )]
    fn refine(raw: Vec<T>) -> (res: Result<Vec<T>, CollectionError<Infallible>>) {
        let ghost raw_model = raw.model();
        let len = raw.len();
        let mut idx: usize = 0;
        while idx < len
            invariant
                len == raw@.len(),
                raw_model == raw.model(),
                0 <= idx <= len,
                forall|k: int| 0 <= k < idx ==> !P::spec_matches(#[trigger] raw_model[k]),
            decreases len - idx,
        {
            if P::matches(&raw [idx]) {
                proof {
                    assert(0 <= idx as int && (idx as int) < raw_model.len() && P::spec_matches(
                        raw_model[idx as int],
                    ));
                }
                return Ok(raw);
            }
            idx += 1;
        }
        Err(CollectionError::NoneMatched)
    }
}

impl<T: StableModel, P: ItemPredicate<T>> PureSealed<Vec<T>> for AnyOf<P> {

}

impl<T: StableModel, P: ItemPredicate<T>> PureFilter<Vec<T>> for AnyOf<P> {
    proof fn lemma_pure_filter(x: Seq<T::M>) {
    }
}

impl<T: StableModel, P: ItemPredicate<T>, R: PureFilter<T>> PipelineSealed<
    Vec<T>,
    AllItems<R>,
> for AnyOf<P> {

}

impl<T: StableModel, P: ItemPredicate<T>, R: PureFilter<T>> PipelineCompatible<
    Vec<T>,
    AllItems<R>,
> for AnyOf<P> {
    proof fn lemma_pipeline_compatible(mid: Seq<T::M>) {
        lemma_all_items_pure_model::<T, R>(mid);
        AllItems::<R>::lemma_canon_carried(mid);
        AllItems::<R>::lemma_carried_admits(mid);
        AllItems::<R>::lemma_carried_idempotent(mid);
    }
}

// ─── StableUnderElementMap & map_items ──────────────────────────────────────
/// Sealed stability contract proving a collection rule depends solely on
/// sequence length and therefore remains carried under arbitrary elementwise
/// mapping (`VS-PRIM-04`, `VS-VERUS-02`, `ARC-L1-03`).
///
/// Sealed inside `vs-core` so external crates cannot forge stability for
/// content-sensitive rules such as [`Distinct`] or [`Sorted`]:
///
/// ```compile_fail
/// use vs_core::{Distinct, StableUnderElementMap};
///
/// impl StableUnderElementMap<i32, i32> for Distinct {}
/// ```
pub trait StableUnderElementMap<T: StableModel, U: StableModel>: SpecRule<Vec<T>> + SpecRule<
    Vec<U>,
> + sealed::StableUnderElementMapSealed<T, U> {
    /// Proves that any `Vec<U>` of the same length as a `Vec<T>` carried value
    /// stays carried under `Self` on `Vec<U>`.
    proof fn lemma_stable_under_element_map(xs: Seq<T::M>, ys: Seq<U::M>)
        requires
            <Self as SpecRule<Vec<T>>>::rule_wf(),
            <Self as SpecRule<Vec<T>>>::spec_carried(xs),
            ys.len() == xs.len(),
        ensures
            <Self as SpecRule<Vec<U>>>::rule_wf(),
            <Self as SpecRule<Vec<U>>>::spec_carried(ys),
    ;
}

impl<
    T: StableModel,
    U: StableModel,
    const MIN: usize,
    const MAX: usize,
> sealed::StableUnderElementMapSealed<T, U> for LenItems<MIN, MAX> {

}

impl<T: StableModel, U: StableModel, const MIN: usize, const MAX: usize> StableUnderElementMap<
    T,
    U,
> for LenItems<MIN, MAX> {
    proof fn lemma_stable_under_element_map(xs: Seq<T::M>, ys: Seq<U::M>) {
    }
}

#[expect(
    clippy::multiple_inherent_impl,
    reason = "Layer 1 collection methods extend Layer 0 Refined<Vec<T>, R> without upward layer imports"
)]
impl<T: StableModel, R: SpecRule<Vec<T>>> Refined<Vec<T>, R> {
    /// Transform every element with `f` while preserving collection rule `R`,
    /// proved sound by [`StableUnderElementMap`] (`VS-PRIM-04`, `ARC-L1-03`).
    ///
    /// Carries no `T: 'static` or `U: 'static` bound.
    #[expect(
        clippy::branches_sharing_code,
        reason = "Verus proof blocks differ inside the Some/None branches"
    )]
    #[must_use]
    pub fn map_items<U: StableModel, F: Fn(T) -> U>(self, f: F) -> (out: Refined<Vec<U>, R>) where
        R: StableUnderElementMap<T, U>,

        requires
            forall|x: T| f.requires((x,)),
        ensures
            out.spec_inner()@.len() == self.spec_inner()@.len(),
            out.model().len() == self.model().len(),
            forall|i: int|
                0 <= i < self.spec_inner()@.len() ==> f.ensures(
                    (self.spec_inner()@[i],),
                    #[trigger] out.spec_inner()@[i],
                ),
            <R as SpecRule<Vec<U>>>::rule_wf(),
            <R as SpecRule<Vec<U>>>::spec_carried(out.model()),
    {
        let inner = self.into_inner();
        let ghost old_seq = inner@;
        let ghost old_model = inner.model();
        let len = inner.len();
        let mut out: Vec<U> = Vec::with_capacity(len);
        let mut iter = inner.into_iter();
        let ghost mut idx: int = 0;

        loop
            invariant
                <R as SpecRule<Vec<T>>>::rule_wf(),
                <R as SpecRule<Vec<T>>>::spec_carried(old_model),
                old_seq == self.spec_inner()@,
                old_model == self.model(),
                len as int == old_seq.len(),
                old_model.len() == old_seq.len(),
                0 <= idx <= len,
                out@.len() == idx,
                iter.obeys_prophetic_iter_laws(),
                iter.remaining() == old_seq.subrange(idx, old_seq.len() as int),
                forall|x: T| f.requires((x,)),
                forall|j: int| 0 <= j < idx ==> f.ensures((old_seq[j],), #[trigger] out@[j]),
            decreases len - idx,
        {
            if let Some(item) = iter.next() {
                proof {
                    assert(item == old_seq[idx]);
                }
                let mapped = f(item);
                out.push(mapped);
                proof {
                    idx = idx + 1;
                }
                ;
            } else {
                proof {
                    assert(idx == len);
                    assert(out.model().len() == old_model.len());
                    <R as StableUnderElementMap<T, U>>::lemma_stable_under_element_map(
                        old_model,
                        out.model(),
                    );
                }
                return Refined::<Vec<U>, R>::from_proven(out);
            }
        }
    }
}

// ─── NonEmptyCollection & total first / last / split_first ──────────────────
/// Sealed proof that every carried `Vec<T>` under `Self` has length `>= 1`.
///
/// Enables total panic-free [`Refined::first`], [`Refined::last`], and
/// [`Refined::split_first`] (`VS-PRIM-04`, `VS-SELF-03`, `ARC-L1-03`).
///
/// Sealed inside `vs-core` and paired with a compile-time [`Gate`] so ordinary
/// non-Verus builds reject `LenItems<0, MAX>::first()` at compile time:
///
/// ```compile_fail
/// use vs_core::{LenItems, Refined};
///
/// let empty = Refined::<Vec<i32>, LenItems<0, 5>>::try_new(vec![]).unwrap();
/// let _ = empty.first();
/// ```
///
/// External crates cannot forge [`NonEmptyCollection`]:
///
/// ```compile_fail
/// use vs_core::{LenItems, NonEmptyCollection};
///
/// struct Bogus;
/// impl NonEmptyCollection<i32> for Bogus {}
/// ```
pub trait NonEmptyCollection<T: StableModel>: SpecRule<Vec<T>> + sealed::NonEmptyCollectionSealed<
    T,
> {
    /// Sealed compile-time gate enforcing non-emptiness in ordinary Rust.
    type NonEmptyGate: Gate;

    /// Proves every carried collection under `Self` has length `>= 1`.
    proof fn lemma_non_empty(val: Seq<T::M>)
        requires
            Self::rule_wf(),
            <Self::NonEmptyGate as Gate>::gate_wf(),
            Self::spec_carried(val),
        ensures
            val.len() >= 1,
    ;
}

impl<T: StableModel, const MIN: usize, const MAX: usize> sealed::NonEmptyCollectionSealed<
    T,
> for LenItems<MIN, MAX> {

}

impl<T: StableModel, const MIN: usize, const MAX: usize> NonEmptyCollection<T> for LenItems<
    MIN,
    MAX,
> {
    type NonEmptyGate = NonEmptyMinGate<MIN>;

    proof fn lemma_non_empty(val: Seq<T::M>) {
    }
}

impl<T: StableModel, P: ItemPredicate<T>> sealed::NonEmptyCollectionSealed<T> for AnyOf<P> {

}

impl<T: StableModel, P: ItemPredicate<T>> NonEmptyCollection<T> for AnyOf<P> {
    type NonEmptyGate = AlwaysValidGate;

    proof fn lemma_non_empty(val: Seq<T::M>) {
        let i = choose|i: int| 0 <= i < val.len() && P::spec_matches(#[trigger] val[i]);
        assert(i >= 0 && i < val.len());
    }
}

impl<
    T: StableModel,
    E: Model,
    A: NonEmptyCollection<T, Error = E> + PipelineCompatible<Vec<T>, B>,
    B: SpecRule<Vec<T>, Error = E>,
> sealed::NonEmptyCollectionSealed<T> for And<A, B> {

}

impl<
    T: StableModel,
    E: Model,
    A: NonEmptyCollection<T, Error = E> + PipelineCompatible<Vec<T>, B>,
    B: SpecRule<Vec<T>, Error = E>,
> NonEmptyCollection<T> for And<A, B> {
    type NonEmptyGate = A::NonEmptyGate;

    proof fn lemma_non_empty(val: Seq<T::M>) {
        A::lemma_non_empty(val);
    }
}

impl<
    T: StableModel,
    E: Model,
    A: NonEmptyCollection<T> + PipelineCompatible<Vec<T>, B>,
    LA: ErrorLift<A::Error, E>,
    B: SpecRule<Vec<T>>,
    LB: ErrorLift<B::Error, E>,
> sealed::NonEmptyCollectionSealed<T> for AndLift<A, LA, B, LB, E> {

}

impl<
    T: StableModel,
    E: Model,
    A: NonEmptyCollection<T> + PipelineCompatible<Vec<T>, B>,
    LA: ErrorLift<A::Error, E>,
    B: SpecRule<Vec<T>>,
    LB: ErrorLift<B::Error, E>,
> NonEmptyCollection<T> for AndLift<A, LA, B, LB, E> {
    type NonEmptyGate = A::NonEmptyGate;

    proof fn lemma_non_empty(val: Seq<T::M>) {
        A::lemma_non_empty(val);
    }
}

impl<
    T: StableModel,
    E: Model,
    R: NonEmptyCollection<T>,
    L: ErrorLift<R::Error, E>,
> sealed::NonEmptyCollectionSealed<T> for LiftErr<R, L, E> {

}

impl<
    T: StableModel,
    E: Model,
    R: NonEmptyCollection<T>,
    L: ErrorLift<R::Error, E>,
> NonEmptyCollection<T> for LiftErr<R, L, E> {
    type NonEmptyGate = R::NonEmptyGate;

    proof fn lemma_non_empty(val: Seq<T::M>) {
        R::lemma_non_empty(val);
    }
}

impl<
    T: StableModel,
    R: NonEmptyCollection<T>,
    M: VerifiedErrorMapper<Vec<T>, R>,
> sealed::NonEmptyCollectionSealed<T> for MapErr<R, M> {

}

impl<
    T: StableModel,
    R: NonEmptyCollection<T>,
    M: VerifiedErrorMapper<Vec<T>, R>,
> NonEmptyCollection<T> for MapErr<R, M> {
    type NonEmptyGate = R::NonEmptyGate;

    proof fn lemma_non_empty(val: Seq<T::M>) {
        R::lemma_non_empty(val);
    }
}

impl<T: StableModel, R: NonEmptyCollection<T>> Refined<Vec<T>, R> {
    /// Total, panic-free borrow of the first element (`VS-PRIM-04`,
    /// `VS-SELF-03`, `ARC-L1-03`).
    #[expect(
        clippy::indexing_slicing,
        reason = "Verus proves v.len() >= 1 via NonEmptyCollection::lemma_non_empty"
    )]
    #[inline]
    #[must_use]
    pub fn first(&self) -> (item: &T)
        requires
            <R::NonEmptyGate as Gate>::gate_wf(),
        ensures
            self.spec_inner()@.len() == self.model().len(),
            self.spec_inner()@.len() >= 1,
            *item == self.spec_inner()@[0],
            item.model() == self.model()[0],
    {
        force_gate::<R::NonEmptyGate>();
        let v = self.as_inner();
        proof {
            R::lemma_non_empty(v.model());
        }
        &v[0]
    }

    /// Total, panic-free borrow of the last element (`VS-PRIM-04`,
    /// `VS-SELF-03`, `ARC-L1-03`).
    #[expect(
        clippy::arithmetic_side_effects,
        clippy::indexing_slicing,
        reason = "Verus proves v.len() >= 1 via NonEmptyCollection::lemma_non_empty"
    )]
    #[inline]
    #[must_use]
    pub fn last(&self) -> (item: &T)
        requires
            <R::NonEmptyGate as Gate>::gate_wf(),
        ensures
            self.spec_inner()@.len() == self.model().len(),
            self.spec_inner()@.len() >= 1,
            *item == self.spec_inner()@.last(),
            item.model() == self.model().last(),
    {
        force_gate::<R::NonEmptyGate>();
        let v = self.as_inner();
        proof {
            R::lemma_non_empty(v.model());
        }
        let last_idx = v.len() - 1;
        &v[last_idx]
    }

    /// Total, panic-free split into `(first, tail)` (`VS-PRIM-04`,
    /// `VS-SELF-03`, `ARC-L1-03`).
    #[expect(
        clippy::indexing_slicing,
        reason = "Verus proves slice.len() >= 1 via NonEmptyCollection::lemma_non_empty"
    )]
    #[inline]
    #[must_use]
    pub fn split_first(&self) -> (parts: (&T, &[T]))
        requires
            <R::NonEmptyGate as Gate>::gate_wf(),
        ensures
            self.spec_inner()@.len() == self.model().len(),
            self.spec_inner()@.len() >= 1,
            *parts.0 == self.spec_inner()@[0],
            parts.0.model() == self.model()[0],
            parts.1@ == self.spec_inner()@.subrange(1, self.spec_inner()@.len() as int),
    {
        force_gate::<R::NonEmptyGate>();
        let v = self.as_inner();
        proof {
            R::lemma_non_empty(v.model());
        }
        let slice = v.as_slice();
        let tail = vstd::slice::slice_subrange(slice, 1, slice.len());
        (&slice[0], tail)
    }
}

// ─── Unwind-safe checked mutations on Refined<Vec<T>, LenItems<MIN, MAX>> ───
/// Fallibly stage `items` into a fresh `Vec<T>` before touching the receiver,
/// isolating iterator panics and staging allocation failures from `self`.
fn stage_iter_fallible<T, I: IntoIterator<Item = T>>(items: I) -> (res: Result<Vec<T>, Vec<T>>)
    requires
        forall|it: I::IntoIter| #[trigger]
            call_ensures(I::into_iter, (items,), it) ==> it.obeys_prophetic_iter_laws()
                && it.decrease() is Some,
    ensures
        match res {
            Ok(batch) => exists|it: I::IntoIter| #[trigger]
                call_ensures(I::into_iter, (items,), it) && batch@ == it.remaining(),
            Err(_) => true,
        },
{
    let mut iter = items.into_iter();
    let ghost init_iter = iter;
    let ghost init_rem = init_iter.remaining();
    let mut batch: Vec<T> = Vec::new();
    let (mut pending_reserve, _) = iter.size_hint();
    loop
        invariant
            call_ensures(I::into_iter, (items,), init_iter),
            init_rem == init_iter.remaining(),
            iter.obeys_prophetic_iter_laws(),
            iter.decrease() is Some,
            batch@ + iter.remaining() == init_rem,
        decreases iter.decrease()->0,
    {
        if let Some(item) = iter.next() {
            let need = if pending_reserve > 1 {
                pending_reserve
            } else {
                1
            };
            pending_reserve = 0;
            if vec_try_reserve(&mut batch, need).is_err() {
                return Err(batch);
            }
            vec_push_within_capacity(&mut batch, item);
            proof {
                assert(batch@ + iter.remaining() =~= init_rem);
            }
            ;
        } else {
            proof {
                assert(batch@ =~= init_iter.remaining());
            }
            return Ok(batch);
        }
    }
}

impl<T: StableModel, const MIN: usize, const MAX: usize> Refined<Vec<T>, LenItems<MIN, MAX>> {
    /// Checked in-place push reserving at least `additional` slots first
    /// (`VS-PRIM-04`, `ARC-L1-03`, `ARC-MIG-01`).
    ///
    /// Preserves `self` unchanged on both domain-bound overflow
    /// ([`PushError::CapacityFull`]) and allocator-reported reservation failure
    /// ([`PushError::AllocFailed`]).
    ///
    /// # Errors
    ///
    /// - Returns [`PushError::CapacityFull`] with `item` when `self.as_inner().len() == MAX`.
    /// - Returns [`PushError::AllocFailed`] with `item` when `Vec::try_reserve` fails.
    pub fn try_push_with_reserve(&mut self, item: T, additional: NonZeroUsize) -> (res: Result<
        (),
        PushError<T>,
    >)
        ensures
            old(self).model().len() == old(self).spec_inner()@.len(),
            final(self).model().len() == final(self).spec_inner()@.len(),
            match res {
                Ok(()) => old(self).model().len() < MAX && final(self).spec_inner()@ == old(
                    self,
                ).spec_inner()@.push(item) && final(self).model() == old(self).model().push(
                    item.model(),
                ),
                Err(PushError::CapacityFull { payload, max }) => old(self).model().len() == MAX
                    && max == MAX && payload == item && final(self).spec_inner()@ == old(
                    self,
                ).spec_inner()@ && final(self).model() == old(self).model(),
                Err(PushError::AllocFailed { payload }) => old(self).model().len() < MAX && payload
                    == item && final(self).spec_inner()@ == old(self).spec_inner()@
                    && final(self).model() == old(self).model(),
            },
    {
        let len = self.as_inner().len();
        if len >= MAX {
            return Err(PushError::CapacityFull { payload: item, max: MAX });
        }
        if self.try_reserve_vec(additional.get()).is_err() {
            return Err(PushError::AllocFailed { payload: item });
        }
        proof {
            assert(additional.get() >= 1);
            assert(spec_capacity(&self.spec_inner()) >= self.spec_inner()@.len() + 1);
            assert(<LenItems<MIN, MAX> as SpecRule<Vec<T>>>::spec_carried(
                self.model().push(item.model()),
            ));
        }
        self.push_vec_within_capacity(item);
        Ok(())
    }

    /// Unwind-safe checked in-place push preserving `self` on every error path
    /// (`VS-PRIM-04`, `ARC-L1-03`, `ARC-MIG-01`).
    ///
    /// Delegates to [`Self::try_push_with_reserve`] with `additional = 1`.
    ///
    /// # Errors
    ///
    /// - Returns [`PushError::CapacityFull`] with `item` when `self.as_inner().len() == MAX`.
    /// - Returns [`PushError::AllocFailed`] with `item` when `Vec::try_reserve` fails.
    #[inline]
    pub fn try_push(&mut self, item: T) -> (res: Result<(), PushError<T>>)
        ensures
            old(self).model().len() == old(self).spec_inner()@.len(),
            final(self).model().len() == final(self).spec_inner()@.len(),
            match res {
                Ok(()) => old(self).model().len() < MAX && final(self).spec_inner()@ == old(
                    self,
                ).spec_inner()@.push(item) && final(self).model() == old(self).model().push(
                    item.model(),
                ),
                Err(PushError::CapacityFull { payload, max }) => old(self).model().len() == MAX
                    && max == MAX && payload == item && final(self).spec_inner()@ == old(
                    self,
                ).spec_inner()@ && final(self).model() == old(self).model(),
                Err(PushError::AllocFailed { payload }) => old(self).model().len() < MAX && payload
                    == item && final(self).spec_inner()@ == old(self).spec_inner()@
                    && final(self).model() == old(self).model(),
            },
    {
        let one = unwrap_proved_some(NonZeroUsize::new(1));
        self.try_push_with_reserve(item, one)
    }

    /// All-or-nothing, unwind-safe checked extension reserving at least
    /// `max(batch.len(), min_reserve)` slots on `self` before committing
    /// (`VS-PRIM-04`, `ARC-L1-03`, `ARC-MIG-01`).
    ///
    /// 1. Stages `items` into a local `Vec<T>` fallibly via `vec_try_reserve` +
    ///    `vec_push_within_capacity` before touching `self` (so a panicking
    ///    iterator or staging OOM leaves `self` untouched).
    /// 2. Checks `batch.len() <= MAX - self.as_inner().len()` (overflow-free
    ///    even for zero-sized elements with `MAX == usize::MAX`).
    /// 3. Calls `try_reserve_vec` on `self` (leaving `self` untouched on OOM).
    /// 4. Commits every staged item via `push_vec_within_capacity` (`no_unwind`).
    ///
    /// # Errors
    ///
    /// - Returns [`PushError::CapacityFull`] carrying the full staged batch
    ///   when `batch.len() > MAX - self.as_inner().len()`.
    /// - Returns [`PushError::AllocFailed`] carrying the staged items when
    ///   staging or target capacity reservation fails.
    #[expect(
        clippy::branches_sharing_code,
        reason = "Verus verifies branch-local proof blocks directly"
    )]
    pub fn try_extend_with_reserve<I: IntoIterator<Item = T>>(
        &mut self,
        items: I,
        min_reserve: usize,
    ) -> (res: Result<(), PushError<Vec<T>>>)
        requires
            forall|it: I::IntoIter| #[trigger]
                call_ensures(I::into_iter, (items,), it) ==> it.obeys_prophetic_iter_laws()
                    && it.decrease() is Some,
        ensures
            old(self).model().len() == old(self).spec_inner()@.len(),
            final(self).model().len() == final(self).spec_inner()@.len(),
            match res {
                Ok(()) => exists|it: I::IntoIter| #[trigger]
                    call_ensures(I::into_iter, (items,), it) && final(self).spec_inner()@ == old(
                        self,
                    ).spec_inner()@ + it.remaining() && final(self).model().len() == old(
                        self,
                    ).model().len() + it.remaining().len() && final(self).model().subrange(
                        0,
                        old(self).model().len() as int,
                    ) == old(self).model() && final(self).model().len() <= MAX,
                Err(PushError::CapacityFull { payload, max }) => max == MAX && payload@.len() > MAX
                    - old(self).model().len() && final(self).spec_inner()@ == old(
                    self,
                ).spec_inner()@ && final(self).model() == old(self).model(),
                Err(PushError::AllocFailed { .. }) => final(self).spec_inner()@ == old(
                    self,
                ).spec_inner()@ && final(self).model() == old(self).model(),
            },
    {
        // Step 1: fallibly stage the caller's iterator before touching `self`.
        let batch = match stage_iter_fallible(items) {
            Ok(staged) => staged,
            Err(partial) => {
                let _inner_ref = self.as_inner();
                return Err(PushError::AllocFailed { payload: partial });
            },
        };
        let ghost init_iter = choose|it: I::IntoIter| #[trigger]
            call_ensures(I::into_iter, (items,), it) && batch@ == it.remaining();

        // Step 2: overflow-safe capacity check (`len <= MAX` from type invariant).
        let len = self.as_inner().len();
        #[expect(
            clippy::arithmetic_side_effects,
            reason = "Verus proves len <= MAX via LenItems::spec_carried"
        )]
        let remaining = MAX - len;
        let batch_len = batch.len();
        if batch_len > remaining {
            return Err(PushError::CapacityFull { payload: batch, max: MAX });
        }
        // Step 3: fallibly reserve target capacity on `self` before mutating.

        let reserve = if min_reserve > batch_len {
            min_reserve
        } else {
            batch_len
        };
        if self.try_reserve_vec(reserve).is_err() {
            return Err(PushError::AllocFailed { payload: batch });
        }
        // Step 4: commit all staged items within pre-reserved capacity (`no_unwind`).

        let ghost old_seq = self.spec_inner()@;
        let ghost old_model = self.model();
        let ghost batch_seq = batch@;
        let ghost batch_model = batch.model();
        let mut batch_iter = batch.into_iter();
        let ghost mut pushed: int = 0;

        loop
            invariant
                call_ensures(I::into_iter, (items,), init_iter),
                batch_seq == init_iter.remaining(),
                old_seq == old(self).spec_inner()@,
                old_model == old(self).model(),
                len as int == old_seq.len(),
                old_model.len() == old_seq.len(),
                batch_len as int == batch_seq.len(),
                batch_model == Seq::new(batch_seq.len(), |i: int| batch_seq[i].model()),
                batch_len <= remaining,
                remaining == MAX - len,
                MIN <= len <= MAX,
                0 <= pushed <= batch_len,
                self.spec_inner()@ == old_seq + batch_seq.subrange(0, pushed),
                self.model() == old_model + batch_model.subrange(0, pushed),
                spec_capacity(&self.spec_inner()) >= len + batch_len,
                batch_iter.obeys_prophetic_iter_laws(),
                batch_iter.remaining() == batch_seq.subrange(pushed, batch_seq.len() as int),
            decreases batch_len - pushed,
        {
            if let Some(item) = batch_iter.next() {
                proof {
                    assert(item == batch_seq[pushed]);
                    assert(item.model() == batch_model[pushed]);
                    assert(self.spec_inner()@.len() == len + pushed);
                    assert(self.model().len() == len + pushed);
                    assert(self.spec_inner()@.len() + 1 <= len + batch_len);
                    assert(len + batch_len <= MAX);
                    assert(<LenItems<MIN, MAX> as SpecRule<Vec<T>>>::spec_carried(
                        self.model().push(item.model()),
                    ));
                }
                self.push_vec_within_capacity(item);
                proof {
                    assert(batch_seq.subrange(0, pushed).push(item) =~= batch_seq.subrange(
                        0,
                        pushed + 1,
                    ));
                    assert(batch_model.subrange(0, pushed).push(item.model())
                        =~= batch_model.subrange(0, pushed + 1));
                    assert(self.spec_inner()@ =~= old_seq + batch_seq.subrange(0, pushed + 1));
                    assert(self.model() =~= old_model + batch_model.subrange(0, pushed + 1));
                    pushed = pushed + 1;
                }
                ;
            } else {
                proof {
                    assert(pushed == batch_len);
                    assert(batch_seq.subrange(0, batch_len as int) =~= batch_seq);
                    assert(self.spec_inner()@ =~= old_seq + init_iter.remaining());
                    assert(self.model().subrange(0, old_model.len() as int) =~= old_model);
                }
                return Ok(());
            }
        }
    }

    /// All-or-nothing, unwind-safe checked extension preserving `self` on
    /// capacity overflow, allocator failure, or iterator panic (`VS-PRIM-04`,
    /// `ARC-L1-03`, `ARC-MIG-01`).
    ///
    /// Delegates to [`Self::try_extend_with_reserve`] with `min_reserve = 0`.
    ///
    /// # Errors
    ///
    /// - Returns [`PushError::CapacityFull`] carrying the full staged batch
    ///   when `batch.len() > MAX - self.as_inner().len()`.
    /// - Returns [`PushError::AllocFailed`] carrying the staged items when
    ///   staging or target capacity reservation fails.
    #[inline]
    pub fn try_extend<I: IntoIterator<Item = T>>(&mut self, items: I) -> (res: Result<
        (),
        PushError<Vec<T>>,
    >)
        requires
            forall|it: I::IntoIter| #[trigger]
                call_ensures(I::into_iter, (items,), it) ==> it.obeys_prophetic_iter_laws()
                    && it.decrease() is Some,
        ensures
            old(self).model().len() == old(self).spec_inner()@.len(),
            final(self).model().len() == final(self).spec_inner()@.len(),
            match res {
                Ok(()) => exists|it: I::IntoIter| #[trigger]
                    call_ensures(I::into_iter, (items,), it) && final(self).spec_inner()@ == old(
                        self,
                    ).spec_inner()@ + it.remaining() && final(self).model().len() == old(
                        self,
                    ).model().len() + it.remaining().len() && final(self).model().subrange(
                        0,
                        old(self).model().len() as int,
                    ) == old(self).model() && final(self).model().len() <= MAX,
                Err(PushError::CapacityFull { payload, max }) => max == MAX && payload@.len() > MAX
                    - old(self).model().len() && final(self).spec_inner()@ == old(
                    self,
                ).spec_inner()@ && final(self).model() == old(self).model(),
                Err(PushError::AllocFailed { .. }) => final(self).spec_inner()@ == old(
                    self,
                ).spec_inner()@ && final(self).model() == old(self).model(),
            },
    {
        self.try_extend_with_reserve(items, 0)
    }
}

} // verus!
impl<EI: Display> Display for CollectionError<EI> {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        match self {
            Self::LenOutOfRange { actual } => {
                write!(f, "collection length {actual} is out of allowed range")
            }
            Self::BadItem { index, source } => {
                write!(f, "invalid collection item at index {index}: {source}")
            }
            Self::DuplicateKey { index } => {
                write!(f, "duplicate collection key at index {index}")
            }
            Self::Unsorted { index } => {
                write!(f, "collection is unsorted at index {index}")
            }
            Self::ForbiddenItem { index } => {
                write!(f, "forbidden collection item at index {index}")
            }
            Self::NoneMatched => f.write_str("no collection item matched the required predicate"),
        }
    }
}

impl<EI: core::error::Error + 'static> core::error::Error for CollectionError<EI> {
    fn source(&self) -> Option<&(dyn core::error::Error + 'static)> {
        if let Self::BadItem {
            index: _index,
            source,
        } = self
        {
            Some(source)
        } else {
            None
        }
    }
}

impl<P> Display for PushError<P> {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        match self {
            Self::CapacityFull {
                payload: _payload,
                max,
            } => {
                write!(f, "collection cannot exceed maximum capacity of {max}")
            }
            Self::AllocFailed { payload: _payload } => {
                f.write_str("allocator failed to reserve collection capacity")
            }
        }
    }
}

impl<P: Debug> core::error::Error for PushError<P> {}
