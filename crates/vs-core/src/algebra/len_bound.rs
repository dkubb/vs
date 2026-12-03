//! Layer 2 self-hosted inclusive length bound `LenBound` (`ARC-L2-01`,
//! `VS-SELF-01`, `VS-SELF-04`, `VS-VERUS-04`).
//!
//! Built via Layer 1 [`crate::record_core!`] over `(lo: usize, hi: usize)`
//! enforcing `lo <= hi`, so inverted or empty length intervals are
//! unrepresentable by construction.
#[cfg(verus_only)]
use crate::kernel::Model;
use crate::kernel::Refined;
use vstd::prelude::*;

crate::record_core! {
    /// Inclusive non-empty length bound (`lo <= hi`) (`ARC-L2-01`, `VS-SELF-01`).
    ///
    /// Self-hosted on Layer 1 [`crate::record_core!`] over `(lo: usize, hi: usize)`
    /// (avoiding method-resolution collisions with [`core::cmp::Ord::min`] and
    /// [`core::cmp::Ord::max`] on owned values). Inverted bounds (`lo > hi`) are
    /// rejected by [`LenBound::try_new`] with [`LenBoundError::Inverted`], and
    /// all algebraic operations (`contains`, `is_subset_of`, `intersect`, `hull`)
    /// are total and panic-free.
    ///
    /// # Examples
    ///
    /// ```
    /// use vs_core::{LenBound, LenBoundError};
    ///
    /// let a = LenBound::try_new(2, 8).unwrap();
    /// let b = LenBound::try_new(5, 12).unwrap();
    /// assert_eq!((*a.lo(), *a.hi()), (2, 8));
    /// assert!(a.contains(5));
    /// assert!(!a.contains(9));
    /// assert_eq!(a.intersect(&b), Some(LenBound::try_new(5, 8).unwrap()));
    /// assert_eq!(a.hull(&b), LenBound::try_new(2, 12).unwrap());
    /// assert_eq!(LenBound::try_new(9, 2), Err(LenBoundError::Inverted));
    /// ```
    ///
    /// External callers cannot bypass [`LenBound::try_new`] via tuple construction:
    ///
    /// ```compile_fail
    /// let _bypass = vs_core::LenBound(todo!());
    /// ```
    #[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
    pub struct LenBound {
        /// Minimum admitted length (inclusive).
        lo: usize,
        /// Maximum admitted length (inclusive).
        hi: usize,
    }

    rule(lo, hi) {
        if *lo <= *hi {
            Ok(())
        } else {
            Err(LenBoundError::Inverted)
        }
    }

    verified(Clone, Eq, Ord)

    /// Error returned by [`LenBound::try_new`] when `lo > hi`.
    #[derive(Clone, Copy)]
    error LenBoundError {
        /// Lower length bound exceeds upper length bound.
        Inverted => "lower length bound must not exceed upper length bound",
    }
}

verus! {

impl LenBound {
    /// Logical membership predicate for a length bound model.
    pub open spec fn spec_contains(bounds: (int, int), len: int) -> bool {
        bounds.0 <= len && len <= bounds.1
    }

    /// Logical subset predicate (`lhs ⊆ rhs`) for non-empty length bounds.
    pub open spec fn spec_is_subset_of(lhs: (int, int), rhs: (int, int)) -> bool {
        rhs.0 <= lhs.0 && lhs.1 <= rhs.1
    }

    /// Exact mathematical intersection of two length bounds.
    pub open spec fn spec_intersect(lhs: (int, int), rhs: (int, int)) -> Option<(int, int)> {
        let lo = if lhs.0 >= rhs.0 {
            lhs.0
        } else {
            rhs.0
        };
        let hi = if lhs.1 <= rhs.1 {
            lhs.1
        } else {
            rhs.1
        };
        if lo <= hi {
            Some((lo, hi))
        } else {
            None
        }
    }

    /// Exact convex hull (least upper bound) of two length bounds.
    pub open spec fn spec_hull(lhs: (int, int), rhs: (int, int)) -> (int, int) {
        let lo = if lhs.0 <= rhs.0 {
            lhs.0
        } else {
            rhs.0
        };
        let hi = if lhs.1 >= rhs.1 {
            lhs.1
        } else {
            rhs.1
        };
        (lo, hi)
    }

    /// Construct a verified [`LenBound`] directly from statically proved
    /// endpoints (`lo <= hi`).
    #[inline]
    #[must_use]
    pub(crate) const fn from_proven(lo: usize, hi: usize) -> (out: Self)
        requires
            lo <= hi,
        ensures
            out.model() == (lo as int, hi as int),
    {
        Self(Refined::from_proven((lo, hi)))
    }

    /// Construct a singleton length bound admitting only `n` (`n..=n`).
    #[inline]
    #[must_use]
    pub const fn exact(n: usize) -> (out: Self)
        ensures
            out.model() == (n as int, n as int),
            forall|k: int| Self::spec_contains(out.model(), k) <==> k == n as int,
    {
        Self(Refined::from_proven((n, n)))
    }

    /// Construct an upper-bounded length interval `0..=hi`.
    #[inline]
    #[must_use]
    pub const fn up_to(hi: usize) -> (out: Self)
        ensures
            out.model() == (0int, hi as int),
            forall|k: int| Self::spec_contains(out.model(), k) <==> (0 <= k && k <= hi as int),
    {
        Self(Refined::from_proven((0, hi)))
    }

    /// Construct the full representable length interval `0..=usize::MAX`.
    #[inline]
    #[must_use]
    pub const fn unbounded() -> (out: Self)
        ensures
            out.model() == (0int, usize::MAX as int),
            forall|k: usize| Self::spec_contains(out.model(), k as int),
    {
        Self(Refined::from_proven((0, usize::MAX)))
    }

    /// Test whether `len` lies inside `self` (`*self.lo() <= len <= *self.hi()`).
    #[inline]
    #[must_use]
    pub const fn contains(&self, len: usize) -> (ok: bool)
        ensures
            ok <==> Self::spec_contains(self.model(), len as int),
    {
        *self.lo() <= len && len <= *self.hi()
    }

    /// Test whether every length admitted by `self` is also admitted by `other`.
    #[inline]
    #[must_use]
    pub const fn is_subset_of(&self, other: &Self) -> (ok: bool)
        ensures
            ok <==> Self::spec_is_subset_of(self.model(), other.model()),
            ok <==> (forall|n: int|
                Self::spec_contains(self.model(), n) ==> Self::spec_contains(other.model(), n)),
    {
        proof {
            self.lemma_wf();
            other.lemma_wf();
            assert(Self::spec_contains(self.model(), self.model().0));
            assert(Self::spec_contains(self.model(), self.model().1));
        }
        *other.lo() <= *self.lo() && *self.hi() <= *other.hi()
    }

    /// Compute the exact intersection of `self` and `other`, returning `None`
    /// when the intervals are disjoint.
    #[inline]
    #[must_use]
    pub const fn intersect(&self, other: &Self) -> (out: Option<Self>)
        ensures
            0 <= self.model().0 <= self.model().1 <= usize::MAX as int,
            0 <= other.model().0 <= other.model().1 <= usize::MAX as int,
            out.model() == Self::spec_intersect(self.model(), other.model()),
            match out {
                Some(r) => forall|n: int|
                    Self::spec_contains(r.model(), n) <==> (Self::spec_contains(self.model(), n)
                        && Self::spec_contains(other.model(), n)),
                None => forall|n: int|
                    !(Self::spec_contains(self.model(), n) && Self::spec_contains(
                        other.model(),
                        n,
                    )),
            },
    {
        proof {
            self.lemma_wf();
            other.lemma_wf();
        }
        let lo = if *self.lo() >= *other.lo() {
            *self.lo()
        } else {
            *other.lo()
        };
        let hi = if *self.hi() <= *other.hi() {
            *self.hi()
        } else {
            *other.hi()
        };
        if lo <= hi {
            Some(Self(Refined::from_proven((lo, hi))))
        } else {
            None
        }
    }

    /// Compute the smallest length bound containing both `self` and `other`.
    #[inline]
    #[must_use]
    pub const fn hull(&self, other: &Self) -> (out: Self)
        ensures
            out.model() == Self::spec_hull(self.model(), other.model()),
            Self::spec_is_subset_of(self.model(), out.model()),
            Self::spec_is_subset_of(other.model(), out.model()),
            forall|sup: (int, int)|
                Self::spec_is_subset_of(self.model(), sup) && Self::spec_is_subset_of(
                    other.model(),
                    sup,
                ) ==> Self::spec_is_subset_of(out.model(), sup),
    {
        let lo = if *self.lo() <= *other.lo() {
            *self.lo()
        } else {
            *other.lo()
        };
        let hi = if *self.hi() >= *other.hi() {
            *self.hi()
        } else {
            *other.hi()
        };
        proof {
            self.lemma_wf();
            other.lemma_wf();
        }
        Self(Refined::from_proven((lo, hi)))
    }
}

} // verus!
#[cfg(any(test, verus_only))]
verus! {

/// Proof witness: intersection is commutative on logical models and exact on membership.
const fn witness_len_bound_intersect_commutes(a: &LenBound, b: &LenBound) -> (pair: (
    Option<LenBound>,
    Option<LenBound>,
))
    ensures
        pair.0.model() == pair.1.model(),
{
    (a.intersect(b), b.intersect(a))
}

/// Proof witness: `exact(n)` is always a subset of `unbounded()`, and their
/// intersection recovers `exact(n)`.
const fn witness_len_bound_exact_in_unbounded(n: usize) -> (out: (bool, Option<LenBound>))
    ensures
        out.0,
        out.1.is_some(),
        out.1.model() == Some((n as int, n as int)),
{
    let single = LenBound::exact(n);
    let all = LenBound::unbounded();
    (single.is_subset_of(&all), single.intersect(&all))
}

} // verus!
#[cfg(test)]
mod tests {
    use alloc::string::ToString;
    use core::cmp::Ordering;
    use core::mem::{align_of, size_of};

    use super::{
        LenBound, LenBoundError, witness_len_bound_exact_in_unbounded,
        witness_len_bound_intersect_commutes,
    };
    use crate::kernel::{Model, StableModel, VerifiedClone, VerifiedEq, VerifiedOrd};

    fn assert_stable<T: Model + StableModel>() {}

    #[test]
    fn try_new_boundaries_and_inverted_rejection() {
        assert_stable::<LenBound>();
        assert_eq!(size_of::<LenBound>(), size_of::<(usize, usize)>());
        assert_eq!(align_of::<LenBound>(), align_of::<(usize, usize)>());

        assert_eq!(LenBound::try_new(1, 0), Err(LenBoundError::Inverted));
        assert_eq!(
            LenBound::try_new(usize::MAX, 0),
            Err(LenBoundError::Inverted)
        );
        assert_eq!(
            LenBound::try_new(usize::MAX, usize::MAX - 1),
            Err(LenBoundError::Inverted)
        );
        assert_eq!(
            LenBoundError::Inverted.to_string(),
            "lower length bound must not exceed upper length bound"
        );

        let zero = LenBound::try_new(0, 0).expect("0 <= 0");
        assert_eq!((*zero.lo(), *zero.hi()), (0, 0));
        assert_eq!(zero.into_parts(), (0, 0));

        let full = LenBound::try_new(0, usize::MAX).expect("0 <= usize::MAX");
        assert_eq!(full, LenBound::unbounded());

        let max_only = LenBound::try_new(usize::MAX, usize::MAX).expect("MAX <= MAX");
        assert_eq!(max_only, LenBound::exact(usize::MAX));
    }

    #[test]
    fn exact_up_to_unbounded_and_contains() {
        let zero = LenBound::exact(0);
        assert!(zero.contains(0));
        assert!(!zero.contains(1));

        let max_only = LenBound::exact(usize::MAX);
        assert!(max_only.contains(usize::MAX));
        assert!(!max_only.contains(usize::MAX - 1));

        let up_to_5 = LenBound::up_to(5);
        assert_eq!(up_to_5.into_parts(), (0, 5));
        assert!(up_to_5.contains(0));
        assert!(up_to_5.contains(5));
        assert!(!up_to_5.contains(6));

        let mid = LenBound::try_new(3, 7).expect("3 <= 7");
        assert!(!mid.contains(2));
        assert!(mid.contains(3));
        assert!(mid.contains(5));
        assert!(mid.contains(7));
        assert!(!mid.contains(8));

        let all = LenBound::unbounded();
        assert!(all.contains(0));
        assert!(all.contains(usize::MAX));
        assert_eq!(
            witness_len_bound_exact_in_unbounded(42),
            (true, Some(LenBound::exact(42)))
        );
    }

    #[test]
    fn is_subset_of_all_branches() {
        let inner = LenBound::try_new(3, 7).expect("3 <= 7");
        let outer = LenBound::try_new(1, 10).expect("1 <= 10");
        let left_out = LenBound::try_new(0, 7).expect("0 <= 7");
        let right_out = LenBound::try_new(3, 11).expect("3 <= 11");

        assert!(inner.is_subset_of(&inner));
        assert!(inner.is_subset_of(&outer));
        assert!(!outer.is_subset_of(&inner));
        assert!(!left_out.is_subset_of(&outer));
        assert!(!right_out.is_subset_of(&outer));
    }

    #[test]
    fn intersect_and_hull_all_branches() {
        let a = LenBound::try_new(2, 8).expect("2 <= 8");
        let b = LenBound::try_new(5, 12).expect("5 <= 12");
        let c = LenBound::try_new(9, 15).expect("9 <= 15");
        let touch = LenBound::try_new(8, 10).expect("8 <= 10");

        let (ab, ba) = witness_len_bound_intersect_commutes(&a, &b);
        assert_eq!(ab, Some(LenBound::try_new(5, 8).expect("5 <= 8")));
        assert_eq!(ab, ba);

        assert_eq!(a.intersect(&touch), Some(LenBound::exact(8)));
        assert_eq!(a.intersect(&c), None);
        assert_eq!(c.intersect(&a), None);

        assert_eq!(a.hull(&b), LenBound::try_new(2, 12).expect("2 <= 12"));
        assert_eq!(b.hull(&a), LenBound::try_new(2, 12).expect("2 <= 12"));
        assert_eq!(a.hull(&c), LenBound::try_new(2, 15).expect("2 <= 15"));
        assert_eq!(c.hull(&a), LenBound::try_new(2, 15).expect("2 <= 15"));
    }

    #[test]
    fn verified_clone_eq_ord() {
        let lo = LenBound::try_new(1, 5).expect("1 <= 5");
        let hi = LenBound::try_new(1, 6).expect("1 <= 6");
        let higher = LenBound::try_new(2, 3).expect("2 <= 3");

        assert_eq!(lo.verified_clone(), lo);
        assert!(lo.verified_eq(&lo));
        assert!(!lo.verified_eq(&hi));
        assert_eq!(lo.verified_cmp(&lo), Ordering::Equal);
        assert_eq!(lo.verified_cmp(&hi), Ordering::Less);
        assert_eq!(hi.verified_cmp(&lo), Ordering::Greater);
        assert_eq!(hi.verified_cmp(&higher), Ordering::Less);
    }
}
