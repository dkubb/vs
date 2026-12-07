//! Layer 2 self-hosted property-generation sizing profile `SizeProfile`
//! (`ARC-L2-03`, `ARC-MIG-01`, `VS-SELF-03`, `VS-SELF-04`, `VS-VERUS-04`).
//!
//! Wraps a verified Layer 2 [`LenBound`] behind `#[repr(transparent)]` so
//! inverted sizing bands (`min > max`) are statically unrepresentable and
//! [`SizeProfile::FULL_BOUNDARY`] (`0..=usize::MAX`) shares one canonical
//! representation with `SizeProfile::small_valid(usize::MAX)`.

use crate::algebra::len_bound::{LenBound, LenBoundError};
use crate::kernel::{Model, StableModel, VerifiedClone, VerifiedEq, VerifiedOrd};
use core::cmp::Ordering;
use vstd::prelude::*;

verus! {

/// Verified sizing band for opt-in property-test generation (`ARC-L2-03`,
/// `ARC-MIG-01`, `VS-SELF-03`).
///
/// Wraps [`LenBound`] so inverted sizing bands (`min > max`) are unrepresentable.
/// [`SizeProfile::clamp_bound`] narrows a rule's admissible [`LenBound`] into a
/// guaranteed admissible sub-bound: their exact intersection when they overlap,
/// or the closest admissible endpoint of the rule when disjoint.
///
/// # Unit Semantics (Bytes vs. Chars)
///
/// `SizeProfile` bounds are interpreted in each rule family's native length
/// unit: element/entry count for collections and maps, Unicode scalar count
/// (`chars`) for char-bounded string rules (`LenChars`, `NonEmpty`), and UTF-8
/// byte length for byte-bounded string rules (`LenBytes`).
///
/// On coupled UTF-8 string schemas that combine both `LenChars` and `LenBytes`,
/// the Layer 4 `proptest` generator targets UTF-8 byte length directly: under
/// [`SizeProfile::FULL_BOUNDARY`], its internal `coupled_byte_caps` scales the
/// default and exact byte caps by the character alphabet's maximum UTF-8 byte
/// width (`max_width` in `1..=4`) so multi-byte alphabets never hit an
/// artificial byte cliff under `LenChars` + `LenBytes`. Under an explicit
/// non-[`SizeProfile::FULL_BOUNDARY`] profile (such as
/// [`SizeProfile::small_valid`]), `profile` clamps the coupled UTF-8 byte range
/// directly and snaps to the nearest reachable UTF-8 byte length within the
/// rule's admissible `LenChars` + `LenBytes` intersection (never emitting
/// inadmissible samples).
///
/// # Examples
///
/// ```
/// use vs_core::{LenBound, LenBoundError, SizeProfile};
///
/// let rule = LenBound::try_new(1, 10_000).unwrap();
/// assert_eq!(SizeProfile::FULL_BOUNDARY.clamp_bound(rule), rule);
/// assert_eq!(
///     SizeProfile::small_valid(16).clamp_bound(rule),
///     LenBound::try_new(1, 16).unwrap()
/// );
/// assert_eq!(
///     SizeProfile::small_valid(0).clamp_bound(rule),
///     LenBound::exact(1)
/// );
/// assert_eq!(SizeProfile::try_bounded(10, 2), Err(LenBoundError::Inverted));
/// ```
///
/// External callers cannot bypass `SizeProfile` constructors via struct literal
/// construction:
///
/// ```compile_fail
/// use vs_core::{LenBound, SizeProfile};
///
/// let _bypass = SizeProfile { band: LenBound::exact(1) };
/// ```
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[verifier::allow(autoderive_clone_without_spec)]
#[repr(transparent)]
pub struct SizeProfile {
    band: LenBound,
}

impl Model for SizeProfile {
    type M = (int, int);

    closed spec fn model(&self) -> (int, int) {
        self.band.model()
    }
}

impl StableModel for SizeProfile {

}

impl VerifiedClone for SizeProfile {
    #[inline]
    fn verified_clone(&self) -> (out: Self) {
        proof {
            use_type_invariant(self);
        }
        Self { band: self.band.verified_clone() }
    }
}

impl VerifiedEq for SizeProfile {
    #[inline]
    fn verified_eq(&self, other: &Self) -> (eq: bool) {
        self.band.verified_eq(&other.band)
    }
}

impl VerifiedOrd for SizeProfile {
    open spec fn spec_lt(a: Self::M, b: Self::M) -> bool {
        a.0 < b.0 || (a.0 == b.0 && a.1 < b.1)
    }

    proof fn lemma_ord_irreflexive(a: Self::M) {
    }

    proof fn lemma_ord_transitive(a: Self::M, b: Self::M, c: Self::M) {
    }

    proof fn lemma_ord_total(a: Self::M, b: Self::M) {
    }

    #[inline]
    fn verified_cmp(&self, other: &Self) -> (ord: Ordering) {
        self.band.verified_cmp(&other.band)
    }
}

impl SizeProfile {
    /// Type invariant inherited from the inner verified [`LenBound`].
    #[verifier::type_invariant]
    closed spec fn wf(self) -> bool {
        LenBound::spec_admits(self.band.model())
    }

    /// Expose the carried `min <= max` sizing-band invariant in Verus proof mode.
    pub proof fn lemma_wf(tracked &self)
        ensures
            LenBound::spec_admits(self.model()),
    {
        use_type_invariant(self);
    }

    /// Construct the full rule-derived sizing band (`0..=usize::MAX`),
    /// preserving every rule's admissible length range unchanged.
    #[inline]
    #[must_use]
    pub const fn full_boundary() -> (out: Self)
        ensures
            out.model() == (0int, usize::MAX as int),
            LenBound::spec_admits(out.model()),
    {
        Self::from_bound(LenBound::unbounded())
    }

    /// Wrap an already-verified [`LenBound`] as a `SizeProfile`.
    #[inline]
    #[must_use]
    pub const fn from_bound(band: LenBound) -> (out: Self)
        ensures
            out.model() == band.model(),
            LenBound::spec_admits(out.model()),
    {
        proof {
            band.lemma_wf();
        }
        Self { band }
    }

    /// Clamp generated valid sizes to `0..=max_len` where a rule has a size
    /// dimension (`ARC-MIG-01`).
    ///
    /// Never produces invalid samples: when a rule's minimum admissible length
    /// exceeds `max_len`, [`Self::clamp_bound`] selects `LenBound::exact(min)`.
    #[inline]
    #[must_use]
    pub const fn small_valid(max_len: usize) -> (out: Self)
        ensures
            out.model() == (0int, max_len as int),
            LenBound::spec_admits(out.model()),
    {
        Self::from_bound(LenBound::up_to(max_len))
    }

    /// Construct a `SizeProfile` with explicit inclusive bounds `min_len..=max_len`.
    ///
    /// # Errors
    ///
    /// Returns [`LenBoundError::Inverted`] when `min_len > max_len`.
    #[inline]
    pub fn try_bounded(min_len: usize, max_len: usize) -> (res: Result<Self, LenBoundError>)
        ensures
            res.is_ok() <==> min_len <= max_len,
            match res {
                Ok(p) => p.model() == (min_len as int, max_len as int) && LenBound::spec_admits(
                    p.model(),
                ),
                Err(e) => e == LenBoundError::Inverted,
            },
    {
        match LenBound::try_new(min_len, max_len) {
            Ok(band) => Ok(Self::from_bound(band)),
            Err(err) => Err(err),
        }
    }

    /// Borrow the underlying verified [`LenBound`].
    #[inline]
    #[must_use]
    pub const fn band(&self) -> (ret: &LenBound)
        ensures
            ret.model() == self.model(),
            LenBound::spec_admits(ret.model()),
    {
        proof {
            use_type_invariant(self);
        }
        &self.band
    }

    /// Preferred minimum length (inclusive). Never exceeds [`Self::max_len`].
    #[inline]
    #[must_use]
    pub const fn min_len(&self) -> (ret: usize)
        ensures
            ret as int == self.model().0,
            self.model().0 <= self.model().1,
    {
        *self.band().lo()
    }

    /// Preferred maximum length (inclusive). Never less than [`Self::min_len`].
    #[inline]
    #[must_use]
    pub const fn max_len(&self) -> (ret: usize)
        ensures
            ret as int == self.model().1,
            self.model().0 <= self.model().1,
    {
        *self.band().hi()
    }

    /// Narrow `rule_bound` to a guaranteed admissible sub-bound within this
    /// profile.
    ///
    /// - When `self.band()` and `rule_bound` overlap, returns their exact
    ///   intersection.
    /// - When `self.band()` lies strictly below `rule_bound`, returns
    ///   `LenBound::exact(*rule_bound.lo())`.
    /// - When `self.band()` lies strictly above `rule_bound`, returns
    ///   `LenBound::exact(*rule_bound.hi())`.
    #[inline]
    #[must_use]
    pub const fn clamp_bound(&self, rule_bound: LenBound) -> (out: LenBound)
        ensures
            0 <= self.model().0 <= self.model().1 <= usize::MAX as int,
            0 <= rule_bound.model().0 <= rule_bound.model().1 <= usize::MAX as int,
            LenBound::spec_is_subset_of(out.model(), rule_bound.model()),
            match LenBound::spec_intersect(self.model(), rule_bound.model()) {
                Some(inter) => out.model() == inter,
                None => if self.model().1 < rule_bound.model().0 {
                    out.model() == (rule_bound.model().0, rule_bound.model().0)
                } else {
                    out.model() == (rule_bound.model().1, rule_bound.model().1)
                },
            },
    {
        proof {
            use_type_invariant(self);
            rule_bound.lemma_wf();
        }
        match self.band.intersect(&rule_bound) {
            Some(inter) => inter,
            None => {
                if *self.band.hi() < *rule_bound.lo() {
                    LenBound::exact(*rule_bound.lo())
                } else {
                    LenBound::exact(*rule_bound.hi())
                }
            },
        }
    }
}

} // verus!

#[expect(
    clippy::multiple_inherent_impl,
    reason = "Verus forbids calling exec const fn in an associated const inside verus!"
)]
impl SizeProfile {
    /// Full rule-derived sizing band (`0..=usize::MAX`), preserving the rule's
    /// entire admissible length range unchanged (`ARC-MIG-01`).
    pub const FULL_BOUNDARY: Self = Self::full_boundary();
}

impl Default for SizeProfile {
    #[inline]
    fn default() -> Self {
        Self::FULL_BOUNDARY
    }
}

#[cfg(any(test, verus_only))]
verus! {

/// Proof witness: `SizeProfile::full_boundary()` leaves every rule bound unchanged.
const fn witness_full_boundary_identity(rule_bound: LenBound) -> (out: LenBound)
    ensures
        out.model() == rule_bound.model(),
{
    let full = SizeProfile::full_boundary();
    full.clamp_bound(rule_bound)
}

/// Proof witness: `clamp_bound` is idempotent and always produces a subset of
/// the original rule bound.
const fn witness_clamp_bound_idempotent(profile: &SizeProfile, rule_bound: LenBound) -> (pair: (
    LenBound,
    LenBound,
))
    ensures
        pair.0.model() == pair.1.model(),
        LenBound::spec_is_subset_of(pair.0.model(), rule_bound.model()),
{
    let once = profile.clamp_bound(rule_bound);
    let twice = profile.clamp_bound(once);
    (once, twice)
}

} // verus!

#[cfg(test)]
mod tests {
    use core::cmp::Ordering;
    use core::mem::{align_of, size_of};

    use super::{SizeProfile, witness_clamp_bound_idempotent, witness_full_boundary_identity};
    use crate::algebra::len_bound::{LenBound, LenBoundError};
    use crate::kernel::{Model, StableModel, VerifiedClone, VerifiedEq, VerifiedOrd};

    fn assert_stable<T: Model + StableModel>() {}

    #[test]
    fn layout_constructors_presets_and_inverted_rejection() {
        assert_stable::<SizeProfile>();
        assert_eq!(size_of::<SizeProfile>(), size_of::<LenBound>());
        assert_eq!(align_of::<SizeProfile>(), align_of::<LenBound>());

        let full = SizeProfile::FULL_BOUNDARY;
        assert_eq!(SizeProfile::default(), full);
        assert_eq!((full.min_len(), full.max_len()), (0, usize::MAX));
        assert_eq!(*full.band(), LenBound::unbounded());
        assert_eq!(full, SizeProfile::small_valid(usize::MAX));

        let small = SizeProfile::small_valid(16);
        assert_eq!((small.min_len(), small.max_len()), (0, 16));
        assert_eq!(*small.band(), LenBound::up_to(16));

        let bounded = SizeProfile::try_bounded(4, 12).expect("4 <= 12");
        assert_eq!((bounded.min_len(), bounded.max_len()), (4, 12));
        assert_eq!(
            bounded,
            SizeProfile::from_bound(LenBound::try_new(4, 12).expect("4 <= 12"))
        );

        assert_eq!(
            SizeProfile::try_bounded(13, 12),
            Err(LenBoundError::Inverted)
        );
        assert_eq!(
            SizeProfile::try_bounded(usize::MAX, 0),
            Err(LenBoundError::Inverted)
        );
    }

    #[test]
    fn clamp_bound_overlap_below_above_and_idempotence() {
        let rule = LenBound::try_new(5, 20).expect("5 <= 20");

        // FULL_BOUNDARY preserves exact rule bound.
        assert_eq!(SizeProfile::FULL_BOUNDARY.clamp_bound(rule), rule);
        assert_eq!(witness_full_boundary_identity(rule), rule);

        // Overlapping profile returns exact intersection.
        let overlap = SizeProfile::try_bounded(10, 30).expect("10 <= 30");
        assert_eq!(
            overlap.clamp_bound(rule),
            LenBound::try_new(10, 20).expect("10 <= 20")
        );
        let (once, twice) = witness_clamp_bound_idempotent(&overlap, rule);
        assert_eq!(once, twice);

        // Profile strictly below rule falls back to rule.min.
        let below = SizeProfile::small_valid(3);
        assert_eq!(below.clamp_bound(rule), LenBound::exact(5));
        let (b1, b2) = witness_clamp_bound_idempotent(&below, rule);
        assert_eq!(b1, b2);

        // Profile strictly above rule falls back to rule.max.
        let above = SizeProfile::try_bounded(25, 50).expect("25 <= 50");
        assert_eq!(above.clamp_bound(rule), LenBound::exact(20));
        let (a1, a2) = witness_clamp_bound_idempotent(&above, rule);
        assert_eq!(a1, a2);
    }

    #[test]
    fn verified_clone_eq_ord() {
        let lo = SizeProfile::small_valid(4);
        let hi = SizeProfile::small_valid(8);

        assert_eq!(lo.verified_clone(), lo);
        assert!(lo.verified_eq(&lo));
        assert!(!lo.verified_eq(&hi));
        assert_eq!(lo.verified_cmp(&lo), Ordering::Equal);
        assert_eq!(lo.verified_cmp(&hi), Ordering::Less);
        assert_eq!(hi.verified_cmp(&lo), Ordering::Greater);
    }
}
