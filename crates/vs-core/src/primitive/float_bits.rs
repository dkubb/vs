//! Layer 1 bit-level IEEE-754 `f64` canonicalisation and total ordering
//! (`ARC-L1-06`, `ARC-STRAT-01`, `VS-CORE-07`, `VS-VERUS-04`).
//!
//! Operates strictly over IEEE-754 `u64` bit patterns bridged via
//! [`crate::trusted_std`], feeding Layer 2 `algebra::schema` without any
//! dependency on Layer 4 floating-point arithmetic.
use crate::kernel::carrier::Refined;
use crate::kernel::traits::{
    Model, Rule, SpecRule, StableModel, VerifiedClone, VerifiedEq, VerifiedOrd,
};
use crate::trusted_std::{f64_from_bits_exec, f64_to_bits_exec};
use core::cmp::Ordering;
use core::error::Error;
use core::fmt::{self, Debug, Display, Formatter};
use core::hash::{Hash, Hasher};
use vstd::prelude::*;

verus! {

/// IEEE-754 binary64 sign bit mask (`1 << 63`).
pub const SIGN_MASK: u64 = 0x8000_0000_0000_0000;

/// IEEE-754 binary64 exponent field mask (bits 52..63).
pub const EXP_MASK: u64 = 0x7ff0_0000_0000_0000;

/// IEEE-754 binary64 mantissa / significand field mask (bits 0..52).
pub const MANTISSA_MASK: u64 = 0x000f_ffff_ffff_ffff;

/// IEEE-754 binary64 negative zero bit pattern (`-0.0`).
pub const NEG_ZERO_BITS: u64 = 0x8000_0000_0000_0000;

/// IEEE-754 binary64 positive zero bit pattern (`+0.0`).
pub const POS_ZERO_BITS: u64 = 0x0000_0000_0000_0000;

/// Specification predicate: `bits` is not an IEEE-754 NaN pattern.
///
/// An IEEE-754 binary64 pattern is non-NaN iff its exponent bits are not all
/// set OR its mantissa bits are all zero (covering `±inf`).
pub open spec fn spec_is_non_nan_bits(bits: u64) -> bool {
    (bits & EXP_MASK) != EXP_MASK || (bits & MANTISSA_MASK) == 0
}

/// Specification predicate: `bits` encodes an IEEE-754 finite number
/// (exponent bits are not all set).
pub open spec fn spec_is_finite_bits(bits: u64) -> bool {
    (bits & EXP_MASK) != EXP_MASK
}

/// Specification predicate: `bits` encodes `+inf` or `-inf`.
pub open spec fn spec_is_infinite_bits(bits: u64) -> bool {
    (bits & EXP_MASK) == EXP_MASK && (bits & MANTISSA_MASK) == 0
}

/// Specification canonicalisation: maps `-0.0` (`0x8000_0000_0000_0000`) to
/// `+0.0` (`0x0000_0000_0000_0000`) and leaves all other bit patterns intact.
pub open spec fn spec_canonicalize_bits(bits: u64) -> u64 {
    if bits == NEG_ZERO_BITS {
        POS_ZERO_BITS
    } else {
        bits
    }
}

/// Specification carried-set predicate: non-NaN and canonical (never `-0.0`).
pub open spec fn spec_is_canonical_non_nan_bits(bits: u64) -> bool {
    spec_is_non_nan_bits(bits) && bits != NEG_ZERO_BITS
}

/// Order-preserving bijection from IEEE-754 sign-magnitude `u64` bits to
/// unsigned `u64` ascending order.
///
/// - Negative patterns (sign bit `1`) are bitwise inverted (`!bits`), reversing
///   magnitude order into `[0, 0x7fff_ffff_ffff_ffff]`.
/// - Non-negative patterns (sign bit `0`) flip only the sign bit
///   (`bits ^ SIGN_MASK`), mapping ascending magnitudes into
///   `[0x8000_0000_0000_0000, u64::MAX]`.
pub open spec fn spec_total_order_key(bits: u64) -> u64 {
    if (bits & SIGN_MASK) != 0 {
        !bits
    } else {
        bits ^ SIGN_MASK
    }
}

/// Proves that [`spec_total_order_key`] is injective over all `u64` bit
/// patterns, guaranteeing strict trichotomy for [`VerifiedOrd`].
pub proof fn lemma_total_order_key_injective(a: u64, b: u64)
    requires
        spec_total_order_key(a) == spec_total_order_key(b),
    ensures
        a == b,
{
    assert(((if (a & 0x8000_0000_0000_0000u64) != 0 {
        !a
    } else {
        a ^ 0x8000_0000_0000_0000u64
    }) == (if (b & 0x8000_0000_0000_0000u64) != 0 {
        !b
    } else {
        b ^ 0x8000_0000_0000_0000u64
    })) ==> a == b) by (bit_vector);
}

/// Proves that `+0.0` bits are non-NaN and canonical.
pub proof fn lemma_pos_zero_canonical()
    ensures
        spec_is_canonical_non_nan_bits(POS_ZERO_BITS),
{
    assert((0u64 & 0x7ff0_0000_0000_0000u64) != 0x7ff0_0000_0000_0000u64) by (bit_vector);
}

/// Proves that canonicalising any non-NaN bit pattern lands in the canonical
/// non-NaN carried set.
pub proof fn lemma_canonicalize_non_nan(bits: u64)
    requires
        spec_is_non_nan_bits(bits),
    ensures
        spec_is_canonical_non_nan_bits(spec_canonicalize_bits(bits)),
{
    lemma_pos_zero_canonical();
}

/// Check whether `bits` represents a non-NaN IEEE-754 binary64 value.
#[inline]
#[must_use]
pub const fn is_non_nan_bits(bits: u64) -> (ok: bool)
    ensures
        ok == spec_is_non_nan_bits(bits),
{
    (bits & EXP_MASK) != EXP_MASK || (bits & MANTISSA_MASK) == 0
}

/// Check whether `bits` represents a finite IEEE-754 binary64 value.
#[inline]
#[must_use]
pub const fn is_finite_bits(bits: u64) -> (ok: bool)
    ensures
        ok == spec_is_finite_bits(bits),
{
    (bits & EXP_MASK) != EXP_MASK
}

/// Check whether `bits` represents `+inf` or `-inf`.
#[inline]
#[must_use]
pub const fn is_infinite_bits(bits: u64) -> (ok: bool)
    ensures
        ok == spec_is_infinite_bits(bits),
{
    (bits & EXP_MASK) == EXP_MASK && (bits & MANTISSA_MASK) == 0
}

/// Canonicalise `-0.0` to `+0.0` while leaving all other `u64` patterns
/// unchanged.
#[inline]
#[must_use]
pub const fn canonicalize_bits(bits: u64) -> (canon: u64)
    ensures
        canon == spec_canonicalize_bits(bits),
{
    if bits == NEG_ZERO_BITS {
        POS_ZERO_BITS
    } else {
        bits
    }
}

/// Check whether `bits` is already a canonical non-NaN bit pattern.
#[inline]
#[must_use]
pub const fn is_canonical_non_nan_bits(bits: u64) -> (ok: bool)
    ensures
        ok == spec_is_canonical_non_nan_bits(bits),
{
    is_non_nan_bits(bits) && bits != NEG_ZERO_BITS
}

/// Compute the unsigned `u64` total-order sort key for IEEE-754 `bits`.
#[inline]
#[must_use]
pub const fn total_order_key(bits: u64) -> (key: u64)
    ensures
        key == spec_total_order_key(bits),
{
    if (bits & SIGN_MASK) != 0 {
        !bits
    } else {
        bits ^ SIGN_MASK
    }
}

/// Typed rejection error produced when an IEEE-754 `f64` bit pattern is `NaN`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum FloatBitsError {
    /// The supplied IEEE-754 binary64 value was `NaN` (all exponent bits set
    /// with a non-zero mantissa).
    Nan,
}

impl Model for FloatBitsError {
    type M = Self;

    open spec fn model(&self) -> Self {
        *self
    }
}

impl StableModel for FloatBitsError {

}

impl VerifiedClone for FloatBitsError {
    #[inline]
    fn verified_clone(&self) -> (out: Self) {
        *self
    }
}

impl VerifiedEq for FloatBitsError {
    #[inline]
    fn verified_eq(&self, other: &Self) -> (eq: bool) {
        matches!((self, other), (Self::Nan, Self::Nan))
    }
}

/// Canonical non-NaN IEEE-754 binary64 value (`ARC-L1-06`).
///
/// Stores the canonical `u64` bit pattern directly behind `#[repr(transparent)]`,
/// excluding all NaN bit patterns and canonicalising `-0.0` to `+0.0`.
/// Provides total [`VerifiedEq`], [`VerifiedOrd`], [`Eq`], [`Ord`], and
/// [`Hash`] consistent with IEEE-754 numerical order (`-inf < ... < +0.0 < ... < +inf`).
#[derive(Clone, Copy)]
#[verifier::allow(autoderive_clone_without_spec)]
#[repr(transparent)]
pub struct NonNanCanonicalF64 {
    bits: u64,
}

impl Model for NonNanCanonicalF64 {
    type M = u64;

    closed spec fn model(&self) -> u64 {
        self.bits
    }
}

impl StableModel for NonNanCanonicalF64 {

}

impl VerifiedClone for NonNanCanonicalF64 {
    #[inline]
    fn verified_clone(&self) -> (out: Self) {
        *self
    }
}

impl VerifiedEq for NonNanCanonicalF64 {
    #[inline]
    fn verified_eq(&self, other: &Self) -> (eq: bool) {
        self.bits == other.bits
    }
}

impl VerifiedOrd for NonNanCanonicalF64 {
    open spec fn spec_lt(a: u64, b: u64) -> bool {
        spec_total_order_key(a) < spec_total_order_key(b)
    }

    proof fn lemma_ord_irreflexive(a: u64) {
    }

    proof fn lemma_ord_transitive(a: u64, b: u64, c: u64) {
    }

    proof fn lemma_ord_total(a: u64, b: u64) {
        if !Self::spec_lt(a, b) && !Self::spec_lt(b, a) {
            lemma_total_order_key_injective(a, b);
        }
    }

    #[expect(
        clippy::comparison_chain,
        reason = "Verus verifies explicit primitive `<` and `>` branches directly"
    )]
    #[inline]
    fn verified_cmp(&self, other: &Self) -> (ord: Ordering) {
        let lhs = total_order_key(self.bits);
        let rhs = total_order_key(other.bits);
        proof {
            assert(Self::spec_lt(self.model(), other.model()) == (spec_total_order_key(self.bits)
                < spec_total_order_key(other.bits)));
            assert(Self::spec_lt(other.model(), self.model()) == (spec_total_order_key(other.bits)
                < spec_total_order_key(self.bits)));
        }
        if lhs < rhs {
            Ordering::Less
        } else if lhs > rhs {
            Ordering::Greater
        } else {
            proof {
                lemma_total_order_key_injective(self.bits, other.bits);
            }
            Ordering::Equal
        }
    }
}

impl NonNanCanonicalF64 {
    /// Type invariant establishing that `self.bits` is non-NaN and never `-0.0`.
    #[verifier::type_invariant]
    closed spec fn wf(self) -> bool {
        spec_is_canonical_non_nan_bits(self.bits)
    }

    /// Expose the carried canonical non-NaN invariant on `self.model()`.
    pub proof fn lemma_model_canonical(tracked &self)
        ensures
            spec_is_canonical_non_nan_bits(self.model()),
    {
        use_type_invariant(self);
    }

    /// Construct a [`NonNanCanonicalF64`] from raw IEEE-754 `u64` bits,
    /// rejecting `NaN` and canonicalising `-0.0` to `+0.0`.
    ///
    /// # Errors
    ///
    /// Returns [`FloatBitsError::Nan`] when `bits` encodes an IEEE-754 NaN.
    #[inline]
    pub const fn from_bits(bits: u64) -> (res: Result<Self, FloatBitsError>)
        ensures
            res.is_ok() <==> spec_is_non_nan_bits(bits),
            match res {
                Ok(v) => v.model() == spec_canonicalize_bits(bits)
                    && spec_is_canonical_non_nan_bits(v.model()),
                Err(e) => e == FloatBitsError::Nan,
            },
    {
        if is_non_nan_bits(bits) {
            let canon = canonicalize_bits(bits);
            proof {
                lemma_canonicalize_non_nan(bits);
            }
            Ok(Self { bits: canon })
        } else {
            Err(FloatBitsError::Nan)
        }
    }

    /// Construct a [`NonNanCanonicalF64`] from an `f64`, rejecting `NaN` and
    /// canonicalising `-0.0` to `+0.0`.
    ///
    /// # Errors
    ///
    /// Returns [`FloatBitsError::Nan`] when `value` is `NaN`.
    #[inline]
    pub const fn try_new(value: f64) -> (res: Result<Self, FloatBitsError>)
        ensures
            res.is_ok() <==> spec_is_non_nan_bits(value.model()),
            match res {
                Ok(v) => v.model() == spec_canonicalize_bits(value.model())
                    && spec_is_canonical_non_nan_bits(v.model()),
                Err(e) => e == FloatBitsError::Nan,
            },
    {
        Self::from_bits(f64_to_bits_exec(value))
    }

    /// Return the canonical IEEE-754 `u64` bit pattern.
    #[inline]
    #[must_use]
    pub const fn to_bits(self) -> (bits: u64)
        ensures
            bits == self.model(),
            spec_is_canonical_non_nan_bits(bits),
    {
        proof {
            use_type_invariant(&self);
        }
        self.bits
    }

    /// Reconstruct the corresponding canonical non-NaN `f64`.
    #[inline]
    #[must_use]
    pub const fn as_f64(self) -> (value: f64)
        ensures
            value.model() == self.model(),
            spec_is_canonical_non_nan_bits(value.model()),
    {
        proof {
            use_type_invariant(&self);
        }
        f64_from_bits_exec(self.bits)
    }

    /// Return `true` iff this value is finite (not `+inf` or `-inf`).
    #[inline]
    #[must_use]
    pub const fn is_finite(self) -> (finite: bool)
        ensures
            finite == spec_is_finite_bits(self.model()),
    {
        is_finite_bits(self.bits)
    }

    /// Return `true` iff this value is `+inf` or `-inf`.
    #[inline]
    #[must_use]
    pub const fn is_infinite(self) -> (infinite: bool)
        ensures
            infinite == spec_is_infinite_bits(self.model()),
    {
        is_infinite_bits(self.bits)
    }

    /// Convert into a Layer 0 [`Refined<f64, NonNanCanonicalF64Rule>`] without
    /// re-checking bits.
    #[inline]
    #[must_use]
    pub const fn to_refined(self) -> (out: Refined<f64, NonNanCanonicalF64Rule>)
        ensures
            out.model() == self.model(),
            spec_is_canonical_non_nan_bits(out.model()),
    {
        let value = self.as_f64();
        Refined::<f64, NonNanCanonicalF64Rule>::from_proven(value)
    }

    /// Convert from a verified [`Refined<f64, NonNanCanonicalF64Rule>`] without
    /// re-checking bits.
    #[inline]
    #[must_use]
    pub fn from_refined(refined: Refined<f64, NonNanCanonicalF64Rule>) -> (out: Self)
        ensures
            out.model() == refined.model(),
            spec_is_canonical_non_nan_bits(out.model()),
    {
        let value = refined.into_inner();
        let bits = f64_to_bits_exec(value);
        Self { bits }
    }
}

/// Canonicalising Layer 1 [`Rule<f64>`] rejecting `NaN` and mapping `-0.0` to
/// `+0.0` (`ARC-L1-06`).
pub struct NonNanCanonicalF64Rule;

impl SpecRule<f64> for NonNanCanonicalF64Rule {
    type Error = FloatBitsError;

    open spec fn rule_wf() -> bool {
        true
    }

    open spec fn is_pure_filter() -> bool {
        false
    }

    open spec fn spec_admits(raw: u64) -> bool {
        spec_is_non_nan_bits(raw)
    }

    open spec fn spec_canon(raw: u64) -> u64 {
        spec_canonicalize_bits(raw)
    }

    open spec fn spec_carried(val: u64) -> bool {
        spec_is_canonical_non_nan_bits(val)
    }

    open spec fn spec_error(_raw: u64) -> FloatBitsError {
        FloatBitsError::Nan
    }

    proof fn lemma_canon_carried(raw: u64) {
        lemma_canonicalize_non_nan(raw);
    }

    proof fn lemma_carried_admits(val: u64) {
    }

    proof fn lemma_carried_idempotent(val: u64) {
    }
}

impl Rule<f64> for NonNanCanonicalF64Rule {
    #[inline]
    fn refine(raw: f64) -> (res: Result<f64, FloatBitsError>) {
        match NonNanCanonicalF64::try_new(raw) {
            Ok(canon) => Ok(canon.as_f64()),
            Err(err) => Err(err),
        }
    }
}

} // verus!
impl Display for FloatBitsError {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        match self {
            Self::Nan => f.write_str("IEEE-754 float value must not be NaN"),
        }
    }
}

impl Error for FloatBitsError {}

impl PartialEq for NonNanCanonicalF64 {
    #[inline]
    fn eq(&self, other: &Self) -> bool {
        self.verified_eq(other)
    }
}

impl Eq for NonNanCanonicalF64 {}

impl PartialOrd for NonNanCanonicalF64 {
    #[inline]
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for NonNanCanonicalF64 {
    #[inline]
    fn cmp(&self, other: &Self) -> Ordering {
        self.verified_cmp(other)
    }
}

impl Hash for NonNanCanonicalF64 {
    #[inline]
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.bits.hash(state);
    }
}

impl Debug for NonNanCanonicalF64 {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        f.debug_tuple("NonNanCanonicalF64")
            .field(&self.as_f64())
            .finish()
    }
}

impl Display for NonNanCanonicalF64 {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        Display::fmt(&self.as_f64(), f)
    }
}

#[cfg(test)]
mod tests {
    use alloc::format;
    use core::cmp::Ordering;
    use core::hash::{Hash, Hasher};

    use super::{
        FloatBitsError, NEG_ZERO_BITS, NonNanCanonicalF64, NonNanCanonicalF64Rule, POS_ZERO_BITS,
        canonicalize_bits, is_canonical_non_nan_bits, is_finite_bits, is_infinite_bits,
        is_non_nan_bits, total_order_key,
    };
    use crate::kernel::carrier::Refined;
    use crate::kernel::traits::{Rule, VerifiedClone, VerifiedEq, VerifiedOrd};

    struct SimpleHasher(u64);

    impl Hasher for SimpleHasher {
        fn finish(&self) -> u64 {
            self.0
        }

        fn write(&mut self, bytes: &[u8]) {
            for &b in bytes {
                self.0 = self.0.wrapping_mul(31).wrapping_add(u64::from(b));
            }
        }
    }

    #[test]
    fn bit_predicates_classify_nan_zero_finite_and_infinite() {
        let pos_qnan = 0x7ff8_0000_0000_0000_u64;
        let neg_snan = 0xfff0_0000_0000_0001_u64;
        let pos_inf = f64::INFINITY.to_bits();
        let neg_inf = f64::NEG_INFINITY.to_bits();
        let one = 1.0_f64.to_bits();

        assert!(!is_non_nan_bits(pos_qnan));
        assert!(!is_non_nan_bits(neg_snan));
        assert!(is_non_nan_bits(pos_inf));
        assert!(is_non_nan_bits(neg_inf));
        assert!(is_non_nan_bits(NEG_ZERO_BITS));
        assert!(is_non_nan_bits(POS_ZERO_BITS));
        assert!(is_non_nan_bits(one));

        assert!(is_finite_bits(one));
        assert!(is_finite_bits(POS_ZERO_BITS));
        assert!(!is_finite_bits(pos_inf));
        assert!(!is_finite_bits(pos_qnan));

        assert!(is_infinite_bits(pos_inf));
        assert!(is_infinite_bits(neg_inf));
        assert!(!is_infinite_bits(one));
        assert!(!is_infinite_bits(pos_qnan));

        assert_eq!(canonicalize_bits(NEG_ZERO_BITS), POS_ZERO_BITS);
        assert_eq!(canonicalize_bits(one), one);

        assert!(!is_canonical_non_nan_bits(NEG_ZERO_BITS));
        assert!(!is_canonical_non_nan_bits(pos_qnan));
        assert!(is_canonical_non_nan_bits(POS_ZERO_BITS));
        assert!(is_canonical_non_nan_bits(pos_inf));
    }

    #[test]
    fn try_new_rejects_nan_and_canonicalizes_negative_zero() {
        assert_eq!(
            NonNanCanonicalF64::try_new(f64::NAN),
            Err(FloatBitsError::Nan)
        );
        assert_eq!(
            NonNanCanonicalF64::from_bits(0x7ff0_0000_0000_0001),
            Err(FloatBitsError::Nan)
        );
        assert_eq!(
            NonNanCanonicalF64::from_bits(0xffff_ffff_ffff_ffff),
            Err(FloatBitsError::Nan)
        );

        let neg_zero = NonNanCanonicalF64::try_new(-0.0_f64).expect("-0.0 is non-NaN");
        let pos_zero = NonNanCanonicalF64::try_new(0.0_f64).expect("+0.0 is non-NaN");
        assert_eq!(neg_zero.to_bits(), POS_ZERO_BITS);
        assert_eq!(neg_zero, pos_zero);
        assert_eq!(neg_zero.as_f64().to_bits(), POS_ZERO_BITS);
        assert!(neg_zero.is_finite());
        assert!(!neg_zero.is_infinite());

        let inf = NonNanCanonicalF64::try_new(f64::INFINITY).expect("+inf is non-NaN");
        assert!(!inf.is_finite());
        assert!(inf.is_infinite());
    }

    #[test]
    fn total_order_matches_ieee754_numerical_order_and_traits() {
        let samples = [
            f64::NEG_INFINITY,
            -f64::MAX,
            -1.5_f64,
            -1.0_f64,
            -f64::MIN_POSITIVE,
            -f64::from_bits(1),
            0.0_f64,
            f64::from_bits(1),
            f64::MIN_POSITIVE,
            1.0_f64,
            1.5_f64,
            f64::MAX,
            f64::INFINITY,
        ];
        let canonical: alloc::vec::Vec<NonNanCanonicalF64> = samples
            .iter()
            .map(|&v| NonNanCanonicalF64::try_new(v).expect("sample is non-NaN"))
            .collect();

        for (i, lhs) in canonical.iter().enumerate() {
            assert!(lhs.verified_eq(lhs));
            assert_eq!(lhs.verified_cmp(lhs), Ordering::Equal);
            assert_eq!(lhs.cmp(lhs), Ordering::Equal);
            assert_eq!(lhs.partial_cmp(lhs), Some(Ordering::Equal));
            assert_eq!(lhs.verified_clone(), *lhs);
            for rhs in canonical.iter().skip(i + 1) {
                assert!(!lhs.verified_eq(rhs));
                assert_eq!(lhs.verified_cmp(rhs), Ordering::Less);
                assert_eq!(rhs.verified_cmp(lhs), Ordering::Greater);
                assert!(lhs < rhs);
                assert!(total_order_key(lhs.to_bits()) < total_order_key(rhs.to_bits()));
            }
        }

        let val = NonNanCanonicalF64::try_new(1.5_f64).expect("valid");
        let neg_zero = NonNanCanonicalF64::try_new(-0.0_f64).expect("valid");
        let pos_zero = NonNanCanonicalF64::try_new(0.0_f64).expect("valid");
        let mut h1 = SimpleHasher(0);
        let mut h2 = SimpleHasher(0);
        let mut h3 = SimpleHasher(0);
        neg_zero.hash(&mut h1);
        pos_zero.hash(&mut h2);
        val.hash(&mut h3);
        assert_eq!(h1.finish(), h2.finish());
        assert_ne!(h3.finish(), h2.finish());

        assert_eq!(format!("{val:?}"), "NonNanCanonicalF64(1.5)");
        assert_eq!(format!("{val}"), "1.5");
        assert_eq!(
            format!("{}", FloatBitsError::Nan),
            "IEEE-754 float value must not be NaN"
        );
        assert_eq!(FloatBitsError::Nan.verified_clone(), FloatBitsError::Nan);
        assert!(FloatBitsError::Nan.verified_eq(&FloatBitsError::Nan));
    }

    #[test]
    fn rule_and_refined_bridge_round_trip() {
        assert_eq!(
            NonNanCanonicalF64Rule::refine(f64::NAN),
            Err(FloatBitsError::Nan)
        );
        let refined_nz = Refined::<f64, NonNanCanonicalF64Rule>::try_new(-0.0_f64)
            .expect("-0.0 canonicalises to +0.0");
        assert_eq!(refined_nz.as_inner().to_bits(), POS_ZERO_BITS);

        let wrapped = NonNanCanonicalF64::from_refined(refined_nz);
        assert_eq!(wrapped.to_bits(), POS_ZERO_BITS);

        let back = wrapped.to_refined();
        assert_eq!(back.as_inner().to_bits(), POS_ZERO_BITS);
        assert!(NonNanCanonicalF64Rule::accepts(f64::NEG_INFINITY));
        assert!(!NonNanCanonicalF64Rule::accepts(f64::NAN));
    }
}
