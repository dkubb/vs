use alloc::string::ToString;

use super::{
    Finite, Float, FloatError, InClosedRange, NEG_F32_MAX_F64_BITS, NEG_F64_MAX_BITS, NEG_INF_BITS,
    NotInfinite, NotNan, POS_F32_MAX_F64_BITS, POS_F64_MAX_BITS, POS_INF_BITS,
};
use crate::algebra::schema::{Schema, SchemaRule};
use crate::kernel::carrier::Refined;
use crate::kernel::traits::{Rule, VerifiedClone};

crate::refinement! {
    /// Macro-generated probability newtype over `f64` in `[0.0, 1.0]`.
    #[derive(Debug, Clone, Copy, PartialEq, PartialOrd)]
    pub UnitProbability: f64, InClosedRange<0, 1, 1, 1>;
}

crate::refinement! {
    /// Macro-generated error-mapped finite float newtype.
    #[derive(Debug, Clone, Copy, PartialEq, PartialOrd)]
    pub CheckedFinite: f64, Finite;

    #[derive(Clone, Copy)]
    error FloatError => pub CheckedFiniteError {
        FloatError::IsNan => Nan: "checked float was NaN",
        FloatError::IsInfinite => Infinite: "checked float was infinite",
        unreachable FloatError::OutOfRange { .. },
    }
}

#[test]
fn bit_constants_match_ieee754_primitives() {
    assert_eq!(NEG_INF_BITS, f64::NEG_INFINITY.to_bits());
    assert_eq!(POS_INF_BITS, f64::INFINITY.to_bits());
    assert_eq!(NEG_F64_MAX_BITS, (-f64::MAX).to_bits());
    assert_eq!(POS_F64_MAX_BITS, f64::MAX.to_bits());
    assert_eq!(NEG_F32_MAX_F64_BITS, (-f64::from(f32::MAX)).to_bits());
    assert_eq!(POS_F32_MAX_F64_BITS, f64::from(f32::MAX).to_bits());
    assert_eq!(<f64 as Float>::FINITE_MAX.to_bits(), POS_F64_MAX_BITS);
    assert_eq!(<f32 as Float>::FINITE_MAX.to_bits(), POS_F32_MAX_F64_BITS);
}

#[test]
fn float_trait_helpers_cover_f32_and_f64() {
    assert_eq!(
        <f32 as Float>::into_f64(0.25_f32).to_bits(),
        0.25_f64.to_bits()
    );
    assert_eq!(
        <f64 as Float>::into_f64(1.5_f64).to_bits(),
        1.5_f64.to_bits()
    );
    assert!(<f32 as Float>::float_is_nan(f32::NAN));
    assert!(!<f32 as Float>::float_is_nan(f32::INFINITY));
    assert!(<f64 as Float>::float_is_nan(f64::NAN));
    assert!(!<f64 as Float>::float_is_nan(-0.0_f64));
    assert!(<f32 as Float>::float_is_infinite(f32::NEG_INFINITY));
    assert!(!<f32 as Float>::float_is_infinite(f32::NAN));
    assert!(<f64 as Float>::float_is_infinite(f64::INFINITY));
    assert!(!<f64 as Float>::float_is_infinite(1.0_f64));
    assert_eq!(
        <f32 as Float>::from_ratio(-1, 4).to_bits(),
        (-0.25_f32).to_bits()
    );
    assert_eq!(
        <f64 as Float>::from_ratio(3, 8).to_bits(),
        0.375_f64.to_bits()
    );
}

#[test]
fn from_ratio_single_rounding_kills_double_rounding_inversions_and_extremes() {
    // Minimal f32 double-rounding witness:
    // (2^24 + 3) / (2^24 + 1) = 16_777_219 / 16_777_217 < 16_777_221 / 16_777_218
    // = (2^24 + 5) / (2^24 + 2); double-rounded `(num as f32) / (den as f32)`
    // inverted order (`0x3f80_0002 > 0x3f80_0001`).
    let f32_lo = <f32 as Float>::from_ratio(0x0100_0003, 0x0100_0001);
    let f32_hi = <f32 as Float>::from_ratio(0x0100_0005, 0x0100_0002);
    assert_eq!(f32_lo.to_bits(), 0x3f80_0001_u32);
    assert_eq!(f32_hi.to_bits(), 0x3f80_0001_u32);
    assert!(f32_lo <= f32_hi);

    // Negative mirror of minimal f32 witness.
    let f32_neg_lo = <f32 as Float>::from_ratio(-0x0100_0005, 0x0100_0002);
    let f32_neg_hi = <f32 as Float>::from_ratio(-0x0100_0003, 0x0100_0001);
    assert_eq!(f32_neg_lo.to_bits(), 0xbf80_0001_u32);
    assert_eq!(f32_neg_hi.to_bits(), 0xbf80_0001_u32);
    assert!(f32_neg_lo <= f32_neg_hi);

    // Minimal f64 double-rounding witness:
    // (2^53 + 3) / (2^53 + 1) = 9_007_199_254_740_995 / 9_007_199_254_740_993
    // < (2^53 + 5) / (2^53 + 2) = 9_007_199_254_740_997 / 9_007_199_254_740_994.
    let f64_lo = <f64 as Float>::from_ratio(0x0020_0000_0000_0003, 0x0020_0000_0000_0001);
    let f64_hi = <f64 as Float>::from_ratio(0x0020_0000_0000_0005, 0x0020_0000_0000_0002);
    assert_eq!(f64_lo.to_bits(), 0x3ff0_0000_0000_0001_u64);
    assert_eq!(f64_hi.to_bits(), 0x3ff0_0000_0000_0001_u64);
    assert!(f64_lo <= f64_hi);

    // Negative mirror of minimal f64 witness.
    let f64_neg_lo = <f64 as Float>::from_ratio(-0x0020_0000_0000_0005, 0x0020_0000_0000_0002);
    let f64_neg_hi = <f64 as Float>::from_ratio(-0x0020_0000_0000_0003, 0x0020_0000_0000_0001);
    assert_eq!(f64_neg_lo.to_bits(), 0xbff0_0000_0000_0001_u64);
    assert_eq!(f64_neg_hi.to_bits(), 0xbff0_0000_0000_0001_u64);
    assert!(f64_neg_lo <= f64_neg_hi);

    // Zero numerator always maps to +0.0 regardless of denominator.
    assert_eq!(<f64 as Float>::from_ratio(0, 1).to_bits(), 0_u64);
    assert_eq!(<f64 as Float>::from_ratio(0, i64::MAX).to_bits(), 0_u64);
    assert_eq!(<f32 as Float>::from_ratio(0, 1).to_bits(), 0_u32);
    assert_eq!(<f32 as Float>::from_ratio(0, i64::MAX).to_bits(), 0_u32);

    // Extreme signed magnitudes: i64::MIN / 1 (-2^63), i64::MAX / 1 (carry-out to +2^63),
    // and +/- 1 / i64::MAX (normal +/- 2^-63).
    assert_eq!(
        <f64 as Float>::from_ratio(i64::MIN, 1).to_bits(),
        0xc3e0_0000_0000_0000_u64
    );
    assert_eq!(
        <f32 as Float>::from_ratio(i64::MIN, 1).to_bits(),
        0xdf00_0000_u32
    );
    assert_eq!(
        <f64 as Float>::from_ratio(i64::MAX, 1).to_bits(),
        0x43e0_0000_0000_0000_u64
    );
    assert_eq!(
        <f32 as Float>::from_ratio(i64::MAX, 1).to_bits(),
        0x5f00_0000_u32
    );
    assert_eq!(
        <f64 as Float>::from_ratio(1, i64::MAX).to_bits(),
        0x3c00_0000_0000_0000_u64
    );
    assert_eq!(
        <f64 as Float>::from_ratio(-1, i64::MAX).to_bits(),
        0xbc00_0000_0000_0000_u64
    );
    assert_eq!(
        <f32 as Float>::from_ratio(1, i64::MAX).to_bits(),
        0x2000_0000_u32
    );
    assert_eq!(
        <f32 as Float>::from_ratio(-1, i64::MAX).to_bits(),
        0xa000_0000_u32
    );
}

#[test]
fn from_ratio_ties_to_even_carry_out_and_non_tie_rounding() {
    // Exact halfway ties-to-even and mantissa carry-out rounding for f64.
    assert_eq!(
        <f64 as Float>::from_ratio((1_i64 << 53) + 1, 2).to_bits(),
        0x4330_0000_0000_0000_u64,
    );
    assert_eq!(
        <f64 as Float>::from_ratio((1_i64 << 53) + 3, 2).to_bits(),
        0x4330_0000_0000_0002_u64,
    );
    assert_eq!(
        <f64 as Float>::from_ratio((1_i64 << 54) - 1, 2).to_bits(),
        0x4340_0000_0000_0000_u64,
    );
    assert_eq!(
        <f64 as Float>::from_ratio(-((1_i64 << 54) - 1), 2).to_bits(),
        0xc340_0000_0000_0000_u64,
    );

    // Exact halfway ties-to-even and mantissa carry-out rounding for f32.
    assert_eq!(
        <f32 as Float>::from_ratio((1_i64 << 24) + 1, 2).to_bits(),
        0x4b00_0000_u32,
    );
    assert_eq!(
        <f32 as Float>::from_ratio((1_i64 << 24) + 3, 2).to_bits(),
        0x4b00_0002_u32,
    );
    assert_eq!(
        <f32 as Float>::from_ratio((1_i64 << 25) - 1, 2).to_bits(),
        0x4b80_0000_u32,
    );
    assert_eq!(
        <f32 as Float>::from_ratio(-((1_i64 << 25) - 1), 2).to_bits(),
        0xcb80_0000_u32,
    );

    // Non-tie strict < 1/2 and > 1/2 fractions agree with exact IEEE-754 literals.
    assert_eq!(
        <f64 as Float>::from_ratio(1, 3).to_bits(),
        (1.0_f64 / 3.0_f64).to_bits()
    );
    assert_eq!(
        <f64 as Float>::from_ratio(2, 3).to_bits(),
        (2.0_f64 / 3.0_f64).to_bits()
    );
    assert_eq!(
        <f64 as Float>::from_ratio(-1, 10).to_bits(),
        (-0.1_f64).to_bits()
    );
    assert_eq!(
        <f32 as Float>::from_ratio(1, 3).to_bits(),
        (1.0_f32 / 3.0_f32).to_bits()
    );
    assert_eq!(
        <f32 as Float>::from_ratio(2, 3).to_bits(),
        (2.0_f32 / 3.0_f32).to_bits()
    );
    assert_eq!(
        <f32 as Float>::from_ratio(-1, 10).to_bits(),
        (-0.1_f32).to_bits()
    );
}

#[test]
fn double_rounding_witness_ranges_admit_weaken_and_expose_valid_schemas() {
    type WitnessF32 = InClosedRange<0x0100_0003, 0x0100_0001, 0x0100_0005, 0x0100_0002>;
    type WitnessF64 = InClosedRange<
        0x0020_0000_0000_0003,
        0x0020_0000_0000_0001,
        0x0020_0000_0000_0005,
        0x0020_0000_0000_0002,
    >;

    let target32 = f32::from_bits(0x3f80_0001);
    let r32: Refined<f32, WitnessF32> =
        Refined::try_new(target32).expect("f32 double-rounding witness range must be inhabited");
    let wide32: Refined<f32, InClosedRange<1, 1, 2, 1>> = r32.weaken();
    let fin32: Refined<f32, Finite> = wide32.weaken();
    assert_eq!(fin32.as_inner().to_bits(), target32.to_bits());
    assert_eq!(
        <WitnessF32 as SchemaRule<f32>>::schema(),
        Schema::try_float_interval(Some(f64::from(target32)), Some(f64::from(target32)))
            .expect("valid singleton f32 witness schema"),
    );

    let target64 = f64::from_bits(0x3ff0_0000_0000_0001);
    let r64: Refined<f64, WitnessF64> =
        Refined::try_new(target64).expect("f64 double-rounding witness range must be inhabited");
    let wide64: Refined<f64, InClosedRange<1, 1, 2, 1>> = r64.weaken();
    let fin64: Refined<f64, Finite> = wide64.weaken();
    assert_eq!(fin64.as_inner().to_bits(), target64.to_bits());
    assert_eq!(
        <WitnessF64 as SchemaRule<f64>>::schema(),
        Schema::try_float_interval(Some(target64), Some(target64))
            .expect("valid singleton f64 witness schema"),
    );
}

#[test]
fn normal_or_zero_f32_widening_matches_ieee754_formula_across_all_normal_exponents() {
    assert_eq!(f64::from(f32::from_bits(0_u32)).to_bits(), 0_u64);
    for exp in 1_u32..=254_u32 {
        for sign in [0_u32, 1_u32] {
            for frac in [0_u32, 1_u32, 0x0040_0000_u32, 0x007f_ffff_u32] {
                let bits32 = (sign << 31) | (exp << 23) | frac;
                let mag32 = u64::from(bits32 & 0x7fff_ffff_u32);
                let expected = (u64::from(sign) << 63) | ((mag32 + (896_u64 << 23)) << 29);
                assert_eq!(f64::from(f32::from_bits(bits32)).to_bits(), expected);
            }
        }
    }
}

#[test]
fn not_nan_admits_non_nan_preserving_bits_and_rejects_nan() {
    let neg_zero = Refined::<f64, NotNan>::try_new(-0.0_f64).expect("-0.0 is non-NaN");
    assert_eq!(neg_zero.as_inner().to_bits(), (-0.0_f64).to_bits());
    assert!(NotNan::accepts(0.0_f64));
    assert!(NotNan::accepts(-1.5_f64));
    assert!(NotNan::accepts(f64::INFINITY));
    assert!(NotNan::accepts(f64::NEG_INFINITY));
    assert_eq!(
        Refined::<f64, NotNan>::try_new(f64::NAN),
        Err(FloatError::IsNan)
    );
    assert_eq!(
        NotNan::refine(f64::from_bits(0xfff0_0000_0000_0001)),
        Err(FloatError::IsNan),
    );

    let r32 = Refined::<f32, NotNan>::try_new(1.5_f32).expect("finite f32 is non-NaN");
    assert_eq!(r32.as_inner().to_bits(), 1.5_f32.to_bits());
    assert!(NotNan::accepts(f32::NEG_INFINITY));
    assert_eq!(
        Refined::<f32, NotNan>::try_new(f32::NAN),
        Err(FloatError::IsNan)
    );
}

#[test]
fn not_infinite_admits_finite_and_nan_and_rejects_infinities() {
    let nan_bits = 0x7ff8_0000_0000_0042_u64;
    let nan = Refined::<f64, NotInfinite>::try_new(f64::from_bits(nan_bits))
        .expect("NaN is not infinite");
    assert_eq!(nan.as_inner().to_bits(), nan_bits);
    assert!(NotInfinite::accepts(-0.0_f64));
    assert!(NotInfinite::accepts(f64::MAX));
    assert_eq!(
        Refined::<f64, NotInfinite>::try_new(f64::INFINITY),
        Err(FloatError::IsInfinite),
    );
    assert_eq!(
        Refined::<f64, NotInfinite>::try_new(f64::NEG_INFINITY),
        Err(FloatError::IsInfinite),
    );

    let nan32 = Refined::<f32, NotInfinite>::try_new(f32::NAN).expect("f32 NaN is not infinite");
    assert!(nan32.as_inner().is_nan());
    assert_eq!(
        Refined::<f32, NotInfinite>::try_new(f32::INFINITY),
        Err(FloatError::IsInfinite),
    );
    assert_eq!(
        Refined::<f32, NotInfinite>::try_new(f32::NEG_INFINITY),
        Err(FloatError::IsInfinite),
    );
}

#[test]
fn finite_admits_finite_and_rejects_nan_and_infinities() {
    let r = Refined::<f64, Finite>::try_new(2.5_f64).expect("finite");
    assert_eq!(r.as_inner().to_bits(), 2.5_f64.to_bits());
    assert!(Finite::accepts(-0.0_f64));
    assert!(Finite::accepts(f64::from_bits(1)));
    assert!(Finite::accepts(f64::MAX));
    assert!(Finite::accepts(-f64::MAX));
    assert_eq!(
        Refined::<f64, Finite>::try_new(f64::NAN),
        Err(FloatError::IsNan)
    );
    assert_eq!(
        Refined::<f64, Finite>::try_new(f64::INFINITY),
        Err(FloatError::IsInfinite),
    );
    assert_eq!(
        Refined::<f64, Finite>::try_new(f64::NEG_INFINITY),
        Err(FloatError::IsInfinite),
    );

    let r32 = Refined::<f32, Finite>::try_new(-f32::MAX).expect("finite f32");
    assert_eq!(r32.as_inner().to_bits(), (-f32::MAX).to_bits());
    assert_eq!(
        Refined::<f32, Finite>::try_new(f32::NAN),
        Err(FloatError::IsNan)
    );
    assert_eq!(
        Refined::<f32, Finite>::try_new(f32::INFINITY),
        Err(FloatError::IsInfinite),
    );
}

#[test]
fn in_closed_range_admits_bounds_and_rejects_nan_and_out_of_range() {
    type Unit = InClosedRange<0, 1, 1, 1>;
    type Half = InClosedRange<-1, 2, 1, 2>;
    type ZeroOnly = InClosedRange<0, 1, 0, 1>;
    type FullI64 = InClosedRange<{ i64::MIN }, 1, { i64::MAX }, 1>;

    let lo = Refined::<f64, Unit>::try_new(0.0_f64).expect("lower endpoint");
    let neg_zero = Refined::<f64, Unit>::try_new(-0.0_f64).expect("-0.0 equals 0.0");
    let hi = Refined::<f64, Unit>::try_new(1.0_f64).expect("upper endpoint");
    assert_eq!(lo.as_inner().to_bits(), 0.0_f64.to_bits());
    assert_eq!(neg_zero.as_inner().to_bits(), (-0.0_f64).to_bits());
    assert_eq!(hi.as_inner().to_bits(), 1.0_f64.to_bits());

    assert_eq!(
        Refined::<f64, Unit>::try_new(-0.5_f64),
        Err(FloatError::OutOfRange { value: -0.5_f64 }),
    );
    assert_eq!(
        Refined::<f64, Unit>::try_new(1.5_f64),
        Err(FloatError::OutOfRange { value: 1.5_f64 }),
    );
    assert_eq!(
        Refined::<f64, Unit>::try_new(f64::INFINITY),
        Err(FloatError::OutOfRange {
            value: f64::INFINITY,
        }),
    );
    assert_eq!(
        Refined::<f64, Unit>::try_new(f64::NEG_INFINITY),
        Err(FloatError::OutOfRange {
            value: f64::NEG_INFINITY,
        }),
    );
    assert_eq!(
        Refined::<f64, Unit>::try_new(f64::NAN),
        Err(FloatError::IsNan)
    );

    let z = Refined::<f64, ZeroOnly>::try_new(-0.0_f64).expect("-0.0 in [0, 0]");
    assert_eq!(z.as_inner().to_bits(), (-0.0_f64).to_bits());
    let full_zero = Refined::<f64, FullI64>::try_new(0.0_f64).expect("0.0 in [i64::MIN, i64::MAX]");
    assert_eq!(full_zero.as_inner().to_bits(), 0.0_f64.to_bits());

    let h = Refined::<f64, Half>::try_new(0.25_f64).expect("inside [-0.5, 0.5]");
    assert_eq!(h.as_inner().to_bits(), 0.25_f64.to_bits());
    assert_eq!(
        Refined::<f64, Half>::try_new(0.75_f64),
        Err(FloatError::OutOfRange { value: 0.75_f64 }),
    );

    let f32_ok = Refined::<f32, Unit>::try_new(0.5_f32).expect("inside f32 unit interval");
    assert_eq!(f32_ok.as_inner().to_bits(), 0.5_f32.to_bits());
    assert_eq!(
        Refined::<f32, Unit>::try_new(1.5_f32),
        Err(FloatError::OutOfRange {
            value: f64::from(1.5_f32),
        }),
    );
    assert_eq!(
        Refined::<f32, Unit>::try_new(f32::NAN),
        Err(FloatError::IsNan)
    );
}

#[test]
fn float_implies_weaken_edges_preserve_value() {
    let r64: Refined<f64, InClosedRange<0, 1, 1, 1>> =
        Refined::try_new(0.25_f64).expect("0.25 in [0, 1]");
    let wide64: Refined<f64, InClosedRange<-1, 2, 3, 2>> = r64.weaken();
    let fin64: Refined<f64, Finite> = wide64.weaken();
    let non_nan64: Refined<f64, NotNan> = fin64.weaken();
    let non_inf64: Refined<f64, NotInfinite> = fin64.weaken();
    let direct_non_nan64: Refined<f64, NotNan> = r64.weaken();
    let direct_non_inf64: Refined<f64, NotInfinite> = r64.weaken();
    assert_eq!(non_nan64.as_inner().to_bits(), 0.25_f64.to_bits());
    assert_eq!(non_inf64.as_inner().to_bits(), 0.25_f64.to_bits());
    assert_eq!(direct_non_nan64.as_inner().to_bits(), 0.25_f64.to_bits());
    assert_eq!(direct_non_inf64.as_inner().to_bits(), 0.25_f64.to_bits());

    let r32: Refined<f32, InClosedRange<0, 1, 1, 1>> =
        Refined::try_new(0.5_f32).expect("0.5 in [0, 1]");
    let fin32: Refined<f32, Finite> = r32.weaken();
    let nn32: Refined<f32, NotNan> = fin32.weaken();
    assert_eq!(nn32.as_inner().to_bits(), 0.5_f32.to_bits());
}

#[test]
fn refinement_macro_works_with_float_rules() {
    let ok = UnitProbability::try_new(0.25_f64).expect("valid probability");
    assert_eq!(ok.as_inner().to_bits(), 0.25_f64.to_bits());
    assert_eq!(ok.as_refined().as_inner().to_bits(), 0.25_f64.to_bits());
    assert_eq!(ok.into_refined().into_inner().to_bits(), 0.25_f64.to_bits());
    assert_eq!(ok.into_inner().to_bits(), 0.25_f64.to_bits());
    assert_eq!(
        UnitProbability::try_new(1.5_f64),
        Err(FloatError::OutOfRange { value: 1.5_f64 }),
    );

    let fin = CheckedFinite::try_new(42.0_f64).expect("valid finite");
    assert_eq!(fin.as_inner().to_bits(), 42.0_f64.to_bits());
    assert_eq!(fin.as_refined().as_inner().to_bits(), 42.0_f64.to_bits());
    assert_eq!(
        fin.into_refined().into_inner().to_bits(),
        42.0_f64.to_bits()
    );
    assert_eq!(fin.into_inner().to_bits(), 42.0_f64.to_bits());
    assert_eq!(
        CheckedFinite::try_new(f64::NAN),
        Err(CheckedFiniteError::Nan)
    );
    assert_eq!(
        CheckedFinite::try_new(f64::INFINITY),
        Err(CheckedFiniteError::Infinite),
    );
}

#[test]
fn float_error_display_clone_and_error_trait() {
    assert_eq!(FloatError::IsNan.to_string(), "value is NaN");
    assert_eq!(FloatError::IsInfinite.to_string(), "value is infinite");
    assert_eq!(
        FloatError::OutOfRange { value: 1.5_f64 }.to_string(),
        "value 1.5 out of admissible range",
    );
    assert_eq!(FloatError::IsNan.verified_clone(), FloatError::IsNan);
    let dyn_err: &dyn core::error::Error = &FloatError::IsNan;
    assert!(dyn_err.source().is_none());
}

#[test]
fn schema_rules_match_carrier_bounds_and_not_infinite_is_opaque() {
    let full = Schema::try_float_interval(Some(f64::NEG_INFINITY), Some(f64::INFINITY))
        .expect("[-inf, +inf]");
    assert_eq!(<NotNan as SchemaRule<f64>>::schema(), full);
    assert_eq!(<NotNan as SchemaRule<f32>>::schema(), full);

    assert_eq!(
        <Finite as SchemaRule<f64>>::schema(),
        Schema::try_float_interval(Some(-f64::MAX), Some(f64::MAX)).expect("f64 finite"),
    );
    assert_eq!(
        <Finite as SchemaRule<f32>>::schema(),
        Schema::try_float_interval(Some(-f64::from(f32::MAX)), Some(f64::from(f32::MAX)))
            .expect("f32 finite"),
    );

    assert_eq!(
        <InClosedRange<1, 2, 3, 4> as SchemaRule<f64>>::schema(),
        Schema::try_float_interval(Some(0.5), Some(0.75)).expect("[0.5, 0.75]"),
    );
    assert_eq!(
        <InClosedRange<1, 2, 3, 4> as SchemaRule<f32>>::schema(),
        Schema::try_float_interval(Some(f64::from(0.5_f32)), Some(f64::from(0.75_f32)))
            .expect("[0.5, 0.75]"),
    );

    let finite_desc = crate::admitted_set!(f64, Finite);
    assert!(finite_desc.starts_with("float in "));
    let not_inf_desc = crate::admitted_set!(f64, NotInfinite);
    assert_eq!(not_inf_desc, "opaque (hand-written refine)");
}

#[cfg(feature = "serde")]
#[expect(
    clippy::big_endian_bytes,
    reason = "explicit IEEE-754 big-endian binary codec fixture for bit-exact float round-trips"
)]
mod serde_tests {
    use alloc::string::String;
    use core::cmp::Ordering;
    use core::fmt::{self, Display, Formatter};
    use serde::de::{self, Deserializer, Visitor};
    use serde::ser::{self, Serializer};
    use serde::{Deserialize, Serialize};

    use super::{Finite, InClosedRange, NotInfinite, NotNan};
    use crate::kernel::carrier::Refined;

    #[derive(Debug, PartialEq, Eq)]
    struct BinErr(String);

    impl Display for BinErr {
        fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
            f.write_str(&self.0)
        }
    }

    impl core::error::Error for BinErr {}

    impl ser::Error for BinErr {
        fn custom<T: Display>(msg: T) -> Self {
            Self(alloc::format!("{msg}"))
        }
    }

    impl de::Error for BinErr {
        fn custom<T: Display>(msg: T) -> Self {
            Self(alloc::format!("{msg}"))
        }
    }

    /// Minimal IEEE-754 binary serializer capturing exact little-endian bytes
    /// for `f32` and `f64` (preserving `NaN` payloads and `-0.0` sign bits).
    struct BinaryFloatSer;

    impl Serializer for BinaryFloatSer {
        type Ok = alloc::vec::Vec<u8>;
        type Error = BinErr;
        type SerializeSeq = ser::Impossible<Self::Ok, BinErr>;
        type SerializeTuple = ser::Impossible<Self::Ok, BinErr>;
        type SerializeTupleStruct = ser::Impossible<Self::Ok, BinErr>;
        type SerializeTupleVariant = ser::Impossible<Self::Ok, BinErr>;
        type SerializeMap = ser::Impossible<Self::Ok, BinErr>;
        type SerializeStruct = ser::Impossible<Self::Ok, BinErr>;
        type SerializeStructVariant = ser::Impossible<Self::Ok, BinErr>;

        fn serialize_f32(self, v: f32) -> Result<Self::Ok, BinErr> {
            Ok(v.to_be_bytes().to_vec())
        }

        fn serialize_f64(self, v: f64) -> Result<Self::Ok, BinErr> {
            Ok(v.to_be_bytes().to_vec())
        }

        fn serialize_bool(self, _: bool) -> Result<Self::Ok, BinErr> {
            Err(BinErr(String::from("unsupported")))
        }
        fn serialize_i8(self, _: i8) -> Result<Self::Ok, BinErr> {
            Err(BinErr(String::from("unsupported")))
        }
        fn serialize_i16(self, _: i16) -> Result<Self::Ok, BinErr> {
            Err(BinErr(String::from("unsupported")))
        }
        fn serialize_i32(self, _: i32) -> Result<Self::Ok, BinErr> {
            Err(BinErr(String::from("unsupported")))
        }
        fn serialize_i64(self, _: i64) -> Result<Self::Ok, BinErr> {
            Err(BinErr(String::from("unsupported")))
        }
        fn serialize_u8(self, _: u8) -> Result<Self::Ok, BinErr> {
            Err(BinErr(String::from("unsupported")))
        }
        fn serialize_u16(self, _: u16) -> Result<Self::Ok, BinErr> {
            Err(BinErr(String::from("unsupported")))
        }
        fn serialize_u32(self, _: u32) -> Result<Self::Ok, BinErr> {
            Err(BinErr(String::from("unsupported")))
        }
        fn serialize_u64(self, _: u64) -> Result<Self::Ok, BinErr> {
            Err(BinErr(String::from("unsupported")))
        }
        fn serialize_char(self, _: char) -> Result<Self::Ok, BinErr> {
            Err(BinErr(String::from("unsupported")))
        }
        fn serialize_str(self, _: &str) -> Result<Self::Ok, BinErr> {
            Err(BinErr(String::from("unsupported")))
        }
        fn serialize_bytes(self, _: &[u8]) -> Result<Self::Ok, BinErr> {
            Err(BinErr(String::from("unsupported")))
        }
        fn serialize_none(self) -> Result<Self::Ok, BinErr> {
            Err(BinErr(String::from("unsupported")))
        }
        fn serialize_some<T: ?Sized + Serialize>(self, _: &T) -> Result<Self::Ok, BinErr> {
            Err(BinErr(String::from("unsupported")))
        }
        fn serialize_unit(self) -> Result<Self::Ok, BinErr> {
            Err(BinErr(String::from("unsupported")))
        }
        fn serialize_unit_struct(self, _: &'static str) -> Result<Self::Ok, BinErr> {
            Err(BinErr(String::from("unsupported")))
        }
        fn serialize_unit_variant(
            self,
            _: &'static str,
            _: u32,
            _: &'static str,
        ) -> Result<Self::Ok, BinErr> {
            Err(BinErr(String::from("unsupported")))
        }
        fn serialize_newtype_struct<T: ?Sized + Serialize>(
            self,
            _: &'static str,
            _: &T,
        ) -> Result<Self::Ok, BinErr> {
            Err(BinErr(String::from("unsupported")))
        }
        fn serialize_newtype_variant<T: ?Sized + Serialize>(
            self,
            _: &'static str,
            _: u32,
            _: &'static str,
            _: &T,
        ) -> Result<Self::Ok, BinErr> {
            Err(BinErr(String::from("unsupported")))
        }
        fn serialize_seq(self, _: Option<usize>) -> Result<Self::SerializeSeq, BinErr> {
            Err(BinErr(String::from("unsupported")))
        }
        fn serialize_tuple(self, _: usize) -> Result<Self::SerializeTuple, BinErr> {
            Err(BinErr(String::from("unsupported")))
        }
        fn serialize_tuple_struct(
            self,
            _: &'static str,
            _: usize,
        ) -> Result<Self::SerializeTupleStruct, BinErr> {
            Err(BinErr(String::from("unsupported")))
        }
        fn serialize_tuple_variant(
            self,
            _: &'static str,
            _: u32,
            _: &'static str,
            _: usize,
        ) -> Result<Self::SerializeTupleVariant, BinErr> {
            Err(BinErr(String::from("unsupported")))
        }
        fn serialize_map(self, _: Option<usize>) -> Result<Self::SerializeMap, BinErr> {
            Err(BinErr(String::from("unsupported")))
        }
        fn serialize_struct(
            self,
            _: &'static str,
            _: usize,
        ) -> Result<Self::SerializeStruct, BinErr> {
            Err(BinErr(String::from("unsupported")))
        }
        fn serialize_struct_variant(
            self,
            _: &'static str,
            _: u32,
            _: &'static str,
            _: usize,
        ) -> Result<Self::SerializeStructVariant, BinErr> {
            Err(BinErr(String::from("unsupported")))
        }
    }

    struct BinaryFloatDe<'bytes>(&'bytes [u8]);

    impl<'de> Deserializer<'de> for BinaryFloatDe<'de> {
        type Error = BinErr;

        fn deserialize_f32<V: Visitor<'de>>(self, visitor: V) -> Result<V::Value, BinErr> {
            let bytes: [u8; 4] = self
                .0
                .try_into()
                .map_err(|_| BinErr(String::from("expected 4 bytes for f32")))?;
            visitor.visit_f32(f32::from_be_bytes(bytes))
        }

        fn deserialize_f64<V: Visitor<'de>>(self, visitor: V) -> Result<V::Value, BinErr> {
            let bytes: [u8; 8] = self
                .0
                .try_into()
                .map_err(|_| BinErr(String::from("expected 8 bytes for f64")))?;
            visitor.visit_f64(f64::from_be_bytes(bytes))
        }

        fn deserialize_any<V: Visitor<'de>>(self, _: V) -> Result<V::Value, BinErr> {
            Err(BinErr(String::from("unsupported")))
        }

        serde::forward_to_deserialize_any! {
            bool i8 i16 i32 i64 i128 u8 u16 u32 u64 u128 char str string
            bytes byte_buf option unit unit_struct newtype_struct seq tuple
            tuple_struct map struct enum identifier ignored_any
        }
    }

    #[test]
    fn finite_json_round_trip_recovers_precision_sensitive_f64_bits() {
        // Precision-sensitive IEEE-754 f64 fixtures including values that
        // require `serde_json/float_roundtrip` for exact bit recovery (`1e23`,
        // smallest positive subnormal `5e-324`, `f64::MIN_POSITIVE`, `f64::MAX`,
        // `1.0 / 49.0`, `1.0 + f64::EPSILON`, `-0.0`).
        let fixtures = [
            0.0_f64,
            -0.0_f64,
            f64::from_bits(1),
            -f64::from_bits(1),
            f64::MIN_POSITIVE,
            -f64::MIN_POSITIVE,
            2.225_073_858_507_201_4e-308_f64,
            0.1_f64,
            1.0_f64 / 49.0_f64,
            1.0_f64 + f64::EPSILON,
            1e23_f64,
            -1e23_f64,
            1.797_693_134_862_315_5e308_f64,
            f64::MAX,
            -f64::MAX,
        ];
        for sample in fixtures {
            let refined = Refined::<f64, Finite>::try_new(sample).expect("fixture is finite");
            let json = serde_json::to_string(&refined).expect("serialize finite f64");
            let decoded: Refined<f64, Finite> =
                serde_json::from_str(&json).expect("deserialize finite f64");
            assert_eq!(
                decoded.as_inner().to_bits(),
                sample.to_bits(),
                "bit mismatch for fixture {sample:?} via JSON `{json}`",
            );
        }

        // Non-finite JSON (`null`) is rejected by Finite, NotNan, NotInfinite, and InClosedRange.
        let _err = serde_json::from_str::<Refined<f64, Finite>>("null").expect_err("null");
        let _err = serde_json::from_str::<Refined<f64, NotNan>>("null").expect_err("null");
        let _err = serde_json::from_str::<Refined<f64, NotInfinite>>("null").expect_err("null");
        let _err = serde_json::from_str::<Refined<f64, InClosedRange<0, 1, 1, 1>>>("null")
            .expect_err("null");
    }

    #[test]
    fn not_infinite_binary_round_trip_preserves_nan_and_total_order_bits() {
        let f64_samples = [
            f64::from_bits(0x7ff8_0000_0000_0000), // canonical qNaN
            f64::from_bits(0x7ff8_0000_0000_0042), // payloaded qNaN
            f64::from_bits(0xfff8_0000_0000_0001), // negative qNaN
            -0.0_f64,
            0.0_f64,
            f64::from_bits(1),
            -42.75_f64,
            f64::MAX,
        ];
        for sample in f64_samples {
            let refined = Refined::<f64, NotInfinite>::try_new(sample).expect("not infinite");
            let bytes = refined.serialize(BinaryFloatSer).expect("encode f64 bytes");
            let decoded = Refined::<f64, NotInfinite>::deserialize(BinaryFloatDe(&bytes))
                .expect("decode f64 bytes");
            assert_eq!(decoded.as_inner().to_bits(), sample.to_bits());
            assert_eq!(decoded.as_inner().total_cmp(&sample), Ordering::Equal);
        }

        for inf in [f64::INFINITY, f64::NEG_INFINITY] {
            let bytes = inf.to_be_bytes();
            let err = Refined::<f64, NotInfinite>::deserialize(BinaryFloatDe(&bytes))
                .expect_err("infinity rejected");
            assert!(err.0.contains("value is infinite"));
        }

        let f32_samples = [f32::NAN, -0.0_f32, 0.0_f32, 1.25_f32, f32::MAX];
        for sample in f32_samples {
            let refined = Refined::<f32, NotInfinite>::try_new(sample).expect("not infinite");
            let bytes = refined.serialize(BinaryFloatSer).expect("encode f32 bytes");
            let decoded = Refined::<f32, NotInfinite>::deserialize(BinaryFloatDe(&bytes))
                .expect("decode f32 bytes");
            assert_eq!(decoded.as_inner().to_bits(), sample.to_bits());
            assert_eq!(decoded.as_inner().total_cmp(&sample), Ordering::Equal);
        }
        let inf32 = f32::INFINITY.to_be_bytes();
        let err32 = Refined::<f32, NotInfinite>::deserialize(BinaryFloatDe(&inf32))
            .expect_err("f32 infinity rejected");
        assert!(err32.0.contains("value is infinite"));
    }

    #[test]
    fn not_nan_and_in_closed_range_serde_admit_and_reject() {
        type Unit = InClosedRange<0, 1, 1, 1>;

        for sample in [f64::NEG_INFINITY, -0.0_f64, 1.25_f64, f64::INFINITY] {
            let refined = Refined::<f64, NotNan>::try_new(sample).expect("non-NaN");
            let bytes = refined.serialize(BinaryFloatSer).expect("encode");
            let decoded =
                Refined::<f64, NotNan>::deserialize(BinaryFloatDe(&bytes)).expect("decode");
            assert_eq!(decoded.as_inner().to_bits(), sample.to_bits());
        }
        let nan_bytes = f64::NAN.to_be_bytes();
        let err = Refined::<f64, NotNan>::deserialize(BinaryFloatDe(&nan_bytes))
            .expect_err("NaN rejected");
        assert!(err.0.contains("value is NaN"));

        let inf32 = Refined::<f32, NotNan>::try_new(f32::INFINITY).expect("non-NaN f32");
        let bytes32 = inf32.serialize(BinaryFloatSer).expect("encode f32");
        let dec32 = Refined::<f32, NotNan>::deserialize(BinaryFloatDe(&bytes32)).expect("decode");
        assert_eq!(dec32.as_inner().to_bits(), f32::INFINITY.to_bits());
        let err32 = Refined::<f32, NotNan>::deserialize(BinaryFloatDe(&f32::NAN.to_be_bytes()))
            .expect_err("f32 NaN rejected");
        assert!(err32.0.contains("value is NaN"));

        let ok: Refined<f64, Unit> = serde_json::from_str("0.5").expect("0.5 in [0, 1]");
        assert_eq!(ok.as_inner().to_bits(), 0.5_f64.to_bits());
        assert_eq!(serde_json::to_string(&ok).expect("ser"), "0.5");
        let _err = serde_json::from_str::<Refined<f64, Unit>>("1.5").expect_err("out of range");
        let _err =
            Refined::<f64, Unit>::deserialize(BinaryFloatDe(&nan_bytes)).expect_err("NaN rejected");

        let ok32: Refined<f32, Unit> = serde_json::from_str("0.25").expect("0.25 in [0, 1]");
        assert_eq!(ok32.as_inner().to_bits(), 0.25_f32.to_bits());
        let _err = serde_json::from_str::<Refined<f32, Unit>>("-0.25").expect_err("out of range");

        let fin32: Refined<f32, Finite> = serde_json::from_str("3.5").expect("finite f32");
        assert_eq!(fin32.as_inner().to_bits(), 3.5_f32.to_bits());
        let err_fin32 =
            Refined::<f32, Finite>::deserialize(BinaryFloatDe(&f32::INFINITY.to_be_bytes()))
                .expect_err("f32 inf rejected");
        assert!(err_fin32.0.contains("value is infinite"));
    }
}

#[cfg(feature = "proptest")]
mod proptest_tests {
    use core::cmp::Ordering;
    use proptest::strategy::{Strategy as _, ValueTree as _};
    use proptest::test_runner::TestRunner;

    use super::super::ArbitraryFloat;
    use super::super::proptest_impls::strategy_from_float_schema;
    use super::{Finite, Float, InClosedRange, NotInfinite, NotNan};
    use crate::algebra::schema::{IntScalarKind, Schema, SchemaRule};
    use crate::algebra::size_profile::SizeProfile;
    use crate::boundary::proptest::ArbitraryRule;
    use crate::boundary::testing::{
        SchemaProbe, assert_schema_boundary_matrix, prop_rule_schema_cross_check,
    };
    use crate::composition::And;
    use crate::kernel::carrier::Refined;
    use crate::primitive::float_bits::NonNanCanonicalF64;

    #[expect(
        clippy::trivially_copy_pass_by_ref,
        reason = "matches testing::assert_schema_boundary_matrix fn(&T) signature"
    )]
    fn embed_f64(value: &f64) -> SchemaProbe {
        SchemaProbe::Float(NonNanCanonicalF64::try_new(*value).expect("probe is non-NaN"))
    }

    #[expect(
        clippy::unneeded_field_pattern,
        reason = "explicit field wildcards satisfy clippy::rest_pattern_accessible_field"
    )]
    fn extract_f64(probe: &SchemaProbe) -> Option<f64> {
        match probe {
            SchemaProbe::Float(v) => Some(v.as_f64()),
            SchemaProbe::Int { kind: _, value: _ }
            | SchemaProbe::Decimal {
                mantissa: _,
                scale: _,
            }
            | SchemaProbe::Str(_)
            | SchemaProbe::Collection(_) => None,
        }
    }

    #[expect(
        clippy::trivially_copy_pass_by_ref,
        reason = "matches testing::assert_schema_boundary_matrix fn(&T) signature"
    )]
    fn embed_f32(value: &f32) -> SchemaProbe {
        SchemaProbe::Float(
            NonNanCanonicalF64::try_new(f64::from(*value)).expect("probe is non-NaN"),
        )
    }

    #[expect(
        clippy::unneeded_field_pattern,
        reason = "explicit field wildcards satisfy clippy::rest_pattern_accessible_field"
    )]
    fn extract_f32(probe: &SchemaProbe) -> Option<f32> {
        match probe {
            SchemaProbe::Float(v) => f32::try_narrow_f64(v.as_f64()),
            SchemaProbe::Int { kind: _, value: _ }
            | SchemaProbe::Decimal {
                mantissa: _,
                scale: _,
            }
            | SchemaProbe::Str(_)
            | SchemaProbe::Collection(_) => None,
        }
    }

    #[test]
    fn arbitrary_float_strategies_emit_non_trivial_classes_for_f64_and_f32() {
        let mut runner = TestRunner::deterministic();

        let any64 = f64::arbitrary_any();
        let any32 = f32::arbitrary_any();
        let v64 = any64.new_tree(&mut runner).expect("tree").current();
        let v32 = any32.new_tree(&mut runner).expect("tree").current();
        assert!(v64.is_finite() || v64.is_infinite() || v64.is_nan());
        assert!(v32.is_finite() || v32.is_infinite() || v32.is_nan());

        // Confirm `arbitrary_finite` produces non-zero normal values (regression
        // against `POSITIVE | NEGATIVE | ZERO` omitting `NORMAL | SUBNORMAL`).
        let fin64 = f64::arbitrary_finite();
        let mut saw_nonzero_f64 = false;
        for _ in 0..64 {
            let v = fin64.new_tree(&mut runner).expect("tree").current();
            assert!(v.is_finite());
            if v != 0.0_f64 {
                saw_nonzero_f64 = true;
            }
        }
        assert!(
            saw_nonzero_f64,
            "arbitrary_finite::<f64> must emit non-zero values"
        );

        let fin32 = f32::arbitrary_finite();
        let mut saw_nonzero_f32 = false;
        for _ in 0..64 {
            let v = fin32.new_tree(&mut runner).expect("tree").current();
            assert!(v.is_finite());
            if v != 0.0_f32 {
                saw_nonzero_f32 = true;
            }
        }
        assert!(
            saw_nonzero_f32,
            "arbitrary_finite::<f32> must emit non-zero values"
        );

        // Singleton range (positive and negative) for both f32 and f64.
        let s32 = f32::arbitrary_in_closed_range(1.0_f32, 1.0_f32);
        assert_eq!(
            s32.new_tree(&mut runner).expect("tree").current().to_bits(),
            1.0_f32.to_bits(),
        );
        let s64 = f64::arbitrary_in_closed_range(-1.0_f64, -1.0_f64);
        assert_eq!(
            s64.new_tree(&mut runner).expect("tree").current().to_bits(),
            (-1.0_f64).to_bits(),
        );

        // Non-singleton range reaches both endpoints and interior values for BOTH f64 and f32.
        let r64 = f64::arbitrary_in_closed_range(-1.0_f64, 1.0_f64);
        let mut saw_lo = false;
        let mut saw_hi = false;
        let mut saw_mid = false;
        for _ in 0..256 {
            let v = r64.new_tree(&mut runner).expect("tree").current();
            assert!((-1.0_f64..=1.0_f64).contains(&v));
            if v.total_cmp(&-1.0_f64) == Ordering::Equal {
                saw_lo = true;
            } else if v.total_cmp(&1.0_f64) == Ordering::Equal {
                saw_hi = true;
            } else {
                saw_mid = true;
            }
        }
        assert!(saw_lo && saw_hi && saw_mid);
    }

    #[test]
    fn arbitrary_f32_closed_range_and_narrowing_reach_endpoints_and_interior() {
        let mut runner = TestRunner::deterministic();
        let r32 = f32::arbitrary_in_closed_range(-1.0_f32, 1.0_f32);
        let mut saw_lo32 = false;
        let mut saw_hi32 = false;
        let mut saw_mid32 = false;
        for _ in 0..256 {
            let v = r32.new_tree(&mut runner).expect("tree").current();
            assert!((-1.0_f32..=1.0_f32).contains(&v));
            if v.total_cmp(&-1.0_f32) == Ordering::Equal {
                saw_lo32 = true;
            } else if v.total_cmp(&1.0_f32) == Ordering::Equal {
                saw_hi32 = true;
            } else {
                saw_mid32 = true;
            }
        }
        assert!(saw_lo32 && saw_hi32 && saw_mid32);

        // `try_narrow_f64` preserves exact values and rejects non-f32 precision.
        assert_eq!(f64::try_narrow_f64(0.1_f64), Some(0.1_f64));
        assert_eq!(f32::try_narrow_f64(0.5_f64), Some(0.5_f32));
        assert_eq!(f32::try_narrow_f64(0.1_f64), None);
    }

    #[test]
    fn schema_fused_float_conjunctions_and_fallbacks() {
        type Overlap = And<InClosedRange<0, 1, 2, 1>, InClosedRange<1, 1, 3, 1>>;

        let mut runner = TestRunner::deterministic();

        // Overlapping float conjunction fuses constructively into [1.0, 2.0].
        let strat64 = <Overlap as ArbitraryRule<f64>>::arbitrary_strategy();
        for _ in 0..64 {
            let v = strat64.new_tree(&mut runner).expect("tree").current();
            assert!((1.0_f64..=2.0_f64).contains(&v));
        }
        let strat32 = <Overlap as ArbitraryRule<f32>>::arbitrary_strategy();
        for _ in 0..64 {
            let v = strat32.new_tree(&mut runner).expect("tree").current();
            assert!((1.0_f32..=2.0_f32).contains(&v));
        }

        // `And<NotNan, NotNan>` hits the `[-inf, +inf]` fused branch.
        let nn_strat = <And<NotNan, NotNan> as ArbitraryRule<f64>>::arbitrary_strategy();
        for _ in 0..32 {
            let v = nn_strat.new_tree(&mut runner).expect("tree").current();
            assert!(!v.is_nan());
        }

        // `And<NotNan, Finite>` hits the `[-FINITE_MAX, +FINITE_MAX]` fused branch.
        let fin_strat = <And<NotNan, Finite> as ArbitraryRule<f64>>::arbitrary_strategy();
        for _ in 0..32 {
            let v = fin_strat.new_tree(&mut runner).expect("tree").current();
            assert!(v.is_finite());
        }

        // Non-float, half-infinite, overflowing-span, and non-f32-representable schemas return None.
        let int_schema =
            Schema::try_interval(IntScalarKind::Integer, Some(0), Some(1)).expect("int schema");
        assert!(strategy_from_float_schema::<f64>(&int_schema).is_none());

        let half_inf = Schema::try_float_interval(None, Some(1.0_f64)).expect("half-infinite");
        assert!(strategy_from_float_schema::<f64>(&half_inf).is_none());
        let half_pos_inf = Schema::try_float_interval(Some(1.0_f64), None).expect("half-pos-inf");
        assert!(strategy_from_float_schema::<f64>(&half_pos_inf).is_none());

        let huge_span = Schema::try_float_interval(Some(-1e308_f64), Some(1e308_f64))
            .expect("wide finite span");
        assert!(strategy_from_float_schema::<f64>(&huge_span).is_none());

        let precise = Schema::try_float_interval(Some(0.1_f64), Some(0.2_f64)).expect("0.1..=0.2");
        assert!(strategy_from_float_schema::<f32>(&precise).is_none());

        let exact_lo_bad_hi =
            Schema::try_float_interval(Some(0.5_f64), Some(0.6_f64)).expect("0.5..=0.6");
        assert!(strategy_from_float_schema::<f32>(&exact_lo_bad_hi).is_none());

        // Wide `f32` span (`hi - lo` overflows `f32` even though finite in `f64`) returns `None`.
        let huge_f32_span =
            Schema::try_float_interval(Some(f64::from(-2.0e38_f32)), Some(f64::from(2.0e38_f32)))
                .expect("wide f32 span");
        assert!(strategy_from_float_schema::<f32>(&huge_f32_span).is_none());

        let neg_inf_only =
            Schema::try_float_interval(Some(f64::NEG_INFINITY), Some(f64::NEG_INFINITY))
                .expect("[-inf, -inf]");
        assert!(strategy_from_float_schema::<f64>(&neg_inf_only).is_none());
        let pos_inf_only = Schema::try_float_interval(Some(f64::INFINITY), Some(f64::INFINITY))
            .expect("[+inf, +inf]");
        assert!(strategy_from_float_schema::<f64>(&pos_inf_only).is_none());
    }

    #[test]
    fn schema_hints_and_half_max_float_intervals_fuse_accurately() {
        let mut runner = TestRunner::deterministic();

        // `lo == -FINITE_MAX` with `hi != FINITE_MAX` (and vice versa) must NOT
        // collapse to `arbitrary_finite` (covers both branches of the `&&` check).
        let neg_max_to_zero =
            Schema::try_float_interval(Some(-f64::MAX), Some(0.0_f64)).expect("[-MAX, 0]");
        let neg_max_strat =
            strategy_from_float_schema::<f64>(&neg_max_to_zero).expect("finite sub-interval");
        for _ in 0..16 {
            let v = neg_max_strat.new_tree(&mut runner).expect("tree").current();
            assert!((-f64::MAX..=0.0_f64).contains(&v));
        }

        let zero_to_max =
            Schema::try_float_interval(Some(0.0_f64), Some(f64::MAX)).expect("[0, MAX]");
        let zero_max_strat =
            strategy_from_float_schema::<f64>(&zero_to_max).expect("finite sub-interval");
        for _ in 0..16 {
            let v = zero_max_strat
                .new_tree(&mut runner)
                .expect("tree")
                .current();
            assert!((0.0_f64..=f64::MAX).contains(&v));
        }

        // Direct `schema_hint` checks on all four float rules.
        assert_eq!(
            <NotNan as ArbitraryRule<f64>>::schema_hint(),
            Some(<NotNan as SchemaRule<f64>>::schema()),
        );
        assert_eq!(
            <Finite as ArbitraryRule<f64>>::schema_hint(),
            Some(<Finite as SchemaRule<f64>>::schema()),
        );
        assert_eq!(
            <InClosedRange<0, 1, 1, 1> as ArbitraryRule<f64>>::schema_hint(),
            Some(<InClosedRange<0, 1, 1, 1> as SchemaRule<f64>>::schema()),
        );
        assert_eq!(<NotInfinite as ArbitraryRule<f64>>::schema_hint(), None);

        // Canonical `[-FINITE_MAX, +FINITE_MAX]` fuses directly to `arbitrary_finite`.
        let finite_schema_f64 = <Finite as SchemaRule<f64>>::schema();
        let finite_fused_f64 = strategy_from_float_schema::<f64>(&finite_schema_f64)
            .expect("canonical [-f64::MAX, +f64::MAX] fuses to arbitrary_finite");
        let mut saw_neg = false;
        let mut saw_pos = false;
        for _ in 0..64 {
            let v = finite_fused_f64
                .new_tree(&mut runner)
                .expect("tree")
                .current();
            assert!(v.is_finite());
            saw_neg |= v < 0.0_f64;
            saw_pos |= v > 0.0_f64;
        }
        assert!(saw_neg && saw_pos);

        let finite_schema_f32 = <Finite as SchemaRule<f32>>::schema();
        assert!(strategy_from_float_schema::<f32>(&finite_schema_f32).is_some());

        let unit = Schema::try_float_interval(Some(0.0_f64), Some(1.0_f64)).expect("[0, 1]");

        // Direct `f32` finite sub-interval fast-path check (`F-05` #4):
        // verifies `f32::strategy_from_finite_bounds` returns `Some` and hits
        // endpoints plus strictly interior values rather than degrading to `None`.
        let f32_unit = strategy_from_float_schema::<f32>(&unit)
            .expect("exact f32 finite sub-interval [0.0, 1.0] hits fast path");
        let mut saw_f32_lo = false;
        let mut saw_f32_hi = false;
        let mut saw_f32_mid = false;
        for _ in 0..256 {
            let v = f32_unit.new_tree(&mut runner).expect("tree").current();
            assert!((0.0_f32..=1.0_f32).contains(&v));
            if v.total_cmp(&0.0_f32) == Ordering::Equal {
                saw_f32_lo = true;
            } else if v.total_cmp(&1.0_f32) == Ordering::Equal {
                saw_f32_hi = true;
            } else {
                saw_f32_mid = true;
            }
        }
        assert!(saw_f32_lo && saw_f32_hi && saw_f32_mid);
        assert!(
            <NotNan as ArbitraryRule<f64>>::strategy_from_fused_schema(
                &unit,
                SizeProfile::FULL_BOUNDARY
            )
            .is_some()
        );
        assert!(
            <Finite as ArbitraryRule<f64>>::strategy_from_fused_schema(
                &unit,
                SizeProfile::FULL_BOUNDARY
            )
            .is_some()
        );
        assert!(
            <InClosedRange<0, 1, 1, 1> as ArbitraryRule<f64>>::strategy_from_fused_schema(
                &unit,
                SizeProfile::FULL_BOUNDARY
            )
            .is_some()
        );
    }

    #[test]
    #[should_panic(expected = "uninhabited And conjunction")]
    fn disjoint_float_conjunction_panics_loudly() {
        type Disjoint = And<InClosedRange<0, 1, 1, 1>, InClosedRange<2, 1, 3, 1>>;
        drop(<Disjoint as ArbitraryRule<f64>>::arbitrary_strategy());
    }

    #[test]
    fn boundary_matrices_and_schema_cross_checks_for_f64_and_f32() {
        assert_schema_boundary_matrix::<f64, NotNan, _, _>(embed_f64, extract_f64);
        assert_schema_boundary_matrix::<f64, Finite, _, _>(embed_f64, extract_f64);
        assert_schema_boundary_matrix::<f64, InClosedRange<-1, 2, 3, 4>, _, _>(
            embed_f64,
            extract_f64,
        );
        assert_schema_boundary_matrix::<f32, NotNan, _, _>(embed_f32, extract_f32);
        assert_schema_boundary_matrix::<f32, Finite, _, _>(embed_f32, extract_f32);
        assert_schema_boundary_matrix::<f32, InClosedRange<0, 1, 1, 1>, _, _>(
            embed_f32,
            extract_f32,
        );

        prop_rule_schema_cross_check::<f64, NotNan, _, _>(f64::arbitrary_not_nan(), embed_f64);
        prop_rule_schema_cross_check::<f64, Finite, _, _>(f64::arbitrary_not_nan(), embed_f64);
        prop_rule_schema_cross_check::<f64, InClosedRange<0, 1, 1, 1>, _, _>(
            f64::arbitrary_not_nan(),
            embed_f64,
        );
        prop_rule_schema_cross_check::<f32, NotNan, _, _>(f32::arbitrary_not_nan(), embed_f32);
        prop_rule_schema_cross_check::<f32, Finite, _, _>(f32::arbitrary_not_nan(), embed_f32);
        prop_rule_schema_cross_check::<f32, InClosedRange<0, 1, 1, 1>, _, _>(
            f32::arbitrary_not_nan(),
            embed_f32,
        );
    }

    proptest::proptest! {
        #[test]
        fn arbitrary_refined_not_nan_f64(r in proptest::arbitrary::any::<Refined<f64, NotNan>>()) {
            proptest::prop_assert!(!r.as_inner().is_nan());
        }

        #[test]
        fn arbitrary_refined_not_infinite_f64(
            r in proptest::arbitrary::any::<Refined<f64, NotInfinite>>()
        ) {
            proptest::prop_assert!(!r.as_inner().is_infinite());
        }

        #[test]
        fn arbitrary_refined_finite_f64(r in proptest::arbitrary::any::<Refined<f64, Finite>>()) {
            proptest::prop_assert!(r.as_inner().is_finite());
        }

        #[test]
        fn arbitrary_refined_in_closed_range_f64(
            r in proptest::arbitrary::any::<Refined<f64, InClosedRange<0, 1, 1, 1>>>()
        ) {
            let v = *r.as_inner();
            proptest::prop_assert!(!v.is_nan());
            proptest::prop_assert!((0.0_f64..=1.0_f64).contains(&v));
        }

        #[test]
        fn arbitrary_refined_not_nan_f32(r in proptest::arbitrary::any::<Refined<f32, NotNan>>()) {
            proptest::prop_assert!(!r.as_inner().is_nan());
        }

        #[test]
        fn arbitrary_refined_not_infinite_f32(
            r in proptest::arbitrary::any::<Refined<f32, NotInfinite>>()
        ) {
            proptest::prop_assert!(!r.as_inner().is_infinite());
        }

        #[test]
        fn arbitrary_refined_finite_f32(r in proptest::arbitrary::any::<Refined<f32, Finite>>()) {
            proptest::prop_assert!(r.as_inner().is_finite());
        }

        #[test]
        fn arbitrary_refined_in_closed_range_f32(
            r in proptest::arbitrary::any::<Refined<f32, InClosedRange<0, 1, 1, 1>>>()
        ) {
            let v = *r.as_inner();
            proptest::prop_assert!(!v.is_nan());
            proptest::prop_assert!((0.0_f32..=1.0_f32).contains(&v));
        }

        #[test]
        fn arbitrary_refined_double_rounding_witness_ranges(
            r32 in proptest::arbitrary::any::<
                Refined<f32, InClosedRange<0x0100_0003, 0x0100_0001, 0x0100_0005, 0x0100_0002>>,
            >(),
            r64 in proptest::arbitrary::any::<
                Refined<
                    f64,
                    InClosedRange<
                        0x0020_0000_0000_0003,
                        0x0020_0000_0000_0001,
                        0x0020_0000_0000_0005,
                        0x0020_0000_0000_0002,
                    >,
                >,
            >(),
        ) {
            proptest::prop_assert_eq!(r32.as_inner().to_bits(), 0x3f80_0001_u32);
            proptest::prop_assert_eq!(r64.as_inner().to_bits(), 0x3ff0_0000_0000_0001_u64);
        }

        #[test]
        fn from_ratio_is_monotone_and_finite_for_all_i64_rationals(
            n1 in proptest::arbitrary::any::<i64>(),
            d1 in 1_i64..=i64::MAX,
            n2 in proptest::arbitrary::any::<i64>(),
            d2 in 1_i64..=i64::MAX,
        ) {
            #[expect(
                clippy::arithmetic_side_effects,
                reason = "|i64::MIN| * i64::MAX < i128::MAX cannot overflow"
            )]
            let (lhs, rhs) = (
                i128::from(n1) * i128::from(d2),
                i128::from(n2) * i128::from(d1),
            );
            let ((lo_n, lo_d), (hi_n, hi_d)) = if lhs <= rhs {
                ((n1, d1), (n2, d2))
            } else {
                ((n2, d2), (n1, d1))
            };
            let lo64 = <f64 as Float>::from_ratio(lo_n, lo_d);
            let hi64 = <f64 as Float>::from_ratio(hi_n, hi_d);
            proptest::prop_assert!(lo64.is_finite() && hi64.is_finite());
            proptest::prop_assert_ne!(lo64.total_cmp(&hi64), Ordering::Greater);

            let lo32 = <f32 as Float>::from_ratio(lo_n, lo_d);
            let hi32 = <f32 as Float>::from_ratio(hi_n, hi_d);
            proptest::prop_assert!(lo32.is_finite() && hi32.is_finite());
            proptest::prop_assert_ne!(lo32.total_cmp(&hi32), Ordering::Greater);
        }
    }
}
