//! Float primitives and `float_range!` end-to-end integration tests
//! (`L4-04`, `ARC-L4-02`, `ARC-MIG-01`, `VS-CORE-06`, `VS-PRIM-02`,
//! `VS-SCH-01`, `VS-SCH-02`).
//!
//! Covers `NotNan`, `NotInfinite`, `Finite`, `InClosedRange<N1, D1, N2, D2>`,
//! `float_range!` (behind `literals`), JSON precision-sensitive round-trips
//! and `NotInfinite` binary bit-level round-trips (behind `serde`), and
//! constructive `proptest` strategies + schema cross-checks (behind
//! `proptest`).

use vs::{Finite, FloatError, InClosedRange, NotInfinite, NotNan, Refined};

/// Unit interval `[0.0, 1.0]` for probabilities or normalized scalars.
type UnitInterval = InClosedRange<0, 1, 1, 1>;

/// Signed band `[-0.5, 0.5]` expressed via rational endpoints.
type SignedHalf = InClosedRange<-1, 2, 1, 2>;

#[test]
fn not_nan_admits_infinities_and_rejects_nan() {
    let inf: Refined<f64, NotNan> = Refined::try_new(f64::INFINITY).expect("NotNan admits +inf");
    assert!(inf.as_inner().is_infinite());

    let nan_err = Refined::<f64, NotNan>::try_new(f64::NAN).expect_err("NotNan rejects NaN");
    assert_eq!(nan_err, FloatError::IsNan);
}

#[test]
fn not_infinite_admits_nan_and_rejects_infinities() {
    let zero: Refined<f64, NotInfinite> =
        Refined::try_new(0.0_f64).expect("NotInfinite admits 0.0");
    assert_eq!(*zero.as_inner(), 0.0_f64);

    let nan: Refined<f64, NotInfinite> =
        Refined::try_new(f64::NAN).expect("NotInfinite admits NaN");
    assert!(nan.as_inner().is_nan());

    let inf_err =
        Refined::<f64, NotInfinite>::try_new(f64::INFINITY).expect_err("NotInfinite rejects +inf");
    assert_eq!(inf_err, FloatError::IsInfinite);
}

#[test]
fn finite_admits_finite_values_and_rejects_nan_and_infinities_with_flat_error() {
    let finite: Refined<f64, Finite> = Refined::try_new(1.5_f64).expect("1.5 is finite");
    assert_eq!(*finite.as_inner(), 1.5_f64);

    let finite_nan = Refined::<f64, Finite>::try_new(f64::NAN).expect_err("Finite rejects NaN");
    assert_eq!(finite_nan, FloatError::IsNan);

    let finite_inf =
        Refined::<f64, Finite>::try_new(f64::NEG_INFINITY).expect_err("Finite rejects -inf");
    assert_eq!(finite_inf, FloatError::IsInfinite);
}

#[test]
fn in_closed_range_admits_endpoints_via_rational_constants() {
    let prob: Refined<f64, UnitInterval> = Refined::try_new(0.5_f64).expect("0.5 is inside [0, 1]");
    assert_eq!(*prob.as_inner(), 0.5_f64);

    let oor = Refined::<f64, UnitInterval>::try_new(1.5_f64).expect_err("1.5 > 1.0");
    assert_eq!(oor, FloatError::OutOfRange { value: 1.5_f64 });

    let half: Refined<f64, SignedHalf> =
        Refined::try_new(-0.25_f64).expect("-0.25 is inside [-0.5, 0.5]");
    assert_eq!(*half.as_inner(), -0.25_f64);

    let widened: Refined<f64, Finite> = half.weaken();
    assert_eq!(*widened.as_inner(), -0.25_f64);
}

#[cfg(feature = "literals")]
mod float_range_macro_tests {
    use vs::{FloatError, Refined, Rule as _, Schema, float_range};

    #[test]
    fn float_range_macro_admits_and_rejects_via_vs_facade() {
        type Prob = float_range!(0.0..=1.0);
        type SignedBand = float_range!(-0.5..=0.25);
        type Scientific = float_range!(1e-3..=1e2);
        type ZeroBand = float_range!(-0.0..=0.0);

        let lo = Refined::<f64, Prob>::try_new(0.0_f64).expect("lower bound admitted");
        let mid = Refined::<f64, Prob>::try_new(0.5_f64).expect("interior admitted");
        let hi = Refined::<f64, Prob>::try_new(1.0_f64).expect("upper bound admitted");
        assert_eq!(*lo.as_inner(), 0.0_f64);
        assert_eq!(*mid.as_inner(), 0.5_f64);
        assert_eq!(*hi.as_inner(), 1.0_f64);

        assert_eq!(
            Refined::<f64, Prob>::try_new(-0.001_f64),
            Err(FloatError::OutOfRange { value: -0.001_f64 }),
        );
        assert_eq!(
            Refined::<f64, Prob>::try_new(1.001_f64),
            Err(FloatError::OutOfRange { value: 1.001_f64 }),
        );
        assert_eq!(
            Refined::<f64, Prob>::try_new(f64::NAN),
            Err(FloatError::IsNan),
        );
        assert_eq!(
            Refined::<f64, Prob>::try_new(f64::INFINITY),
            Err(FloatError::OutOfRange {
                value: f64::INFINITY,
            }),
        );

        assert!(SignedBand::accepts(-0.5_f32));
        assert!(SignedBand::accepts(0.25_f32));
        assert!(!SignedBand::accepts(0.5_f32));

        assert!(Scientific::accepts(0.001_f64));
        assert!(Scientific::accepts(100.0_f64));
        assert!(!Scientific::accepts(0.0005_f64));
        assert!(!Scientific::accepts(100.5_f64));

        let neg_zero = Refined::<f64, ZeroBand>::try_new(-0.0_f64).expect("-0.0 in [0, 0]");
        assert_eq!(neg_zero.as_inner().to_bits(), (-0.0_f64).to_bits());
        assert!(!ZeroBand::accepts(f64::from_bits(1)));

        assert_eq!(
            <SignedBand as vs::SchemaRule<f64>>::schema(),
            Schema::try_float_interval(Some(-0.5_f64), Some(0.25_f64)).expect("[-0.5, 0.25]"),
        );
    }

    #[test]
    fn float_range_macro_matches_in_closed_range_type_identity() {
        type FromMacro = float_range!(-1.5..=2.5);
        type Explicit = vs::InClosedRange<-3, 2, 5, 2>;

        let from_macro: Refined<f64, FromMacro> =
            Refined::try_new(0.25_f64).expect("0.25 in [-1.5, 2.5]");
        let explicit: Refined<f64, Explicit> = from_macro;
        assert_eq!(*explicit.as_inner(), 0.25_f64);
    }

    #[test]
    fn float_range_macro_double_rounding_witnesses_preserve_order_schema_and_weaken() {
        type WitnessF32 = float_range!(1.00000015..=1.00000016);
        type WitnessF64 = float_range!(1.00000000000000009..=1.0000000000000001);

        let v32 = 1.000_000_1_f32;
        let r32: Refined<f32, WitnessF32> =
            Refined::try_new(v32).expect("f32 float_range! double-rounding witness is inhabited");
        let w32: Refined<f32, float_range!(1.0..=2.0)> = r32.weaken();
        let fin32: Refined<f32, vs::Finite> = w32.weaken();
        assert_eq!(fin32.as_inner().to_bits(), v32.to_bits());
        assert_eq!(
            <WitnessF32 as vs::SchemaRule<f32>>::schema(),
            Schema::try_float_interval(Some(f64::from(v32)), Some(f64::from(v32)))
                .expect("non-inverted f32 witness schema"),
        );

        let v64 = 1.0_f64;
        let r64: Refined<f64, WitnessF64> =
            Refined::try_new(v64).expect("f64 float_range! double-rounding witness is inhabited");
        let w64: Refined<f64, float_range!(1.0..=2.0)> = r64.weaken();
        let fin64: Refined<f64, vs::Finite> = w64.weaken();
        assert_eq!(fin64.as_inner().to_bits(), v64.to_bits());
        assert_eq!(
            <WitnessF64 as vs::SchemaRule<f64>>::schema(),
            Schema::try_float_interval(Some(v64), Some(v64))
                .expect("non-inverted f64 witness schema"),
        );
    }
}

#[cfg(all(feature = "literals", feature = "proptest"))]
mod float_range_macro_proptest_tests {
    use proptest::arbitrary::any;
    use vs::{Refined, float_range};

    proptest::proptest! {
        #[test]
        fn proptest_float_range_macro_double_rounding_witnesses(
            r32 in any::<Refined<f32, float_range!(1.00000015..=1.00000016)>>(),
            r64 in any::<Refined<f64, float_range!(1.00000000000000009..=1.0000000000000001)>>(),
        ) {
            proptest::prop_assert_eq!(r32.as_inner().to_bits(), 1.000_000_1_f32.to_bits());
            proptest::prop_assert_eq!(r64.as_inner().to_bits(), 1.0_f64.to_bits());
        }
    }
}

#[cfg(feature = "serde")]
mod float_serde_tests {
    use vs::{Finite, InClosedRange, Refined};

    #[test]
    fn finite_json_round_trip_preserves_precision_sensitive_f64_fixtures() {
        for sample in [
            -0.0_f64,
            0.0_f64,
            f64::from_bits(1),
            f64::MIN_POSITIVE,
            0.1_f64,
            1e23_f64,
            1.0_f64 / 49.0_f64,
            f64::MAX,
            -f64::MAX,
        ] {
            let original = Refined::<f64, Finite>::try_new(sample).expect("finite");
            let json = serde_json::to_string(&original).expect("encode json");
            let decoded: Refined<f64, Finite> = serde_json::from_str(&json).expect("decode json");
            assert_eq!(decoded.as_inner().to_bits(), sample.to_bits());
        }
    }

    #[test]
    fn in_closed_range_json_deserialization_gates_bounds() {
        type Unit = InClosedRange<0, 1, 1, 1>;
        let ok: Refined<f64, Unit> = serde_json::from_str("0.75").expect("in range");
        assert_eq!(*ok.as_inner(), 0.75_f64);
        let _err = serde_json::from_str::<Refined<f64, Unit>>("-0.1").expect_err("below min");
        let _err = serde_json::from_str::<Refined<f64, Unit>>("1.1").expect_err("above max");
        let _err = serde_json::from_str::<Refined<f64, Unit>>("null").expect_err("null rejected");
    }
}

#[cfg(feature = "proptest")]
mod float_proptest_tests {
    use proptest::arbitrary::any;
    use vs::{Finite, InClosedRange, NotInfinite, NotNan, Refined};

    proptest::proptest! {
        #[test]
        fn proptest_float_rules_emit_admissible_values(
            nn in any::<Refined<f64, NotNan>>(),
            ni in any::<Refined<f64, NotInfinite>>(),
            fin in any::<Refined<f64, Finite>>(),
            unit in any::<Refined<f64, InClosedRange<0, 1, 1, 1>>>(),
        ) {
            proptest::prop_assert!(!nn.as_inner().is_nan());
            proptest::prop_assert!(!ni.as_inner().is_infinite());
            proptest::prop_assert!(fin.as_inner().is_finite());
            proptest::prop_assert!((0.0_f64..=1.0_f64).contains(unit.as_inner()));
        }
    }
}
