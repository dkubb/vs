//! End-to-end integration tests for Layer 4 fixed-point decimal rules,
//! schema reflection, codecs, property generation, `refinement!`, and
//! `vs::decimal!` through the `vs` facade crate (`L4-08`, `ARC-L3-03`,
//! `ARC-L4-02`, `VS-CORE-06`, `VS-PRIM-02`, `VS-SCH-01`, `VS-SCH-02`).

#![cfg(feature = "decimal")]

use rust_decimal::Decimal;
use vs::{
    And, DECIMAL_MAX_SCALE, DecimalError, DecimalInRange, DecimalPositive, DecimalPrecision,
    DecimalScale, IntScalarKind, Or, Refined, Rule as _, Schema, SchemaRule, admitted_set,
    refinement,
};
#[cfg(any(feature = "literals", feature = "proptest"))]
use vs::{DECIMAL_MAX_MANTISSA, DECIMAL_MIN_MANTISSA};

refinement! {
    /// Strictly positive monetary amount with exact 2-decimal-place scale.
    #[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
    pub UsdCents: Decimal, And<DecimalPositive, DecimalScale<2>>;
    impl Display;
}

refinement! {
    /// Named domain percentage `0.00..=100.00` with flat domain error mapping.
    #[derive(Debug, Clone, Copy, PartialEq, Eq)]
    pub Percentage: Decimal, DecimalInRange<0, 10_000, 2>;
    impl Display;

    /// Flat domain error for [`Percentage`].
    error DecimalError => pub PercentageError {
        /// Percentage fell outside `0.00..=100.00`.
        DecimalError::OutOfRange { value } => OutOfRange {
            /// Offending percentage value.
            value: Decimal,
        }: "percentage {value} must lie in 0.00..=100.00",
        unreachable DecimalError::NotPositive { .. }
            | DecimalError::ScaleMismatch { .. }
            | DecimalError::PrecisionExceeded { .. },
    }
}

#[test]
fn all_four_decimal_rules_admit_and_reject_at_boundaries() {
    type BasisPoints = DecimalInRange<0, 10_000, 2>;

    // DecimalPositive
    assert!(DecimalPositive::accepts(Decimal::from_i128_with_scale(
        1,
        DECIMAL_MAX_SCALE
    )));
    assert!(DecimalPositive::accepts(Decimal::MAX));
    assert_eq!(
        Refined::<Decimal, DecimalPositive>::try_new(Decimal::ZERO),
        Err(DecimalError::NotPositive {
            value: Decimal::ZERO,
        }),
    );
    let neg_zero = Decimal::from_parts(0, 0, 0, true, 2);
    assert_eq!(
        Refined::<Decimal, DecimalPositive>::try_new(neg_zero),
        Err(DecimalError::NotPositive { value: neg_zero }),
    );
    assert_eq!(
        Refined::<Decimal, DecimalPositive>::try_new(Decimal::new(-1, 0)),
        Err(DecimalError::NotPositive {
            value: Decimal::new(-1, 0),
        }),
    );

    // DecimalScale
    let s2 = Refined::<Decimal, DecimalScale<2>>::try_new(Decimal::new(1999, 2)).expect("scale 2");
    assert_eq!(s2.as_inner().scale(), 2);
    assert_eq!(
        Refined::<Decimal, DecimalScale<2>>::try_new(Decimal::new(20, 0)),
        Err(DecimalError::ScaleMismatch {
            expected: 2,
            actual: 0,
        }),
    );
    assert_eq!(
        Refined::<Decimal, DecimalScale<2>>::try_new(Decimal::new(19990, 3)),
        Err(DecimalError::ScaleMismatch {
            expected: 2,
            actual: 3,
        }),
    );

    // DecimalPrecision
    assert!(DecimalPrecision::<0>::accepts(Decimal::ZERO));
    assert!(DecimalPrecision::<1>::accepts(Decimal::new(1, 5)));
    assert!(DecimalPrecision::<5>::accepts(Decimal::new(12_345, 2)));
    assert_eq!(
        Refined::<Decimal, DecimalPrecision<5>>::try_new(Decimal::new(123_456, 2)),
        Err(DecimalError::PrecisionExceeded {
            limit: 5,
            actual: 6,
        }),
    );
    assert!(DecimalPrecision::<29>::accepts(Decimal::MAX));
    assert!(DecimalPrecision::<29>::accepts(Decimal::MIN));

    // DecimalInRange (cross-scale rational comparison)
    assert!(BasisPoints::accepts(Decimal::ZERO));
    assert!(BasisPoints::accepts(Decimal::new(50, 0)));
    assert!(BasisPoints::accepts(Decimal::new(10_000, 2)));
    assert!(BasisPoints::accepts(Decimal::new(100, 0)));
    assert_eq!(
        Refined::<Decimal, BasisPoints>::try_new(Decimal::new(-1, 28)),
        Err(DecimalError::OutOfRange {
            value: Decimal::new(-1, 28),
        }),
    );
    assert_eq!(
        Refined::<Decimal, BasisPoints>::try_new(Decimal::new(10_001, 2)),
        Err(DecimalError::OutOfRange {
            value: Decimal::new(10_001, 2),
        }),
    );
}

#[test]
fn refinement_macro_and_compositions_work_with_decimal_rules() {
    type NonZeroBand = Or<DecimalInRange<-10, -1, 0>, DecimalInRange<1, 10, 0>>;

    let price = UsdCents::try_new(Decimal::new(2495, 2)).expect("valid USD cents");
    let copied = price;
    assert_eq!(copied.to_string(), "24.95");
    assert_eq!(
        UsdCents::try_new(Decimal::new(0, 2)),
        Err(DecimalError::NotPositive {
            value: Decimal::new(0, 2),
        }),
    );
    assert_eq!(
        UsdCents::try_new(Decimal::new(25, 0)),
        Err(DecimalError::ScaleMismatch {
            expected: 2,
            actual: 0,
        }),
    );

    let pct = Percentage::try_new(Decimal::new(7500, 2)).expect("75.00%");
    assert_eq!(pct.to_string(), "75.00");
    assert_eq!(
        Percentage::try_new(Decimal::new(101, 0)),
        Err(PercentageError::OutOfRange {
            value: Decimal::new(101, 0),
        }),
    );

    assert!(NonZeroBand::accepts(Decimal::new(-5, 0)));
    assert!(NonZeroBand::accepts(Decimal::new(5, 0)));
    assert!(!NonZeroBand::accepts(Decimal::ZERO));
}

#[test]
fn schema_reflection_and_admitted_set_match_facade_contract() {
    assert_eq!(
        <DecimalInRange<0, 10_000, 2> as SchemaRule<Decimal>>::schema(),
        <DecimalInRange<0, 100, 0> as SchemaRule<Decimal>>::schema(),
    );
    assert_eq!(
        <DecimalPositive as SchemaRule<Decimal>>::schema(),
        Schema::try_interval(IntScalarKind::Decimal { scale: 28 }, Some(1), None)
            .expect("valid positive interval"),
    );
    assert_eq!(
        admitted_set!(Decimal, DecimalInRange<1, 99_999, 2>),
        "decimal in 0.01..=999.99",
    );
    assert_eq!(
        admitted_set!(Decimal, DecimalPositive),
        "decimal in 0.0000000000000000000000000001..",
    );
    assert_eq!(
        admitted_set!(Decimal, DecimalScale<2>),
        "opaque (hand-written refine)",
    );
    assert_eq!(
        admitted_set!(Decimal, DecimalPrecision<6>),
        "opaque (hand-written refine)",
    );
}

#[cfg(feature = "literals")]
#[test]
fn decimal_macro_expands_through_vs_facade_end_to_end() {
    type Price = vs::decimal!(0.01..=999.99);
    type Signed = vs::decimal!(-10.5..=25);
    type Sci = vs::decimal!(1e-2..=1e2);
    type Extreme = vs::decimal!(-79228162514264337593543950335..=79228162514264337593543950335);

    let ok = Refined::<Decimal, Price>::try_new(Decimal::new(4250, 2)).expect("valid price");
    assert_eq!(*ok.as_inner(), Decimal::new(4250, 2));
    assert_eq!(
        Refined::<Decimal, Price>::try_new(Decimal::ZERO),
        Err(DecimalError::OutOfRange {
            value: Decimal::ZERO,
        }),
    );

    assert!(Signed::accepts(Decimal::new(-105, 1)));
    assert!(Signed::accepts(Decimal::new(25, 0)));
    assert!(!Signed::accepts(Decimal::new(-106, 1)));

    assert!(Sci::accepts(Decimal::new(1, 2)));
    assert!(Sci::accepts(Decimal::new(100, 0)));
    assert!(!Sci::accepts(Decimal::new(10001, 2)));

    assert!(Extreme::accepts(Decimal::MIN));
    assert!(Extreme::accepts(Decimal::MAX));
    assert_eq!(
        <Extreme as SchemaRule<Decimal>>::schema(),
        Schema::try_interval(
            IntScalarKind::Decimal { scale: 0 },
            Some(DECIMAL_MIN_MANTISSA),
            Some(DECIMAL_MAX_MANTISSA),
        )
        .expect("full range schema"),
    );
}

#[cfg(feature = "serde")]
#[test]
fn serde_round_trips_and_gates_decimal_rules_and_newtypes() {
    let cents: UsdCents = serde_json::from_str(r#""19.95""#).expect("valid USD cents");
    assert_eq!(
        serde_json::to_string(&cents).expect("serialize"),
        r#""19.95""#
    );

    let bad_scale = serde_json::from_str::<UsdCents>(r#""19.9""#).expect_err("wrong scale");
    assert!(
        bad_scale
            .to_string()
            .contains("does not equal required scale 2"),
    );

    let bad_sign = serde_json::from_str::<UsdCents>(r#""0.00""#).expect_err("zero rejected");
    assert!(bad_sign.to_string().contains("not strictly positive"));

    let pct: Percentage = serde_json::from_str("42.5").expect("numeric JSON");
    let wire = serde_json::to_string(&pct).expect("serialize");
    let round: Percentage = serde_json::from_str(&wire).expect("round-trip");
    assert_eq!(round, pct);

    let pct_err = serde_json::from_str::<Percentage>(r#""100.01""#).expect_err("over 100");
    assert!(pct_err.to_string().contains("must lie in 0.00..=100.00"));

    let prec_ok: Refined<Decimal, DecimalPrecision<4>> =
        serde_json::from_str(r#""99.99""#).expect("4 digits");
    assert_eq!(
        serde_json::to_string(&prec_ok).expect("serialize"),
        r#""99.99""#
    );
    let prec_err = serde_json::from_str::<Refined<Decimal, DecimalPrecision<4>>>(r#""100.00""#)
        .expect_err("5 digits rejected");
    assert!(
        prec_err
            .to_string()
            .contains("significant digits; limit is 4")
    );
}

#[cfg(feature = "proptest")]
mod proptest_checks {
    use super::*;
    use proptest::strategy::Strategy as _;
    use vs::testing::{SchemaProbe, assert_schema_boundary_matrix, prop_rule_schema_cross_check};

    fn embed_decimal(d: &Decimal) -> SchemaProbe {
        let scale = u8::try_from(d.scale()).expect("rust_decimal scale fits u8");
        SchemaProbe::decimal(d.mantissa(), scale)
    }

    #[expect(
        clippy::unneeded_field_pattern,
        reason = "explicit field wildcards satisfy clippy::rest_pattern_accessible_field"
    )]
    fn extract_decimal(probe: &SchemaProbe) -> Option<Decimal> {
        match *probe {
            SchemaProbe::Int {
                kind: IntScalarKind::Decimal { scale },
                value,
            } => Decimal::try_from_i128_with_scale(value, u32::from(scale)).ok(),
            SchemaProbe::Int { kind: _, value: _ }
            | SchemaProbe::Float(_)
            | SchemaProbe::Str(_)
            | SchemaProbe::Collection(_) => None,
        }
    }

    #[test]
    fn facade_decimal_schema_boundary_matrices_and_cross_checks() {
        assert_schema_boundary_matrix::<Decimal, DecimalPositive, _, _>(
            embed_decimal,
            extract_decimal,
        );
        assert_schema_boundary_matrix::<Decimal, DecimalInRange<1, 99_999, 2>, _, _>(
            embed_decimal,
            extract_decimal,
        );
        assert_schema_boundary_matrix::<Decimal, DecimalInRange<0, 10_000, 2>, _, _>(
            embed_decimal,
            extract_decimal,
        );

        let raw_strategy = (
            DECIMAL_MIN_MANTISSA..=DECIMAL_MAX_MANTISSA,
            0_u32..=DECIMAL_MAX_SCALE,
        )
            .prop_map(|(m, s)| Decimal::from_i128_with_scale(m, s));

        prop_rule_schema_cross_check::<Decimal, DecimalPositive, _, _>(
            raw_strategy.clone(),
            embed_decimal,
        );
        prop_rule_schema_cross_check::<Decimal, DecimalInRange<1, 99_999, 2>, _, _>(
            raw_strategy,
            embed_decimal,
        );
    }

    proptest::proptest! {
        #[test]
        fn proptest_generates_admissible_facade_decimal_types(
            pos in proptest::arbitrary::any::<Refined<Decimal, DecimalPositive>>(),
            s2 in proptest::arbitrary::any::<Refined<Decimal, DecimalScale<2>>>(),
            p6 in proptest::arbitrary::any::<Refined<Decimal, DecimalPrecision<6>>>(),
            pct in proptest::arbitrary::any::<Percentage>(),
            cents in proptest::arbitrary::any::<UsdCents>(),
        ) {
            proptest::prop_assert!(DecimalPositive::accepts(*pos.as_inner()));
            proptest::prop_assert!(DecimalScale::<2>::accepts(*s2.as_inner()));
            proptest::prop_assert!(DecimalPrecision::<6>::accepts(*p6.as_inner()));
            proptest::prop_assert!(DecimalInRange::<0, 10_000, 2>::accepts(*pct.as_inner()));
            proptest::prop_assert!(*cents.as_inner() > Decimal::ZERO);
            proptest::prop_assert_eq!(cents.as_inner().scale(), 2);
        }
    }
}
