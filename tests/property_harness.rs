//! Macro-free Layer 4 property-testing harness, oracle, and failure-mode
//! integration fixtures (`ARC-L4-01`, `ARC-TEST-01`, `VS-SCH-02`, `VS-TEST-01`).

#![expect(
    clippy::unwrap_used,
    clippy::disallowed_methods,
    reason = "integration test: unwrap keeps the focus on the facade API"
)]

use core::fmt::{self, Display, Formatter};
use proptest::arbitrary::{Arbitrary, any};
use proptest::prelude::*;
use vs::primitive::{
    AllItems, AndCollection, AsciiAlphanumeric, AsciiDigit, BoundedLine, CharExcept, EachChar,
    EqualTo, GreaterThan, IdentityKey, ItemPredicate, LenChars, LenItems, Not, NumericError,
    Sorted, Within,
};
use vs::testing::{
    SchemaProbe, assert_collection_boundary_matrix, assert_int_boundary_matrix,
    assert_string_boundary_matrix, prop_image_refines, prop_rule_schema_cross_check,
    prop_schema_cross_check, prop_string_schema_cross_check, prop_total,
};
use vs::transform::AsciiLowercase;
use vs::{
    And, ArbitraryChar, ArbitraryCheck, ArbitraryPredicate, ArbitraryRule, Check, Filter, Model,
    Refined, Rule, SizeProfile, SpecRule, StableModel, profiled_refined,
};

// ─── Opt-in `ArbitraryCheck` forwarding to `Filter<P>` ──────────────────────

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct OddErr;

impl Model for OddErr {
    type M = Self;
}

impl StableModel for OddErr {}

impl Display for OddErr {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        f.write_str("expected even integer")
    }
}

struct EvenCheck;

impl Check<i32> for EvenCheck {
    type Error = OddErr;

    fn check(v: &i32) -> Result<(), OddErr> {
        if (*v & 1) == 0 { Ok(()) } else { Err(OddErr) }
    }
}

impl ArbitraryCheck<i32> for EvenCheck {
    type Strategy = BoxedStrategy<i32>;

    fn arbitrary_strategy() -> Self::Strategy {
        (-500_i32..=500_i32)
            .prop_map(|n| n.checked_mul(2).unwrap())
            .boxed()
    }
}

// ─── Opaque custom rule with manual user `Arbitrary` strategy (unblocked) ───

struct MultipleOfThree;

impl SpecRule<i32> for MultipleOfThree {
    type Error = OddErr;
}

impl Rule<i32> for MultipleOfThree {
    fn refine(raw: i32) -> Result<i32, OddErr> {
        if raw.checked_rem(3) == Some(0) {
            Ok(raw)
        } else {
            Err(OddErr)
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct TripletValue(Refined<i32, MultipleOfThree>);

impl Arbitrary for TripletValue {
    type Parameters = ();
    type Strategy = BoxedStrategy<Self>;

    fn arbitrary_with((): Self::Parameters) -> Self::Strategy {
        (-300_i32..=300_i32)
            .prop_map(|n| Self(Refined::try_new(n.checked_mul(3).unwrap()).unwrap()))
            .boxed()
    }
}

// ─── Deliberately broken generator proving `Refined::try_new` catches bugs ──

struct AlwaysPosRule;

impl SpecRule<i32> for AlwaysPosRule {
    type Error = OddErr;
}

impl Rule<i32> for AlwaysPosRule {
    fn refine(raw: i32) -> Result<i32, OddErr> {
        if raw > 0 { Ok(raw) } else { Err(OddErr) }
    }
}

impl ArbitraryRule<i32> for AlwaysPosRule {
    type Strategy = BoxedStrategy<i32>;

    fn arbitrary_strategy() -> Self::Strategy {
        // Buggy strategy emitting inadmissible `0`.
        Just(0_i32).boxed()
    }
}

// ─── Unsatisfiable `ItemPredicate` for `AnyOf` loud failure ─────────────────

struct NeverMatches;

impl ItemPredicate<u8> for NeverMatches {
    fn matches(_item: &u8) -> bool {
        false
    }
}

impl ArbitraryPredicate<u8> for NeverMatches {
    fn try_matching_strategy() -> Option<BoxedStrategy<u8>> {
        None
    }
}

#[test]
fn testing_oracles_validate_totality_image_boundaries_and_schema_agreement() {
    prop_total(any::<Refined<i32, Within<-100, 100>>>(), |r| {
        i64::from(*r.as_inner()).checked_add(1).unwrap()
    });

    prop_image_refines::<_, i32, GreaterThan<0>, _>(any::<Refined<i32, Within<0, 100>>>(), |r| {
        r.into_inner().checked_add(1).unwrap()
    });

    assert_int_boundary_matrix::<i32, Within<-16, 16>>();
    assert_int_boundary_matrix::<i32, Not<EqualTo<0>>>();
    assert_string_boundary_matrix::<BoundedLine<64>>();
    assert_collection_boundary_matrix::<
        i32,
        AndCollection<LenItems<1, 6>, AllItems<Within<1, 100>>, NumericError>,
        _,
        _,
    >(
        |i| i32::try_from(i).unwrap().checked_add(1).unwrap(),
        |v| SchemaProbe::int(i128::from(*v)),
    );
    assert_collection_boundary_matrix::<i32, Sorted<IdentityKey>, _, _>(
        |i| i32::try_from(i).unwrap(),
        |v| SchemaProbe::int(i128::from(*v)),
    );

    prop_schema_cross_check::<i32, Within<-50, 50>, _, _>(any::<i32>(), |v| {
        SchemaProbe::int(i128::from(*v))
    });
    prop_rule_schema_cross_check::<i32, Within<1, 25>, _, _>(any::<i32>(), |v| {
        SchemaProbe::int(i128::from(*v))
    });
    prop_string_schema_cross_check::<
        AsciiLowercase<And<LenChars<1, 16>, EachChar<AsciiAlphanumeric>>>,
    >();
}

proptest! {
    #[test]
    fn arbitrary_check_generates_valid_filter_values(val in any::<Refined<i32, Filter<EvenCheck>>>()) {
        prop_assert_eq!(*val.as_inner() & 1, 0);
    }

    #[test]
    fn opaque_custom_rule_allows_manual_arbitrary_strategy(val in any::<TripletValue>()) {
        prop_assert_eq!(val.0.as_inner().checked_rem(3), Some(0));
    }

    #[test]
    fn profiled_refined_clamps_string_lengths_without_invalid_samples(
        s in profiled_refined::<String, BoundedLine<128>>(SizeProfile::small_valid(12)),
    ) {
        prop_assert!(s.as_inner().chars().count() <= 12);
    }
}

#[test]
#[should_panic(expected = "ArbitraryRule strategy emitted an inadmissible value")]
fn inadmissible_generator_panics_loudly() {
    let mut runner = proptest::test_runner::TestRunner::default();
    let _inadmissible: Refined<i32, AlwaysPosRule> = any::<Refined<i32, AlwaysPosRule>>()
        .new_tree(&mut runner)
        .unwrap()
        .current();
}

#[test]
#[should_panic(expected = "uninhabited Not<R> numeric domain")]
fn uninhabited_not_primitive_fails_loudly() {
    drop(<Not<Within<-128, 127>> as ArbitraryRule<i8>>::arbitrary_strategy());
}

#[test]
#[should_panic(expected = "empty CharSet")]
fn uninhabited_char_predicate_fails_loudly() {
    type EmptyChars = CharExcept<AsciiDigit, AsciiDigit>;
    drop(EmptyChars::char_strategy());
}

#[test]
#[should_panic(expected = "uninhabited And conjunction: empty schema intersection")]
fn uninhabited_conjunction_fails_loudly() {
    drop(<And<EqualTo<0>, EqualTo<1>> as ArbitraryRule<i32>>::arbitrary_strategy());
}

#[test]
#[should_panic(expected = "ArbitraryPredicate is unsatisfiable")]
fn unsatisfiable_any_of_fails_loudly() {
    drop(vs::primitive::AnyOf::<NeverMatches>::arbitrary_strategy());
}
