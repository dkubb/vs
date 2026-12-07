//! All-family `proptest` constructive generation, facade `ArbitraryRule`
//! coverage audit, `SizeProfile` clamping, fused-schema conjunctions, and
//! `testing` boundary-matrix / schema cross-check oracles (`VS-SCH-02`,
//! `VS-TEST-01`, `ARC-L4-01`, `ARC-TEST-01`).

#![expect(
    clippy::unwrap_used,
    clippy::disallowed_methods,
    reason = "integration test: unwrap keeps focus on all-family property contracts"
)]

use core::net::{IpAddr, SocketAddr};
use core::time::Duration;
use proptest::prelude::*;
use proptest::strategy::ValueTree as _;
use std::collections::BTreeMap;
use vs::primitive::{
    AllItems, AllKeys, AllMap, AllValues, AndCollection, AnyOf, Ascii, AsciiAlphabetic,
    AsciiAlphanumeric, AsciiDigit, AsciiGraphic, AsciiLowercase as AsciiLowerChar,
    AsciiUppercase as AsciiUpperChar, AtLeast, AtMost, BoundedLine, BoundedText, CharEither,
    CharExcept, CharLiteral, CharPredicate, Distinct, DurationAtLeast, DurationAtMost,
    DurationInRange, EachChar, EqualTo, FirstChar, GreaterThan, HostPort, IdentChar, IdentDashChar,
    IdentStart, IdentityKey, IndexBelow, ItemPredicate, LenBytes, LenChars, LenEntries, LenItems,
    LessThan, Negative, NonControl, NonEmpty, NonEmptyVec, NonLoopback, NonMulticast,
    NonUnspecified, NonZero, NoneOf, Not, NotEqualTo, NumericError, Positive, PrintableLine,
    PrintableMultiline, RelativePath, Sorted, UniqueByKey, Within, Xor,
};
use vs::testing::{
    SchemaProbe, assert_collection_boundary_matrix, assert_int_boundary_matrix,
    assert_string_boundary_matrix, prop_image_refines, prop_rule_schema_cross_check,
    prop_schema_cross_check, prop_string_schema_cross_check, prop_total,
};
use vs::transform::{
    AsciiLowercase as LowercaseTransform, AsciiUppercase as UppercaseTransform, Trim,
};
use vs::{
    All, And, Any, ArbitraryChar, ArbitraryPredicate, ArbitraryRule, Finite, InClosedRange, MapErr,
    NotInfinite, NotNan, Or, Refined, Rejected, SizeProfile, StableModel, TotalMap,
    VerifiedErrorMapper, arbitrary_closed_set, arbitrary_closed_set_invalid, arbitrary_total_map,
    closed_set, profiled_refined, record, refinement,
};

#[cfg(feature = "chrono")]
use chrono::{DateTime, NaiveDate, Utc};
#[cfg(feature = "decimal")]
use rust_decimal::Decimal;
#[cfg(feature = "serde")]
use serde_test::{Token as SerdeToken, assert_ser_tokens, assert_ser_tokens_error};
#[cfg(feature = "url")]
use url::Url;

refinement! {
    /// Percentage domain type in `0..=100`.
    #[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
    pub Percent: i32, Within<0, 100>;
    const try_new;
}

record! {
    /// Cross-field ordered pair enforcing `left <= right`.
    #[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
    pub struct OrderedPair {
        /// Lower endpoint.
        left: i8,
        /// Upper endpoint.
        right: i8,
    }

    rule(left, right) {
        if *left <= *right {
            Ok(())
        } else {
            Err(OrderedPairError::Reversed)
        }
    }

    /// Error returned when `left > right`.
    #[derive(Clone, Copy)]
    error OrderedPairError {
        /// Left exceeds right.
        Reversed => "left must be less than or equal to right",
    }
}

closed_set! {
    /// Closed set exercised alongside `TotalMap` in all-family generation.
    pub enum Priority {
        /// Low priority.
        Low = "low",
        /// Normal priority.
        Normal = "normal",
        /// Urgent priority.
        Urgent = "urgent",
    }
}

struct IsZero;

impl ItemPredicate<i32> for IsZero {
    fn matches(value: &i32) -> bool {
        *value == 0
    }
}

impl ArbitraryPredicate<i32> for IsZero {
    fn try_matching_strategy() -> Option<BoxedStrategy<i32>> {
        Some(Just(0_i32).boxed())
    }
}

struct IdentityMapper;

impl VerifiedErrorMapper<i32, Within<0, 100>> for IdentityMapper {
    type Error = NumericError;

    fn map_error(rejected: Rejected<i32, Within<0, 100>>) -> Self::Error {
        rejected.into_err()
    }
}

const fn assert_rule<T: StableModel + core::fmt::Debug + 'static, R>()
where
    R: ArbitraryRule<T>,
{
}

const fn assert_char<P>()
where
    P: ArbitraryChar,
{
}

#[cfg(feature = "hex")]
const fn assert_hex_rule_families() {
    use vs::primitive::{HexChar, HexFixedAny, HexFixedLower, HexFixedNormalized, HexLowerChar};

    assert_char::<HexChar>();
    assert_char::<HexLowerChar>();
    assert_rule::<String, HexFixedLower<4>>();
    assert_rule::<String, HexFixedAny<4>>();
    assert_rule::<String, HexFixedNormalized<4>>();
    assert_rule::<String, LowercaseTransform<HexFixedAny<4>>>();
}

#[cfg(not(feature = "hex"))]
const fn assert_hex_rule_families() {}

#[cfg(feature = "chrono")]
const fn assert_chrono_rule_families() {
    use vs::{
        DateAtLeast, DateAtMost, DateInRange, DateTimeAtLeast, DateTimeAtMost, DateTimeInRange,
    };

    assert_rule::<NaiveDate, DateAtLeast<730_120>>();
    assert_rule::<NaiveDate, DateAtMost<767_009>>();
    assert_rule::<NaiveDate, DateInRange<730_120, 767_009>>();
    assert_rule::<DateTime<Utc>, DateTimeAtLeast<1_704_067_200>>();
    assert_rule::<DateTime<Utc>, DateTimeAtMost<1_893_456_000>>();
    assert_rule::<DateTime<Utc>, DateTimeInRange<1_704_067_200, 1_893_456_000>>();
}

#[cfg(not(feature = "chrono"))]
const fn assert_chrono_rule_families() {}

#[cfg(feature = "decimal")]
const fn assert_decimal_rule_families() {
    use vs::{DecimalInRange, DecimalPositive, DecimalPrecision, DecimalScale};

    assert_rule::<Decimal, DecimalPositive>();
    assert_rule::<Decimal, DecimalScale<2>>();
    assert_rule::<Decimal, DecimalPrecision<6>>();
    assert_rule::<Decimal, DecimalInRange<0, 10_000, 2>>();
}

#[cfg(not(feature = "decimal"))]
const fn assert_decimal_rule_families() {}

#[cfg(feature = "url")]
const fn assert_url_rule_families() {
    assert_rule::<Url, vs::HttpUrl>();
}

#[cfg(not(feature = "url"))]
const fn assert_url_rule_families() {}

#[cfg(feature = "regex")]
mod regex_family {
    use super::assert_rule;
    use vs::define_pattern;

    define_pattern!(pub UpperCode = "^[A-Z][A-Z0-9]{1,5}$");

    pub const fn assert_regex_rule_families() {
        assert_rule::<String, UpperCode>();
    }
}

#[cfg(not(feature = "regex"))]
mod regex_family {
    pub const fn assert_regex_rule_families() {}
}

#[cfg(feature = "unicode")]
const fn assert_unicode_rule_families() {
    assert_char::<vs::PrintableChar>();
    assert_rule::<String, EachChar<vs::PrintableChar>>();
    assert_rule::<String, FirstChar<vs::PrintableChar>>();
}

#[cfg(not(feature = "unicode"))]
const fn assert_unicode_rule_families() {}

#[test]
fn all_public_rule_families_implement_arbitrary_rule() {
    // Numeric primitives, aliases, and finite indices.
    assert_rule::<i32, Within<0, 100>>();
    assert_rule::<i32, AtLeast<0>>();
    assert_rule::<i32, AtMost<100>>();
    assert_rule::<i32, GreaterThan<0>>();
    assert_rule::<i32, LessThan<100>>();
    assert_rule::<i32, EqualTo<42>>();
    assert_rule::<i32, NotEqualTo<0>>();
    assert_rule::<i32, NonZero>();
    assert_rule::<i32, Positive>();
    assert_rule::<i32, Negative>();
    assert_rule::<usize, IndexBelow<16>>();

    // Float primitives.
    assert_rule::<f64, NotNan>();
    assert_rule::<f64, NotInfinite>();
    assert_rule::<f64, Finite>();
    assert_rule::<f64, InClosedRange<0, 1, 10, 1>>();

    // String length, character, bounded printable, and path primitives.
    assert_rule::<String, LenChars<1, 8>>();
    assert_rule::<String, LenBytes<1, 8>>();
    assert_rule::<String, NonEmpty>();
    assert_rule::<String, EachChar<AsciiAlphanumeric>>();
    assert_rule::<String, FirstChar<IdentStart>>();
    assert_rule::<String, BoundedLine<32>>();
    assert_rule::<String, BoundedText<32>>();
    assert_rule::<String, RelativePath>();

    // Character predicates.
    assert_char::<vs::char_literal!('x')>();
    assert_char::<CharLiteral<0x2D>>();
    assert_char::<CharEither<vs::char_literal!('x'), vs::char_literal!('-')>>();
    assert_char::<CharExcept<AsciiGraphic, vs::char_literal!('/')>>();
    assert_char::<Ascii>();
    assert_char::<AsciiGraphic>();
    assert_char::<AsciiAlphanumeric>();
    assert_char::<AsciiAlphabetic>();
    assert_char::<AsciiUpperChar>();
    assert_char::<AsciiLowerChar>();
    assert_char::<AsciiDigit>();
    assert_char::<IdentChar>();
    assert_char::<IdentStart>();
    assert_char::<IdentDashChar>();
    assert_char::<NonControl>();
    assert_char::<PrintableLine>();
    assert_char::<PrintableMultiline>();

    // Collection & map primitives.
    assert_rule::<Vec<i32>, LenItems<1, 5>>();
    assert_rule::<Vec<i32>, NonEmptyVec<8>>();
    assert_rule::<Vec<i32>, AllItems<Within<0, 100>>>();
    assert_rule::<Vec<i32>, AndCollection<LenItems<1, 4>, AllItems<Within<0, 10>>, NumericError>>();
    assert_rule::<Vec<i32>, UniqueByKey<IdentityKey>>();
    assert_rule::<Vec<i32>, Distinct>();
    assert_rule::<Vec<i32>, Sorted<IdentityKey>>();
    assert_rule::<Vec<i32>, NoneOf<IsZero>>();
    assert_rule::<Vec<i32>, AnyOf<IsZero>>();
    assert_rule::<BTreeMap<i32, String>, LenEntries<1, 4>>();
    assert_rule::<BTreeMap<i32, String>, AllKeys<Positive>>();
    assert_rule::<BTreeMap<i32, String>, AllValues<NonEmpty>>();
    assert_rule::<
        BTreeMap<i32, String>,
        AllMap<(LenEntries<1, 4>, AllKeys<Positive>, AllValues<NonEmpty>)>,
    >();

    // Duration & network primitives.
    assert_rule::<Duration, DurationAtLeast<1_000>>();
    assert_rule::<Duration, DurationAtMost<5_000_000_000>>();
    assert_rule::<Duration, DurationInRange<1_000, 5_000_000_000>>();
    assert_rule::<IpAddr, NonLoopback>();
    assert_rule::<IpAddr, NonUnspecified>();
    assert_rule::<IpAddr, NonMulticast>();
    assert_rule::<SocketAddr, HostPort<NonLoopback>>();

    // Composition & transformers.
    assert_rule::<i32, And<AtLeast<0>, AtMost<100>>>();
    assert_rule::<i32, Or<LessThan<0>, GreaterThan<100>>>();
    assert_rule::<i32, Not<EqualTo<0>>>();
    assert_rule::<i32, Xor<Within<0, 10>, Within<5, 15>>>();
    assert_rule::<i32, MapErr<Within<0, 100>, IdentityMapper>>();
    assert_rule::<i32, All<(Within<0, 100>, AtLeast<10>, AtMost<90>)>>();
    assert_rule::<i32, Any<(LessThan<0>, EqualTo<0>, GreaterThan<100>)>>();
    assert_rule::<String, UppercaseTransform<EachChar<AsciiAlphanumeric>>>();
    assert_rule::<String, Trim<EachChar<AsciiAlphanumeric>>>();

    // Feature-gated rule families.
    assert_hex_rule_families();
    assert_chrono_rule_families();
    assert_decimal_rule_families();
    assert_url_rule_families();
    regex_family::assert_regex_rule_families();
    assert_unicode_rule_families();
}

#[test]
fn size_profiles_clamp_string_and_bounded_rules_while_full_boundary_hits_edges() {
    let mut runner = proptest::test_runner::TestRunner::deterministic();

    // Small valid clamp on LenChars<0, 10_000_000>.
    let small_chars =
        profiled_refined::<String, LenChars<0, 10_000_000>>(SizeProfile::small_valid(4));
    for _ in 0_u32..64 {
        let v = small_chars.new_tree(&mut runner).unwrap().current();
        assert!(v.as_inner().chars().count() <= 4);
    }

    // Small valid clamp above rule max keeps rule max.
    let kept_max = profiled_refined::<String, LenChars<0, 4>>(SizeProfile::small_valid(10));
    for _ in 0_u32..64 {
        let v = kept_max.new_tree(&mut runner).unwrap().current();
        assert!(v.as_inner().chars().count() <= 4);
    }

    // Small valid clamp on LenBytes.
    let small_bytes = profiled_refined::<String, LenBytes<0, 1024>>(SizeProfile::small_valid(4));
    for _ in 0_u32..64 {
        let v = small_bytes.new_tree(&mut runner).unwrap().current();
        assert!(v.as_inner().len() <= 4);
    }

    // FULL_BOUNDARY reaches both MIN and MAX edges.
    let full = profiled_refined::<String, LenChars<2, 8>>(SizeProfile::FULL_BOUNDARY);
    let mut saw_min = false;
    let mut saw_max = false;
    for _ in 0_u32..256 {
        let len = full
            .new_tree(&mut runner)
            .unwrap()
            .current()
            .as_inner()
            .chars()
            .count();
        saw_min |= len == 2;
        saw_max |= len == 8;
    }
    assert!(saw_min, "FULL_BOUNDARY must reach MIN");
    assert!(saw_max, "FULL_BOUNDARY must reach MAX");

    // NonEmpty with 0 cap respects minimum length 1.
    let non_empty = profiled_refined::<String, NonEmpty>(SizeProfile::small_valid(0));
    for _ in 0_u32..16 {
        assert_eq!(
            non_empty
                .new_tree(&mut runner)
                .unwrap()
                .current()
                .as_inner()
                .chars()
                .count(),
            1,
        );
    }
}

#[test]
fn size_profiles_and_newtype_arbitrary_cover_first_char_printable_and_endpoints() {
    let mut runner = proptest::test_runner::TestRunner::deterministic();

    // FirstChar zero and one caps.
    let first_zero = profiled_refined::<String, FirstChar<IdentStart>>(SizeProfile::small_valid(0));
    for _ in 0_u32..16 {
        assert_eq!(
            first_zero
                .new_tree(&mut runner)
                .unwrap()
                .current()
                .as_inner(),
            "",
        );
    }
    let first_one = profiled_refined::<String, FirstChar<IdentStart>>(SizeProfile::small_valid(1));
    for _ in 0_u32..64 {
        let v = first_one.new_tree(&mut runner).unwrap().current();
        assert!(v.as_inner().chars().count() <= 1);
        if let Some(ch) = v.as_inner().chars().next() {
            assert!(IdentStart::test(ch));
        }
    }

    // BoundedLine / BoundedText clamped to 4 chars.
    let line_s = profiled_refined::<String, BoundedLine<32>>(SizeProfile::small_valid(4));
    let text_s = profiled_refined::<String, BoundedText<32>>(SizeProfile::small_valid(4));
    for _ in 0_u32..64 {
        let line = line_s.new_tree(&mut runner).unwrap().current();
        let text = text_s.new_tree(&mut runner).unwrap().current();
        assert!((1..=4).contains(&line.as_inner().chars().count()));
        assert!(line.as_inner().chars().all(PrintableLine::test));
        assert!((1..=4).contains(&text.as_inner().chars().count()));
        assert!(text.as_inner().chars().all(PrintableMultiline::test));
    }

    // `refinement!` newtype reaches both endpoints deterministically.
    let percent_s = any::<Percent>();
    let mut saw_zero = false;
    let mut saw_hundred = false;
    for _ in 0_u32..256 {
        let val = *percent_s
            .new_tree(&mut runner)
            .unwrap()
            .current()
            .as_inner();
        saw_zero |= val == 0;
        saw_hundred |= val == 100;
    }
    assert!(saw_zero, "Percent Arbitrary must reach 0");
    assert!(saw_hundred, "Percent Arbitrary must reach 100");
}

#[test]
fn fused_schema_conjunctions_and_testing_oracles_agree_across_families() {
    // Boundary matrices and cross-check oracles.
    assert_int_boundary_matrix::<i32, Within<-32, 32>>();
    assert_int_boundary_matrix::<i32, All<(Within<0, 100>, AtLeast<10>, AtMost<90>)>>();
    assert_int_boundary_matrix::<i32, Xor<Within<0, 10>, Within<5, 15>>>();
    assert_string_boundary_matrix::<
        All<(
            LenChars<1, 16>,
            FirstChar<IdentStart>,
            EachChar<IdentDashChar>,
        )>,
    >();
    assert_collection_boundary_matrix::<
        i32,
        AndCollection<LenItems<1, 6>, AllItems<Within<1, 50>>, NumericError>,
        _,
        _,
    >(
        |i| i32::try_from(i).unwrap().checked_add(1).unwrap(),
        |v| SchemaProbe::int(i128::from(*v)),
    );

    prop_total(any::<Refined<i32, Within<-50, 50>>>(), |r| {
        i64::from(*r.as_inner()).checked_add(10).unwrap()
    });
    prop_image_refines::<_, i32, Positive, _>(any::<Refined<i32, Within<0, 100>>>(), |r| {
        r.into_inner().checked_add(1).unwrap()
    });
    prop_schema_cross_check::<i32, All<(Within<0, 100>, AtLeast<10>, AtMost<90>)>, _, _>(
        any::<i32>(),
        |v| SchemaProbe::int(i128::from(*v)),
    );
    prop_rule_schema_cross_check::<i32, Or<LessThan<0>, GreaterThan<100>>, _, _>(
        any::<i32>(),
        |v| SchemaProbe::int(i128::from(*v)),
    );
    prop_string_schema_cross_check::<
        LowercaseTransform<And<LenChars<2, 12>, EachChar<AsciiAlphanumeric>>>,
    >();
    prop_string_schema_cross_check::<Trim<EachChar<AsciiAlphanumeric>>>();
}

proptest! {
    #[test]
    fn core_families_generate_valid_refined_values(
        non_zero in any::<Refined<i32, NonZero>>(),
        not_nan in any::<Refined<f64, NotNan>>(),
        in_range in any::<Refined<f64, InClosedRange<0, 1, 10, 1>>>(),
        idx in any::<Refined<usize, IndexBelow<16>>>(),
        dur in any::<Refined<Duration, DurationInRange<1_000, 5_000_000_000>>>(),
        ip in any::<Refined<IpAddr, NonLoopback>>(),
        host_port in any::<Refined<SocketAddr, HostPort<NonUnspecified>>>(),
        path in any::<Refined<String, RelativePath>>(),
        percent in any::<Percent>(),
        pair in any::<OrderedPair>(),
    ) {
        prop_assert_ne!(*non_zero.as_inner(), 0);
        prop_assert!(!not_nan.as_inner().is_nan());
        prop_assert!((0.0..=10.0).contains(in_range.as_inner()));
        prop_assert!(*idx.as_inner() < 16);
        prop_assert!((1_000..=5_000_000_000).contains(&dur.as_inner().as_nanos()));
        prop_assert!(!ip.as_inner().is_loopback());
        prop_assert!(!host_port.as_inner().ip().is_unspecified());
        prop_assert!(!path.as_inner().is_empty());
        prop_assert!((0..=100).contains(percent.as_inner()));
        prop_assert!(pair.left() <= pair.right());
    }

    #[test]
    fn fused_conjunctions_collections_maps_and_closed_sets_generate_valid_values(
        all in profiled_refined::<i32, All<(Within<0, 100>, AtLeast<10>, AtMost<90>)>>(
            SizeProfile::FULL_BOUNDARY,
        ),
        any_val in profiled_refined::<i32, Any<(LessThan<0>, EqualTo<0>, GreaterThan<100>)>>(
            SizeProfile::small_valid(4),
        ),
        xor_val in profiled_refined::<i32, Xor<Within<0, 10>, Within<5, 15>>>(
            SizeProfile::small_valid(4),
        ),
        mapped in profiled_refined::<i32, MapErr<Within<0, 100>, IdentityMapper>>(
            SizeProfile::small_valid(4),
        ),
        coll in any::<Refined<Vec<i32>, AndCollection<LenItems<1, 4>, AllItems<Within<0, 10>>, NumericError>>>(),
        cfg_map in any::<Refined<BTreeMap<i32, String>, AllMap<(LenEntries<1, 4>, AllKeys<Positive>, AllValues<NonEmpty>)>>>(),
        prio in arbitrary_closed_set::<Priority>(),
        bad_prio in arbitrary_closed_set_invalid::<Priority>(),
        prio_map in arbitrary_total_map::<Priority, i16, _>(-50_i16..=50_i16),
    ) {
        prop_assert!((10..=90).contains(all.as_inner()));
        prop_assert!(*any_val.as_inner() <= 0 || *any_val.as_inner() > 100);
        prop_assert!((0..=10).contains(xor_val.as_inner()) ^ (5..=15).contains(xor_val.as_inner()));
        prop_assert!((0..=100).contains(mapped.as_inner()));
        prop_assert!((1..=4).contains(&coll.as_inner().len()));
        prop_assert!(coll.as_inner().iter().all(|x| (0..=10).contains(x)));
        prop_assert!((1..=4).contains(&cfg_map.as_inner().len()));
        prop_assert!(cfg_map.as_inner().iter().all(|(k, v)| *k > 0 && !v.is_empty()));
        prop_assert_eq!(Priority::parse(prio.as_str()), Ok(prio));
        prop_assert!(Priority::parse(&bad_prio).is_err());
        prop_assert_eq!(prio_map.len(), Priority::COUNT);
        let typed_map: TotalMap<Priority, i16> = prio_map;
        prop_assert_eq!(typed_map.try_get(prio), Some(typed_map.get(prio)));
    }
}

#[cfg(feature = "hex")]
proptest! {
    #[test]
    fn hex_transformer_canonicalises_arbitrary_input(
        r in any::<Refined<String, LowercaseTransform<vs::primitive::HexFixedAny<4>>>>(),
    ) {
        prop_assert_eq!(r.as_inner().len(), 4);
        prop_assert_eq!(r.as_inner(), &r.as_inner().to_ascii_lowercase());
    }
}

#[cfg(all(
    feature = "chrono",
    feature = "decimal",
    feature = "url",
    feature = "regex",
    feature = "unicode"
))]
proptest! {
    #[test]
    fn optional_ecosystem_families_generate_admissible_values(
        d in any::<Refined<NaiveDate, vs::DateInRange<730_120, 767_009>>>(),
        dt in any::<Refined<DateTime<Utc>, vs::DateTimeInRange<1_704_067_200, 1_893_456_000>>>(),
        dec in any::<Refined<Decimal, vs::DecimalInRange<1, 10_000, 2>>>(),
        url in any::<Refined<Url, vs::HttpUrl>>(),
        code in any::<Refined<String, regex_family::UpperCode>>(),
        printable in any::<Refined<String, EachChar<vs::PrintableChar>>>(),
    ) {
        use vs::Rule as _;

        prop_assert!(vs::DateInRange::<730_120, 767_009>::accepts(*d.as_inner()));
        prop_assert!(vs::DateTimeInRange::<1_704_067_200, 1_893_456_000>::accepts(*dt.as_inner()));
        prop_assert!(vs::DecimalInRange::<1, 10_000, 2>::accepts(*dec.as_inner()));
        prop_assert!(url.as_inner().scheme() == "http" || url.as_inner().scheme() == "https");
        prop_assert!((2..=6).contains(&code.as_inner().len()));
        prop_assert!(printable.as_inner().chars().all(vs::PrintableChar::test));
    }
}

#[cfg(feature = "serde")]
#[test]
fn record_serde_for_ordered_pair_validates_tokens_and_rejects_malformed_objects() {
    let pair = OrderedPair::try_new(1, 2).unwrap();

    assert_ser_tokens(
        &pair,
        &[
            SerdeToken::Struct {
                name: "OrderedPair",
                len: 2,
            },
            SerdeToken::Str("left"),
            SerdeToken::I8(1),
            SerdeToken::Str("right"),
            SerdeToken::I8(2),
            SerdeToken::StructEnd,
        ],
    );
    assert_ser_tokens_error(
        &pair,
        &[SerdeToken::Bool(true)],
        r#"expected Token::Bool(true) but serialized as Struct { name: "OrderedPair", len: 2, }"#,
    );

    let decoded: OrderedPair = serde_json::from_str(r#"{"left":1,"right":2}"#).unwrap();
    assert_eq!(decoded, pair);
    drop(serde_json::from_str::<OrderedPair>(r#"{"left":3,"right":2}"#).unwrap_err());
    drop(serde_json::from_str::<OrderedPair>(r#"{"right":2}"#).unwrap_err());
    drop(serde_json::from_str::<OrderedPair>(r#"{"left":1,"left":2,"right":2}"#).unwrap_err());
}
