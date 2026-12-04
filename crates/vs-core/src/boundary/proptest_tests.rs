//! Unit tests for `boundary::proptest` covering every Layer 1–2 family,
//! `SizeProfile`, `ArbitraryCheck`, fused conjunctions, uninhabited failure
//! paths, and inadmissible-generator panic detection.

use super::*;
use crate::algebra::char_range::CharRange;
use crate::algebra::char_set::CharSet;
use crate::composition::{All, AllLift, And, AndLift, Any, IdLift, LiftErr, MapErr, Or};
use crate::kernel::laws::{Rejected, VerifiedErrorMapper};
use crate::kernel::traits::{Check, Filter, Model, Rule, SpecRule, StableModel};
use crate::primitive::closed_set_witnesses::WitnessStatus;
use crate::primitive::collection::{
    AllItems, AndCollection, AnyOf, CollectionError, CollectionLenLift, Distinct, IdentityKey,
    ItemPredicate, KeyFn, LenItems, NonEmptyVec, NoneOf, Sorted, UniqueByKey,
};
use crate::primitive::duration::{DurationAtLeast, DurationAtMost, DurationInRange};
use crate::primitive::index::IndexBelow;
use crate::primitive::map::{AllKeys, AllMap, AllValues, LenEntries, MapError, MapLenLift};
use crate::primitive::net::{HostPort, NonLoopback, NonMulticast, NonUnspecified};
use crate::primitive::numeric::{
    AtLeast, AtMost, EqualTo, GreaterThan, LessThan, Negative, NonZero, Not, NotEqualTo,
    NumericError, Positive, Within, Xor,
};
use crate::primitive::path::RelativePath;
use crate::primitive::string::{
    Ascii, AsciiAlphabetic, AsciiAlphanumeric, AsciiDigit, AsciiGraphic,
    AsciiLowercase as AsciiLowerChar, AsciiUppercase as AsciiUpperChar, BoundedLine, BoundedText,
    CharEither, CharExcept, CharLiteral, EachChar, FirstChar, IdentChar, IdentDashChar, IdentStart,
    LenBytes, LenChars, NonControl, NonEmpty, PrintableLine, PrintableMultiline, StringError,
};
#[cfg(feature = "hex")]
use crate::primitive::string::{
    HexChar, HexFixedAny, HexFixedLower, HexFixedNormalized, HexLowerChar,
};
use crate::transform::{AsciiLowercase, AsciiUppercase, Trim};
use alloc::borrow::Cow;
use alloc::boxed::Box;
use alloc::collections::BTreeMap;
use alloc::string::String;
use alloc::vec::Vec;
use core::cmp::Ordering;
use core::convert::Infallible;
use core::net::{IpAddr, SocketAddr};
use core::num::NonZeroUsize;
use core::time::Duration;
use proptest::strategy::ValueTree as _;
use proptest::test_runner::{Config, TestRunner};

fn sample_many<S: Strategy>(strategy: &S, count: usize) -> Vec<S::Value>
where
    S::Value: fmt::Debug,
{
    let mut runner = TestRunner::new(Config::with_cases(
        u32::try_from(count).expect("sample count fits u32"),
    ));
    let mut out = Vec::with_capacity(count);
    for _ in 0..count {
        let val = strategy
            .new_tree(&mut runner)
            .expect("strategy must produce a value")
            .current();
        out.push(val);
    }
    out
}

fn assert_all_refine<T, R>(count: usize)
where
    T: StableModel + fmt::Debug + 'static,
    R: ArbitraryRule<T> + 'static,
    R::Error: fmt::Debug,
{
    let strat = any::<Refined<T, R>>();
    let samples = sample_many(&strat, count);
    assert_eq!(samples.len(), count);
    for refined in samples {
        let raw = refined.into_inner();
        let _rechecked = R::refine(raw).expect("generated value must refine");
    }
}

#[test]
fn numeric_and_index_generators_are_edge_biased_and_admissible() {
    assert_all_refine::<i8, Within<-5, 5>>(64);
    assert_all_refine::<i16, Within<0, 0>>(16);
    assert_all_refine::<i32, Within<1, 2>>(32);
    assert_all_refine::<i32, Within<1, 3>>(32);
    assert_all_refine::<i32, Within<-10, -1>>(32);
    assert_all_refine::<i64, AtLeast<10>>(32);
    assert_all_refine::<i128, AtMost<10>>(32);
    assert_all_refine::<isize, GreaterThan<-5>>(32);
    assert_all_refine::<u8, LessThan<20>>(32);
    assert_all_refine::<u16, EqualTo<42>>(16);
    assert_all_refine::<u32, NotEqualTo<7>>(32);
    assert_all_refine::<i32, NonZero>(64);
    assert_all_refine::<i32, Positive>(32);
    assert_all_refine::<i32, Negative>(32);
    assert_all_refine::<usize, AtLeast<1>>(32);
    assert_all_refine::<NonZeroUsize, Within<1, 100>>(32);

    // Not<R> with 1 piece (left only, right only) and 2 pieces.
    assert_all_refine::<i8, Not<AtLeast<0>>>(32);
    assert_all_refine::<i8, Not<AtMost<0>>>(32);
    assert_all_refine::<i8, Not<Within<-10, 10>>>(32);

    // Xor<A, B> disjoint left/right and overlapping.
    assert_all_refine::<i32, Xor<Within<0, 5>, Within<10, 15>>>(32);
    assert_all_refine::<i32, Xor<Within<10, 15>, Within<0, 5>>>(32);
    assert_all_refine::<i32, Xor<AtLeast<0>, AtMost<10>>>(32);

    // Edge-bias witness: Within<0, 1000> hits boundary anchors 0, 1, 999, 1000.
    let samples = sample_many(&Within::<0, 1000>::arbitrary_strategy(), 400);
    assert!(samples.contains(&0));
    assert!(samples.contains(&1));
    assert!(samples.contains(&999));
    assert!(samples.contains(&1000));
    let neg_pos = sample_many(&Within::<-1000, 1000>::arbitrary_strategy(), 400);
    assert!(neg_pos.contains(&0));

    // IndexBelow<N> for singleton and multi-slot bounds.
    assert_all_refine::<usize, IndexBelow<1>>(16);
    let idx_samples = sample_many(&IndexBelow::<500>::arbitrary_strategy(), 400);
    assert!(idx_samples.iter().all(|&i| i < 500));
    assert!(idx_samples.contains(&0));
    assert!(idx_samples.contains(&499));
    // Default strategy_with_profile delegates to arbitrary_strategy.
    let via_profile = sample_many(
        &IndexBelow::<4>::strategy_with_profile(SizeProfile::small_valid(2)),
        16,
    );
    assert!(via_profile.iter().all(|&i| i < 4));
}

#[test]
#[should_panic(expected = "uninhabited numeric range")]
fn numeric_in_range_panics_on_empty_range() {
    drop(i8::arbitrary_in_range(10, 5));
}

#[test]
#[should_panic(expected = "uninhabited Not<R> numeric domain")]
fn not_full_carrier_domain_panics_loudly() {
    drop(<Not<Within<-128, 127>> as ArbitraryRule<i8>>::arbitrary_strategy());
}

#[test]
#[should_panic(expected = "uninhabited Xor<A, B> numeric domain")]
fn xor_identical_intervals_panics_loudly() {
    drop(<Xor<Within<1, 10>, Within<1, 10>> as ArbitraryRule<i32>>::arbitrary_strategy());
}

#[test]
#[should_panic(expected = "IndexBelow<0> is uninhabited")]
fn index_below_zero_panics_loudly() {
    drop(IndexBelow::<0>::arbitrary_strategy());
}

#[test]
#[should_panic(expected = "uninhabited And conjunction: empty schema intersection")]
fn empty_numeric_and_conjunction_panics_loudly() {
    drop(<And<EqualTo<0>, EqualTo<1>> as ArbitraryRule<i32>>::arbitrary_strategy());
}

#[test]
fn char_predicates_and_string_rules() {
    type EmptyPred = CharExcept<AsciiDigit, AsciiDigit>;

    // Exercise every CharPredicate's ArbitraryChar impl.
    for s in [
        Ascii::char_strategy(),
        AsciiGraphic::char_strategy(),
        AsciiAlphabetic::char_strategy(),
        AsciiAlphanumeric::char_strategy(),
        AsciiUpperChar::char_strategy(),
        AsciiLowerChar::char_strategy(),
        AsciiDigit::char_strategy(),
        IdentChar::char_strategy(),
        IdentStart::char_strategy(),
        IdentDashChar::char_strategy(),
        NonControl::char_strategy(),
        PrintableLine::char_strategy(),
        PrintableMultiline::char_strategy(),
        CharLiteral::<'x'>::char_strategy(),
        CharEither::<AsciiDigit, CharLiteral<'_'>>::char_strategy(),
        CharExcept::<AsciiAlphanumeric, AsciiDigit>::char_strategy(),
    ] {
        let drawn = sample_many(&s, 8);
        assert_eq!(drawn.len(), 8);
    }

    // Surrogate-gap-spanning CharSet sampling.
    let gap_set = CharSet::from_range(CharRange::try_new('\u{D7FE}', '\u{E001}').expect("valid"));
    let gap_chars = sample_many(&strategy_from_char_set(&gap_set), 32);
    assert!(gap_chars.iter().all(|&c| gap_set.contains(c)));

    // String rules over String, Box<str>, and Cow<'static, str>.
    assert_all_refine::<String, LenChars<0, 8>>(32);
    assert_all_refine::<Box<str>, LenChars<1, 10>>(16);
    assert_all_refine::<Cow<'static, str>, NonEmpty>(16);
    assert_all_refine::<String, LenBytes<0, 12>>(32);
    assert_all_refine::<String, LenBytes<4, 16>>(32);
    assert_all_refine::<String, EachChar<AsciiAlphanumeric>>(24);
    assert_all_refine::<String, FirstChar<IdentStart>>(24);
    assert_all_refine::<String, BoundedLine<80>>(32);
    assert_all_refine::<String, BoundedText<256>>(32);

    // Fused string conjunctions: LenChars + FirstChar + EachChar, LenBytes + EachChar (ASCII & non-ASCII & multi-byte).
    assert_all_refine::<String, And<LenChars<0, 4>, FirstChar<IdentStart>>>(24);
    assert_all_refine::<String, And<LenBytes<1, 16>, EachChar<AsciiLowerChar>>>(24);
    assert_all_refine::<String, And<LenBytes<0, 12>, EachChar<NonControl>>>(24);
    assert_all_refine::<String, All<(LenBytes<0, 12>, FirstChar<NonControl>, EachChar<NonControl>)>>(
        24,
    );
    assert_all_refine::<String, And<LenBytes<2, 6>, EachChar<CharLiteral<'é'>>>>(16);

    // Empty-predicate EachChar and FirstChar schema_hint both admit only `""`,
    // matching `SchemaRule` exactness (`VS-SCH-01`, `VS-SCH-02`).
    assert!(EmptyPred::try_char_strategy().is_none());
    let empty_str_schema =
        Schema::string(LenBound::exact(0), LenUnit::Chars, CharSet::full(), None);
    let each_empty_hint = <EachChar<EmptyPred> as ArbitraryRule<String>>::schema_hint();
    assert_eq!(each_empty_hint, Some(empty_str_schema.clone()));
    let first_empty_hint = <FirstChar<EmptyPred> as ArbitraryRule<String>>::schema_hint();
    assert_eq!(first_empty_hint, Some(empty_str_schema));
    assert_all_refine::<String, FirstChar<EmptyPred>>(8);
    assert_all_refine::<String, And<LenChars<0, 0>, FirstChar<IdentStart>>>(8);
    let zero_first = sample_many(
        &profiled_refined::<String, FirstChar<IdentStart>>(SizeProfile::small_valid(0)),
        8,
    );
    assert!(zero_first.iter().all(|v| v.as_inner().is_empty()));
}

#[test]
fn string_transformers_hex_relative_path_and_size_profile() {
    // Transformers: Trim, AsciiLowercase, AsciiUppercase.
    assert_all_refine::<String, Trim<EachChar<AsciiLowerChar>>>(24);
    assert_all_refine::<String, AsciiLowercase<And<LenChars<1, 8>, EachChar<AsciiAlphanumeric>>>>(
        24,
    );
    assert_all_refine::<String, AsciiUppercase<And<LenChars<1, 8>, EachChar<AsciiAlphanumeric>>>>(
        24,
    );

    // Hex rules when feature = "hex".
    #[cfg(feature = "hex")]
    {
        assert_eq!(sample_many(&HexChar::char_strategy(), 8).len(), 8);
        assert_eq!(sample_many(&HexLowerChar::char_strategy(), 8).len(), 8);
        assert_all_refine::<String, HexFixedLower<0>>(8);
        assert_all_refine::<String, HexFixedLower<8>>(24);
        assert_all_refine::<String, HexFixedAny<8>>(24);
        assert_all_refine::<String, HexFixedNormalized<8>>(24);
        assert!(<HexFixedLower<8> as ArbitraryRule<String>>::schema_hint().is_some());
        assert!(<HexFixedAny<8> as ArbitraryRule<String>>::schema_hint().is_some());
        assert_all_refine::<String, And<LenChars<8, 8>, HexFixedLower<8>>>(16);
        assert_all_refine::<String, And<LenChars<8, 8>, HexFixedAny<8>>>(16);
    };

    // RelativePath (both String and Cow<'static, str>).
    assert_all_refine::<String, RelativePath>(32);
    assert_all_refine::<Cow<'static, str>, RelativePath>(16);

    // SizeProfile clamping with profiled_refined (both FULL_BOUNDARY and clamped on the same rule).
    let full_same = sample_many(
        &profiled_refined::<String, LenChars<1, 80>>(SizeProfile::FULL_BOUNDARY),
        16,
    );
    assert!(full_same.iter().all(|s| {
        let len = s.as_inner().chars().count();
        (1..=80).contains(&len)
    }));
    let small = SizeProfile::small_valid(5);
    let clamped = sample_many(&profiled_refined::<String, LenChars<1, 80>>(small), 32);
    assert!(clamped.iter().all(|s| {
        let len = s.as_inner().chars().count();
        (1..=5).contains(&len)
    }));
    // Profile below rule MIN clamps cleanly to exact MIN (never invalid).
    let below = SizeProfile::small_valid(2);
    let exact_min = sample_many(&profiled_refined::<String, LenChars<6, 12>>(below), 16);
    assert!(exact_min.iter().all(|s| s.as_inner().chars().count() == 6));
    // Unbounded LenChars caps span under FULL_BOUNDARY.
    let unbounded = sample_many(
        &<LenChars<1, { usize::MAX }> as ArbitraryRule<String>>::arbitrary_strategy(),
        16,
    );
    assert!(unbounded.iter().all(|s| {
        let len = s.chars().count();
        (1..=65).contains(&len)
    }));
    // Explicit upper bound in 65..=256 preserved verbatim.
    let exact_hi = sample_many(
        &<LenChars<1, 100> as ArbitraryRule<String>>::arbitrary_strategy(),
        16,
    );
    assert!(exact_hi.iter().all(|s| {
        let len = s.chars().count();
        (1..=100).contains(&len)
    }));
}

#[test]
#[should_panic(expected = "empty CharSet")]
fn empty_char_predicate_panics_loudly() {
    type EmptyPred = CharExcept<AsciiDigit, AsciiDigit>;
    drop(EmptyPred::char_strategy());
}

#[test]
#[should_panic(expected = "uninhabited LenBytes string schema")]
fn uninhabited_multibyte_len_bytes_panics_loudly() {
    drop(<And<LenBytes<1, 1>, EachChar<CharLiteral<'é'>>> as ArbitraryRule<String>>::arbitrary_strategy());
}

// ─── Collection & Map Helpers ───────────────────────────────────────────────

struct ModFourKey;

impl KeyFn<u16> for ModFourKey {
    type Key = u16;

    fn keys_eq(a: &u16, b: &u16) -> bool {
        (*a & 3) == (*b & 3)
    }

    fn keys_cmp(a: &u16, b: &u16) -> Ordering {
        (*a & 3).cmp(&(*b & 3))
    }
}

struct IsZeroPred;

impl ItemPredicate<i32> for IsZeroPred {
    fn matches(item: &i32) -> bool {
        *item == 0
    }
}

impl ArbitraryPredicate<i32> for IsZeroPred {
    fn try_matching_strategy() -> Option<BoxedStrategy<i32>> {
        Some(Just(0).boxed())
    }
}

struct UnsatisfiablePred;

impl ItemPredicate<i32> for UnsatisfiablePred {
    fn matches(_item: &i32) -> bool {
        false
    }
}

impl ArbitraryPredicate<i32> for UnsatisfiablePred {
    fn try_matching_strategy() -> Option<BoxedStrategy<i32>> {
        None
    }
}

#[test]
fn collection_and_map_generators_and_fused_collection_compositions() {
    type BoundedPosItems = AndCollection<LenItems<1, 5>, AllItems<Within<1, 10>>, NumericError>;
    type BoundedDistinct = AndCollection<LenItems<1, 5>, Distinct, Infallible>;
    type BoundedSorted = AndCollection<LenItems<1, 5>, Sorted<IdentityKey>, Infallible>;
    type BoundedSortedDistinct = AllLift<
        (
            (LenItems<1, 5>, CollectionLenLift),
            (Sorted<IdentityKey>, CollectionLenLift),
            (Distinct, CollectionLenLift),
        ),
        CollectionError<Infallible>,
    >;
    type NarrowedLen = AndLift<
        LenItems<1, 6>,
        CollectionLenLift,
        LenItems<2, 4>,
        CollectionLenLift,
        CollectionError<Infallible>,
    >;
    type BoundedUniqueKey = AndCollection<UniqueByKey<ModFourKey>, LenItems<0, 4>, Infallible>;

    assert_all_refine::<Vec<i32>, LenItems<0, 6>>(24);
    assert_all_refine::<Vec<i32>, NonEmptyVec<6>>(24);
    assert_all_refine::<Vec<i32>, AllItems<Within<1, 10>>>(24);
    assert_all_refine::<Vec<i32>, Distinct>(24);
    assert_all_refine::<Vec<u16>, UniqueByKey<ModFourKey>>(24);
    assert_all_refine::<Vec<i32>, Sorted<IdentityKey>>(24);
    assert_all_refine::<Vec<u16>, Sorted<ModFourKey>>(24);
    assert_all_refine::<Vec<i32>, NoneOf<IsZeroPred>>(24);
    assert_all_refine::<Vec<i32>, AnyOf<IsZeroPred>>(24);

    // Fused collection conjunctions: LenItems + AllItems, LenItems + Distinct,
    // LenItems + Sorted, AllLift (LenItems + Sorted + Distinct), LenItems + LenItems.
    assert_all_refine::<Vec<i32>, BoundedPosItems>(24);
    assert_all_refine::<Vec<i32>, BoundedDistinct>(24);
    assert_all_refine::<Vec<i32>, BoundedSorted>(24);
    assert_all_refine::<Vec<i32>, BoundedSortedDistinct>(24);
    assert_all_refine::<Vec<i32>, NarrowedLen>(24);

    // Non-fused collection conjunction fallback (custom UniqueByKey & custom Sorted have no schema_hint).
    assert_all_refine::<Vec<u16>, BoundedUniqueKey>(24);
    assert!(<Sorted<ModFourKey> as ArbitraryRule<Vec<u16>>>::schema_hint().is_none());
    let sorted_schema = Schema::collection(LenBound::unbounded(), None, true, false);
    assert!(
        <Sorted<ModFourKey> as ArbitraryRule<Vec<u16>>>::strategy_from_fused_schema(
            &sorted_schema,
            SizeProfile::FULL_BOUNDARY,
        )
        .is_none()
    );
    assert_all_refine::<Vec<u16>, And<Sorted<ModFourKey>, Sorted<IdentityKey>>>(16);

    // Map rules: LenEntries, AllKeys, AllValues, and all 4 AllMap shapes.
    assert_all_refine::<BTreeMap<u16, i32>, LenEntries<1, 4>>(24);
    assert_all_refine::<BTreeMap<i32, i32>, AllKeys<Within<1, 50>>>(24);
    assert_all_refine::<BTreeMap<u16, i32>, AllValues<Within<1, 50>>>(24);
    assert_all_refine::<
        BTreeMap<i32, i32>,
        AllMap<(
            LenEntries<1, 4>,
            AllKeys<Within<1, 50>>,
            AllValues<Within<-10, 10>>,
        )>,
    >(24);
    assert_all_refine::<BTreeMap<i32, i32>, AllMap<(LenEntries<1, 4>, AllKeys<Within<1, 50>>)>>(24);
    assert_all_refine::<BTreeMap<u16, i32>, AllMap<(LenEntries<1, 4>, AllValues<Within<1, 50>>)>>(
        24,
    );
    assert_all_refine::<
        BTreeMap<i32, i32>,
        AllMap<(AllKeys<Within<1, 50>>, AllValues<Within<1, 50>>)>,
    >(24);
}

#[test]
#[should_panic(expected = "ArbitraryPredicate is unsatisfiable")]
fn unsatisfiable_any_of_predicate_panics_loudly() {
    drop(AnyOf::<UnsatisfiablePred>::arbitrary_strategy());
}

#[test]
fn duration_and_net_generators() {
    assert_all_refine::<Duration, DurationAtLeast<1_000>>(24);
    assert_all_refine::<Duration, DurationAtMost<5_000_000_000>>(24);
    assert_all_refine::<Duration, DurationInRange<500, 5_000>>(24);
    // Fused Duration conjunction.
    assert_all_refine::<Duration, And<DurationAtLeast<100>, DurationAtMost<1_000>>>(24);
    // Non-duration schema returns None from Duration::strategy_from_fused_schema.
    assert!(
        <DurationAtLeast<0> as ArbitraryRule<Duration>>::strategy_from_fused_schema(
            &Schema::empty(),
            SizeProfile::FULL_BOUNDARY,
        )
        .is_none()
    );

    // Net rules & compositions.
    assert_all_refine::<IpAddr, NonLoopback>(32);
    assert_all_refine::<IpAddr, NonUnspecified>(32);
    assert_all_refine::<IpAddr, NonMulticast>(32);
    assert_all_refine::<IpAddr, And<NonLoopback, NonUnspecified>>(32);
    assert_all_refine::<IpAddr, All<(NonLoopback, NonUnspecified, NonMulticast)>>(32);
    assert_all_refine::<SocketAddr, HostPort<NonLoopback>>(32);
    assert_all_refine::<SocketAddr, HostPort<All<(NonLoopback, NonUnspecified, NonMulticast)>>>(32);
}

#[test]
#[should_panic(expected = "uninhabited And conjunction: empty schema intersection")]
fn empty_duration_conjunction_panics_loudly() {
    drop(And::<DurationAtLeast<2_000>, DurationAtMost<1_000>>::arbitrary_strategy());
}

// ─── `ArbitraryCheck`, `Opaque`, Compositions, `ClosedSet`, `TotalMap` ──────

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct OddErr;

impl Model for OddErr {
    type M = Self;
}

impl StableModel for OddErr {}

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
        (-1_000_i32..=1_000_i32)
            .prop_map(|n| n.wrapping_mul(2))
            .boxed()
    }
}

struct IdentityNumericMapper;

impl VerifiedErrorMapper<i32, Within<1, 10>> for IdentityNumericMapper {
    type Error = NumericError;

    fn map_error(rejected: Rejected<i32, Within<1, 10>>) -> NumericError {
        rejected.into_err()
    }
}

#[test]
fn arbitrary_check_opaque_lift_map_closed_set_and_total_map() {
    type LiftedNum = LiftErr<Within<1, 10>, IdLift, NumericError>;
    type MappedNum = MapErr<Within<1, 10>, IdentityNumericMapper>;

    // ArbitraryCheck -> Filter<EvenCheck>.
    assert_all_refine::<i32, Filter<EvenCheck>>(32);
    let via_profile = sample_many(
        &<Filter<EvenCheck> as ArbitraryRule<i32>>::strategy_with_profile(
            SizeProfile::small_valid(4),
        ),
        16,
    );
    assert!(via_profile.iter().all(|v| (*v & 1) == 0));

    // Opaque<T> Arbitrary.
    let opaques = sample_many(&any::<Opaque<u16>>(), 16);
    assert_eq!(opaques.len(), 16);

    // LiftErr and MapErr forwarding (including schema_hint & strategy_from_fused_schema).
    assert_all_refine::<i32, LiftedNum>(24);
    assert_all_refine::<i32, And<LiftedNum, Within<5, 20>>>(24);
    assert_all_refine::<i32, MappedNum>(24);
    assert!(<MappedNum as ArbitraryRule<i32>>::schema_hint().is_some());
    assert!(
        <MappedNum as ArbitraryRule<i32>>::strategy_from_fused_schema(
            &<Within<1, 10> as SchemaRule<i32>>::schema(),
            SizeProfile::FULL_BOUNDARY,
        )
        .is_some()
    );

    // ClosedSet admissible & invalid generators + TotalMap Arbitrary.
    let valid_members = sample_many(&arbitrary_closed_set::<WitnessStatus>(), 32);
    assert!(
        valid_members
            .iter()
            .all(|&m| parse_closed_set::<WitnessStatus>(m.as_str()) == Ok(m))
    );
    let invalid_wires = sample_many(&arbitrary_closed_set_invalid::<WitnessStatus>(), 32);
    assert!(
        invalid_wires
            .iter()
            .all(|s| parse_closed_set::<WitnessStatus>(s).is_err())
    );
    let maps = sample_many(&any::<TotalMap<WitnessStatus, u16>>(), 16);
    assert!(
        maps.iter()
            .all(|m| m.len() == WitnessStatus::members().len())
    );
}

#[test]
fn or_and_any_combinator_generators() {
    // Or and Any (arities 2..=8).
    assert_all_refine::<i32, Or<EqualTo<1>, EqualTo<2>>>(24);
    assert_all_refine::<
        i32,
        And<Or<Within<1, 10>, Within<20, 30>>, Or<Within<5, 25>, Within<5, 25>>>,
    >(24);
    assert_all_refine::<i32, Any<(EqualTo<1>, EqualTo<2>)>>(16);
    assert_all_refine::<i32, Any<(EqualTo<1>, EqualTo<2>, EqualTo<3>)>>(16);
    assert_all_refine::<i32, Any<(EqualTo<1>, EqualTo<2>, EqualTo<3>, EqualTo<4>)>>(16);
    assert_all_refine::<i32, Any<(EqualTo<1>, EqualTo<2>, EqualTo<3>, EqualTo<4>, EqualTo<5>)>>(16);
    assert_all_refine::<
        i32,
        Any<(
            EqualTo<1>,
            EqualTo<2>,
            EqualTo<3>,
            EqualTo<4>,
            EqualTo<5>,
            EqualTo<6>,
        )>,
    >(16);
    assert_all_refine::<
        i32,
        Any<(
            EqualTo<1>,
            EqualTo<2>,
            EqualTo<3>,
            EqualTo<4>,
            EqualTo<5>,
            EqualTo<6>,
            EqualTo<7>,
        )>,
    >(16);
    assert_all_refine::<
        i32,
        Any<(
            EqualTo<1>,
            EqualTo<2>,
            EqualTo<3>,
            EqualTo<4>,
            EqualTo<5>,
            EqualTo<6>,
            EqualTo<7>,
            EqualTo<8>,
        )>,
    >(16);
    // Any schema_hint + strategy_from_fused_schema (including non-schema fallback).
    assert_all_refine::<
        i32,
        And<Any<(Within<1, 5>, Within<10, 15>)>, Any<(Within<3, 12>, Within<3, 12>)>>,
    >(16);
    assert!(
        <Any<(Within<1, 5>, Within<10, 15>)> as ArbitraryRule<i32>>::strategy_from_fused_schema(
            &Schema::empty(),
            SizeProfile::FULL_BOUNDARY,
        )
        .is_none()
    );
}

#[test]
fn all_combinator_generators_fused_and_cross_filtered() {
    // All (arities 2..=8) — fused schema.
    assert_all_refine::<i32, All<(AtLeast<0>, AtMost<10>)>>(16);
    assert_all_refine::<i32, All<(AtLeast<0>, AtMost<10>, Not<EqualTo<5>>)>>(16);
    assert_all_refine::<i32, All<(AtLeast<0>, AtMost<10>, GreaterThan<-1>, LessThan<11>)>>(16);
    assert_all_refine::<
        i32,
        All<(
            AtLeast<0>,
            AtMost<10>,
            GreaterThan<-1>,
            LessThan<11>,
            Not<EqualTo<5>>,
        )>,
    >(16);
    assert_all_refine::<
        i32,
        All<(
            AtLeast<0>,
            AtMost<10>,
            GreaterThan<-1>,
            LessThan<11>,
            Not<EqualTo<5>>,
            Not<EqualTo<6>>,
        )>,
    >(16);
    assert_all_refine::<
        i32,
        All<(
            AtLeast<0>,
            AtMost<10>,
            GreaterThan<-1>,
            LessThan<11>,
            Not<EqualTo<5>>,
            Not<EqualTo<6>>,
            Not<EqualTo<7>>,
        )>,
    >(16);
    assert_all_refine::<
        i32,
        All<(
            AtLeast<0>,
            AtMost<10>,
            GreaterThan<-1>,
            LessThan<11>,
            Not<EqualTo<5>>,
            Not<EqualTo<6>>,
            Not<EqualTo<7>>,
            Not<EqualTo<8>>,
        )>,
    >(16);
    // All cross-filter path (no schema_hint on Filter<EvenCheck> / net rules).
    assert_all_refine::<i32, All<(Filter<EvenCheck>, Filter<EvenCheck>)>>(16);
    assert_all_refine::<IpAddr, All<(NonLoopback, NonUnspecified, NonMulticast, NonLoopback)>>(16);
    assert_all_refine::<
        IpAddr,
        All<(
            NonLoopback,
            NonUnspecified,
            NonMulticast,
            NonLoopback,
            NonUnspecified,
        )>,
    >(16);
    assert_all_refine::<
        IpAddr,
        All<(
            NonLoopback,
            NonUnspecified,
            NonMulticast,
            NonLoopback,
            NonUnspecified,
            NonMulticast,
        )>,
    >(16);
    assert_all_refine::<
        IpAddr,
        All<(
            NonLoopback,
            NonUnspecified,
            NonMulticast,
            NonLoopback,
            NonUnspecified,
            NonMulticast,
            NonLoopback,
        )>,
    >(16);
    assert_all_refine::<
        IpAddr,
        All<(
            NonLoopback,
            NonUnspecified,
            NonMulticast,
            NonLoopback,
            NonUnspecified,
            NonMulticast,
            NonLoopback,
            NonUnspecified,
        )>,
    >(16);
}

#[test]
fn all_lift_combinator_generators_fused() {
    type L = IdLift;

    // AllLift (arities 2..=8) — fused schema.
    assert_all_refine::<i32, AllLift<((AtLeast<0>, L), (AtMost<10>, L)), NumericError>>(16);
    assert_all_refine::<
        i32,
        AllLift<((AtLeast<0>, L), (AtMost<10>, L), (Not<EqualTo<5>>, L)), NumericError>,
    >(16);
    assert_all_refine::<
        i32,
        AllLift<
            (
                (AtLeast<0>, L),
                (AtMost<10>, L),
                (GreaterThan<-1>, L),
                (LessThan<11>, L),
            ),
            NumericError,
        >,
    >(16);
    assert_all_refine::<
        i32,
        AllLift<
            (
                (AtLeast<0>, L),
                (AtMost<10>, L),
                (GreaterThan<-1>, L),
                (LessThan<11>, L),
                (Not<EqualTo<5>>, L),
            ),
            NumericError,
        >,
    >(16);
    assert_all_refine::<
        i32,
        AllLift<
            (
                (AtLeast<0>, L),
                (AtMost<10>, L),
                (GreaterThan<-1>, L),
                (LessThan<11>, L),
                (Not<EqualTo<5>>, L),
                (Not<EqualTo<6>>, L),
            ),
            NumericError,
        >,
    >(16);
    assert_all_refine::<
        i32,
        AllLift<
            (
                (AtLeast<0>, L),
                (AtMost<10>, L),
                (GreaterThan<-1>, L),
                (LessThan<11>, L),
                (Not<EqualTo<5>>, L),
                (Not<EqualTo<6>>, L),
                (Not<EqualTo<7>>, L),
            ),
            NumericError,
        >,
    >(16);
    assert_all_refine::<
        i32,
        AllLift<
            (
                (AtLeast<0>, L),
                (AtMost<10>, L),
                (GreaterThan<-1>, L),
                (LessThan<11>, L),
                (Not<EqualTo<5>>, L),
                (Not<EqualTo<6>>, L),
                (Not<EqualTo<7>>, L),
                (Not<EqualTo<8>>, L),
            ),
            NumericError,
        >,
    >(16);
}

#[test]
fn all_lift_combinator_generators_cross_filtered() {
    type ML = MapLenLift;
    type ME = MapError<Infallible, Infallible>;

    // AllLift cross-filter path (map LenEntries has no schema_hint).
    assert_all_refine::<
        BTreeMap<u16, i32>,
        AllLift<((LenEntries<0, 4>, ML), (LenEntries<1, 3>, ML)), ME>,
    >(16);
    assert_all_refine::<
        BTreeMap<u16, i32>,
        AllLift<
            (
                (LenEntries<0, 4>, ML),
                (LenEntries<1, 3>, ML),
                (LenEntries<0, 5>, ML),
            ),
            ME,
        >,
    >(16);
    assert_all_refine::<
        BTreeMap<u16, i32>,
        AllLift<
            (
                (LenEntries<0, 4>, ML),
                (LenEntries<1, 3>, ML),
                (LenEntries<0, 5>, ML),
                (LenEntries<0, 6>, ML),
            ),
            ME,
        >,
    >(16);
    assert_all_refine::<
        BTreeMap<u16, i32>,
        AllLift<
            (
                (LenEntries<0, 4>, ML),
                (LenEntries<1, 3>, ML),
                (LenEntries<0, 5>, ML),
                (LenEntries<0, 6>, ML),
                (LenEntries<0, 7>, ML),
            ),
            ME,
        >,
    >(16);
    assert_all_refine::<
        BTreeMap<u16, i32>,
        AllLift<
            (
                (LenEntries<0, 4>, ML),
                (LenEntries<1, 3>, ML),
                (LenEntries<0, 5>, ML),
                (LenEntries<0, 6>, ML),
                (LenEntries<0, 7>, ML),
                (LenEntries<0, 8>, ML),
            ),
            ME,
        >,
    >(16);
    assert_all_refine::<
        BTreeMap<u16, i32>,
        AllLift<
            (
                (LenEntries<0, 4>, ML),
                (LenEntries<1, 3>, ML),
                (LenEntries<0, 5>, ML),
                (LenEntries<0, 6>, ML),
                (LenEntries<0, 7>, ML),
                (LenEntries<0, 8>, ML),
                (LenEntries<0, 9>, ML),
            ),
            ME,
        >,
    >(16);
    assert_all_refine::<
        BTreeMap<u16, i32>,
        AllLift<
            (
                (LenEntries<0, 4>, ML),
                (LenEntries<1, 3>, ML),
                (LenEntries<0, 5>, ML),
                (LenEntries<0, 6>, ML),
                (LenEntries<0, 7>, ML),
                (LenEntries<0, 8>, ML),
                (LenEntries<0, 9>, ML),
                (LenEntries<0, 10>, ML),
            ),
            ME,
        >,
    >(16);
}

// ─── Inadmissible-Generator Panic Witness ───────────────────────────────────

struct BrokenRule;

impl SpecRule<i32> for BrokenRule {
    type Error = OddErr;
}

impl Rule<i32> for BrokenRule {
    fn refine(raw: i32) -> Result<i32, OddErr> {
        if raw > 0 { Ok(raw) } else { Err(OddErr) }
    }
}

impl ArbitraryRule<i32> for BrokenRule {
    type Strategy = BoxedStrategy<i32>;

    fn arbitrary_strategy() -> Self::Strategy {
        Just(-1).boxed()
    }
}

#[test]
#[should_panic(expected = "ArbitraryRule strategy emitted an inadmissible value")]
fn inadmissible_generator_panics_loudly_through_try_new() {
    let strat = any::<Refined<i32, BrokenRule>>();
    drop(sample_many(&strat, 1));
}

#[test]
#[should_panic(expected = "uninhabited AndLift conjunction: empty schema intersection")]
fn empty_and_lift_conjunction_panics_loudly() {
    drop(<AndLift<
        EqualTo<0>,
        IdLift,
        EqualTo<1>,
        IdLift,
        NumericError,
    > as ArbitraryRule<i32>>::arbitrary_strategy());
}

#[test]
#[should_panic(expected = "uninhabited All conjunction: empty schema intersection")]
fn empty_all_conjunction_panics_loudly() {
    drop(<All<(EqualTo<0>, EqualTo<1>)> as ArbitraryRule<i32>>::arbitrary_strategy());
}

#[test]
#[should_panic(expected = "uninhabited AllLift conjunction: empty schema intersection")]
fn empty_all_lift_conjunction_panics_loudly() {
    drop(<AllLift<
        ((EqualTo<0>, IdLift), (EqualTo<1>, IdLift)),
        NumericError,
    > as ArbitraryRule<i32>>::arbitrary_strategy());
}

#[test]
fn non_matching_fused_schema_returns_none() {
    // Numeric schema passed to string/collection/duration fused-schema hooks returns None.
    let int_schema = <Within<1, 10> as SchemaRule<i32>>::schema();
    let str_schema = <LenChars<1, 5> as SchemaRule<String>>::schema();
    let empty = Schema::empty();

    assert!(
        <Within<1, 10> as ArbitraryRule<i32>>::strategy_from_fused_schema(
            &str_schema,
            SizeProfile::FULL_BOUNDARY
        )
        .is_none()
    );
    assert!(
        <LenChars<1, 5> as ArbitraryRule<String>>::strategy_from_fused_schema(
            &int_schema,
            SizeProfile::FULL_BOUNDARY
        )
        .is_none()
    );
    assert!(
        <LenItems<1, 5> as ArbitraryRule<Vec<i32>>>::strategy_from_fused_schema(
            &int_schema,
            SizeProfile::FULL_BOUNDARY
        )
        .is_none()
    );
    assert!(
        <AllItems<Within<1, 10>> as ArbitraryRule<Vec<i32>>>::strategy_from_fused_schema(
            &int_schema,
            SizeProfile::FULL_BOUNDARY
        )
        .is_none()
    );
    assert!(
        <Distinct as ArbitraryRule<Vec<i32>>>::strategy_from_fused_schema(
            &int_schema,
            SizeProfile::FULL_BOUNDARY
        )
        .is_none()
    );
    assert!(
        <Sorted<IdentityKey> as ArbitraryRule<Vec<i32>>>::strategy_from_fused_schema(
            &int_schema,
            SizeProfile::FULL_BOUNDARY
        )
        .is_none()
    );

    // Union containing non-integer branch rejects integer interval collection.
    let mixed = Schema::union_pair(int_schema, str_schema);
    assert!(
        <Within<1, 10> as ArbitraryRule<i32>>::strategy_from_fused_schema(
            &mixed,
            SizeProfile::FULL_BOUNDARY
        )
        .is_none()
    );
    assert!(
        <Within<1, 10> as ArbitraryRule<i32>>::strategy_from_fused_schema(
            &empty,
            SizeProfile::FULL_BOUNDARY
        )
        .is_none()
    );

    // Wrong IntScalarKind returns false in collect_int_intervals.
    let dur_schema = <DurationInRange<10, 20> as SchemaRule<Duration>>::schema();
    assert!(
        <Within<1, 10> as ArbitraryRule<i32>>::strategy_from_fused_schema(
            &dur_schema,
            SizeProfile::FULL_BOUNDARY
        )
        .is_none()
    );

    // Default trait strategy_from_fused_schema on Filter<EvenCheck>.
    assert!(
        <Filter<EvenCheck> as ArbitraryRule<i32>>::strategy_from_fused_schema(
            &empty,
            SizeProfile::FULL_BOUNDARY
        )
        .is_none()
    );
}

#[test]
fn non_fusible_str_intersections_int_unions_and_none_schema_hints() {
    // 2-branch and 3-branch non-Str Intersections return None in strategy_from_str_schema.
    let two_inter = Schema::try_intersection_branches(vec![Schema::regex("a"), Schema::regex("b")])
        .expect("two distinct regexes");
    assert!(strategy_from_str_schema::<String>(&two_inter, SizeProfile::FULL_BOUNDARY).is_none());
    let three_inter = Schema::try_intersection_branches(vec![
        Schema::regex("a"),
        Schema::regex("b"),
        Schema::regex("c"),
    ])
    .expect("three distinct regexes");
    assert!(strategy_from_str_schema::<String>(&three_inter, SizeProfile::FULL_BOUNDARY).is_none());

    // Union of two IntIntervals exercises collect_int_intervals Union true path.
    let int_union = Schema::union_pair(
        <Within<1, 5> as SchemaRule<i32>>::schema(),
        <Within<10, 15> as SchemaRule<i32>>::schema(),
    );
    let union_strat = <Within<1, 20> as ArbitraryRule<i32>>::strategy_from_fused_schema(
        &int_union,
        SizeProfile::FULL_BOUNDARY,
    )
    .expect("union of integer intervals");
    assert_eq!(sample_many(&union_strat, 8).len(), 8);

    // schema_hint()? None short-circuit branches on And, AndLift, Or, All, AllLift, Any.
    assert!(
        <And<Distinct, UniqueByKey<ModFourKey>> as ArbitraryRule<Vec<u16>>>::schema_hint()
            .is_none()
    );
    assert!(
        <AndCollection<LenItems<0, 4>, UniqueByKey<ModFourKey>, Infallible> as ArbitraryRule<
            Vec<u16>,
        >>::schema_hint()
        .is_none()
    );
    assert!(
        <Or<Distinct, UniqueByKey<ModFourKey>> as ArbitraryRule<Vec<u16>>>::schema_hint().is_none()
    );
    assert!(
        <Or<UniqueByKey<ModFourKey>, Distinct> as ArbitraryRule<Vec<u16>>>::schema_hint().is_none()
    );
    assert!(
        <All<(Distinct, UniqueByKey<ModFourKey>)> as ArbitraryRule<Vec<u16>>>::schema_hint()
            .is_none()
    );
    assert!(
        <AllLift<
            (
                (LenItems<0, 4>, CollectionLenLift),
                (UniqueByKey<ModFourKey>, IdLift)
            ),
            CollectionError<Infallible>,
        > as ArbitraryRule<Vec<u16>>>::schema_hint()
        .is_none()
    );
    assert!(
        <Any<(UniqueByKey<ModFourKey>, Distinct)> as ArbitraryRule<Vec<u16>>>::schema_hint()
            .is_none()
    );
    assert!(
        <Any<(Distinct, UniqueByKey<ModFourKey>)> as ArbitraryRule<Vec<u16>>>::schema_hint()
            .is_none()
    );
}

#[test]
fn fused_edge_cases_and_any_arities_schema_hooks() {
    type LiftedNum = LiftErr<Within<1, 10>, IdLift, NumericError>;

    // Fused numeric Union (Not), EqualTo, Xor, LiftErr (on right), DurationInRange.
    assert_all_refine::<i32, And<Not<Within<-10, 10>>, Within<-20, 20>>>(24);
    assert_all_refine::<i32, And<Within<0, 5>, EqualTo<1>>>(16);
    assert_all_refine::<i32, And<Within<0, 20>, Xor<Within<0, 5>, Within<10, 15>>>>(24);
    assert_all_refine::<i32, And<Within<5, 20>, LiftedNum>>(24);
    assert_all_refine::<Duration, And<DurationAtLeast<100>, DurationInRange<500, 1_000>>>(24);

    // Fused string rules: NonEmpty, ASCII LenBytes + FirstChar, non-ASCII FirstChar,
    // mixed LenBytes + FirstChar + EachChar, LenChars + LenBytes (various bounds),
    // and multi-byte LenBytes allowing lo == 0.
    assert_all_refine::<String, And<LenChars<0, 8>, NonEmpty>>(24);
    assert_all_refine::<
        String,
        And<LenBytes<1, 8>, All<(FirstChar<IdentStart>, EachChar<AsciiAlphanumeric>)>>,
    >(24);
    assert_all_refine::<
        String,
        All<(
            LenBytes<2, 12>,
            FirstChar<CharLiteral<'é'>>,
            EachChar<NonControl>,
        )>,
    >(24);
    assert_all_refine::<String, All<(LenBytes<0, 12>, FirstChar<IdentStart>, EachChar<NonControl>)>>(
        24,
    );
    assert_all_refine::<String, And<LenChars<1, 4>, LenBytes<1, 8>>>(24);
    assert_all_refine::<String, And<LenChars<3, 4>, LenBytes<2, 8>>>(24);
    assert_all_refine::<String, And<LenBytes<0, 1>, EachChar<CharLiteral<'é'>>>>(16);
}

#[test]
fn direct_mixed_str_schema_first_char_hooks() {
    // Direct str_schema hooks: (None, Some(f)), overlapping (Some(l), Some(r)), and n == 0 with first-char.
    let none_some_first = Schema::intersect(
        Schema::string(
            LenBound::try_new(0, 8).expect("valid"),
            LenUnit::Chars,
            CharSet::full(),
            None,
        ),
        Schema::string(
            LenBound::try_new(1, 8).expect("valid"),
            LenUnit::Bytes,
            CharSet::full(),
            Some(CharSet::single('a')),
        ),
    );
    assert_eq!(
        sample_many(
            &strategy_from_str_schema::<String>(&none_some_first, SizeProfile::FULL_BOUNDARY)
                .expect("some"),
            8,
        )
        .len(),
        8
    );
    let ac = CharSet::from_range(CharRange::try_new('a', 'c').expect("valid"));
    let ab_only = CharSet::from_range(CharRange::try_new('a', 'b').expect("valid"));
    let bc_only = CharSet::from_range(CharRange::try_new('b', 'c').expect("valid"));
    let both_first_overlap = Schema::intersect(
        Schema::string(
            LenBound::try_new(1, 4).expect("valid"),
            LenUnit::Chars,
            ac.clone(),
            Some(ab_only),
        ),
        Schema::string(
            LenBound::try_new(1, 4).expect("valid"),
            LenUnit::Bytes,
            ac,
            Some(bc_only),
        ),
    );
    assert!(
        sample_many(
            &strategy_from_str_schema::<String>(&both_first_overlap, SizeProfile::FULL_BOUNDARY)
                .expect("some"),
            8,
        )
        .iter()
        .all(|s| s.starts_with('b'))
    );
    let zero_first = Schema::string(
        LenBound::try_new(0, 0).expect("valid"),
        LenUnit::Chars,
        CharSet::single('a'),
        Some(CharSet::single('a')),
    );
    let zero_samples = sample_many(
        &strategy_from_str_schema::<String>(&zero_first, SizeProfile::FULL_BOUNDARY).expect("some"),
        4,
    );
    assert!(zero_samples.iter().all(String::is_empty));
}

#[test]
fn direct_mixed_str_schema_bytes_and_empty_intersections() {
    let single_bytes = Schema::string(
        LenBound::try_new(0, 8).expect("valid"),
        LenUnit::Bytes,
        CharSet::full(),
        None,
    );
    let byte_samples = sample_many(
        &strategy_from_str_schema::<String>(&single_bytes, SizeProfile::FULL_BOUNDARY)
            .expect("some"),
        8,
    );
    assert!(byte_samples.iter().all(|s| s.len() <= 8));

    let disjoint_alpha_empty = Schema::intersect(
        Schema::string(
            LenBound::try_new(0, 4).expect("valid"),
            LenUnit::Chars,
            CharSet::single('a'),
            None,
        ),
        Schema::string(
            LenBound::try_new(0, 4).expect("valid"),
            LenUnit::Bytes,
            CharSet::single('b'),
            None,
        ),
    );
    assert!(
        sample_many(
            &strategy_from_str_schema::<String>(&disjoint_alpha_empty, SizeProfile::FULL_BOUNDARY)
                .expect("empty string strategy"),
            4,
        )
        .iter()
        .all(String::is_empty)
    );

    let ab = CharSet::from_range(CharRange::try_new('a', 'b').expect("valid"));
    let disjoint_first_empty = Schema::intersect(
        Schema::string(
            LenBound::try_new(0, 4).expect("valid"),
            LenUnit::Chars,
            ab.clone(),
            Some(CharSet::single('a')),
        ),
        Schema::string(
            LenBound::try_new(0, 4).expect("valid"),
            LenUnit::Bytes,
            ab,
            Some(CharSet::single('b')),
        ),
    );
    assert!(
        sample_many(
            &strategy_from_str_schema::<String>(&disjoint_first_empty, SizeProfile::FULL_BOUNDARY)
                .expect("empty string strategy"),
            4,
        )
        .iter()
        .all(String::is_empty)
    );
}

#[test]
fn collection_fused_hooks_and_overflow_boundaries() {
    type BoundedPosItems = AndCollection<LenItems<1, 4>, AllItems<Within<1, 5>>, NumericError>;
    type StrOr = Or<LenChars<1, 2>, LenChars<5, 6>>;
    type StrOrLift = AndLift<StrOr, IdLift, StrOr, IdLift, [StringError; 2]>;

    // Collection AllItems + AndCollection schema_hint / fused-schema + dedup duplicate branch.
    assert!(<AllItems<Within<1, 5>> as ArbitraryRule<Vec<i32>>>::schema_hint().is_some());
    assert!(<BoundedPosItems as ArbitraryRule<Vec<i32>>>::schema_hint().is_some());
    let coll_schema = Schema::collection(
        LenBound::try_new(1, 4).expect("valid"),
        Some(<Within<3, 5> as SchemaRule<i32>>::schema()),
        false,
        false,
    );
    let all_items_fused =
        <AllItems<Within<1, 10>> as ArbitraryRule<Vec<i32>>>::strategy_from_fused_schema(
            &coll_schema,
            SizeProfile::FULL_BOUNDARY,
        )
        .expect("collection schema");
    let narrowed_samples = sample_many(&all_items_fused, 16);
    assert_eq!(narrowed_samples.len(), 16);
    assert!(
        narrowed_samples
            .iter()
            .all(|v| (1..=4).contains(&v.len()) && v.iter().all(|x| (3..=5).contains(x)))
    );
    assert_eq!(dedup_verified_eq(vec![1_i32, 1, 2]), vec![1, 2]);

    // effective_len_range overflow boundary (lo + default_cap overflows usize).
    let (ov_lo, ov_hi) = effective_len_range(
        usize::MAX.checked_sub(2).expect("valid"),
        usize::MAX,
        SizeProfile::FULL_BOUNDARY,
        64,
        256,
    );
    assert_eq!(ov_lo, usize::MAX.checked_sub(2).expect("valid"));
    assert_eq!(ov_hi, usize::MAX);

    // AndLift, All, and AllLift with non-empty non-fusible Union<Str> schema_hint fall back to prop_filter_map.
    assert_all_refine::<String, StrOrLift>(16);
    assert_all_refine::<String, All<(StrOr, StrOr)>>(16);
    assert_all_refine::<String, AllLift<((StrOr, IdLift), (StrOr, IdLift)), [StringError; 2]>>(16);
}

#[test]
fn any_arities_three_through_eight_schema_hooks() {
    type Any3 = Any<(EqualTo<1>, EqualTo<2>, EqualTo<3>)>;
    type Any4 = Any<(EqualTo<1>, EqualTo<2>, EqualTo<3>, EqualTo<4>)>;
    type Any5 = Any<(EqualTo<1>, EqualTo<2>, EqualTo<3>, EqualTo<4>, EqualTo<5>)>;
    type Any6 = Any<(
        EqualTo<1>,
        EqualTo<2>,
        EqualTo<3>,
        EqualTo<4>,
        EqualTo<5>,
        EqualTo<6>,
    )>;
    type Any7 = Any<(
        EqualTo<1>,
        EqualTo<2>,
        EqualTo<3>,
        EqualTo<4>,
        EqualTo<5>,
        EqualTo<6>,
        EqualTo<7>,
    )>;
    type Any8 = Any<(
        EqualTo<1>,
        EqualTo<2>,
        EqualTo<3>,
        EqualTo<4>,
        EqualTo<5>,
        EqualTo<6>,
        EqualTo<7>,
        EqualTo<8>,
    )>;

    let int_s = <Within<1, 10> as SchemaRule<i32>>::schema();
    assert!(<Any3 as ArbitraryRule<i32>>::schema_hint().is_some());
    assert!(
        <Any3 as ArbitraryRule<i32>>::strategy_from_fused_schema(
            &int_s,
            SizeProfile::FULL_BOUNDARY
        )
        .is_some()
    );
    assert!(<Any4 as ArbitraryRule<i32>>::schema_hint().is_some());
    assert!(
        <Any4 as ArbitraryRule<i32>>::strategy_from_fused_schema(
            &int_s,
            SizeProfile::FULL_BOUNDARY
        )
        .is_some()
    );
    assert!(<Any5 as ArbitraryRule<i32>>::schema_hint().is_some());
    assert!(
        <Any5 as ArbitraryRule<i32>>::strategy_from_fused_schema(
            &int_s,
            SizeProfile::FULL_BOUNDARY
        )
        .is_some()
    );
    assert!(<Any6 as ArbitraryRule<i32>>::schema_hint().is_some());
    assert!(
        <Any6 as ArbitraryRule<i32>>::strategy_from_fused_schema(
            &int_s,
            SizeProfile::FULL_BOUNDARY
        )
        .is_some()
    );
    assert!(<Any7 as ArbitraryRule<i32>>::schema_hint().is_some());
    assert!(
        <Any7 as ArbitraryRule<i32>>::strategy_from_fused_schema(
            &int_s,
            SizeProfile::FULL_BOUNDARY
        )
        .is_some()
    );
    assert!(<Any8 as ArbitraryRule<i32>>::schema_hint().is_some());
    assert!(
        <Any8 as ArbitraryRule<i32>>::strategy_from_fused_schema(
            &int_s,
            SizeProfile::FULL_BOUNDARY
        )
        .is_some()
    );
}

#[test]
#[should_panic(expected = "empty alphabet intersection")]
fn mixed_str_intersection_disjoint_alphabet_panics() {
    let schema = Schema::intersect(
        Schema::string(
            LenBound::try_new(0, 4).expect("valid"),
            LenUnit::Chars,
            CharSet::single('a'),
            None,
        ),
        Schema::string(
            LenBound::try_new(1, 4).expect("valid"),
            LenUnit::Bytes,
            CharSet::single('b'),
            None,
        ),
    );
    drop(strategy_from_str_schema::<String>(
        &schema,
        SizeProfile::FULL_BOUNDARY,
    ));
}

#[test]
#[should_panic(expected = "empty alphabet intersection")]
fn mixed_str_intersection_disjoint_alphabet_nonzero_chars_panics() {
    let schema = Schema::intersect(
        Schema::string(
            LenBound::try_new(1, 4).expect("valid"),
            LenUnit::Chars,
            CharSet::single('a'),
            None,
        ),
        Schema::string(
            LenBound::try_new(0, 4).expect("valid"),
            LenUnit::Bytes,
            CharSet::single('b'),
            None,
        ),
    );
    drop(strategy_from_str_schema::<String>(
        &schema,
        SizeProfile::FULL_BOUNDARY,
    ));
}

#[test]
#[should_panic(expected = "empty first-char intersection")]
fn mixed_str_intersection_disjoint_first_panics() {
    let ab = CharSet::from_range(CharRange::try_new('a', 'b').expect("valid"));
    let schema = Schema::intersect(
        Schema::string(
            LenBound::try_new(0, 4).expect("valid"),
            LenUnit::Chars,
            ab.clone(),
            Some(CharSet::single('a')),
        ),
        Schema::string(
            LenBound::try_new(1, 4).expect("valid"),
            LenUnit::Bytes,
            ab,
            Some(CharSet::single('b')),
        ),
    );
    drop(strategy_from_str_schema::<String>(
        &schema,
        SizeProfile::FULL_BOUNDARY,
    ));
}

#[test]
#[should_panic(expected = "empty first-char intersection")]
fn mixed_str_intersection_disjoint_first_nonzero_chars_panics() {
    let ab = CharSet::from_range(CharRange::try_new('a', 'b').expect("valid"));
    let schema = Schema::intersect(
        Schema::string(
            LenBound::try_new(1, 4).expect("valid"),
            LenUnit::Chars,
            ab.clone(),
            Some(CharSet::single('a')),
        ),
        Schema::string(
            LenBound::try_new(0, 4).expect("valid"),
            LenUnit::Bytes,
            ab,
            Some(CharSet::single('b')),
        ),
    );
    drop(strategy_from_str_schema::<String>(
        &schema,
        SizeProfile::FULL_BOUNDARY,
    ));
}

#[test]
#[should_panic(expected = "minimum bytes 2 exceeds max bytes 1")]
fn mixed_str_intersection_min_bytes_exceeds_max_panics() {
    let schema = Schema::intersect(
        Schema::string(
            LenBound::try_new(1, 4).expect("valid"),
            LenUnit::Chars,
            CharSet::single('é'),
            None,
        ),
        Schema::string(
            LenBound::try_new(0, 1).expect("valid"),
            LenUnit::Bytes,
            CharSet::full(),
            None,
        ),
    );
    drop(strategy_from_str_schema::<String>(
        &schema,
        SizeProfile::FULL_BOUNDARY,
    ));
}

#[test]
#[should_panic(expected = "uninhabited numeric range: 5 > 3")]
fn edge_biased_i128_panics_on_empty_range() {
    drop(edge_biased_i128(5, 3));
}

#[test]
#[should_panic(expected = "uninhabited duration conjunction")]
fn strategy_from_duration_schema_panics_on_negative_interval() {
    let neg_dur =
        Schema::try_interval(IntScalarKind::Duration, Some(-10), Some(-1)).expect("valid");
    drop(strategy_from_duration_schema(&neg_dur));
}

#[test]
fn pure_helpers_edge_points_effective_len_interval_diff_and_dedup() {
    // edge_points_i128 exact boundary sets (no duplicates, includes interior neighbors and 0).
    assert_eq!(edge_points_i128(0, 1), vec![0, 1]);
    assert_eq!(edge_points_i128(0, 2), vec![0, 2, 1]);
    assert_eq!(edge_points_i128(0, 3), vec![0, 3, 1, 2]);
    assert_eq!(edge_points_i128(-5, 5), vec![-5, 5, -4, 4, 0]);
    assert_eq!(edge_points_i128(-5, 0), vec![-5, 0, -4, -1]);
    assert_eq!(edge_points_i128(0, 5), vec![0, 5, 1, 4]);

    // effective_len_range preserves exact_cap verbatim and caps exact_cap + 1.
    assert_eq!(
        effective_len_range(0, 256, SizeProfile::FULL_BOUNDARY, 64, 256),
        (0, 256),
    );
    assert_eq!(
        effective_len_range(0, 257, SizeProfile::FULL_BOUNDARY, 64, 256),
        (0, 64),
    );

    // interval_diff handles touching endpoints and equal start/end boundaries precisely.
    assert_eq!(interval_diff((0, 5), (5, 10)), vec![(0, 4)]);
    assert_eq!(interval_diff((5, 10), (0, 5)), vec![(6, 10)]);
    assert_eq!(interval_diff((0, 10), (0, 5)), vec![(6, 10)]);
    assert_eq!(interval_diff((0, 10), (5, 10)), vec![(0, 4)]);

    // dedup_by_key preserves first representative per key class.
    assert_eq!(
        dedup_by_key::<u16, ModFourKey>(vec![1, 5, 2, 6, 3]),
        vec![1, 2, 3],
    );
}

struct IsNegativePred;

impl ItemPredicate<i32> for IsNegativePred {
    fn matches(item: &i32) -> bool {
        *item < 0
    }
}

#[test]
fn schema_hints_and_non_degenerate_strategies() {
    // Explicit schema_hint contracts for numeric, string, collection, and combinator rules.
    assert_eq!(
        <AtLeast<0> as ArbitraryRule<i32>>::schema_hint(),
        Some(<AtLeast<0> as SchemaRule<i32>>::schema()),
    );
    assert_eq!(
        <AtMost<10> as ArbitraryRule<i32>>::schema_hint(),
        Some(<AtMost<10> as SchemaRule<i32>>::schema()),
    );
    assert_eq!(
        <GreaterThan<0> as ArbitraryRule<i32>>::schema_hint(),
        Some(<GreaterThan<0> as SchemaRule<i32>>::schema()),
    );
    assert_eq!(
        <LessThan<10> as ArbitraryRule<i32>>::schema_hint(),
        Some(<LessThan<10> as SchemaRule<i32>>::schema()),
    );
    assert_eq!(
        <Not<Within<1, 5>> as ArbitraryRule<i32>>::schema_hint(),
        Some(<Not<Within<1, 5>> as SchemaRule<i32>>::schema()),
    );
    assert_eq!(
        <Xor<Within<0, 3>, Within<2, 5>> as ArbitraryRule<i32>>::schema_hint(),
        Some(<Xor<Within<0, 3>, Within<2, 5>> as SchemaRule<i32>>::schema()),
    );
    assert_eq!(
        <NonEmpty as ArbitraryRule<String>>::schema_hint(),
        Some(<NonEmpty as SchemaRule<String>>::schema()),
    );
    assert_eq!(
        <LenItems<1, 4> as ArbitraryRule<Vec<i32>>>::schema_hint(),
        Some(<LenItems<1, 4> as SchemaRule<Vec<i32>>>::schema()),
    );
    assert_eq!(
        <Distinct as ArbitraryRule<Vec<i32>>>::schema_hint(),
        Some(<Distinct as SchemaRule<Vec<i32>>>::schema()),
    );
    assert_eq!(
        <LiftErr<Within<1, 5>, IdLift, NumericError> as ArbitraryRule<i32>>::schema_hint(),
        Some(<Within<1, 5> as SchemaRule<i32>>::schema()),
    );
    assert_eq!(
        <Or<EqualTo<1>, EqualTo<2>> as ArbitraryRule<i32>>::schema_hint(),
        Some(<Or<EqualTo<1>, EqualTo<2>> as SchemaRule<i32>>::schema()),
    );

    // strategy_from_char_set must NOT collapse multi-char or multi-range sets to Just(first.lo()).
    let az = CharSet::from_range(CharRange::try_new('a', 'z').expect("valid"));
    let az_samples = sample_many(&strategy_from_char_set(&az), 32);
    assert!(az_samples.iter().any(|&c| c != 'a'));

    let two_singletons = CharSet::single('a').union(&CharSet::single('z'));
    let two_samples = sample_many(&strategy_from_char_set(&two_singletons), 32);
    assert!(two_samples.contains(&'a') && two_samples.contains(&'z'));

    // str_bytes_strategy with ASCII body and multi-byte first char must respect byte length.
    let mb_first = str_bytes_strategy(2, 2, &CharSet::single('a'), Some(&CharSet::single('é')));
    let mb_samples = sample_many(&mb_first, 16);
    assert!(mb_samples.iter().all(|s| s == "é"));

    // Mixed char+byte length intersection enforces both c_lo > 1 (with c_hi == MAX) and finite c_hi.
    assert_all_refine::<String, And<And<LenChars<0, 2>, LenBytes<1, 10>>, EachChar<AsciiLowerChar>>>(
        32,
    );
    assert_all_refine::<
        String,
        And<And<LenChars<2, { usize::MAX }>, LenBytes<2, 4>>, EachChar<CharLiteral<'é'>>>,
    >(32);

    // Fused Sorted + Distinct + LenItems<2, 4> over u8 exercises dedup_by equality precisely.
    assert_all_refine::<Vec<u8>, And<And<LenItems<2, 4>, Distinct>, Sorted<IdentityKey>>>(32);

    // NoneOf<IsNegativePred> must retain non-negative items (not drop them all).
    let non_neg_samples = sample_many(
        &<NoneOf<IsNegativePred> as ArbitraryRule<Vec<i32>>>::arbitrary_strategy(),
        32,
    );
    assert!(non_neg_samples.iter().any(|v| !v.is_empty()));
    assert!(
        non_neg_samples
            .iter()
            .all(|v| Refined::<Vec<i32>, NoneOf<IsNegativePred>>::try_new(v.clone()).is_ok())
    );
}

#[test]
#[should_panic(expected = "empty first-char intersection")]
fn mixed_str_intersection_single_sided_disjoint_first_panics() {
    let ab = CharSet::from_range(CharRange::try_new('a', 'b').expect("valid"));
    let schema = Schema::intersect(
        Schema::string(
            LenBound::try_new(1, 4).expect("valid"),
            LenUnit::Chars,
            ab,
            Some(CharSet::single('b')),
        ),
        Schema::string(
            LenBound::try_new(1, 4).expect("valid"),
            LenUnit::Bytes,
            CharSet::single('a'),
            None,
        ),
    );
    drop(strategy_from_str_schema::<String>(
        &schema,
        SizeProfile::FULL_BOUNDARY,
    ));
}

#[test]
fn opaque_arbitrary_char_and_constrained_each_char_schema_paths() {
    struct OpaqueVowel;
    impl CharPredicate for OpaqueVowel {
        fn test(c: char) -> bool {
            matches!(c, 'a' | 'e' | 'i' | 'o' | 'u')
        }
    }
    impl ArbitraryChar for OpaqueVowel {
        fn try_char_strategy() -> Option<BoxedStrategy<char>> {
            Some(proptest::sample::select(&['a', 'e', 'i', 'o', 'u'][..]).boxed())
        }
    }

    // Default `char_set_hint()` is `None`, so `EachChar` and `FirstChar` omit
    // `schema_hint()` instead of fabricating a CharSet.
    assert!(OpaqueVowel::char_set_hint().is_none());
    assert!(<EachChar<OpaqueVowel> as ArbitraryRule<String>>::schema_hint().is_none());
    assert!(<FirstChar<OpaqueVowel> as ArbitraryRule<String>>::schema_hint().is_none());

    // `strategy_constrained_by_schema` accepts `LenUnit::Chars` + full alphabet
    // with `first: None`, and returns `None` for byte-unit, restricted-alphabet,
    // first-char-constrained, or non-string schemas.
    let chars_full = Schema::string(
        LenBound::try_new(2, 5).expect("valid"),
        LenUnit::Chars,
        CharSet::full(),
        None,
    );
    let constrained =
        <EachChar<OpaqueVowel> as ArbitraryRule<String>>::strategy_constrained_by_schema(
            &chars_full,
            SizeProfile::FULL_BOUNDARY,
        )
        .expect("Chars + full alphabet + no first must produce a constructive strategy");
    let samples = sample_many(&constrained, 32);
    assert!(samples.iter().all(|s| {
        let len = s.chars().count();
        (2..=5).contains(&len) && s.chars().all(OpaqueVowel::test)
    }));

    let bytes_full = Schema::string(
        LenBound::try_new(2, 5).expect("valid"),
        LenUnit::Bytes,
        CharSet::full(),
        None,
    );
    assert!(
        <EachChar<OpaqueVowel> as ArbitraryRule<String>>::strategy_constrained_by_schema(
            &bytes_full,
            SizeProfile::FULL_BOUNDARY,
        )
        .is_none()
    );

    let chars_narrow = Schema::string(
        LenBound::try_new(2, 5).expect("valid"),
        LenUnit::Chars,
        CharSet::single('a'),
        None,
    );
    assert!(
        <EachChar<OpaqueVowel> as ArbitraryRule<String>>::strategy_constrained_by_schema(
            &chars_narrow,
            SizeProfile::FULL_BOUNDARY,
        )
        .is_none()
    );

    let chars_with_first = Schema::string(
        LenBound::try_new(2, 5).expect("valid"),
        LenUnit::Chars,
        CharSet::full(),
        Some(CharSet::single('a')),
    );
    assert!(
        <EachChar<OpaqueVowel> as ArbitraryRule<String>>::strategy_constrained_by_schema(
            &chars_with_first,
            SizeProfile::FULL_BOUNDARY,
        )
        .is_none()
    );

    assert!(
        <EachChar<OpaqueVowel> as ArbitraryRule<String>>::strategy_constrained_by_schema(
            &Schema::empty(),
            SizeProfile::FULL_BOUNDARY,
        )
        .is_none()
    );

    // Conjunctions with `LenChars` in either operand order succeed constructively.
    assert_all_refine::<String, And<LenChars<2, 6>, EachChar<OpaqueVowel>>>(32);
    assert_all_refine::<String, And<EachChar<OpaqueVowel>, LenChars<2, 6>>>(32);
    assert_all_refine::<String, FirstChar<OpaqueVowel>>(32);
}

#[test]
fn char_either_and_except_preserve_schema_char_set_hints() {
    assert_eq!(
        <CharEither<AsciiLowerChar, AsciiDigit> as ArbitraryChar>::char_set_hint(),
        Some(<CharEither<AsciiLowerChar, AsciiDigit> as SchemaChar>::char_set()),
    );
    assert!(
        <CharEither<AsciiLowerChar, AsciiDigit> as ArbitraryChar>::char_set_hint()
            .flatten()
            .is_some(),
    );
    assert_eq!(
        <CharExcept<AsciiGraphic, AsciiDigit> as ArbitraryChar>::char_set_hint(),
        Some(<CharExcept<AsciiGraphic, AsciiDigit> as SchemaChar>::char_set()),
    );
    assert!(
        <CharExcept<AsciiGraphic, AsciiDigit> as ArbitraryChar>::char_set_hint()
            .flatten()
            .is_some(),
    );
    assert_all_refine::<
        String,
        And<LenChars<1, 6>, EachChar<CharEither<AsciiLowerChar, AsciiDigit>>>,
    >(32);
}
