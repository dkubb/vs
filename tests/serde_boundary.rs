//! Macro-free Layer 4 `serde` integration fixtures over the `vs` facade
//! (`ARC-L4-01`, `VS-CORE-06`, `VS-CORE-07`, `VS-TCB-02`).

#![expect(
    clippy::unwrap_used,
    clippy::disallowed_methods,
    reason = "integration test: unwrap keeps the focus on the facade API"
)]

use core::fmt::{self, Display, Formatter};
use core::net::{IpAddr, Ipv4Addr, SocketAddr};
use core::sync::atomic::{AtomicUsize, Ordering};
use core::time::Duration;
use std::collections::BTreeMap;
use vs::primitive::{
    AllItems, AllKeys, AllMap, AllValues, AndCollection, AtLeast, AtMost, BoundedLine, BoundedText,
    CollectionError, CollectionLenLift, Distinct, DurationAtLeast, DurationAtMost, DurationInRange,
    EachChar, EqualTo, FirstChar, GreaterThan, HostPort, IdentChar, IdentStart, LenBytes, LenChars,
    LenEntries, LenItems, LessThan, Negative, NonEmpty, NonEmptyVec, NonLoopback, NonMulticast,
    NonUnspecified, NonZero, NormalRelativePath, NotEqualTo, NumericError, PathError, Positive,
    RelativePath, Sorted, Within,
};
use vs::transform::{AsciiLowercase, AsciiUppercase, Trim};
use vs::{
    All, And, AndLift, Check, ClosedSet, Filter, IdLift, Model, Opaque, Or, Refined, StableModel,
    TotalMap, deserialize_closed_set, serialize_closed_set,
};

// ─── Handwritten `ClosedSet` for macro-free `ClosedSet` + `TotalMap` serde ──

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Region {
    West,
    East,
}

impl ClosedSet for Region {
    fn members() -> &'static [(&'static str, Self)] {
        &[("west", Self::West), ("east", Self::East)]
    }

    fn index_of(self) -> usize {
        match self {
            Self::West => 0,
            Self::East => 1,
        }
    }

    fn as_str(self) -> &'static str {
        match self {
            Self::West => "west",
            Self::East => "east",
        }
    }
}

#[derive(Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
#[serde(deny_unknown_fields)]
struct ServiceRegion {
    #[serde(with = "vs::boundary::serde::closed_set")]
    region: Region,
}

// ─── Custom `Check<T>` + `Filter<P>` and `Opaque<T>` ────────────────────────

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct OddError;

impl Model for OddError {
    type M = Self;
}

impl Display for OddError {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        f.write_str("value must be even")
    }
}

struct EvenCheck;

impl Check<i32> for EvenCheck {
    type Error = OddError;

    fn check(v: &i32) -> Result<(), OddError> {
        if (*v & 1) == 0 { Ok(()) } else { Err(OddError) }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
struct ForeignId(u64);

struct NonZeroForeign;

impl Check<Opaque<ForeignId>> for NonZeroForeign {
    type Error = OddError;

    fn check(v: &Opaque<ForeignId>) -> Result<(), OddError> {
        if v.0.0 != 0 { Ok(()) } else { Err(OddError) }
    }
}

// ─── Counting element / map value deserializer for overflow abort proof ─────

static ELEMENT_DEC_COUNT: AtomicUsize = AtomicUsize::new(0);
static MAP_VAL_DEC_COUNT: AtomicUsize = AtomicUsize::new(0);

#[derive(Debug, Clone, Copy, PartialEq, Eq, serde::Serialize)]
struct CountedItem(i32);

impl Model for CountedItem {
    type M = i32;
}

impl StableModel for CountedItem {}

impl<'de> serde::Deserialize<'de> for CountedItem {
    fn deserialize<D>(deserializer: D) -> Result<Self, D::Error>
    where
        D: serde::Deserializer<'de>,
    {
        ELEMENT_DEC_COUNT.fetch_add(1, Ordering::Relaxed);
        i32::deserialize(deserializer).map(Self)
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct CountedMapVal(i32);

impl Model for CountedMapVal {
    type M = i32;
}

impl StableModel for CountedMapVal {}

impl<'de> serde::Deserialize<'de> for CountedMapVal {
    fn deserialize<D>(deserializer: D) -> Result<Self, D::Error>
    where
        D: serde::Deserializer<'de>,
    {
        MAP_VAL_DEC_COUNT.fetch_add(1, Ordering::Relaxed);
        i32::deserialize(deserializer).map(Self)
    }
}

#[test]
fn numeric_string_duration_net_path_filter_opaque_round_trip_and_reject() {
    // Numeric
    let n: Refined<i32, Within<0, 100>> = serde_json::from_str("42").unwrap();
    assert_eq!(serde_json::to_string(&n).unwrap(), "42");
    assert!(
        serde_json::from_str::<Refined<i32, Within<0, 100>>>("101")
            .unwrap_err()
            .to_string()
            .contains("not in admissible range")
    );
    let _: Refined<i32, AtLeast<10>> = serde_json::from_str("10").unwrap();
    let _: Refined<i32, AtMost<10>> = serde_json::from_str("10").unwrap();
    let _: Refined<i32, GreaterThan<0>> = serde_json::from_str("1").unwrap();
    let _: Refined<i32, LessThan<0>> = serde_json::from_str("-1").unwrap();
    let _: Refined<i32, EqualTo<7>> = serde_json::from_str("7").unwrap();
    let _: Refined<i32, NotEqualTo<7>> = serde_json::from_str("8").unwrap();
    let _: Refined<i32, NonZero> = serde_json::from_str("-3").unwrap();
    let _: Refined<i32, Positive> = serde_json::from_str("5").unwrap();
    let _: Refined<i32, Negative> = serde_json::from_str("-5").unwrap();

    // String & transformers
    let s: Refined<String, Trim<AsciiLowercase<LenChars<1, 8>>>> =
        serde_json::from_str(r#""  HeLLo  ""#).unwrap();
    assert_eq!(s.as_inner(), "hello");
    assert_eq!(serde_json::to_string(&s).unwrap(), r#""hello""#);
    let upper: Refined<String, AsciiUppercase<NonEmpty>> = serde_json::from_str(r#""ok""#).unwrap();
    assert_eq!(upper.as_inner(), "OK");
    let bytes: Refined<String, LenBytes<1, 4>> = serde_json::from_str(r#""abcd""#).unwrap();
    assert_eq!(bytes.as_inner(), "abcd");
    let ident: Refined<String, And<FirstChar<IdentStart>, EachChar<IdentChar>>> =
        serde_json::from_str(r#""foo_1""#).unwrap();
    assert_eq!(ident.as_inner(), "foo_1");
    let line: Refined<String, BoundedLine<16>> = serde_json::from_str(r#""hello""#).unwrap();
    assert_eq!(line.as_inner(), "hello");
    let text: Refined<String, BoundedText<16>> = serde_json::from_str(r#""a\nb""#).unwrap();
    assert_eq!(text.as_inner(), "a\nb");

    // Borrowed zero-copy `&str`
    let borrowed: Refined<&str, NonEmpty> = serde_json::from_str(r#""borrowed""#).unwrap();
    assert_eq!(*borrowed.as_inner(), "borrowed");

    // Duration
    let dur = Refined::<Duration, DurationInRange<1_000_000_000, 5_000_000_000>>::try_new(
        Duration::from_secs(2),
    )
    .unwrap();
    let dur_json = serde_json::to_string(&dur).unwrap();
    let dur_round: Refined<Duration, DurationInRange<1_000_000_000, 5_000_000_000>> =
        serde_json::from_str(&dur_json).unwrap();
    assert_eq!(dur_round, dur);
    let _: Refined<Duration, DurationAtLeast<1_000_000_000>> =
        serde_json::from_str(&dur_json).unwrap();
    let _: Refined<Duration, DurationAtMost<5_000_000_000>> =
        serde_json::from_str(&dur_json).unwrap();

    // Net
    let ip: Refined<IpAddr, All<(NonLoopback, NonUnspecified, NonMulticast)>> =
        serde_json::from_str(r#""192.0.2.1""#).unwrap();
    assert_eq!(*ip.as_inner(), IpAddr::V4(Ipv4Addr::new(192, 0, 2, 1)));
    assert!(
        serde_json::from_str::<Refined<IpAddr, NonLoopback>>(r#""127.0.0.1""#)
            .unwrap_err()
            .to_string()
            .contains("loopback")
    );
    let sock: Refined<SocketAddr, HostPort<NonLoopback>> =
        serde_json::from_str(r#""192.0.2.1:8080""#).unwrap();
    assert_eq!(sock.as_inner().port(), 8080);

    // Path
    let path: Refined<String, RelativePath> = serde_json::from_str(r#""a/b/c.txt""#).unwrap();
    assert_eq!(path.as_inner(), "a/b/c.txt");
    assert!(
        serde_json::from_str::<Refined<String, RelativePath>>(r#""../escape""#)
            .unwrap_err()
            .to_string()
            .contains("parent")
    );
    let norm_path: Refined<String, NormalRelativePath> =
        serde_json::from_str(r#"".hidden/c.txt""#).unwrap();
    assert_eq!(norm_path.as_inner(), ".hidden/c.txt");
    assert_eq!(
        serde_json::to_string(&norm_path).unwrap(),
        r#"".hidden/c.txt""#
    );
    assert!(
        serde_json::from_str::<Refined<String, NormalRelativePath>>(r#""a/./b""#)
            .unwrap_err()
            .to_string()
            .contains("current directory")
    );

    // Filter<P> & Opaque<T> & Or
    let even: Refined<i32, Filter<EvenCheck>> = serde_json::from_str("8").unwrap();
    assert_eq!(*even.as_inner(), 8);
    assert!(
        serde_json::from_str::<Refined<i32, Filter<EvenCheck>>>("7")
            .unwrap_err()
            .to_string()
            .contains("value must be even")
    );
    let fid: Refined<Opaque<ForeignId>, Filter<NonZeroForeign>> =
        serde_json::from_str("99").unwrap();
    assert_eq!(serde_json::to_string(&fid).unwrap(), "99");
    let either: Refined<i32, Or<EqualTo<1>, EqualTo<2>>> = serde_json::from_str("2").unwrap();
    assert_eq!(*either.as_inner(), 2);
}

#[test]
fn streaming_len_items_and_and_collection_abort_at_max_plus_one() {
    type Bounded = Refined<Vec<CountedItem>, LenItems<1, 3>>;
    type BoundedPos =
        Refined<Vec<i32>, AndCollection<NonEmptyVec<3>, AllItems<Within<1, 10>>, NumericError>>;
    let huge = format!(
        "[{}]",
        (0..2_000)
            .map(|n| n.to_string())
            .collect::<Vec<_>>()
            .join(",")
    );

    ELEMENT_DEC_COUNT.store(0, Ordering::Relaxed);
    let err = serde_json::from_str::<Bounded>(&huge).unwrap_err();
    assert!(
        err.to_string()
            .contains("collection length 4 is out of allowed range")
    );
    // Materialized at most MAX = 3 elements before IgnoredAny probed element 4 and aborted.
    assert_eq!(ELEMENT_DEC_COUNT.load(Ordering::Relaxed), 3);

    // AndCollection forwards leading LenItems streaming bound!
    let ok: BoundedPos = serde_json::from_str("[1, 5, 10]").unwrap();
    assert_eq!(ok.as_inner(), &[1, 5, 10]);
    let over = serde_json::from_str::<BoundedPos>("[1, 2, 3, 999, 999]").unwrap_err();
    assert!(
        over.to_string()
            .contains("collection length 4 is out of allowed range")
    );
    let bad_item = serde_json::from_str::<BoundedPos>("[1, 99]").unwrap_err();
    assert!(bad_item.to_string().contains("index 1"));

    // Distinct & Sorted
    let uniq: Refined<Vec<i32>, And<LenItems<1, 4>, Distinct>> =
        serde_json::from_str("[3, 1, 2]").unwrap();
    assert_eq!(uniq.as_inner(), &[3, 1, 2]);
    let sorted: Refined<Vec<i32>, And<LenItems<1, 4>, Sorted>> =
        serde_json::from_str("[1, 2, 3]").unwrap();
    assert_eq!(sorted.as_inner(), &[1, 2, 3]);

    // `refinement!` with an `error` block over `LenItems<1, 4>` keeps the exact
    // same `MAX = 4` streaming materialization bound and emits the mapped error.
    vs::refinement! {
        /// Counted bounded list verifying error-block streaming DoS protection.
        #[derive(Debug, PartialEq, Eq)]
        CountedBatch: Vec<CountedItem>, LenItems<1, 4>;
        no_proptest;

        /// Flat domain error for [`CountedBatch`].
        #[derive(Clone, Copy)]
        error vs::primitive::CollectionError<core::convert::Infallible> => CountedBatchError {
            /// Count outside `1..=4`.
            vs::primitive::CollectionError::LenOutOfRange { actual } => OutOfRange {
                /// Observed count at abort.
                actual: usize,
            }: "counted batch length {actual} outside 1..=4",
            unreachable vs::primitive::CollectionError::BadItem { .. }
                | vs::primitive::CollectionError::DuplicateKey { .. }
                | vs::primitive::CollectionError::Unsorted { .. }
                | vs::primitive::CollectionError::ForbiddenItem { .. }
                | vs::primitive::CollectionError::NoneMatched,
        }
    }

    ELEMENT_DEC_COUNT.store(0, Ordering::Relaxed);
    let batch_err = serde_json::from_str::<CountedBatch>(&huge).unwrap_err();
    assert!(
        batch_err
            .to_string()
            .contains("counted batch length 5 outside 1..=4"),
        "unexpected error: {batch_err}",
    );
    assert_eq!(ELEMENT_DEC_COUNT.load(Ordering::Relaxed), 4);
    assert_eq!(
        CountedBatch::try_new(vec![CountedItem(1)])
            .unwrap()
            .as_inner(),
        &[CountedItem(1)],
    );
    assert_eq!(
        CountedBatch::try_new(Vec::new()).unwrap_err(),
        CountedBatchError::OutOfRange { actual: 0 },
    );
}

#[test]
fn streaming_len_entries_duplicates_and_abort_at_max_plus_one() {
    type BoundedMap = Refined<BTreeMap<i32, CountedMapVal>, LenEntries<1, 3>>;
    type FullMap = Refined<
        BTreeMap<i32, String>,
        AllMap<(
            LenEntries<1, 2>,
            AllKeys<Within<1, 10>>,
            AllValues<Trim<NonEmpty>>,
        )>,
    >;

    // Duplicate at MAX boundary collapses last-wins and is admitted.
    let dup_ok: Refined<BTreeMap<i32, i32>, LenEntries<1, 3>> =
        serde_json::from_str(r#"{"1":10,"2":20,"3":30,"1":99}"#).unwrap();
    assert_eq!(dup_ok.as_inner().get(&1), Some(&99));
    assert_eq!(dup_ok.as_inner().len(), 3);

    // Huge 500-entry map aborts at MAX + 1 = 4 distinct keys, materializing only 3 values.
    let huge_map = format!(
        "{{{}}}",
        (1..=500)
            .map(|n| format!(r#""{n}":{n}"#))
            .collect::<Vec<_>>()
            .join(",")
    );
    MAP_VAL_DEC_COUNT.store(0, Ordering::Relaxed);
    let err = serde_json::from_str::<BoundedMap>(&huge_map).unwrap_err();
    assert!(err.to_string().contains("map length 4 out of range"));
    assert_eq!(MAP_VAL_DEC_COUNT.load(Ordering::Relaxed), 3);

    // AllMap leading with LenEntries streams first, then checks keys and canonicalises values.
    let parsed: FullMap = serde_json::from_str(r#"{"1":"  hi  ","2":"ok"}"#).unwrap();
    assert_eq!(
        parsed.as_inner(),
        &BTreeMap::from([(1, "hi".to_string()), (2, "ok".to_string())])
    );
    let over = serde_json::from_str::<FullMap>(r#"{"1":"a","2":"b","3":"c"}"#).unwrap_err();
    assert!(over.to_string().contains("map length 3 out of range"));

    // Duplicate-key flood aborts in O(MAX) wire work (2 * MAX = 6 values materialized).
    let dup_flood = format!(
        "{{{}}}",
        (0..500)
            .map(|n| format!(r#""1":{n}"#))
            .collect::<Vec<_>>()
            .join(",")
    );
    MAP_VAL_DEC_COUNT.store(0, Ordering::Relaxed);
    let flood_err = serde_json::from_str::<BoundedMap>(&dup_flood).unwrap_err();
    assert!(
        flood_err
            .to_string()
            .contains("exceeded streaming cap of 6"),
        "unexpected error: {flood_err}",
    );
    assert_eq!(MAP_VAL_DEC_COUNT.load(Ordering::Relaxed), 6);
}

#[test]
fn handwritten_closed_set_and_total_map_serde() {
    let payload = ServiceRegion {
        region: Region::West,
    };
    let json = serde_json::to_string(&payload).unwrap();
    assert_eq!(json, r#"{"region":"west"}"#);
    let round: ServiceRegion = serde_json::from_str(&json).unwrap();
    assert_eq!(round, payload);

    // Direct function helpers
    let mut buf = Vec::new();
    let mut ser = serde_json::Serializer::new(&mut buf);
    serialize_closed_set(&Region::East, &mut ser).unwrap();
    assert_eq!(buf, br#""east""#);
    let mut de = serde_json::Deserializer::from_slice(&buf);
    assert_eq!(
        deserialize_closed_set::<Region, _>(&mut de).unwrap(),
        Region::East
    );

    // TotalMap: declaration order, missing, duplicate, unknown, non-map
    let quotas = TotalMap::try_new([(Region::East, 20_u32), (Region::West, 10)]).unwrap();
    let json = serde_json::to_string(&quotas).unwrap();
    assert_eq!(json, r#"{"west":10,"east":20}"#);
    let round: TotalMap<Region, u32> = serde_json::from_str(&json).unwrap();
    assert_eq!(round, quotas);

    let missing = serde_json::from_str::<TotalMap<Region, u32>>(r#"{"west":10}"#).unwrap_err();
    assert!(
        missing
            .to_string()
            .contains(r#"missing value for key "east""#)
    );

    let dup = serde_json::from_str::<TotalMap<Region, u32>>(r#"{"west":10,"west":11,"east":20}"#)
        .unwrap_err();
    assert!(
        dup.to_string()
            .contains(r#"duplicate value for key "west""#)
    );

    let unknown =
        serde_json::from_str::<TotalMap<Region, u32>>(r#"{"west":10,"north":30,"east":20}"#)
            .unwrap_err();
    assert!(
        unknown
            .to_string()
            .contains(r#"invalid value "north": expected one of "west", "east""#)
    );

    let non_map = serde_json::from_str::<TotalMap<Region, u32>>("[]").unwrap_err();
    assert!(
        non_map
            .to_string()
            .contains("expected a map with exactly one value for each of 2 declared keys")
    );
}

#[cfg(feature = "hex")]
mod or_unreachable_serde {
    use vs::primitive::StringError;
    use vs::{HexFixedLower, Or, refinement};

    refinement! {
        /// SHA-1 (40 hex) or SHA-256 (64 hex) lowercase object ID exercising
        /// `Or<...>` + `unreachable` partial error mapping under `serde`.
        #[derive(Debug, Clone, PartialEq, Eq)]
        ObjectId: String, Or<HexFixedLower<40>, HexFixedLower<64>>;

        /// Flat domain error for [`ObjectId`].
        #[derive(Clone, Copy)]
        error [StringError; 2] => ObjectIdError {
            /// Neither 40-char nor 64-char lowercase hex.
            [
                StringError::BadHexLength { .. } | StringError::BadChar { .. },
                StringError::BadHexLength { .. } | StringError::BadChar { .. },
            ] => Invalid: "expected 40 or 64 lowercase hex characters",
            unreachable [
                StringError::CharCountOutOfRange { .. }
                | StringError::ByteLenOutOfRange { .. }
                | StringError::Empty
                | StringError::BadFirstChar,
                _,
            ]
                | [
                    _,
                    StringError::CharCountOutOfRange { .. }
                    | StringError::ByteLenOutOfRange { .. }
                    | StringError::Empty
                    | StringError::BadFirstChar,
                ],
        }
    }

    #[test]
    fn or_refinement_with_unreachable_arm_round_trips_under_serde() {
        let sha1 = "a".repeat(40);
        let json = format!("\"{sha1}\"");
        let parsed: ObjectId = serde_json::from_str(&json).unwrap();
        assert_eq!(parsed.as_inner(), &sha1);
        assert_eq!(serde_json::to_string(&parsed).unwrap(), json);

        let sha256 = "b".repeat(64);
        let json2 = format!("\"{sha256}\"");
        let parsed2: ObjectId = serde_json::from_str(&json2).unwrap();
        assert_eq!(parsed2.as_inner(), &sha256);

        let err = serde_json::from_str::<ObjectId>("\"not-hex\"").unwrap_err();
        assert!(
            err.to_string()
                .contains("expected 40 or 64 lowercase hex characters")
        );

        let huge_hex = format!(r#""{}""#, "a".repeat(10_000));
        let err_huge = serde_json::from_str::<ObjectId>(&huge_hex).unwrap_err();
        assert!(
            err_huge
                .to_string()
                .contains("expected 40 or 64 lowercase hex characters"),
            "oversized ObjectId must preserve mapped error via bounded StrBytes witness: {err_huge}",
        );
    }
}

#[test]
fn order_independent_streaming_caps_abort_at_max_plus_one() {
    struct PositiveCounted;

    impl Check<CountedItem> for PositiveCounted {
        type Error = OddError;

        fn check(v: &CountedItem) -> Result<(), OddError> {
            if v.0 >= 0 { Ok(()) } else { Err(OddError) }
        }
    }

    struct EvenLenCounted;

    impl Check<Vec<CountedItem>> for EvenLenCounted {
        type Error = CollectionError<core::convert::Infallible>;

        fn check(v: &Vec<CountedItem>) -> Result<(), Self::Error> {
            if v.len().is_multiple_of(2) {
                Ok(())
            } else {
                Err(CollectionError::LenOutOfRange { actual: v.len() })
            }
        }
    }

    type ReversedAndLift = AndLift<
        AllItems<Filter<PositiveCounted>>,
        IdLift,
        LenItems<0, 3>,
        CollectionLenLift,
        CollectionError<OddError>,
    >;
    type ReversedAll = All<(Filter<EvenLenCounted>, LenItems<0, 3>)>;

    let huge = format!(
        "[{}]",
        (1..=500)
            .map(|n| n.to_string())
            .collect::<Vec<_>>()
            .join(",")
    );

    ELEMENT_DEC_COUNT.store(0, Ordering::Relaxed);
    let err =
        serde_json::from_str::<Refined<Vec<CountedItem>, ReversedAndLift>>(&huge).unwrap_err();
    assert!(
        err.to_string()
            .contains("collection length 4 is out of allowed range"),
        "unexpected error: {err}",
    );
    assert_eq!(ELEMENT_DEC_COUNT.load(Ordering::Relaxed), 3);

    let ok: Refined<Vec<CountedItem>, ReversedAndLift> = serde_json::from_str("[1,2,3]").unwrap();
    assert_eq!(
        ok.as_inner(),
        &[CountedItem(1), CountedItem(2), CountedItem(3)]
    );
    assert!(
        serde_json::from_str::<Refined<Vec<CountedItem>, ReversedAndLift>>("[1,-2]")
            .unwrap_err()
            .to_string()
            .contains("index 1")
    );

    ELEMENT_DEC_COUNT.store(0, Ordering::Relaxed);
    let all_err =
        serde_json::from_str::<Refined<Vec<CountedItem>, ReversedAll>>(&huge).unwrap_err();
    assert!(
        all_err
            .to_string()
            .contains("collection length 4 is out of allowed range"),
        "unexpected error: {all_err}",
    );
    assert_eq!(ELEMENT_DEC_COUNT.load(Ordering::Relaxed), 3);
}

#[test]
fn or_disjunction_streaming_caps_and_error_block() {
    use core::convert::Infallible;
    use vs::{Any, VerifiedClone, refinement};

    static OR_ELEMENT_DEC_COUNT: AtomicUsize = AtomicUsize::new(0);

    #[derive(Debug, Clone, Copy, PartialEq, Eq, serde::Serialize)]
    struct CountedOrItem(i32);

    impl Model for CountedOrItem {
        type M = i32;
    }

    impl StableModel for CountedOrItem {}

    impl VerifiedClone for CountedOrItem {
        fn verified_clone(&self) -> Self {
            *self
        }
    }

    impl<'de> serde::Deserialize<'de> for CountedOrItem {
        fn deserialize<D>(deserializer: D) -> Result<Self, D::Error>
        where
            D: serde::Deserializer<'de>,
        {
            OR_ELEMENT_DEC_COUNT.fetch_add(1, Ordering::Relaxed);
            i32::deserialize(deserializer).map(Self)
        }
    }

    type TwoBands = Refined<Vec<CountedOrItem>, Or<LenItems<0, 3>, LenItems<10, 12>>>;
    type ThreeBands =
        Refined<Vec<CountedOrItem>, Any<(LenItems<0, 3>, LenItems<5, 7>, LenItems<10, 12>)>>;

    refinement! {
        /// Banded batch exercising `Or<LenItems, LenItems>` streaming cap + error block.
        #[derive(Debug, PartialEq, Eq)]
        BandedBatch: Vec<CountedOrItem>, Or<LenItems<0, 3>, LenItems<10, 12>>;
        no_proptest;

        /// Flat domain error for [`BandedBatch`].
        #[derive(Clone, Copy)]
        error [CollectionError<Infallible>; 2] => BandedBatchError {
            /// Neither 0..=3 nor 10..=12.
            [
                CollectionError::LenOutOfRange { actual },
                CollectionError::LenOutOfRange { .. },
            ] => OutOfBands {
                /// Observed count at abort or rejection.
                actual: usize,
            }: "banded batch count {actual} outside 0..=3 or 10..=12",
            unreachable [
                CollectionError::BadItem { .. }
                | CollectionError::DuplicateKey { .. }
                | CollectionError::Unsorted { .. }
                | CollectionError::ForbiddenItem { .. }
                | CollectionError::NoneMatched,
                _,
            ]
                | [
                    _,
                    CollectionError::BadItem { .. }
                    | CollectionError::DuplicateKey { .. }
                    | CollectionError::Unsorted { .. }
                    | CollectionError::ForbiddenItem { .. }
                    | CollectionError::NoneMatched,
                ],
        }
    }

    let huge = format!(
        "[{}]",
        (1..=2_000)
            .map(|n| n.to_string())
            .collect::<Vec<_>>()
            .join(",")
    );

    OR_ELEMENT_DEC_COUNT.store(0, Ordering::Relaxed);
    let or_err = serde_json::from_str::<TwoBands>(&huge).unwrap_err();
    assert!(
        or_err
            .to_string()
            .contains("collection length 13 is out of allowed range"),
        "unexpected error: {or_err}",
    );
    assert_eq!(OR_ELEMENT_DEC_COUNT.load(Ordering::Relaxed), 13);

    OR_ELEMENT_DEC_COUNT.store(0, Ordering::Relaxed);
    let any_err = serde_json::from_str::<ThreeBands>(&huge).unwrap_err();
    assert!(
        any_err
            .to_string()
            .contains("collection length 13 is out of allowed range"),
        "unexpected error: {any_err}",
    );
    assert_eq!(OR_ELEMENT_DEC_COUNT.load(Ordering::Relaxed), 13);

    OR_ELEMENT_DEC_COUNT.store(0, Ordering::Relaxed);
    let banded_err = serde_json::from_str::<BandedBatch>(&huge).unwrap_err();
    assert!(
        banded_err
            .to_string()
            .contains("banded batch count 13 outside 0..=3 or 10..=12"),
        "unexpected error: {banded_err}",
    );
    assert_eq!(OR_ELEMENT_DEC_COUNT.load(Ordering::Relaxed), 13);
    assert_eq!(
        serde_json::from_str::<BandedBatch>("[1,2,3]")
            .unwrap()
            .as_inner()
            .len(),
        3,
    );
}

#[test]
fn map_err_streaming_cap_and_nested_error_block() {
    use vs::kernel::laws::Rejected;
    use vs::{MapErr, VerifiedErrorMapper, refinement};

    static MAP_ERR_ELEMENT_DEC_COUNT: AtomicUsize = AtomicUsize::new(0);

    #[derive(Debug, Clone, Copy, PartialEq, Eq, serde::Serialize)]
    struct CountedMapErrItem(i32);

    impl Model for CountedMapErrItem {
        type M = i32;
    }

    impl StableModel for CountedMapErrItem {}

    impl<'de> serde::Deserialize<'de> for CountedMapErrItem {
        fn deserialize<D>(deserializer: D) -> Result<Self, D::Error>
        where
            D: serde::Deserializer<'de>,
        {
            MAP_ERR_ELEMENT_DEC_COUNT.fetch_add(1, Ordering::Relaxed);
            i32::deserialize(deserializer).map(Self)
        }
    }

    #[derive(Debug, Clone, Copy, PartialEq, Eq)]
    struct InnerBatchErr;

    impl Model for InnerBatchErr {
        type M = Self;
    }

    impl Display for InnerBatchErr {
        fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
            f.write_str("inner batch domain error")
        }
    }

    struct InnerBatchMapper;

    impl VerifiedErrorMapper<Vec<CountedMapErrItem>, LenItems<1, 3>> for InnerBatchMapper {
        type Error = InnerBatchErr;

        fn map_error(rejected: Rejected<Vec<CountedMapErrItem>, LenItems<1, 3>>) -> InnerBatchErr {
            let _err = rejected.into_err();
            InnerBatchErr
        }
    }

    type MappedBatch = Refined<Vec<CountedMapErrItem>, MapErr<LenItems<1, 3>, InnerBatchMapper>>;

    refinement! {
        /// Outer wrapper with error block over `MapErr<LenItems<1, 3>, InnerBatchMapper>`.
        #[derive(Debug, PartialEq, Eq)]
        OuterMappedBatch: Vec<CountedMapErrItem>, MapErr<LenItems<1, 3>, InnerBatchMapper>;
        no_proptest;

        /// Flat domain error for [`OuterMappedBatch`].
        #[derive(Clone, Copy)]
        error InnerBatchErr => OuterMappedBatchError {
            /// Wrapped inner domain rejection.
            InnerBatchErr => RejectedBatch: "outer mapped batch rejected",
        }
    }

    let huge = format!(
        "[{}]",
        (1..=2_000)
            .map(|n| n.to_string())
            .collect::<Vec<_>>()
            .join(",")
    );

    MAP_ERR_ELEMENT_DEC_COUNT.store(0, Ordering::Relaxed);
    let mapped_err = serde_json::from_str::<MappedBatch>(&huge).unwrap_err();
    assert!(
        mapped_err.to_string().contains("inner batch domain error"),
        "unexpected error: {mapped_err}",
    );
    assert_eq!(MAP_ERR_ELEMENT_DEC_COUNT.load(Ordering::Relaxed), 4);

    MAP_ERR_ELEMENT_DEC_COUNT.store(0, Ordering::Relaxed);
    let outer_err = serde_json::from_str::<OuterMappedBatch>(&huge).unwrap_err();
    assert!(
        outer_err
            .to_string()
            .contains("outer mapped batch rejected"),
        "unexpected error: {outer_err}",
    );
    assert_eq!(MAP_ERR_ELEMENT_DEC_COUNT.load(Ordering::Relaxed), 4);
}

#[test]
fn normal_relative_path_serde_and_refinement_integration() {
    use vs::boundary::serde::DeserializeRule;
    use vs::refinement;

    refinement! {
        /// Domain wrapper over `NormalRelativePath` exercising `refinement!` serde wiring (`DOG-06`).
        #[derive(Debug, Clone, PartialEq, Eq)]
        SandboxFilePath: String, NormalRelativePath;
        impl AsRef<str>;

        /// Flat domain error for [`SandboxFilePath`].
        #[derive(Clone, Copy)]
        error PathError => SandboxFilePathError {
            /// Path was empty.
            PathError::Empty => Empty: "sandbox path is empty",
            /// Path was absolute.
            PathError::Absolute => Absolute: "sandbox path must be relative",
            /// Path contained a `.` current-directory segment.
            PathError::CurrentDir { index } => CurrentDir {
                /// 0-based segment index.
                index: usize,
            }: "sandbox path segment {index} must not be `.`",
            /// Path contained a `..` parent-traversal segment.
            PathError::ParentTraversal { index } => ParentTraversal {
                /// 0-based segment index.
                index: usize,
            }: "sandbox path segment {index} must not traverse upward",
            /// Path contained an empty segment.
            PathError::EmptySegment { index } => EmptySegment {
                /// 0-based segment index.
                index: usize,
            }: "sandbox path segment {index} is empty",
            /// Path contained a control character.
            PathError::ControlChar { offset } => ControlChar {
                /// UTF-8 byte offset.
                offset: usize,
            }: "sandbox path contains control char at byte {offset}",
            /// Path contained a backslash.
            PathError::Backslash { offset } => Backslash {
                /// UTF-8 byte offset.
                offset: usize,
            }: "sandbox path contains backslash at byte {offset}",
        }
    }

    for valid in ["src/main.rs", ".hidden", ".git/config", "..notes/todo.md"] {
        let json = serde_json::to_string(valid).unwrap();
        let parsed: SandboxFilePath = serde_json::from_str(&json).unwrap();
        assert_eq!(parsed.as_ref(), valid);
        assert_eq!(serde_json::to_string(&parsed).unwrap(), json);

        let borrowed: Refined<&str, NormalRelativePath> = serde_json::from_str(&json).unwrap();
        assert_eq!(*borrowed.as_inner(), valid);
    }

    for (wire, needle) in [
        (r#"".""#, "sandbox path segment 0 must not be `.`"),
        (r#""a/./b""#, "sandbox path segment 1 must not be `.`"),
        (r#""..""#, "sandbox path segment 0 must not traverse upward"),
        (r#""/etc/passwd""#, "sandbox path must be relative"),
        (r#""""#, "sandbox path is empty"),
        (
            r#""a\u0000b""#,
            "sandbox path contains control char at byte 1",
        ),
    ] {
        let err = serde_json::from_str::<SandboxFilePath>(wire).unwrap_err();
        assert!(
            err.to_string().contains(needle),
            "wire {wire}: expected {needle:?} in {err}"
        );
    }

    let mut de = serde_json::Deserializer::from_str(r#""a/./b""#);
    let custom_err =
        <NormalRelativePath as DeserializeRule<'_, String>>::deserialize_refined_with_err(
            &mut de,
            |err| format!("boundary-mapped: {err}"),
        )
        .unwrap_err();
    assert!(
        custom_err
            .to_string()
            .contains("boundary-mapped: path segment 1 is `.` (current directory)")
    );
}

#[cfg(feature = "url-serde")]
#[test]
fn http_url_combinators_enforce_pre_parse_cap_through_public_facade() {
    use url::Url;
    use vs::kernel::laws::Rejected;
    use vs::{HttpUrl, HttpUrlError, MapErr, VerifiedErrorMapper};

    struct HttpsOnly;
    impl Check<Url> for HttpsOnly {
        type Error = HttpUrlError;

        fn check(v: &Url) -> Result<(), HttpUrlError> {
            if v.scheme() == "https" {
                Ok(())
            } else {
                Err(HttpUrlError::UnsupportedScheme)
            }
        }
    }

    #[derive(Debug, Clone, Copy, PartialEq, Eq)]
    struct FacadeUrlErr;
    impl Model for FacadeUrlErr {
        type M = Self;
    }
    impl Display for FacadeUrlErr {
        fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
            f.write_str("facade url rejected")
        }
    }

    struct FacadeUrlMapper;
    impl VerifiedErrorMapper<Url, HttpUrl> for FacadeUrlMapper {
        type Error = FacadeUrlErr;

        fn map_error(rejected: Rejected<Url, HttpUrl>) -> FacadeUrlErr {
            let _err = rejected.into_err();
            FacadeUrlErr
        }
    }

    type TrailingSecureUrl = Refined<Url, And<Filter<HttpsOnly>, HttpUrl>>;
    type MappedUrl = Refined<Url, MapErr<HttpUrl, FacadeUrlMapper>>;
    type OrUrl = Refined<Url, Or<HttpUrl, HttpUrl>>;

    let huge_malformed = format!(r#""not-a-url-{}""#, "a".repeat(10_000));
    for err in [
        serde_json::from_str::<TrailingSecureUrl>(&huge_malformed)
            .unwrap_err()
            .to_string(),
        serde_json::from_str::<MappedUrl>(&huge_malformed)
            .unwrap_err()
            .to_string(),
        serde_json::from_str::<OrUrl>(&huge_malformed)
            .unwrap_err()
            .to_string(),
    ] {
        assert!(
            err.contains("url byte length 10010 exceeds maximum 2048"),
            "expected pre-parse cap error, got: {err}",
        );
    }

    let ok: TrailingSecureUrl = serde_json::from_str(r#""https://example.com/ok""#).unwrap();
    assert_eq!(ok.as_inner().as_str(), "https://example.com/ok");
    let mapped_bad = serde_json::from_str::<MappedUrl>(r#""ftp://example.com/""#).unwrap_err();
    assert!(mapped_bad.to_string().contains("facade url rejected"));
}

#[test]
fn string_rules_enforce_pre_allocation_str_bytes_caps_through_public_facade() {
    use vs::boundary::serde::{DeserializeRule, StreamingCap};
    use vs::kernel::laws::Rejected;
    use vs::primitive::StringError;
    use vs::{MapErr, VerifiedErrorMapper};

    static STR_FILTER_CALLS: AtomicUsize = AtomicUsize::new(0);

    struct FacadeStrCheck;
    impl Check<String> for FacadeStrCheck {
        type Error = StringError;

        fn check(v: &String) -> Result<(), StringError> {
            STR_FILTER_CALLS.fetch_add(1, Ordering::Relaxed);
            if v.starts_with('a') {
                Ok(())
            } else {
                Err(StringError::BadFirstChar)
            }
        }
    }

    #[derive(Debug, Clone, Copy, PartialEq, Eq)]
    struct FacadeStrErr;
    impl Model for FacadeStrErr {
        type M = Self;
    }
    impl Display for FacadeStrErr {
        fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
            f.write_str("facade string rejected")
        }
    }

    struct FacadeStrMapper;
    impl VerifiedErrorMapper<String, LenBytes<0, 32>> for FacadeStrMapper {
        type Error = FacadeStrErr;

        fn map_error(rejected: Rejected<String, LenBytes<0, 32>>) -> FacadeStrErr {
            let _err = rejected.into_err();
            FacadeStrErr
        }
    }

    type TrailingLenBytes = Refined<String, And<Filter<FacadeStrCheck>, LenBytes<0, 32>>>;
    type OrLenBytes = Refined<String, Or<LenBytes<0, 16>, LenBytes<0, 32>>>;
    type MappedLenBytes = Refined<String, MapErr<LenBytes<0, 32>, FacadeStrMapper>>;

    assert_eq!(
        <LenBytes<0, 32> as DeserializeRule<'_, String>>::STREAMING_CAP,
        Some(StreamingCap::StrBytes(32)),
    );
    assert_eq!(
        <LenChars<0, 16> as DeserializeRule<'_, String>>::STREAMING_CAP,
        Some(StreamingCap::StrBytes(64)),
    );

    let huge = format!(r#""!{}""#, "x".repeat(10_000));

    STR_FILTER_CALLS.store(0, Ordering::Relaxed);
    let err = serde_json::from_str::<TrailingLenBytes>(&huge).unwrap_err();
    assert_eq!(STR_FILTER_CALLS.load(Ordering::Relaxed), 0);
    assert!(
        err.to_string()
            .contains("byte length 10001 not in admissible range"),
        "unexpected error: {err}",
    );

    let or_err = serde_json::from_str::<OrLenBytes>(&huge).unwrap_err();
    assert!(
        or_err
            .to_string()
            .contains("byte length 33 not in admissible range"),
        "unexpected error: {or_err}",
    );

    let mapped_err = serde_json::from_str::<MappedLenBytes>(&huge).unwrap_err();
    assert!(
        mapped_err.to_string().contains("facade string rejected"),
        "unexpected error: {mapped_err}",
    );

    let utf8_ok: Refined<String, LenChars<1, 4>> = serde_json::from_str(r#""€€€€""#).unwrap();
    assert_eq!(utf8_ok.as_inner(), "€€€€");
    let borrowed_ok: Refined<&str, LenBytes<1, 8>> = serde_json::from_str(r#""borrowed""#).unwrap();
    assert_eq!(*borrowed_ok.as_inner(), "borrowed");
}

#[test]
fn ascii_case_transformers_preserve_str_bytes_caps_through_public_facade() {
    use vs::boundary::serde::{DeserializeRule, StreamingCap};

    let huge = format!(r#""!{}""#, "x".repeat(10_000));

    assert_eq!(
        <AsciiLowercase<LenBytes<1, 32>> as DeserializeRule<'_, String>>::STREAMING_CAP,
        Some(StreamingCap::StrBytes(32)),
    );
    assert_eq!(
        <AsciiUppercase<LenChars<1, 16>> as DeserializeRule<'_, String>>::STREAMING_CAP,
        Some(StreamingCap::StrBytes(64)),
    );
    let lowered: Refined<String, AsciiLowercase<LenBytes<1, 32>>> =
        serde_json::from_str(r#""HeLLo""#).unwrap();
    assert_eq!(lowered.as_inner(), "hello");
    let lowered_over =
        serde_json::from_str::<Refined<String, AsciiLowercase<LenBytes<1, 32>>>>(&huge)
            .unwrap_err();
    assert!(
        lowered_over
            .to_string()
            .contains("byte length 10001 not in admissible range"),
        "unexpected error: {lowered_over}",
    );
    #[cfg(feature = "hex")]
    {
        use vs::primitive::HexFixedNormalized;
        assert_eq!(
            <HexFixedNormalized<8> as DeserializeRule<'_, String>>::STREAMING_CAP,
            Some(StreamingCap::StrBytes(8)),
        );
        let hex_ok: Refined<String, HexFixedNormalized<8>> =
            serde_json::from_str(r#""DeAdBeEf""#).unwrap();
        assert_eq!(hex_ok.as_inner(), "deadbeef");
        let hex_over =
            serde_json::from_str::<Refined<String, HexFixedNormalized<8>>>(&huge).unwrap_err();
        assert!(
            hex_over
                .to_string()
                .contains("hex string length 10001 does not match expected length"),
            "unexpected error: {hex_over}",
        );
    }
}
