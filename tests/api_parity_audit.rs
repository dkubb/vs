//! Complete `ARC-MIG-01` public-API parity audit, exhaustive per-rule
//! admit/reject + `admitted_set!` corpus, and mechanical zero-production-test-switches
//! and zero-boundary-`from_proven` audit (`VS-TEST-01`, `VS-GATE-01`, `ARC-MIG-01`,
//! `ARC-TEST-01`).

#![expect(
    clippy::unwrap_used,
    clippy::disallowed_methods,
    clippy::too_many_lines,
    clippy::cognitive_complexity,
    clippy::items_after_statements,
    reason = "exhaustive API parity & admit/reject corpus integration test suite"
)]

use core::cmp::Ordering;
use core::convert::Infallible;
use core::mem::{align_of, size_of};
use core::net::{IpAddr, Ipv4Addr, Ipv6Addr, SocketAddr};
use core::num::NonZeroUsize;
use core::time::Duration;
use std::borrow::Cow;
use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};

use vs::algebra::{BranchKind, BranchList, LabelSet, StrictlySeparatedRanges};
use vs::primitive::float_bits::{FloatBitsError, NonNanCanonicalF64, NonNanCanonicalF64Rule};
use vs::primitive::pure_engines::{DateTimeTicksBound, TICKS_PER_SECOND};
use vs::primitive::{AsciiLowercase as PredAsciiLowercase, AsciiUppercase as PredAsciiUppercase};
use vs::transform::{AsciiLowercase as TxAsciiLowercase, AsciiUppercase as TxAsciiUppercase};
use vs::{
    All, AllItems, AllKeys, AllLift, AllMap, AllValues, And, AndCollection, AndLift, Any, AnyOf,
    Ascii, AsciiAlphabetic, AsciiAlphanumeric, AsciiDigit, AsciiGraphic, AtLeast, AtMost,
    BoundedLine, BoundedText, CRATE_NAME, CharEither, CharExcept, CharLiteral, CharPredicate,
    CharRange, CharSet, Check, ClosedSet, ClosedSetError, ClosedSetTableError, CollectionError,
    CollectionLenLift, DATETIME_TICKS_PER_SECOND, DURATION_MAX_NANOS, Distinct, DurationAtLeast,
    DurationAtMost, DurationError, DurationInRange, EachChar, EqualTo, Filter, Finite, FirstChar,
    FloatError, GreaterThan, HostPort, IdLift, IdentChar, IdentDashChar, IdentStart, IdentityKey,
    InClosedRange, IndexBelow, IndexError, ItemPredicate, KeyFn, LenBound, LenBytes, LenChars,
    LenEntries, LenItems, LessThan, LiftErr, MapErr, MapError, MapKeyLift, MapLenLift, MapValLift,
    Model, NANOS_PER_SEC, Negative, NetError, NonControl, NonEmpty, NonEmptyVec, NonLoopback,
    NonMulticast, NonUnspecified, NonZero, NoneOf, Not, NotEqualTo, NotInfinite, NotNan, Numeric,
    NumericError, Opaque, Or, PathError, Positive, PrintableLine, PrintableMultiline, PushError,
    Refined, Rejected, RelativePath, Rule, Schema, SchemaChar, SchemaInterval, SchemaRule,
    SizeProfile, Sorted, StableModel, StringError, TotalMap, TotalMapError, Trim, UniqueByKey,
    VerifiedClone, VerifiedErrorMapper, Within, Xor, admitted_set, closed_set, record, refinement,
    verify_table,
};

// ─────────────────────────────────────────────────────────────────────────────
// Helper fixtures for custom Check / KeyFn / ItemPredicate / ErrorMapper / ClosedSet
// ─────────────────────────────────────────────────────────────────────────────

struct EvenCheck;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct NotEvenError(i32);

impl Model for NotEvenError {
    type M = Self;
}

impl StableModel for NotEvenError {}

impl Check<i32> for EvenCheck {
    type Error = NotEvenError;

    fn check(v: &i32) -> Result<(), NotEvenError> {
        if v & 1 == 0 {
            Ok(())
        } else {
            Err(NotEvenError(*v))
        }
    }
}

#[cfg(feature = "proptest")]
impl vs::ArbitraryCheck<i32> for EvenCheck {
    type Strategy = proptest::strategy::Just<i32>;

    fn arbitrary_strategy() -> Self::Strategy {
        proptest::strategy::Just(4)
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct MappedNumericErr(i128);

impl Model for MappedNumericErr {
    type M = Self;
}

impl StableModel for MappedNumericErr {}

struct NumericToMapped;

impl VerifiedErrorMapper<i32, Within<1, 10>> for NumericToMapped {
    type Error = MappedNumericErr;

    fn map_error(rejected: Rejected<i32, Within<1, 10>>) -> MappedNumericErr {
        let NumericError::OutOfRange { value } = rejected.into_err();
        MappedNumericErr(value)
    }
}

struct IsZeroPred;

impl ItemPredicate<i32> for IsZeroPred {
    fn matches(item: &i32) -> bool {
        *item == 0
    }
}

#[cfg(feature = "proptest")]
impl vs::ArbitraryPredicate<i32> for IsZeroPred {
    fn try_matching_strategy() -> Option<proptest::strategy::BoxedStrategy<i32>> {
        use proptest::strategy::Strategy as _;
        Some(proptest::strategy::Just(0).boxed())
    }
}

struct StrLenKey;

impl KeyFn<&str> for StrLenKey {
    type Key = usize;

    fn keys_eq(a: &&str, b: &&str) -> bool {
        a.len() == b.len()
    }

    fn keys_cmp(a: &&str, b: &&str) -> Ordering {
        a.len().cmp(&b.len())
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct ThirdPartyUuid {
    hi: u64,
    lo: u64,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct NilUuidError;

impl Model for NilUuidError {
    type M = Self;
}

impl StableModel for NilUuidError {}

struct NonNilUuid;

impl Check<Opaque<ThirdPartyUuid>> for NonNilUuid {
    type Error = NilUuidError;

    fn check(v: &Opaque<ThirdPartyUuid>) -> Result<(), NilUuidError> {
        if v.0.hi == 0 && v.0.lo == 0 {
            Err(NilUuidError)
        } else {
            Ok(())
        }
    }
}

closed_set! {
    /// Closed-set witness for `ARC-MIG-01` parity checks.
    pub enum AuditColor {
        /// Red channel.
        Red = "red",
        /// Green channel.
        Green = "green",
        /// Blue channel.
        Blue = "blue",
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum EmptyManualSet {}

impl ClosedSet for EmptyManualSet {
    fn members() -> &'static [(&'static str, Self)] {
        &[]
    }

    fn member_at(_index: usize) -> Option<(&'static str, Self)> {
        None
    }

    fn index_of(self) -> usize {
        match self {}
    }

    fn as_str(self) -> &'static str {
        match self {}
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum DupWireManualSet {
    A,
    B,
}

impl ClosedSet for DupWireManualSet {
    fn members() -> &'static [(&'static str, Self)] {
        &[("same", Self::A), ("same", Self::B)]
    }

    fn member_at(index: usize) -> Option<(&'static str, Self)> {
        Self::members().get(index).copied()
    }

    fn index_of(self) -> usize {
        match self {
            Self::A => 0,
            Self::B => 1,
        }
    }

    fn as_str(self) -> &'static str {
        "same"
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum DupVariantManualSet {
    Only,
}

impl ClosedSet for DupVariantManualSet {
    fn members() -> &'static [(&'static str, Self)] {
        &[("one", Self::Only), ("two", Self::Only)]
    }

    fn member_at(index: usize) -> Option<(&'static str, Self)> {
        Self::members().get(index).copied()
    }

    fn index_of(self) -> usize {
        0
    }

    fn as_str(self) -> &'static str {
        "one"
    }
}

refinement! {
    /// Sample named refinement for `ARC-MIG-01` parity checks.
    #[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
    pub AuditPort: u16, Within<1, 65_000>;
    const try_new;
    verified(Clone, Eq, Ord);
}

record! {
    /// Sample product record for `ARC-MIG-01` parity checks.
    #[derive(Debug, Clone, Copy, PartialEq, Eq)]
    pub struct AuditRange {
        /// Inclusive lower bound.
        lo: u32,
        /// Inclusive upper bound.
        hi: u32,
    }

    rule(lo, hi) {
        if *lo <= *hi {
            Ok(())
        } else {
            Err(AuditRangeError::Inverted)
        }
    }

    /// Rejection error for [`AuditRange`].
    #[derive(Clone, Copy)]
    error AuditRangeError {
        /// Lower bound exceeded upper bound.
        Inverted => "lo must not exceed hi",
    }
}

/// Const-callable accessor proving `Refined::as_inner` remains `const fn` (`ARC-MIG-01`).
const fn read_port_const(p: Refined<u16, Within<1, 65_000>>) -> u16 {
    *p.as_inner()
}

/// Const-constructed `AuditPort` proving `const try_new` + `const as_inner`.
const CONST_HTTPS_PORT: u16 = match AuditPort::try_new(443) {
    Ok(p) => *p.as_inner(),
    Err(_) => 0,
};

// ─────────────────────────────────────────────────────────────────────────────
// Section A: Complete `ARC-MIG-01` Legacy Public-API Parity Audit
// ─────────────────────────────────────────────────────────────────────────────

#[test]
fn arc_mig_01_rename_kernel_const_as_inner_accepts_and_char_predicate_test() {
    // 1. Rename: `vs`, `vs_core`
    assert_eq!(CRATE_NAME, "vs-core");
    assert_eq!(vs_core::CRATE_NAME, "vs-core");

    // 2. `Refined::as_inner` (`const fn`) + `const try_new`
    assert_eq!(CONST_HTTPS_PORT, 443);
    let port: Refined<u16, Within<1, 65_000>> = Refined::try_new(8080).unwrap();
    assert_eq!(read_port_const(port), 8080);

    // 3. `Rule::accepts`
    assert!(<Within<1, 10> as Rule<u8>>::accepts(5));
    assert!(!<Within<1, 10> as Rule<u8>>::accepts(0));
    assert!(<NonEmpty as Rule<&str>>::accepts("ok"));
    assert!(!<NonEmpty as Rule<&str>>::accepts(""));

    // 4. `CharPredicate::test`
    assert!(<AsciiAlphanumeric as CharPredicate>::test('Z'));
    assert!(!<AsciiAlphanumeric as CharPredicate>::test('-'));
    assert!(<PrintableLine as CharPredicate>::test(' '));
    assert!(!<PrintableLine as CharPredicate>::test('\n'));
    assert!(<PrintableMultiline as CharPredicate>::test('\n'));

    // 5. `Opaque<T>` zero-cost transparent wrapper + `Check<T>` + `Filter<P>`
    assert_eq!(
        size_of::<Opaque<ThirdPartyUuid>>(),
        size_of::<ThirdPartyUuid>()
    );
    assert_eq!(
        align_of::<Opaque<ThirdPartyUuid>>(),
        align_of::<ThirdPartyUuid>()
    );
    let raw_id = Opaque(ThirdPartyUuid { hi: 1, lo: 2 });
    let refined_id =
        Refined::<Opaque<ThirdPartyUuid>, Filter<NonNilUuid>>::try_new(raw_id).unwrap();
    let cloned_id = refined_id.verified_clone();
    assert_eq!(cloned_id, refined_id);
    assert_eq!(
        Refined::<Opaque<ThirdPartyUuid>, Filter<NonNilUuid>>::try_new(Opaque(ThirdPartyUuid {
            hi: 0,
            lo: 0,
        })),
        Err(NilUuidError),
    );
}

#[test]
fn arc_mig_01_closed_set_verify_table_total_map_and_push_error() {
    // 6. `ClosedSet::members()`, `closed_set::verify_table`, `TotalMap::try_get`
    assert_eq!(AuditColor::members().len(), 3);
    assert_eq!(AuditColor::COUNT, 3);
    assert_eq!(vs::closed_set::verify_table::<AuditColor>(), Ok(()));
    assert_eq!(verify_table::<AuditColor>(), Ok(()));
    assert_eq!(
        vs::closed_set::verify_table::<EmptyManualSet>(),
        Err(ClosedSetTableError::EmptyTable),
    );
    assert_eq!(
        vs::closed_set::verify_table::<DupWireManualSet>(),
        Err(ClosedSetTableError::DuplicateWire {
            first: 0,
            second: 1,
            wire: "same",
        }),
    );
    assert_eq!(
        vs::closed_set::verify_table::<DupVariantManualSet>(),
        Err(ClosedSetTableError::DuplicateVariant {
            first: 0,
            second: 1,
        }),
    );

    let map = TotalMap::<AuditColor, u8>::from_fn(|c| match c {
        AuditColor::Red => 1,
        AuditColor::Green => 2,
        AuditColor::Blue => 3,
    });
    assert_eq!(map.get(AuditColor::Green), &2);
    assert_eq!(map.try_get(AuditColor::Blue), Some(&3));
    assert_eq!(map[AuditColor::Red], 1);

    let err: ClosedSetError<AuditColor> = "purple".parse::<AuditColor>().unwrap_err();
    assert_eq!(err.value(), "purple");
    assert_eq!(
        TotalMap::<AuditColor, u8>::try_new([(AuditColor::Red, 1)]),
        Err(TotalMapError::MissingKey {
            key: AuditColor::Green,
        }),
    );

    // 7. `Refined::try_push` / `try_extend` with `PushError<P>` (`CapacityFull` vs `AllocFailed`)
    let mut xs: Refined<Vec<u8>, LenItems<1, 2>> = Refined::try_new(vec![10]).unwrap();
    xs.try_push(20).unwrap();
    assert_eq!(xs.as_inner().as_slice(), &[10, 20]);
    assert_eq!(
        xs.try_push(30),
        Err(PushError::CapacityFull {
            payload: 30,
            max: 2,
        }),
    );
    // Receiver preserved intact on overflow.
    assert_eq!(xs.as_inner().as_slice(), &[10, 20]);

    let mut ys: Refined<Vec<u8>, LenItems<0, 2>> = Refined::try_new(vec![1]).unwrap();
    assert_eq!(
        ys.try_extend(vec![2, 3]),
        Err(PushError::CapacityFull {
            payload: vec![2, 3],
            max: 2,
        }),
    );
    assert_eq!(ys.as_inner().as_slice(), &[1]);
    ys.try_extend(vec![2]).unwrap();
    assert_eq!(ys.as_inner().as_slice(), &[1, 2]);
    // Verify `AllocFailed` variant exists on `PushError`.
    let alloc_variant: PushError<u8> = PushError::AllocFailed { payload: 9 };
    assert!(matches!(
        alloc_variant,
        PushError::AllocFailed { payload: 9 }
    ));
}

#[test]
fn arc_mig_01_numeric_nonzero_usize_borrowed_collections_string_aliases_and_ticks() {
    // 8. `Numeric` including `NonZeroUsize`
    let nz_five = NonZeroUsize::new(5).unwrap();
    let nz_one = NonZeroUsize::new(1).unwrap();
    assert_eq!(nz_five.to_i128(), 5);
    assert_eq!(
        *Refined::<NonZeroUsize, Within<2, 10>>::try_new(nz_five)
            .unwrap()
            .as_inner(),
        nz_five,
    );
    assert_eq!(
        Refined::<NonZeroUsize, Within<2, 10>>::try_new(nz_one),
        Err(NumericError::OutOfRange { value: 1 }),
    );

    // 9. Borrowed non-`'static` `Distinct`, `Sorted<K>`, `UniqueByKey<K>`
    let owned_a = String::from("alpha");
    let owned_b = String::from("beta");
    let owned_c = String::from("gamma");
    let a = owned_a.as_str();
    let b = owned_b.as_str();
    let c = owned_c.as_str();
    let distinct = Refined::<Vec<&str>, Distinct>::try_new(vec![a, b, c]).unwrap();
    assert_eq!(distinct.as_inner().as_slice(), &[a, b, c]);
    assert_eq!(
        Refined::<Vec<&str>, Distinct>::try_new(vec![a, b, a]),
        Err(CollectionError::DuplicateKey { index: 2 }),
    );

    let sorted = Refined::<Vec<&str>, Sorted<IdentityKey>>::try_new(vec![a, b, c]).unwrap();
    assert_eq!(sorted.as_inner().as_slice(), &[a, b, c]);
    assert_eq!(
        Refined::<Vec<&str>, Sorted<IdentityKey>>::try_new(vec![b, a]),
        Err(CollectionError::Unsorted { index: 1 }),
    );

    let unique = Refined::<Vec<&str>, UniqueByKey<StrLenKey>>::try_new(vec!["a", "bb"]).unwrap();
    assert_eq!(unique.as_inner().as_slice(), &["a", "bb"]);
    assert_eq!(
        Refined::<Vec<&str>, UniqueByKey<StrLenKey>>::try_new(vec!["a", "x"]),
        Err(CollectionError::DuplicateKey { index: 1 }),
    );

    // 10. `BoundedLine`, `BoundedText`, `PrintableLine`, `PrintableMultiline`, `SizeProfile`, `SchemaInterval`, `SchemaChar`
    let line = Refined::<String, BoundedLine<16>>::try_new(String::from("hello world")).unwrap();
    assert_eq!(line.as_inner(), "hello world");
    assert_eq!(
        Refined::<String, BoundedLine<16>>::try_new(String::from("a\nb")),
        Err(StringError::BadChar { offset: 1 }),
    );

    let text = Refined::<String, BoundedText<16>>::try_new(String::from("a\nb")).unwrap();
    assert_eq!(text.as_inner(), "a\nb");
    assert_eq!(
        Refined::<String, BoundedText<16>>::try_new(String::from("a\0b")),
        Err(StringError::BadChar { offset: 1 }),
    );

    let profile = SizeProfile::full_boundary();
    assert_eq!(profile.min_len(), 0);
    assert_eq!(
        <Within<1, 5> as SchemaInterval<i32>>::interval_bounds(),
        (Some(1), Some(5)),
    );
    assert_ne!(<Within<1, 5> as SchemaRule<i32>>::schema(), Schema::empty(),);
    assert!(<PrintableLine as SchemaChar>::char_set().is_some());

    // 11. `DateTime` `2_000_000_000` ticks/sec order (`DateTimeTicksBound`)
    assert_eq!(DATETIME_TICKS_PER_SECOND, 2_000_000_000);
    assert_eq!(TICKS_PER_SECOND, 2_000_000_000);
    let bound = DateTimeTicksBound::try_from_whole_seconds(1_000, 1_001).unwrap();
    // Leap second `1_999_999_999` ns at second 1_000 lies strictly before whole second 1_001.
    assert_eq!(bound.check_timestamp(1_000, 1_999_999_999), Ok(()));
    // Sub-second overshoot `(1_001, 1)` is strictly after whole second 1_001.
    let _overshoot_err = bound.check_timestamp(1_001, 1).unwrap_err();

    // 12. `RelativePath` exact byte-offset and segment-index errors + `.` acceptance
    assert_eq!(
        *Refined::<&str, RelativePath>::try_new("./a/./b")
            .unwrap()
            .as_inner(),
        "./a/./b",
    );
    assert_eq!(
        Refined::<&str, RelativePath>::try_new(""),
        Err(PathError::Empty),
    );
    assert_eq!(
        Refined::<&str, RelativePath>::try_new("a\\b"),
        Err(PathError::Backslash { offset: 1 }),
    );
    assert_eq!(
        Refined::<&str, RelativePath>::try_new("a\0b"),
        Err(PathError::ControlChar { offset: 1 }),
    );
    assert_eq!(
        Refined::<&str, RelativePath>::try_new("/etc/passwd"),
        Err(PathError::Absolute),
    );
    assert_eq!(
        Refined::<&str, RelativePath>::try_new("C:foo"),
        Err(PathError::Absolute),
    );
    assert_eq!(
        Refined::<&str, RelativePath>::try_new("a/../b"),
        Err(PathError::ParentTraversal { index: 1 }),
    );
    assert_eq!(
        Refined::<&str, RelativePath>::try_new("a//b"),
        Err(PathError::EmptySegment { index: 1 }),
    );

    // 13. Named `record!` parity
    let rec = AuditRange::try_new(2, 9).unwrap();
    assert_eq!(*rec.lo(), 2);
    assert_eq!(*rec.hi(), 9);
    assert_eq!(AuditRange::try_new(9, 2), Err(AuditRangeError::Inverted));
}

// ─────────────────────────────────────────────────────────────────────────────
// Section B: Exhaustive Per-Rule Admit/Reject Corpus + `admitted_set!`
// ─────────────────────────────────────────────────────────────────────────────

#[test]
fn corpus_kernel_and_composition_rules() {
    // Filter<P>
    assert_eq!(
        *Refined::<i32, Filter<EvenCheck>>::try_new(4)
            .unwrap()
            .as_inner(),
        4,
    );
    assert_eq!(
        Refined::<i32, Filter<EvenCheck>>::try_new(3),
        Err(NotEvenError(3)),
    );
    assert_eq!(
        admitted_set!(i32, Filter<EvenCheck>),
        "opaque (hand-written refine)",
    );

    // And<A, B>
    assert_eq!(
        *Refined::<i32, And<AtLeast<1>, AtMost<5>>>::try_new(3)
            .unwrap()
            .as_inner(),
        3,
    );
    assert_eq!(
        Refined::<i32, And<AtLeast<1>, AtMost<5>>>::try_new(0),
        Err(NumericError::OutOfRange { value: 0 }),
    );
    assert_ne!(
        admitted_set!(i32, And<AtLeast<1>, AtMost<5>>),
        "opaque (hand-written refine)",
    );

    // Or<A, B>
    assert_eq!(
        *Refined::<i32, Or<EqualTo<1>, EqualTo<9>>>::try_new(9)
            .unwrap()
            .as_inner(),
        9,
    );
    assert_eq!(
        Refined::<i32, Or<EqualTo<1>, EqualTo<9>>>::try_new(5),
        Err([
            NumericError::OutOfRange { value: 5 },
            NumericError::OutOfRange { value: 5 },
        ]),
    );
    assert_ne!(
        admitted_set!(i32, Or<EqualTo<1>, EqualTo<9>>),
        "opaque (hand-written refine)",
    );

    // All<(R1, R2, ...)>
    type All3 = All<(AtLeast<1>, AtMost<10>, NotEqualTo<5>)>;
    assert_eq!(*Refined::<i32, All3>::try_new(4).unwrap().as_inner(), 4);
    assert_eq!(
        Refined::<i32, All3>::try_new(5),
        Err(NumericError::OutOfRange { value: 5 }),
    );
    assert_ne!(admitted_set!(i32, All3), "opaque (hand-written refine)");

    // Any<(R1, R2, ...)>
    type Any3 = Any<(EqualTo<1>, EqualTo<3>, EqualTo<7>)>;
    assert_eq!(*Refined::<i32, Any3>::try_new(7).unwrap().as_inner(), 7);
    assert_eq!(
        Refined::<i32, Any3>::try_new(4),
        Err([
            NumericError::OutOfRange { value: 4 },
            NumericError::OutOfRange { value: 4 },
            NumericError::OutOfRange { value: 4 },
        ]),
    );
    assert_ne!(admitted_set!(i32, Any3), "opaque (hand-written refine)");

    // Not<R>
    assert_eq!(
        *Refined::<i32, Not<EqualTo<0>>>::try_new(-1)
            .unwrap()
            .as_inner(),
        -1,
    );
    assert_eq!(
        Refined::<i32, Not<EqualTo<0>>>::try_new(0),
        Err(NumericError::OutOfRange { value: 0 }),
    );
    assert_ne!(
        admitted_set!(i32, Not<EqualTo<0>>),
        "opaque (hand-written refine)",
    );

    // Xor<A, B>
    type XorBand = Xor<Within<0, 10>, Within<5, 15>>;
    assert_eq!(*Refined::<i32, XorBand>::try_new(2).unwrap().as_inner(), 2);
    assert_eq!(
        Refined::<i32, XorBand>::try_new(7),
        Err(NumericError::OutOfRange { value: 7 }),
    );
    assert_ne!(admitted_set!(i32, XorBand), "opaque (hand-written refine)");

    // MapErr<R, M>
    assert_eq!(
        *Refined::<i32, MapErr<Within<1, 10>, NumericToMapped>>::try_new(10)
            .unwrap()
            .as_inner(),
        10,
    );
    assert_eq!(
        Refined::<i32, MapErr<Within<1, 10>, NumericToMapped>>::try_new(11),
        Err(MappedNumericErr(11)),
    );
    assert_ne!(
        admitted_set!(i32, MapErr<Within<1, 10>, NumericToMapped>),
        "opaque (hand-written refine)",
    );

    // LiftErr<R, L, E>, AndLift, AllLift
    type LiftedLen = LiftErr<LenItems<1, 3>, CollectionLenLift, CollectionError<NumericError>>;
    assert_eq!(
        Refined::<Vec<i32>, LiftedLen>::try_new(vec![1])
            .unwrap()
            .as_inner()
            .as_slice(),
        &[1],
    );
    assert_eq!(
        Refined::<Vec<i32>, LiftedLen>::try_new(vec![]),
        Err(CollectionError::LenOutOfRange { actual: 0 }),
    );

    type BoundedPos = AndLift<
        LenItems<1, 2>,
        CollectionLenLift,
        AllItems<Positive>,
        IdLift,
        CollectionError<NumericError>,
    >;
    assert_eq!(
        Refined::<Vec<i32>, BoundedPos>::try_new(vec![1, 2])
            .unwrap()
            .as_inner()
            .as_slice(),
        &[1, 2],
    );
    assert_eq!(
        Refined::<Vec<i32>, BoundedPos>::try_new(vec![1, 0]),
        Err(CollectionError::BadItem {
            index: 1,
            source: NumericError::OutOfRange { value: 0 },
        }),
    );
    assert_ne!(
        admitted_set!(Vec<i32>, BoundedPos),
        "opaque (hand-written refine)",
    );

    type AllLiftedMap = AllLift<
        (
            (LenEntries<1, 2>, MapLenLift),
            (AllKeys<Positive>, MapKeyLift),
            (AllValues<NonEmpty>, MapValLift),
        ),
        MapError<NumericError, StringError>,
    >;
    let mut ok_map = BTreeMap::new();
    ok_map.insert(5_i32, String::from("ok"));
    assert_eq!(
        Refined::<BTreeMap<i32, String>, AllLiftedMap>::try_new(ok_map.clone())
            .unwrap()
            .into_inner(),
        ok_map,
    );
    let mut bad_map = BTreeMap::new();
    bad_map.insert(5_i32, String::new());
    assert_eq!(
        Refined::<BTreeMap<i32, String>, AllLiftedMap>::try_new(bad_map),
        Err(MapError::BadValue {
            index: 0,
            source: StringError::Empty,
        }),
    );
}

#[test]
fn corpus_numeric_index_and_implication_rules() {
    // AtLeast, AtMost, Within, GreaterThan, LessThan, EqualTo, NotEqualTo, NonZero, Positive, Negative
    assert_eq!(
        *Refined::<i32, AtLeast<5>>::try_new(5).unwrap().as_inner(),
        5
    );
    assert_eq!(
        Refined::<i32, AtLeast<5>>::try_new(4),
        Err(NumericError::OutOfRange { value: 4 }),
    );
    assert_ne!(
        admitted_set!(i32, AtLeast<5>),
        "opaque (hand-written refine)"
    );

    assert_eq!(
        *Refined::<i32, AtMost<5>>::try_new(5).unwrap().as_inner(),
        5
    );
    assert_eq!(
        Refined::<i32, AtMost<5>>::try_new(6),
        Err(NumericError::OutOfRange { value: 6 }),
    );
    assert_ne!(
        admitted_set!(i32, AtMost<5>),
        "opaque (hand-written refine)"
    );

    assert_eq!(
        *Refined::<i32, Within<-2, 2>>::try_new(-2)
            .unwrap()
            .as_inner(),
        -2,
    );
    assert_eq!(
        Refined::<i32, Within<-2, 2>>::try_new(3),
        Err(NumericError::OutOfRange { value: 3 }),
    );
    assert_ne!(
        admitted_set!(i32, Within<-2, 2>),
        "opaque (hand-written refine)",
    );

    assert_eq!(
        *Refined::<i32, GreaterThan<5>>::try_new(6)
            .unwrap()
            .as_inner(),
        6,
    );
    assert_eq!(
        Refined::<i32, GreaterThan<5>>::try_new(5),
        Err(NumericError::OutOfRange { value: 5 }),
    );
    assert_ne!(
        admitted_set!(i32, GreaterThan<5>),
        "opaque (hand-written refine)",
    );

    assert_eq!(
        *Refined::<i32, LessThan<5>>::try_new(4).unwrap().as_inner(),
        4,
    );
    assert_eq!(
        Refined::<i32, LessThan<5>>::try_new(5),
        Err(NumericError::OutOfRange { value: 5 }),
    );
    assert_ne!(
        admitted_set!(i32, LessThan<5>),
        "opaque (hand-written refine)",
    );

    assert_eq!(
        *Refined::<i32, EqualTo<42>>::try_new(42).unwrap().as_inner(),
        42,
    );
    assert_eq!(
        Refined::<i32, EqualTo<42>>::try_new(41),
        Err(NumericError::OutOfRange { value: 41 }),
    );
    assert_ne!(
        admitted_set!(i32, EqualTo<42>),
        "opaque (hand-written refine)",
    );

    assert_eq!(
        *Refined::<i32, NotEqualTo<7>>::try_new(8)
            .unwrap()
            .as_inner(),
        8,
    );
    assert_eq!(
        Refined::<i32, NotEqualTo<7>>::try_new(7),
        Err(NumericError::OutOfRange { value: 7 }),
    );
    assert_ne!(
        admitted_set!(i32, NotEqualTo<7>),
        "opaque (hand-written refine)",
    );

    assert_eq!(
        *Refined::<i32, NonZero>::try_new(-1).unwrap().as_inner(),
        -1
    );
    assert_eq!(
        Refined::<i32, NonZero>::try_new(0),
        Err(NumericError::OutOfRange { value: 0 }),
    );
    assert_ne!(admitted_set!(i32, NonZero), "opaque (hand-written refine)");

    assert_eq!(*Refined::<i32, Positive>::try_new(1).unwrap().as_inner(), 1);
    assert_eq!(
        Refined::<i32, Positive>::try_new(0),
        Err(NumericError::OutOfRange { value: 0 }),
    );
    assert_ne!(admitted_set!(i32, Positive), "opaque (hand-written refine)");

    assert_eq!(
        *Refined::<i32, Negative>::try_new(-1).unwrap().as_inner(),
        -1
    );
    assert_eq!(
        Refined::<i32, Negative>::try_new(0),
        Err(NumericError::OutOfRange { value: 0 }),
    );
    assert_ne!(admitted_set!(i32, Negative), "opaque (hand-written refine)");

    // Implication & single-sided conjunction weakening / projection
    let narrow: Refined<i32, Within<5, 10>> = Refined::try_new(7).unwrap();
    let wide: Refined<i32, Within<0, 20>> = narrow.weaken();
    assert_eq!(*wide.as_inner(), 7);

    let conj: Refined<i32, And<Within<5, 10>, NotEqualTo<8>>> = Refined::try_new(7).unwrap();
    let wl: Refined<i32, And<AtLeast<1>, NotEqualTo<8>>> = conj.weaken_left();
    assert_eq!(*wl.as_inner(), 7);
    let wr: Refined<i32, And<Within<5, 10>, NotEqualTo<8>>> =
        Refined::<i32, And<Within<5, 10>, EqualTo<7>>>::try_new(7)
            .unwrap()
            .weaken_right();
    assert_eq!(*wr.as_inner(), 7);
    let pl: Refined<i32, Within<5, 10>> = conj.project_left();
    let pr: Refined<i32, NotEqualTo<8>> = conj.project_right();
    assert_eq!((*pl.as_inner(), *pr.as_inner()), (7, 7));

    // IndexBelow<N> (frozen schema -> opaque)
    let idx: Refined<usize, IndexBelow<4>> = Refined::try_new(2).unwrap();
    assert_eq!(*idx.as_inner(), 2);
    assert_eq!(
        Refined::<usize, IndexBelow<4>>::try_new(4),
        Err(IndexError::OutOfRange { value: 4 }),
    );
    let mut arr = [10, 20, 30, 40];
    assert_eq!(*idx.get_from(&arr), 30);
    *idx.get_mut_from(&mut arr) = 33;
    assert_eq!(arr[2], 33);
    assert_eq!(*idx.checked_add(1).unwrap().as_inner(), 3);
    assert!(idx.checked_add(2).is_none());
    assert_eq!(*idx.checked_sub(2).unwrap().as_inner(), 0);
    assert!(idx.checked_sub(3).is_none());
    assert_eq!(
        admitted_set!(usize, IndexBelow<4>),
        "opaque (hand-written refine)",
    );
}

#[test]
fn corpus_string_predicates_and_transformers() {
    // LenChars, LenBytes, NonEmpty
    assert_eq!(
        *Refined::<&str, LenChars<1, 3>>::try_new("éé")
            .unwrap()
            .as_inner(),
        "éé",
    );
    assert_eq!(
        Refined::<&str, LenChars<1, 3>>::try_new("abcd"),
        Err(StringError::CharCountOutOfRange { actual: 4 }),
    );
    assert_ne!(
        admitted_set!(String, LenChars<1, 3>),
        "opaque (hand-written refine)",
    );

    assert_eq!(
        *Refined::<&str, LenBytes<2, 4>>::try_new("é")
            .unwrap()
            .as_inner(),
        "é",
    );
    assert_eq!(
        Refined::<&str, LenBytes<2, 4>>::try_new("a"),
        Err(StringError::ByteLenOutOfRange { actual: 1 }),
    );
    assert_ne!(
        admitted_set!(String, LenBytes<2, 4>),
        "opaque (hand-written refine)",
    );

    assert_eq!(
        *Refined::<&str, NonEmpty>::try_new("x").unwrap().as_inner(),
        "x"
    );
    assert_eq!(
        Refined::<&str, NonEmpty>::try_new(""),
        Err(StringError::Empty),
    );
    assert_ne!(
        admitted_set!(String, NonEmpty),
        "opaque (hand-written refine)",
    );

    // Every unconditional CharPredicate with EachChar<P> + SchemaChar
    macro_rules! check_char_pred {
        ($pred:ty, $good:expr, $bad:expr, $bad_offset:expr) => {{
            let ok = Refined::<&str, EachChar<$pred>>::try_new($good).unwrap();
            assert_eq!(*ok.as_inner(), $good);
            assert_eq!(
                Refined::<&str, EachChar<$pred>>::try_new($bad),
                Err(StringError::BadChar {
                    offset: $bad_offset,
                }),
            );
            assert_ne!(
                admitted_set!(String, EachChar<$pred>),
                "opaque (hand-written refine)",
            );
        }};
    }

    check_char_pred!(Ascii, "hi\n", "aé", 1);
    check_char_pred!(AsciiGraphic, "a!~", "a b", 1);
    check_char_pred!(AsciiAlphabetic, "Az", "a1", 1);
    check_char_pred!(AsciiAlphanumeric, "Az09", "a-1", 1);
    check_char_pred!(PredAsciiUppercase, "AZ", "Ab", 1);
    check_char_pred!(PredAsciiLowercase, "az", "aB", 1);
    check_char_pred!(AsciiDigit, "09", "0a", 1);
    check_char_pred!(IdentChar, "aZ_9", "a-b", 1);
    check_char_pred!(IdentStart, "aZ_", "a1", 1);
    check_char_pred!(IdentDashChar, "aZ_9-", "a.b", 1);
    check_char_pred!(NonControl, "Café 🦀", "a\tb", 1);
    check_char_pred!(PrintableLine, "Hello 🦀", "a\nb", 1);
    check_char_pred!(PrintableMultiline, "a\nb", "a\u{200D}b", 1);
    check_char_pred!(vs::char_literal!('x'), "xxx", "xy", 1);
    check_char_pred!(CharLiteral<0x2D>, "---", "-+", 1);
    check_char_pred!(CharEither<AsciiDigit, vs::char_literal!('-')>, "1-2", "1a", 1);
    check_char_pred!(CharExcept<PredAsciiLowercase, vs::char_literal!('z')>, "ab", "az", 1);

    // FirstChar<P>
    assert_eq!(
        *Refined::<&str, FirstChar<IdentStart>>::try_new("a1")
            .unwrap()
            .as_inner(),
        "a1",
    );
    assert_eq!(
        Refined::<&str, FirstChar<IdentStart>>::try_new("1a"),
        Err(StringError::BadFirstChar),
    );
    assert_ne!(
        admitted_set!(String, FirstChar<IdentStart>),
        "opaque (hand-written refine)",
    );

    // BoundedLine / BoundedText
    assert_ne!(
        admitted_set!(String, BoundedLine<64>),
        "opaque (hand-written refine)",
    );
    assert_ne!(
        admitted_set!(String, BoundedText<64>),
        "opaque (hand-written refine)",
    );

    // Transformers: Trim, AsciiLowercase, AsciiUppercase
    assert_eq!(
        Refined::<String, Trim<NonEmpty>>::try_new(String::from("  hi  "))
            .unwrap()
            .as_inner(),
        "hi",
    );
    assert_eq!(
        Refined::<String, Trim<NonEmpty>>::try_new(String::from(" \t ")),
        Err(StringError::Empty),
    );
    assert_ne!(
        admitted_set!(String, Trim<NonEmpty>),
        "opaque (hand-written refine)",
    );

    assert_eq!(
        Refined::<String, TxAsciiLowercase<EachChar<PredAsciiLowercase>>>::try_new(String::from(
            "AbC"
        ))
        .unwrap()
        .as_inner(),
        "abc",
    );
    assert_eq!(
        Refined::<String, TxAsciiLowercase<EachChar<PredAsciiLowercase>>>::try_new(String::from(
            "A1"
        )),
        Err(StringError::BadChar { offset: 1 }),
    );
    assert_ne!(
        admitted_set!(String, TxAsciiLowercase<EachChar<PredAsciiLowercase>>),
        "opaque (hand-written refine)",
    );

    assert_eq!(
        Refined::<String, TxAsciiUppercase<EachChar<PredAsciiUppercase>>>::try_new(String::from(
            "aBc"
        ))
        .unwrap()
        .as_inner(),
        "ABC",
    );
    assert_eq!(
        Refined::<String, TxAsciiUppercase<EachChar<PredAsciiUppercase>>>::try_new(String::from(
            "a1"
        )),
        Err(StringError::BadChar { offset: 1 }),
    );
    assert_ne!(
        admitted_set!(String, TxAsciiUppercase<EachChar<PredAsciiUppercase>>),
        "opaque (hand-written refine)",
    );
}

#[test]
fn corpus_collection_map_duration_net_path_float_and_algebra_rules() {
    // Collection: LenItems, AllItems, UniqueByKey, Distinct, Sorted, NoneOf, AnyOf, AndCollection, NonEmptyVec
    let nev: Refined<Vec<i32>, NonEmptyVec<3>> = Refined::try_new(vec![10, 20]).unwrap();
    assert_eq!(*nev.first(), 10);
    assert_eq!(*nev.last(), 20);
    assert_eq!(nev.split_first(), (&10, &[20][..]));
    let mapped = nev.map_items(|x| x.saturating_add(1));
    assert_eq!(mapped.as_inner().as_slice(), &[11, 21]);
    assert_eq!(
        Refined::<Vec<i32>, NonEmptyVec<3>>::try_new(vec![]),
        Err(CollectionError::LenOutOfRange { actual: 0 }),
    );
    assert_ne!(
        admitted_set!(Vec<i32>, LenItems<1, 3>),
        "opaque (hand-written refine)",
    );

    assert_eq!(
        Refined::<Vec<i32>, AllItems<Positive>>::try_new(vec![1, 2])
            .unwrap()
            .as_inner()
            .as_slice(),
        &[1, 2],
    );
    assert_eq!(
        Refined::<Vec<i32>, AllItems<Positive>>::try_new(vec![1, -2]),
        Err(CollectionError::BadItem {
            index: 1,
            source: NumericError::OutOfRange { value: -2 },
        }),
    );
    assert_ne!(
        admitted_set!(Vec<i32>, AllItems<Positive>),
        "opaque (hand-written refine)",
    );

    assert_eq!(
        Refined::<Vec<i32>, NoneOf<IsZeroPred>>::try_new(vec![1, 2])
            .unwrap()
            .as_inner()
            .as_slice(),
        &[1, 2],
    );
    assert_eq!(
        Refined::<Vec<i32>, NoneOf<IsZeroPred>>::try_new(vec![1, 0]),
        Err(CollectionError::ForbiddenItem { index: 1 }),
    );
    assert_eq!(
        admitted_set!(Vec<i32>, NoneOf<IsZeroPred>),
        "opaque (hand-written refine)",
    );

    assert_eq!(
        Refined::<Vec<i32>, AnyOf<IsZeroPred>>::try_new(vec![1, 0])
            .unwrap()
            .as_inner()
            .as_slice(),
        &[1, 0],
    );
    assert_eq!(
        Refined::<Vec<i32>, AnyOf<IsZeroPred>>::try_new(vec![1, 2]),
        Err(CollectionError::NoneMatched),
    );
    assert_eq!(
        admitted_set!(Vec<i32>, AnyOf<IsZeroPred>),
        "opaque (hand-written refine)",
    );

    type BoundedAllPos = AndCollection<LenItems<1, 3>, AllItems<Positive>, NumericError>;
    assert_eq!(
        Refined::<Vec<i32>, BoundedAllPos>::try_new(vec![3])
            .unwrap()
            .as_inner()
            .as_slice(),
        &[3],
    );
    assert_eq!(
        Refined::<Vec<i32>, BoundedAllPos>::try_new(vec![]),
        Err(CollectionError::LenOutOfRange { actual: 0 }),
    );
    assert_ne!(
        admitted_set!(Vec<i32>, BoundedAllPos),
        "opaque (hand-written refine)",
    );
    assert_ne!(
        admitted_set!(Vec<i32>, Distinct),
        "opaque (hand-written refine)",
    );
    assert_ne!(
        admitted_set!(Vec<i32>, Sorted<IdentityKey>),
        "opaque (hand-written refine)",
    );

    // Map: LenEntries, AllKeys, AllValues, AllMap
    let mut m1 = BTreeMap::new();
    m1.insert(1_i32, String::from("a"));
    assert_eq!(
        Refined::<BTreeMap<i32, String>, LenEntries<1, 2>>::try_new(m1.clone())
            .unwrap()
            .into_inner(),
        m1,
    );
    assert_eq!(
        Refined::<BTreeMap<i32, String>, LenEntries<1, 2>>::try_new(BTreeMap::new()),
        Err(MapError::<Infallible, Infallible>::LenOutOfRange { actual: 0 }),
    );

    let mut bad_key_map = BTreeMap::new();
    bad_key_map.insert(-1_i32, String::from("a"));
    assert_eq!(
        Refined::<BTreeMap<i32, String>, AllKeys<Positive>>::try_new(bad_key_map),
        Err(MapError::BadKey {
            index: 0,
            source: NumericError::OutOfRange { value: -1 },
        }),
    );
    assert_eq!(
        Refined::<BTreeMap<i32, String>, AllKeys<Positive>>::try_new(m1.clone())
            .unwrap()
            .into_inner(),
        m1,
    );

    let mut bad_val_map = BTreeMap::new();
    bad_val_map.insert(1_i32, String::new());
    assert_eq!(
        Refined::<BTreeMap<i32, String>, AllValues<NonEmpty>>::try_new(bad_val_map.clone()),
        Err(MapError::BadValue {
            index: 0,
            source: StringError::Empty,
        }),
    );
    assert_eq!(
        Refined::<BTreeMap<i32, String>, AllValues<NonEmpty>>::try_new(m1.clone())
            .unwrap()
            .into_inner(),
        m1,
    );

    type FullMapRule = AllMap<(LenEntries<1, 2>, AllKeys<Positive>, AllValues<NonEmpty>)>;
    assert_eq!(
        Refined::<BTreeMap<i32, String>, FullMapRule>::try_new(m1.clone())
            .unwrap()
            .into_inner(),
        m1,
    );
    assert_eq!(
        Refined::<BTreeMap<i32, String>, FullMapRule>::try_new(bad_val_map),
        Err(MapError::BadValue {
            index: 0,
            source: StringError::Empty,
        }),
    );

    // Duration: DurationAtLeast, DurationAtMost, DurationInRange
    assert_eq!(NANOS_PER_SEC, 1_000_000_000);
    assert_eq!(DURATION_MAX_NANOS, Duration::MAX.as_nanos());
    let d1 = Duration::from_secs(1);
    let d0 = Duration::ZERO;
    let d5 = Duration::from_secs(5);
    assert_eq!(
        *Refined::<Duration, DurationAtLeast<1_000_000_000>>::try_new(d1)
            .unwrap()
            .as_inner(),
        d1,
    );
    assert_eq!(
        Refined::<Duration, DurationAtLeast<1_000_000_000>>::try_new(d0),
        Err(DurationError::OutOfRange { value: d0 }),
    );
    assert_ne!(
        admitted_set!(Duration, DurationAtLeast<1_000_000_000>),
        "opaque (hand-written refine)",
    );

    assert_eq!(
        *Refined::<Duration, DurationAtMost<1_000_000_000>>::try_new(d1)
            .unwrap()
            .as_inner(),
        d1,
    );
    assert_eq!(
        Refined::<Duration, DurationAtMost<1_000_000_000>>::try_new(d5),
        Err(DurationError::OutOfRange { value: d5 }),
    );
    assert_ne!(
        admitted_set!(Duration, DurationAtMost<1_000_000_000>),
        "opaque (hand-written refine)",
    );

    assert_eq!(
        *Refined::<Duration, DurationInRange<1_000_000_000, 5_000_000_000>>::try_new(d1)
            .unwrap()
            .as_inner(),
        d1,
    );
    assert_eq!(
        Refined::<Duration, DurationInRange<1_000_000_000, 5_000_000_000>>::try_new(d0),
        Err(DurationError::OutOfRange { value: d0 }),
    );
    assert_ne!(
        admitted_set!(Duration, DurationInRange<1_000_000_000, 5_000_000_000>),
        "opaque (hand-written refine)",
    );

    // Net: NonLoopback, NonUnspecified, NonMulticast, HostPort (intentional opaque schema)
    let public_ip = IpAddr::V4(Ipv4Addr::new(93, 184, 216, 34));
    let loopback_ip = IpAddr::V4(Ipv4Addr::LOCALHOST);
    let unspec_ip = IpAddr::V6(Ipv6Addr::UNSPECIFIED);
    let mcast_ip = IpAddr::V4(Ipv4Addr::new(224, 0, 0, 1));
    assert_eq!(
        *Refined::<IpAddr, NonLoopback>::try_new(public_ip)
            .unwrap()
            .as_inner(),
        public_ip,
    );
    assert_eq!(
        Refined::<IpAddr, NonLoopback>::try_new(loopback_ip),
        Err(NetError::Loopback { addr: loopback_ip }),
    );
    assert_eq!(
        admitted_set!(IpAddr, NonLoopback),
        "opaque (hand-written refine)",
    );

    assert_eq!(
        *Refined::<IpAddr, NonUnspecified>::try_new(public_ip)
            .unwrap()
            .as_inner(),
        public_ip,
    );
    assert_eq!(
        Refined::<IpAddr, NonUnspecified>::try_new(unspec_ip),
        Err(NetError::Unspecified { addr: unspec_ip }),
    );

    assert_eq!(
        *Refined::<IpAddr, NonMulticast>::try_new(public_ip)
            .unwrap()
            .as_inner(),
        public_ip,
    );
    assert_eq!(
        Refined::<IpAddr, NonMulticast>::try_new(mcast_ip),
        Err(NetError::Multicast { addr: mcast_ip }),
    );

    let ok_sock = SocketAddr::new(public_ip, 443);
    let bad_sock = SocketAddr::new(loopback_ip, 443);
    assert_eq!(
        *Refined::<SocketAddr, HostPort<NonLoopback>>::try_new(ok_sock)
            .unwrap()
            .as_inner(),
        ok_sock,
    );
    assert_eq!(
        Refined::<SocketAddr, HostPort<NonLoopback>>::try_new(bad_sock),
        Err(NetError::Loopback { addr: loopback_ip }),
    );
    assert_eq!(
        admitted_set!(SocketAddr, HostPort<NonLoopback>),
        "opaque (hand-written refine)",
    );

    // Path: RelativePath across String, &str, Cow<str> (intentional opaque schema)
    assert_eq!(
        Refined::<String, RelativePath>::try_new(String::from("dir/file.txt"))
            .unwrap()
            .as_inner(),
        "dir/file.txt",
    );
    assert_eq!(
        Refined::<Cow<'_, str>, RelativePath>::try_new(Cow::Borrowed("dir/file.txt"))
            .unwrap()
            .as_inner()
            .as_ref(),
        "dir/file.txt",
    );
    assert_eq!(
        admitted_set!(String, RelativePath),
        "opaque (hand-written refine)",
    );

    // Float bits & Algebra self-hosted rules
    assert_eq!(
        NonNanCanonicalF64::try_new(-0.0_f64).unwrap().to_bits(),
        0.0_f64.to_bits(),
    );
    assert_eq!(
        Refined::<f64, NonNanCanonicalF64Rule>::try_new(f64::NAN),
        Err(FloatBitsError::Nan),
    );
    let r1 = CharRange::try_new('a', 'c').unwrap();
    let r2 = CharRange::try_new('e', 'g').unwrap();
    assert_eq!(
        Refined::<Vec<CharRange>, StrictlySeparatedRanges>::try_new(vec![r1, r2])
            .unwrap()
            .as_inner()
            .as_slice(),
        &[r1, r2],
    );
    let _not_sep =
        Refined::<Vec<CharRange>, StrictlySeparatedRanges>::try_new(vec![r2, r1]).unwrap_err();
    let _cs = CharSet::try_new(vec![r1, r2]).unwrap();
    let _lb = LenBound::try_new(1, 4).unwrap();
    let _dup_branch =
        BranchList::try_new(BranchKind::Union, vec![Schema::empty(), Schema::empty()]).unwrap_err();
    let _ls = LabelSet::try_from_strs(&["a", "b"]).unwrap();

    // Float (Layer 4, unconditional): NotNan, NotInfinite, Finite, InClosedRange (f32 + f64)
    assert_eq!(
        *Refined::<f64, NotNan>::try_new(f64::INFINITY)
            .unwrap()
            .as_inner(),
        f64::INFINITY,
    );
    assert_eq!(
        Refined::<f64, NotNan>::try_new(f64::NAN),
        Err(FloatError::IsNan)
    );
    assert_ne!(admitted_set!(f64, NotNan), "opaque (hand-written refine)");

    assert!(
        Refined::<f32, NotInfinite>::try_new(f32::NAN)
            .unwrap()
            .as_inner()
            .is_nan()
    );
    assert_eq!(
        Refined::<f32, NotInfinite>::try_new(f32::NEG_INFINITY),
        Err(FloatError::IsInfinite),
    );
    // `NotInfinite` admits `NaN`, which is intentionally outside `FloatInterval` (`NonNanCanonicalF64`).
    assert_eq!(
        admitted_set!(f32, NotInfinite),
        "opaque (hand-written refine)",
    );

    assert_eq!(
        *Refined::<f64, Finite>::try_new(1.25_f64)
            .unwrap()
            .as_inner(),
        1.25_f64,
    );
    assert_eq!(
        Refined::<f64, Finite>::try_new(f64::INFINITY),
        Err(FloatError::IsInfinite),
    );
    assert_ne!(admitted_set!(f64, Finite), "opaque (hand-written refine)");

    assert_eq!(
        *Refined::<f64, InClosedRange<0, 1, 1, 1>>::try_new(0.5_f64)
            .unwrap()
            .as_inner(),
        0.5_f64,
    );
    assert_eq!(
        Refined::<f64, InClosedRange<0, 1, 1, 1>>::try_new(1.5_f64),
        Err(FloatError::OutOfRange { value: 1.5_f64 }),
    );
    assert_ne!(
        admitted_set!(f64, InClosedRange<0, 1, 1, 1>),
        "opaque (hand-written refine)",
    );
}

#[cfg(feature = "hex")]
#[test]
fn corpus_hex_feature_rules() {
    use vs::{HexChar, HexFixedAny, HexFixedLower, HexFixedNormalized, HexLowerChar};

    assert_eq!(
        *Refined::<&str, EachChar<HexChar>>::try_new("09aF")
            .unwrap()
            .as_inner(),
        "09aF",
    );
    assert_eq!(
        Refined::<&str, EachChar<HexChar>>::try_new("0g"),
        Err(StringError::BadChar { offset: 1 }),
    );
    assert_ne!(
        admitted_set!(String, EachChar<HexChar>),
        "opaque (hand-written refine)",
    );

    assert_eq!(
        *Refined::<&str, EachChar<HexLowerChar>>::try_new("09af")
            .unwrap()
            .as_inner(),
        "09af",
    );
    assert_eq!(
        Refined::<&str, EachChar<HexLowerChar>>::try_new("0A"),
        Err(StringError::BadChar { offset: 1 }),
    );

    assert_eq!(
        *Refined::<&str, HexFixedLower<4>>::try_new("dead")
            .unwrap()
            .as_inner(),
        "dead",
    );
    assert_eq!(
        Refined::<&str, HexFixedLower<4>>::try_new("de"),
        Err(StringError::BadHexLength { actual: 2 }),
    );
    assert_ne!(
        admitted_set!(String, HexFixedLower<4>),
        "opaque (hand-written refine)",
    );

    assert_eq!(
        *Refined::<&str, HexFixedAny<4>>::try_new("DeAd")
            .unwrap()
            .as_inner(),
        "DeAd",
    );
    assert_eq!(
        Refined::<&str, HexFixedAny<4>>::try_new("DeAz"),
        Err(StringError::BadChar { offset: 3 }),
    );
    assert_ne!(
        admitted_set!(String, HexFixedAny<4>),
        "opaque (hand-written refine)",
    );

    assert_eq!(
        Refined::<String, HexFixedNormalized<4>>::try_new(String::from("DeAd"))
            .unwrap()
            .as_inner(),
        "dead",
    );
    assert_eq!(
        Refined::<String, HexFixedNormalized<4>>::try_new(String::from("De")),
        Err(StringError::BadHexLength { actual: 2 }),
    );
    assert_ne!(
        admitted_set!(String, HexFixedNormalized<4>),
        "opaque (hand-written refine)",
    );
}

#[cfg(feature = "literals")]
#[test]
fn corpus_literals_feature_macros() {
    use vs::{duration, float_range};

    type Window = duration!(250ms..=2s);
    assert_eq!(
        *Refined::<Duration, Window>::try_new(Duration::from_secs(1))
            .unwrap()
            .as_inner(),
        Duration::from_secs(1),
    );
    assert_eq!(
        Refined::<Duration, Window>::try_new(Duration::from_millis(100)),
        Err(DurationError::OutOfRange {
            value: Duration::from_millis(100),
        }),
    );

    type UnitInterval = float_range!(0.0..=1.0);
    assert_eq!(
        *Refined::<f64, UnitInterval>::try_new(0.25_f64)
            .unwrap()
            .as_inner(),
        0.25_f64,
    );
    assert_eq!(
        Refined::<f64, UnitInterval>::try_new(-0.5_f64),
        Err(FloatError::OutOfRange { value: -0.5_f64 }),
    );
}

#[cfg(feature = "chrono")]
#[test]
fn corpus_chrono_date_and_datetime_rules() {
    use chrono::{DateTime, NaiveDate, Utc};
    use vs::{
        DateAtLeast, DateAtMost, DateError, DateInRange, DateTimeAtLeast, DateTimeAtMost,
        DateTimeError, DateTimeInRange,
    };

    let d_2025 = NaiveDate::from_ymd_opt(2025, 1, 1).unwrap();
    let d_2024 = NaiveDate::from_ymd_opt(2024, 12, 31).unwrap();
    let d_2026 = NaiveDate::from_ymd_opt(2026, 1, 1).unwrap();
    // 2025-01-01 is 739_252 days from CE (1-based).
    assert_eq!(
        *Refined::<NaiveDate, DateAtLeast<739_252>>::try_new(d_2025)
            .unwrap()
            .as_inner(),
        d_2025,
    );
    assert_eq!(
        Refined::<NaiveDate, DateAtLeast<739_252>>::try_new(d_2024),
        Err(DateError::OutOfRange { value: d_2024 }),
    );
    assert_ne!(
        admitted_set!(NaiveDate, DateAtLeast<739_252>),
        "opaque (hand-written refine)",
    );

    assert_eq!(
        *Refined::<NaiveDate, DateAtMost<739_252>>::try_new(d_2025)
            .unwrap()
            .as_inner(),
        d_2025,
    );
    assert_eq!(
        Refined::<NaiveDate, DateAtMost<739_252>>::try_new(d_2026),
        Err(DateError::OutOfRange { value: d_2026 }),
    );

    assert_eq!(
        *Refined::<NaiveDate, DateInRange<739_252, 739_616>>::try_new(d_2025)
            .unwrap()
            .as_inner(),
        d_2025,
    );
    assert_eq!(
        Refined::<NaiveDate, DateInRange<739_252, 739_616>>::try_new(d_2024),
        Err(DateError::OutOfRange { value: d_2024 }),
    );
    assert_ne!(
        admitted_set!(NaiveDate, DateInRange<739_252, 739_616>),
        "opaque (hand-written refine)",
    );

    // DateTime<Utc> including leap-second subsec ordering (2016-12-31T23:59:60.5Z -> sec 1_483_228_799, nanos 1_500_000_000)
    const LEAP_SEC: i64 = 1_483_228_799;
    const AFTER_LEAP_SEC: i64 = 1_483_228_800; // 2017-01-01T00:00:00Z
    let dt_lo = DateTime::<Utc>::from_timestamp(LEAP_SEC, 0).unwrap();
    let dt_before = DateTime::<Utc>::from_timestamp(LEAP_SEC - 1, 999_999_999).unwrap();
    let dt_leap_hi = NaiveDate::from_ymd_opt(2016, 12, 31)
        .unwrap()
        .and_hms_nano_opt(23, 59, 59, 1_500_000_000)
        .unwrap()
        .and_utc();
    let dt_after = DateTime::<Utc>::from_timestamp(AFTER_LEAP_SEC, 1).unwrap();

    assert_eq!(
        *Refined::<DateTime<Utc>, DateTimeAtLeast<LEAP_SEC>>::try_new(dt_lo)
            .unwrap()
            .as_inner(),
        dt_lo,
    );
    assert_eq!(
        Refined::<DateTime<Utc>, DateTimeAtLeast<LEAP_SEC>>::try_new(dt_before),
        Err(DateTimeError::OutOfRange { value: dt_before }),
    );
    assert_ne!(
        admitted_set!(DateTime<Utc>, DateTimeAtLeast<LEAP_SEC>),
        "opaque (hand-written refine)",
    );

    assert_eq!(
        *Refined::<DateTime<Utc>, DateTimeAtMost<AFTER_LEAP_SEC>>::try_new(dt_leap_hi)
            .unwrap()
            .as_inner(),
        dt_leap_hi,
    );
    assert_eq!(
        Refined::<DateTime<Utc>, DateTimeAtMost<AFTER_LEAP_SEC>>::try_new(dt_after),
        Err(DateTimeError::OutOfRange { value: dt_after }),
    );

    assert_eq!(
        *Refined::<DateTime<Utc>, DateTimeInRange<LEAP_SEC, AFTER_LEAP_SEC>>::try_new(dt_leap_hi)
            .unwrap()
            .as_inner(),
        dt_leap_hi,
    );
    assert_eq!(
        Refined::<DateTime<Utc>, DateTimeInRange<LEAP_SEC, AFTER_LEAP_SEC>>::try_new(dt_after),
        Err(DateTimeError::OutOfRange { value: dt_after }),
    );
    assert_ne!(
        admitted_set!(DateTime<Utc>, DateTimeInRange<LEAP_SEC, AFTER_LEAP_SEC>),
        "opaque (hand-written refine)",
    );
}

#[cfg(all(feature = "chrono", feature = "literals"))]
#[test]
fn corpus_date_macro() {
    use chrono::NaiveDate;
    use vs::{DateError, date};

    type Window = date!(2024 - 01 - 01..=2025 - 12 - 31);
    let ok = NaiveDate::from_ymd_opt(2024, 2, 29).unwrap();
    let bad = NaiveDate::from_ymd_opt(2026, 1, 1).unwrap();
    assert_eq!(
        *Refined::<NaiveDate, Window>::try_new(ok)
            .unwrap()
            .as_inner(),
        ok
    );
    assert_eq!(
        Refined::<NaiveDate, Window>::try_new(bad),
        Err(DateError::OutOfRange { value: bad }),
    );
}

#[cfg(feature = "decimal")]
#[test]
fn corpus_decimal_rules() {
    use rust_decimal::Decimal;
    use vs::{DecimalError, DecimalInRange, DecimalPositive, DecimalPrecision, DecimalScale};

    assert_eq!(
        *Refined::<Decimal, DecimalPositive>::try_new(Decimal::ONE)
            .unwrap()
            .as_inner(),
        Decimal::ONE,
    );
    assert_eq!(
        Refined::<Decimal, DecimalPositive>::try_new(Decimal::ZERO),
        Err(DecimalError::NotPositive {
            value: Decimal::ZERO,
        }),
    );
    assert_ne!(
        admitted_set!(Decimal, DecimalPositive),
        "opaque (hand-written refine)",
    );

    let d_scale2 = Decimal::new(1234, 2);
    let d_scale3 = Decimal::new(1234, 3);
    assert_eq!(
        *Refined::<Decimal, DecimalScale<2>>::try_new(d_scale2)
            .unwrap()
            .as_inner(),
        d_scale2,
    );
    assert_eq!(
        Refined::<Decimal, DecimalScale<2>>::try_new(d_scale3),
        Err(DecimalError::ScaleMismatch {
            expected: 2,
            actual: 3,
        }),
    );

    assert_eq!(
        *Refined::<Decimal, DecimalPrecision<4>>::try_new(d_scale2)
            .unwrap()
            .as_inner(),
        d_scale2,
    );
    assert_eq!(
        Refined::<Decimal, DecimalPrecision<3>>::try_new(d_scale2),
        Err(DecimalError::PrecisionExceeded {
            limit: 3,
            actual: 4,
        }),
    );

    assert_eq!(
        *Refined::<Decimal, DecimalInRange<1, 9999, 2>>::try_new(d_scale2)
            .unwrap()
            .as_inner(),
        d_scale2,
    );
    assert_eq!(
        Refined::<Decimal, DecimalInRange<1, 9999, 2>>::try_new(Decimal::ZERO),
        Err(DecimalError::OutOfRange {
            value: Decimal::ZERO,
        }),
    );
    assert_ne!(
        admitted_set!(Decimal, DecimalInRange<1, 9999, 2>),
        "opaque (hand-written refine)",
    );
}

#[cfg(all(feature = "decimal", feature = "literals"))]
#[test]
fn corpus_decimal_macro() {
    use rust_decimal::Decimal;
    use vs::{DecimalError, decimal};

    type Price = decimal!(0.01..=99.99);
    let ok = Decimal::new(1999, 2);
    assert_eq!(
        *Refined::<Decimal, Price>::try_new(ok).unwrap().as_inner(),
        ok
    );
    assert_eq!(
        Refined::<Decimal, Price>::try_new(Decimal::ZERO),
        Err(DecimalError::OutOfRange {
            value: Decimal::ZERO,
        }),
    );
}

#[cfg(feature = "url")]
#[test]
fn corpus_url_rule() {
    use url::Url;
    use vs::{HTTP_URL_MAX_LEN, HttpUrl, HttpUrlError};

    assert_eq!(HTTP_URL_MAX_LEN, 2_048);
    let ok = Url::parse("https://example.com/path").unwrap();
    assert_eq!(
        Refined::<Url, HttpUrl>::try_new(ok.clone())
            .unwrap()
            .into_inner(),
        ok,
    );
    let bad_scheme = Url::parse("ftp://example.com/file").unwrap();
    assert_eq!(
        Refined::<Url, HttpUrl>::try_new(bad_scheme),
        Err(HttpUrlError::UnsupportedScheme),
    );
    let bad_frag = Url::parse("https://example.com/#frag").unwrap();
    assert_eq!(
        Refined::<Url, HttpUrl>::try_new(bad_frag),
        Err(HttpUrlError::HasFragment),
    );
    assert_eq!(admitted_set!(Url, HttpUrl), "opaque (hand-written refine)",);
}

#[cfg(feature = "regex")]
#[test]
fn corpus_regex_pattern_rule() {
    use vs::{Pattern, PatternError, RegexPattern, define_pattern};

    define_pattern!(pub AuditCodePattern = "^[A-Z]{2}[0-9]{3}$");

    assert_eq!(
        *Refined::<&str, AuditCodePattern>::try_new("AB123")
            .unwrap()
            .as_inner(),
        "AB123",
    );
    assert_eq!(
        Refined::<&str, AuditCodePattern>::try_new("ab123"),
        Err(PatternError::NoMatch),
    );
    assert_ne!(
        admitted_set!(String, AuditCodePattern),
        "opaque (hand-written refine)",
    );

    struct MalformedManual;
    impl RegexPattern for MalformedManual {
        const PATTERN: &'static str = "(?x)x #unterminated";
    }
    assert_eq!(
        Refined::<&str, Pattern<MalformedManual>>::try_new("x"),
        Err(PatternError::InvalidPattern),
    );
}

#[cfg(feature = "unicode")]
#[test]
fn corpus_unicode_feature_rules_and_reexports() {
    use core::any::TypeId;
    use vs::PrintableChar;

    // `ARC-MIG-01`: `PrintableLine`, `PrintableMultiline` moved to Layer 1 and re-exported under `unicode`.
    assert_eq!(
        TypeId::of::<vs::unicode::PrintableLine>(),
        TypeId::of::<PrintableLine>(),
    );
    assert_eq!(
        TypeId::of::<vs::unicode::PrintableMultiline>(),
        TypeId::of::<PrintableMultiline>(),
    );
    assert_eq!(
        TypeId::of::<vs::unicode::PrintableChar>(),
        TypeId::of::<PrintableChar>(),
    );

    assert_eq!(
        *Refined::<&str, EachChar<PrintableChar>>::try_new("Café 漢字 🦀")
            .unwrap()
            .as_inner(),
        "Café 漢字 🦀",
    );
    assert_eq!(
        Refined::<&str, EachChar<PrintableChar>>::try_new("a\u{200E}b"),
        Err(StringError::BadChar { offset: 1 }),
    );
    assert_eq!(
        *Refined::<&str, FirstChar<PrintableChar>>::try_new("🦀\t")
            .unwrap()
            .as_inner(),
        "🦀\t",
    );
    assert_eq!(
        Refined::<&str, FirstChar<PrintableChar>>::try_new("\u{2028}ok"),
        Err(StringError::BadFirstChar),
    );
    assert_eq!(
        admitted_set!(String, EachChar<PrintableChar>),
        "opaque (hand-written refine)",
    );
}

#[cfg(feature = "serde")]
#[test]
fn corpus_serde_feature_exports_and_serialize_flat() {
    use core::fmt;
    use vs::{
        DeserializeRule, SpecRule, deserialize_closed_set, deserialize_rule, parse_then_refine,
        serialize_closed_set, serialize_flat,
    };

    #[derive(Debug, PartialEq, Eq)]
    struct FlatPair {
        a: u32,
        b: u32,
    }

    serialize_flat! {
        impl Serialize for FlatPair as |pair| {
            "a" => pair.a,
            "b" => pair.b,
        }
    }

    #[derive(Debug, Clone, Copy, PartialEq, Eq)]
    struct OddError;

    impl Model for OddError {
        type M = Self;
    }

    impl StableModel for OddError {}

    impl fmt::Display for OddError {
        fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
            f.write_str("expected even number")
        }
    }

    struct ManualEven;

    impl SpecRule<i32> for ManualEven {
        type Error = OddError;
    }

    impl Rule<i32> for ManualEven {
        fn refine(raw: i32) -> Result<i32, OddError> {
            if raw & 1 == 0 { Ok(raw) } else { Err(OddError) }
        }
    }

    deserialize_rule! {
        impl[] DeserializeRule<i32> for ManualEven
    }

    let pair = FlatPair { a: 1, b: 2 };
    assert_eq!(serde_json::to_string(&pair).unwrap(), r#"{"a":1,"b":2}"#);

    let even: Refined<i32, ManualEven> = serde_json::from_str("42").unwrap();
    assert_eq!(*even.as_inner(), 42);
    let odd_err = serde_json::from_str::<Refined<i32, ManualEven>>("41").unwrap_err();
    assert!(odd_err.to_string().contains("expected even number"));

    // Confirm root re-export of `DeserializeRule`, `parse_then_refine`, `serialize_closed_set`, `deserialize_closed_set`.
    let mut de = serde_json::Deserializer::from_str("443");
    let parsed_port: Refined<u16, Within<1, 65_000>> = parse_then_refine(&mut de).unwrap();
    assert_eq!(*parsed_port.as_inner(), 443);

    let mut de2 = serde_json::Deserializer::from_str("80");
    let parsed_port2: Refined<u16, Within<1, 65_000>> =
        <Within<1, 65_000> as DeserializeRule<'_, u16>>::deserialize_refined(&mut de2).unwrap();
    assert_eq!(*parsed_port2.as_inner(), 80);

    let mut buf = Vec::new();
    let mut ser = serde_json::Serializer::new(&mut buf);
    serialize_closed_set(&AuditColor::Red, &mut ser).unwrap();
    assert_eq!(buf, br#""red""#);

    let mut de_color = serde_json::Deserializer::from_str(r#""green""#);
    let parsed_color: AuditColor = deserialize_closed_set(&mut de_color).unwrap();
    assert_eq!(parsed_color, AuditColor::Green);
}

#[cfg(feature = "proptest")]
#[test]
fn corpus_proptest_and_testing_exports() {
    use proptest::strategy::{Strategy as _, ValueTree as _};
    use proptest::test_runner::TestRunner;
    use vs::{
        ArbitraryChar, ArbitraryCheck, ArbitraryFloat, ArbitraryNumeric, ArbitraryPredicate,
        ArbitraryRule, SchemaProbe, arbitrary_closed_set, arbitrary_closed_set_invalid,
        arbitrary_record, arbitrary_total_map, assert_collection_boundary_matrix,
        assert_int_boundary_matrix, assert_schema_boundary_matrix, assert_string_boundary_matrix,
        profiled_refined, prop_image_refines, prop_rule_schema_cross_check,
        prop_schema_cross_check, prop_string_schema_cross_check, prop_total, schema_denotes,
        strategy_from_char_set,
    };

    fn assert_traits<
        R: ArbitraryRule<i32>,
        C: ArbitraryChar,
        N: ArbitraryNumeric,
        F: ArbitraryFloat,
    >() {
    }
    fn assert_check_pred<K: ArbitraryCheck<i32>, P: ArbitraryPredicate<i32>>() {}

    // Confirm root + `vs::testing` exports are wired and runnable.
    let mut runner = TestRunner::deterministic();
    let sample = profiled_refined::<String, BoundedLine<12>>(SizeProfile::full_boundary())
        .new_tree(&mut runner)
        .unwrap()
        .current();
    assert!(sample.as_inner().chars().count() <= 12);

    prop_total(0_u8..=10, |n| u16::from(n).saturating_add(1));
    prop_image_refines::<_, u8, Within<1, 11>, _>(0_u8..=10, |n| n.saturating_add(1));
    assert_int_boundary_matrix::<i32, Within<1, 5>>();
    assert_string_boundary_matrix::<LenChars<1, 4>>();

    // Compile-time symbol presence checks on root proptest/testing re-exports.
    let probe_items = (
        arbitrary_closed_set::<AuditColor>,
        arbitrary_closed_set_invalid::<AuditColor>,
        arbitrary_record::<i32, Filter<EvenCheck>, i32>,
        arbitrary_total_map::<AuditColor, u8, proptest::strategy::Just<u8>>,
        strategy_from_char_set,
        schema_denotes,
        SchemaProbe::int(1),
        assert_schema_boundary_matrix::<
            i32,
            Within<1, 5>,
            fn(&i32) -> SchemaProbe,
            fn(&SchemaProbe) -> Option<i32>,
        >,
        assert_collection_boundary_matrix::<
            i32,
            LenItems<1, 2>,
            fn(usize) -> i32,
            fn(&i32) -> SchemaProbe,
        >,
        prop_schema_cross_check::<
            i32,
            Within<1, 5>,
            proptest::strategy::Just<i32>,
            fn(&i32) -> SchemaProbe,
        >,
        prop_rule_schema_cross_check::<
            i32,
            Within<1, 5>,
            proptest::strategy::Just<i32>,
            fn(&i32) -> SchemaProbe,
        >,
        prop_string_schema_cross_check::<LenChars<1, 4>>,
    );
    drop(probe_items);
    assert_traits::<Within<1, 5>, AsciiDigit, i32, f64>();
    assert_check_pred::<EvenCheck, IsZeroPred>();
    let _ = vs::testing::prop_total::<proptest::strategy::Just<u8>, fn(u8) -> u8, u8>;
}

// ─────────────────────────────────────────────────────────────────────────────
// Section C: Mechanical Zero-Production-Test-Switches & Zero-Boundary-from_proven Audit
// (`VS-TEST-01`, `ARC-TEST-01`)
// ─────────────────────────────────────────────────────────────────────────────

/// Collect all `.rs` files recursively under `dir`, sorted deterministically.
fn collect_rs_files(dir: &Path, out: &mut Vec<PathBuf>) {
    let entries = fs::read_dir(dir).expect("read source directory");
    for entry in entries {
        let path = entry.expect("read dir entry").path();
        if path.is_dir() {
            collect_rs_files(&path, out);
        } else if path.extension().is_some_and(|ext| ext == "rs") {
            out.push(path);
        } else {
            // Non-Rust entry; skip.
        }
    }
    out.sort();
}

/// Advance delimiter depth (`open` increments, `close` decrements) across `line`.
fn step_delim_depth(mut depth: usize, line: &str, open: u8, close: u8) -> (usize, bool) {
    let mut saw_open = false;
    for byte in line.bytes() {
        if byte == open {
            depth = depth.saturating_add(1);
            saw_open = true;
        } else if byte == close {
            depth = depth.saturating_sub(1);
        } else {
            // Other bytes do not affect delimiter depth.
        }
    }
    (depth, saw_open)
}

/// Strip Rust line comments, nested block comments, and string/raw-string/char
/// literals while preserving newlines so line numbers remain exact.
#[expect(
    clippy::indexing_slicing,
    clippy::string_slice,
    clippy::arithmetic_side_effects,
    clippy::cognitive_complexity,
    reason = "bounds-checked lexical scanner used solely inside integration test"
)]
fn strip_comments_and_literals(source: &str) -> String {
    let bytes = source.as_bytes();
    let len = bytes.len();
    let mut out = String::with_capacity(len);
    let mut i = 0;

    while i < len {
        // Line comment `//...`
        if i + 1 < len && bytes[i] == b'/' && bytes[i + 1] == b'/' {
            i += 2;
            while i < len && bytes[i] != b'\n' {
                i += 1;
            }
            continue;
        }
        // Nested block comment `/* ... */`
        if i + 1 < len && bytes[i] == b'/' && bytes[i + 1] == b'*' {
            let mut depth = 1_usize;
            i += 2;
            while i < len && depth > 0 {
                if i + 1 < len && bytes[i] == b'/' && bytes[i + 1] == b'*' {
                    depth += 1;
                    i += 2;
                } else if i + 1 < len && bytes[i] == b'*' && bytes[i + 1] == b'/' {
                    depth -= 1;
                    i += 2;
                } else {
                    if bytes[i] == b'\n' {
                        out.push('\n');
                    }
                    i += 1;
                }
            }
            out.push(' ');
            continue;
        }
        // Raw string literal `r#"..."#` or `br#"..."#`
        if bytes[i] == b'r' || (i + 1 < len && bytes[i] == b'b' && bytes[i + 1] == b'r') {
            let start = if bytes[i] == b'b' { i + 2 } else { i + 1 };
            let mut hashes = 0_usize;
            let mut j = start;
            while j < len && bytes[j] == b'#' {
                hashes += 1;
                j += 1;
            }
            if j < len && bytes[j] == b'"' {
                j += 1;
                while j < len {
                    if bytes[j] == b'\n' {
                        out.push('\n');
                        j += 1;
                        continue;
                    }
                    if bytes[j] == b'"' {
                        let mut k = j + 1;
                        let mut matched = 0_usize;
                        while matched < hashes && k < len && bytes[k] == b'#' {
                            matched += 1;
                            k += 1;
                        }
                        if matched == hashes {
                            j = k;
                            break;
                        }
                    }
                    j += 1;
                }
                out.push_str("\"\"");
                i = j;
                continue;
            }
        }
        // Normal / byte string literal `"..."`
        if bytes[i] == b'"' {
            i += 1;
            while i < len {
                if bytes[i] == b'\\' && i + 1 < len {
                    if bytes[i + 1] == b'\n' {
                        out.push('\n');
                    }
                    i += 2;
                } else if bytes[i] == b'"' {
                    i += 1;
                    break;
                } else {
                    if bytes[i] == b'\n' {
                        out.push('\n');
                    }
                    i += 1;
                }
            }
            out.push_str("\"\"");
            continue;
        }
        // Character literal `'x'` or `'\u{...}'` (distinguished from lifetimes `'a` / `'static`)
        if bytes[i] == b'\'' {
            if i + 2 < len && bytes[i + 1] == b'\\' {
                let mut j = i + 2;
                while j < len && bytes[j] != b'\'' && bytes[j] != b'\n' {
                    j += 1;
                }
                if j < len && bytes[j] == b'\'' {
                    out.push_str("'_'");
                    i = j + 1;
                    continue;
                }
            } else if let Some(ch) = source[i + 1..].chars().next() {
                let after = i + 1 + ch.len_utf8();
                if ch != '\n' && after < len && bytes[after] == b'\'' {
                    out.push_str("'_'");
                    i = after + 1;
                    continue;
                }
            } else {
                // Trailing single quote at EOF.
            }
        }

        let ch = source[i..].chars().next().unwrap();
        out.push(ch);
        i += ch.len_utf8();
    }

    out
}

/// True iff `text` contains identifier `word` at ASCII identifier boundaries.
fn contains_ident(text: &str, word: &str) -> bool {
    let bytes = text.as_bytes();
    let wlen = word.len();
    let mut pos = 0_usize;
    while let Some(rel) = text.get(pos..).and_then(|s| s.find(word)) {
        let start = pos.saturating_add(rel);
        let end = start.saturating_add(wlen);
        let left_ok = start.checked_sub(1).is_none_or(|idx| {
            bytes
                .get(idx)
                .is_none_or(|b| !(b.is_ascii_alphanumeric() || *b == b'_'))
        });
        let right_ok = bytes
            .get(end)
            .is_none_or(|b| !(b.is_ascii_alphanumeric() || *b == b'_'));
        if left_ok && right_ok {
            return true;
        }
        pos = start.saturating_add(1);
    }
    false
}

/// Check a single production line for forbidden test switches or boundary
/// `from_proven` calls.
fn check_production_line(rel: &str, line_no: usize, trimmed: &str, violations: &mut Vec<String>) {
    if trimmed.contains("cfg!(") && contains_ident(trimmed, "test") {
        violations.push(format!(
            "{rel}:{line_no}: forbidden runtime `cfg!(test)` switch in production code: `{trimmed}`",
        ));
    }
    if trimmed.contains("env::var") || trimmed.contains("option_env!") {
        violations.push(format!(
            "{rel}:{line_no}: forbidden environment variable lookup in production library code: `{trimmed}`",
        ));
    }
    if rel.starts_with("crates/vs-core/src/boundary/") && contains_ident(trimmed, "from_proven") {
        violations.push(format!(
            "{rel}:{line_no}: forbidden `from_proven` call in Layer 4 boundary module: `{trimmed}`",
        ));
    }
}

/// Validate the item that a top-level `#[cfg(...test...)]` attribute attaches to.
fn validate_cfg_test_target(
    rel: &str,
    attr_line: usize,
    attr_text: &str,
    trimmed: &str,
    violations: &mut Vec<String>,
) {
    let allowed_target = trimmed.starts_with("mod ")
        || trimmed.starts_with("pub(crate) mod ")
        || trimmed.starts_with("extern crate self as vs_core;")
        || trimmed.starts_with("verus!")
        || trimmed.starts_with("crate::record_core!")
        || trimmed.starts_with("use ");
    let exposes_pub = trimmed.starts_with("pub ") && !trimmed.starts_with("pub(crate) mod ");
    if !allowed_target || exposes_pub {
        violations.push(format!(
            "{rel}:{attr_line}: production `#[cfg(...test...)]` (`{attr_text}`) attaches to `{trimmed}`",
        ));
    }
}

/// Extract production code lines outside `#[cfg(test)] mod tests` blocks and
/// audit every remaining `#[cfg(...test...)]` attribute and runtime test switch.
fn audit_production_file(rel: &str, source: &str, violations: &mut Vec<String>) {
    let stripped = strip_comments_and_literals(source);

    let mut brace_depth: usize = 0;
    let mut in_test_mod_depth: Option<usize> = None;
    let mut pending_test_mod_attr = false;
    let mut pending_cfg_test_attr: Option<(usize, String)> = None;
    let mut pending_attr_bracket_depth: usize = 0;

    for (idx, raw_line) in stripped.lines().enumerate() {
        let line_no = idx.saturating_add(1);
        let trimmed = raw_line.trim();

        if let Some(target_depth) = in_test_mod_depth {
            brace_depth = step_delim_depth(brace_depth, raw_line, b'{', b'}').0;
            if brace_depth <= target_depth {
                in_test_mod_depth = None;
            }
            continue;
        }

        if pending_attr_bracket_depth > 0 {
            pending_attr_bracket_depth =
                step_delim_depth(pending_attr_bracket_depth, raw_line, b'[', b']').0;
            continue;
        }

        if (pending_test_mod_attr || pending_cfg_test_attr.is_some()) && trimmed.starts_with("#[") {
            pending_attr_bracket_depth = step_delim_depth(0, raw_line, b'[', b']').0;
            continue;
        }

        if pending_test_mod_attr {
            if trimmed.starts_with("mod tests")
                || (trimmed.starts_with("mod ") && trimmed.contains("_tests"))
            {
                pending_test_mod_attr = false;
                pending_cfg_test_attr = None;
                let base_depth = brace_depth;
                let (next_depth, opened) = step_delim_depth(brace_depth, raw_line, b'{', b'}');
                brace_depth = next_depth;
                if opened && brace_depth > base_depth {
                    in_test_mod_depth = Some(base_depth);
                }
                continue;
            }
            if !trimmed.is_empty() {
                pending_test_mod_attr = false;
            }
        }

        if let Some((attr_line, attr_text)) = pending_cfg_test_attr.as_ref()
            && !trimmed.is_empty()
        {
            validate_cfg_test_target(rel, *attr_line, attr_text, trimmed, violations);
            pending_cfg_test_attr = None;
        }

        check_production_line(rel, line_no, trimmed, violations);

        if trimmed.starts_with("#[cfg(") && contains_ident(trimmed, "test") {
            if brace_depth > 0 {
                violations.push(format!(
                    "{rel}:{line_no}: forbidden `#[cfg(...test...)]` inside production block (brace depth {brace_depth}): `{trimmed}`",
                ));
            } else {
                if trimmed == "#[cfg(test)]" {
                    pending_test_mod_attr = true;
                }
                pending_cfg_test_attr = Some((line_no, trimmed.to_owned()));
            }
        }

        brace_depth = step_delim_depth(brace_depth, raw_line, b'{', b'}').0;
    }
}

#[test]
fn vs_test_01_zero_production_test_switches_and_zero_boundary_from_proven() {
    let manifest_dir = Path::new(env!("CARGO_MANIFEST_DIR"));
    let mut files = Vec::new();
    collect_rs_files(&manifest_dir.join("crates/vs-core/src"), &mut files);
    collect_rs_files(&manifest_dir.join("src"), &mut files);

    assert!(
        files.len() >= 25,
        "expected at least 25 library source files, found {}",
        files.len(),
    );

    let mut violations = Vec::new();
    let mut audited_count = 0_usize;

    for path in files {
        let rel = path
            .strip_prefix(manifest_dir)
            .expect("strip manifest dir")
            .to_string_lossy()
            .replace('\\', "/");

        // Skip dedicated witness/test files compiled only under `cfg(any(test, verus_only))` / `cfg(test)`.
        if rel.ends_with("_witnesses.rs") || rel.ends_with("_tests.rs") {
            continue;
        }

        let source = fs::read_to_string(&path).expect("read library source file");
        audit_production_file(&rel, &source, &mut violations);
        audited_count = audited_count.saturating_add(1);
    }

    assert!(
        audited_count >= 20,
        "expected at least 20 production files audited, got {audited_count}",
    );
    assert!(
        violations.is_empty(),
        "VS-TEST-01 / ARC-TEST-01 audit violations:\n{}",
        violations.join("\n"),
    );

    // Self-check negative controls proving our scanner catches real violations!
    let mut synthetic_violations = Vec::new();
    audit_production_file(
        "crates/vs-core/src/boundary/fake.rs",
        "pub fn bypass(x: u32) { if cfg!(test) {} let _ = Refined::from_proven(x); }",
        &mut synthetic_violations,
    );
    assert!(
        synthetic_violations
            .iter()
            .any(|v| v.contains("cfg!(test)")),
        "scanner must catch runtime cfg!(test)",
    );
    assert!(
        synthetic_violations
            .iter()
            .any(|v| v.contains("from_proven")),
        "scanner must catch Layer 4 boundary from_proven",
    );

    let mut nested_cfg_violations = Vec::new();
    audit_production_file(
        "crates/vs-core/src/fake.rs",
        "impl Foo {\n    #[cfg(test)]\n    pub fn test_only_ctor() {}\n}\n",
        &mut nested_cfg_violations,
    );
    assert!(
        nested_cfg_violations
            .iter()
            .any(|v| v.contains("inside production block")),
        "scanner must catch #[cfg(test)] constructor inside production impl",
    );
}
