//! `vs-core` — `#![no_std]` + `alloc` Verus-verified refinement kernel.
//!
//! Refer to `docs/IDEA.md` and `docs/ARCHITECTURE.md` in the repository
//! root for the authoritative specification and stratified architecture.
#![cfg_attr(
    feature = "literals",
    doc = "

## Compile-time literal macros (`literals` feature)

Direct `vs_core` consumers resolve [`duration!`] directly through `::vs_core`:

```
use core::time::Duration;
use vs_core::{DurationError, Refined, duration};

type RetryBackoff = duration!(250ms..=30s);
type MinDelay = duration!(1s..);
type MaxTimeout = duration!(..=1d);

let ok = Refined::<Duration, RetryBackoff>::try_new(Duration::from_secs(5)).unwrap();
assert_eq!(ok.as_inner().as_secs(), 5);

let too_long = Duration::from_secs(31);
assert_eq!(
    Refined::<Duration, RetryBackoff>::try_new(too_long),
    Err(DurationError::OutOfRange { value: too_long }),
);

assert!(Refined::<Duration, MinDelay>::try_new(Duration::from_secs(1)).is_ok());
assert!(Refined::<Duration, MaxTimeout>::try_new(Duration::from_secs(3_600)).is_ok());
```

Inverted bounds fail at compile time on the direct `vs_core` path:

```compile_fail
use core::time::Duration;
use vs_core::{Refined, duration};

type Inverted = duration!(30s..=250ms);
let _ = Refined::<Duration, Inverted>::try_new(Duration::from_secs(1));
```

Bounds exceeding `core::time::Duration::MAX` fail at compile time on the direct
`vs_core` path:

```compile_fail
use core::time::Duration;
use vs_core::{Refined, duration};

type Overflow = duration!(..=18446744073709551616000000000ns);
let _ = Refined::<Duration, Overflow>::try_new(Duration::ZERO);
```

Half-open duration ranges fail at compile time on the direct `vs_core` path:

```compile_fail
use core::time::Duration;
use vs_core::{Refined, duration};

type HalfOpen = duration!(1s..10s);
let _ = Refined::<Duration, HalfOpen>::try_new(Duration::from_secs(5));
```

Direct `vs_core` consumers resolve [`float_range!`] directly through `::vs_core`:

```
use vs_core::{FloatError, Refined, float_range};

type Probability = float_range!(0.0..=1.0);
type SignedBand = float_range!(-0.5..=0.25);

let p = Refined::<f64, Probability>::try_new(0.5_f64).unwrap();
assert_eq!(*p.as_inner(), 0.5_f64);
assert_eq!(
    Refined::<f64, Probability>::try_new(1.5_f64),
    Err(FloatError::OutOfRange { value: 1.5_f64 }),
);
assert_eq!(
    Refined::<f64, Probability>::try_new(f64::NAN),
    Err(FloatError::IsNan),
);

let s = Refined::<f32, SignedBand>::try_new(-0.25_f32).unwrap();
assert_eq!(*s.as_inner(), -0.25_f32);
```

Inverted float ranges fail at compile time on the direct `vs_core` path:

```compile_fail
use vs_core::{Refined, float_range};

type Inverted = float_range!(1.5..=1.0);
let _ = Refined::<f64, Inverted>::try_new(1.25_f64);
```

`NaN` float range bounds fail at compile time on the direct `vs_core` path:

```compile_fail
use vs_core::{Refined, float_range};

type BadNan = float_range!(NaN..=1.0);
let _ = Refined::<f64, BadNan>::try_new(0.5_f64);
```

Infinite float range bounds fail at compile time on the direct `vs_core` path:

```compile_fail
use vs_core::{Refined, float_range};

type BadInf = float_range!(0.0..=inf);
let _ = Refined::<f64, BadInf>::try_new(0.5_f64);
```

Open-ended float ranges fail at compile time on the direct `vs_core` path:

```compile_fail
use vs_core::{Refined, float_range};

type Open = float_range!(0.0..);
let _ = Refined::<f64, Open>::try_new(0.5_f64);
```

Half-open float ranges fail at compile time on the direct `vs_core` path:

```compile_fail
use vs_core::{Refined, float_range};

type HalfOpen = float_range!(0.0..1.0);
let _ = Refined::<f64, HalfOpen>::try_new(0.5_f64);
```
"
)]
#![cfg_attr(
    feature = "regex",
    doc = "

## Compile-time regex patterns (`regex` feature)

Direct `vs_core` consumers define whole-string anchored (`\\A(?:RE)\\z`) regex
rules on stable Rust with [`define_pattern!`]:

```
use vs_core::{PatternError, Refined, define_pattern};

define_pattern!(pub Ident = r\"^[A-Z][a-z0-9_]*$\");
// Positive control: a newline closes the extended-mode comment before `)\\z`.
define_pattern!(pub ExtendedOk = \"(?x)x #tail\\n\");

let ok = Refined::<String, Ident>::try_new(String::from(\"Item_1\")).unwrap();
assert_eq!(ok.as_inner(), \"Item_1\");
assert_eq!(
    Refined::<&str, Ident>::try_new(\"bad\"),
    Err(PatternError::NoMatch),
);
assert_eq!(*Refined::<&str, ExtendedOk>::try_new(\"x\").unwrap().as_inner(), \"x\");
```

An unterminated `(?x)` trailing comment comments out `\\A(?:RE)\\z`'s closing
`)\\z` and fails at compile time on the direct `vs_core` path:

```compile_fail
use vs_core::define_pattern;

define_pattern!(pub CommentHazard = r\"(?x)x #tail\");
```

Handwritten [`RegexPattern`] implementations with malformed patterns fail
fallibly with [`PatternError::InvalidPattern`] rather than panicking:

```
use vs_core::{Pattern, PatternError, Refined, RegexPattern};

struct Bad;
impl RegexPattern for Bad {
    const PATTERN: &'static str = r\"(?x)x #tail\";
}

assert_eq!(
    Refined::<&str, Pattern<Bad>>::try_new(\"x\"),
    Err(PatternError::InvalidPattern),
);
```
"
)]
#![cfg_attr(
    all(feature = "chrono", feature = "literals"),
    doc = "

Direct `vs_core` consumers resolve [`date!`] directly through `::vs_core`:

```
use chrono::{Datelike as _, NaiveDate};
use vs_core::{DateError, Refined, date};

type ReleaseWindow = date!(2020-01-01..=2030-12-31);
type SinceY2K = date!(2000-01-01..);
type ThisCentury = date!(..=2100-12-31);

let ok = Refined::<NaiveDate, ReleaseWindow>::try_new(
    NaiveDate::from_ymd_opt(2024, 2, 29).unwrap(),
)
.unwrap();
assert_eq!(ok.as_inner().year(), 2024);

let too_early = NaiveDate::from_ymd_opt(2019, 12, 31).unwrap();
assert_eq!(
    Refined::<NaiveDate, ReleaseWindow>::try_new(too_early),
    Err(DateError::OutOfRange { value: too_early }),
);

assert!(
    Refined::<NaiveDate, SinceY2K>::try_new(NaiveDate::from_ymd_opt(2000, 1, 1).unwrap()).is_ok()
);
assert!(
    Refined::<NaiveDate, ThisCentury>::try_new(NaiveDate::from_ymd_opt(2100, 12, 31).unwrap())
        .is_ok()
);
```

Inverted date bounds fail at compile time on the direct `vs_core` path:

```compile_fail
use chrono::NaiveDate;
use vs_core::{Refined, date};

type Inverted = date!(2030-12-31..=2020-01-01);
let _ = Refined::<NaiveDate, Inverted>::try_new(NaiveDate::from_ymd_opt(2025, 1, 1).unwrap());
```

Non-leap-year Feb 29 fails at compile time on the direct `vs_core` path:

```compile_fail
use chrono::NaiveDate;
use vs_core::{Refined, date};

type BadLeap = date!(2023-02-29..=2023-03-01);
let _ = Refined::<NaiveDate, BadLeap>::try_new(NaiveDate::from_ymd_opt(2023, 3, 1).unwrap());
```

Half-open date ranges fail at compile time on the direct `vs_core` path:

```compile_fail
use chrono::NaiveDate;
use vs_core::{Refined, date};

type HalfOpen = date!(2020-01-01..2030-12-31);
let _ = Refined::<NaiveDate, HalfOpen>::try_new(NaiveDate::from_ymd_opt(2025, 1, 1).unwrap());
```
"
)]
#![cfg_attr(
    all(feature = "decimal", feature = "literals"),
    doc = "

## Compile-time fixed-point decimal ranges (`decimal` + `literals` features)

Direct `vs_core` consumers validate closed decimal ranges at compile time with
[`decimal!`] (resolving through `::vs_core::DecimalInRange`):

```
use rust_decimal::Decimal;
use vs_core::{DecimalError, Refined, decimal};

type UnitPrice = decimal!(0.01..=999.99);
type SignedDelta = decimal!(-10.5..=25);

let ok = Refined::<Decimal, UnitPrice>::try_new(Decimal::new(1999, 2)).unwrap();
assert_eq!(*ok.as_inner(), Decimal::new(1999, 2));

let zero = Decimal::ZERO;
assert_eq!(
    Refined::<Decimal, UnitPrice>::try_new(zero),
    Err(DecimalError::OutOfRange { value: zero }),
);

assert!(Refined::<Decimal, SignedDelta>::try_new(Decimal::new(-105, 1)).is_ok());
assert!(Refined::<Decimal, SignedDelta>::try_new(Decimal::new(25, 0)).is_ok());
```

Open-ended lower ranges fail at compile time on the direct `vs_core` path:

```compile_fail
use rust_decimal::Decimal;
use vs_core::{Refined, decimal};

type OpenLower = decimal!(0.01..);
let _ = Refined::<Decimal, OpenLower>::try_new(Decimal::ONE);
```

Open-ended upper ranges fail at compile time on the direct `vs_core` path:

```compile_fail
use rust_decimal::Decimal;
use vs_core::{Refined, decimal};

type OpenUpper = decimal!(..=999.99);
let _ = Refined::<Decimal, OpenUpper>::try_new(Decimal::ONE);
```

Half-open decimal ranges fail at compile time on the direct `vs_core` path:

```compile_fail
use rust_decimal::Decimal;
use vs_core::{Refined, decimal};

type HalfOpen = decimal!(0.01..999.99);
let _ = Refined::<Decimal, HalfOpen>::try_new(Decimal::ONE);
```

Inverted decimal ranges fail at compile time on the direct `vs_core` path:

```compile_fail
use rust_decimal::Decimal;
use vs_core::{Refined, decimal};

type Inverted = decimal!(10.00..=5.00);
let _ = Refined::<Decimal, Inverted>::try_new(Decimal::ONE);
```
"
)]
#![no_std]
#![cfg_attr(coverage_nightly, feature(coverage_attribute))]
// Verus's `verus!` macro synthesizes undocumented `pub spec fn is_<Variant>`
// helper methods on `pub enum`s in separate `impl` blocks. Ordinary `cargo`,
// `clippy`, and `cargo doc` still enforce `#![deny(missing_docs)]` strictly.
#![cfg_attr(verus_only, allow(missing_docs))]

extern crate alloc;
#[cfg(all(test, any(feature = "regex", feature = "literals")))]
extern crate self as vs_core;
#[cfg(feature = "regex")]
extern crate std;

pub mod algebra;
pub mod boundary;
pub mod composition;
#[cfg(any(test, verus_only))]
mod composition_witnesses;
pub mod implies;
#[cfg(any(test, verus_only))]
mod implies_witnesses;
pub mod kernel;
pub mod macros;
pub mod macros_core;
pub mod primitive;
#[cfg(any(test, verus_only))]
mod string_witnesses;
pub mod transform;
pub mod trusted_std;

/// Internal `vstd` re-export used by declarative macros so callers in ordinary
/// Rust crates do not need a direct `vstd` dependency (`ARC-L1-06`, `ARC-L3-01`).
#[doc(hidden)]
pub use vstd as __vstd;

/// Internal `serde` re-export used by `__vs_emit_serde!` so consumer crates
/// enabling `vs/serde` do not need a direct `serde` dependency (`ARC-STRAT-01`).
#[cfg(feature = "serde")]
#[doc(hidden)]
pub use serde as __serde;

/// Internal `proptest` re-export used by `__vs_emit_proptest!` so consumer
/// crates enabling `vs/proptest` do not need a direct `proptest` dependency
/// (`ARC-STRAT-01`, `ARC-L4-01`).
#[cfg(feature = "proptest")]
#[doc(hidden)]
pub use proptest as __proptest;

#[cfg(feature = "chrono")]
pub use boundary::date::{
    DateAtLeast, DateAtMost, DateError, DateInRange, NAIVE_DATE_MAX_DAYS, NAIVE_DATE_MIN_DAYS,
};

pub use boundary::float::{
    Finite, Float, FloatError, FloatErrorModel, FloatRangeGate, FloatRangeNarrowGate,
    InClosedRange, NotInfinite, NotNan,
};

#[cfg(feature = "proptest")]
pub use boundary::float::ArbitraryFloat;
#[cfg(feature = "serde")]
pub use boundary::serde::{
    DeserializeRule, deserialize_closed_set, parse_then_refine, serialize_closed_set,
};

#[cfg(feature = "proptest")]
pub use boundary::proptest::{
    ArbitraryChar, ArbitraryCheck, ArbitraryNumeric, ArbitraryPredicate, ArbitraryRule,
    arbitrary_closed_set, arbitrary_closed_set_invalid, arbitrary_record, arbitrary_total_map,
    profiled_refined, strategy_from_char_set,
};

#[cfg(feature = "proptest")]
pub use boundary::testing;
#[cfg(feature = "proptest")]
pub use boundary::testing::{
    SchemaProbe, assert_collection_boundary_matrix, assert_int_boundary_matrix,
    assert_schema_boundary_matrix, assert_string_boundary_matrix, prop_image_refines,
    prop_rule_schema_cross_check, prop_schema_cross_check, prop_string_schema_cross_check,
    prop_total, schema_denotes,
};

#[cfg(feature = "chrono")]
pub use boundary::datetime::{
    DATETIME_MAX_SECS, DATETIME_MIN_SECS, DateTimeAtLeast, DateTimeAtMost, DateTimeBoundGate,
    DateTimeError, DateTimeInRange, DateTimeRangeGate,
};
#[cfg(all(feature = "chrono", verus_only))]
pub use boundary::datetime::{spec_datetime_secs, spec_datetime_subsec_nanos, spec_datetime_ticks};

#[cfg(feature = "decimal")]
pub use boundary::decimal::{
    DECIMAL_MAX_MANTISSA, DECIMAL_MAX_PRECISION, DECIMAL_MAX_SCALE, DECIMAL_MAX_SCALE_U8,
    DECIMAL_MIN_MANTISSA, DecimalError, DecimalInRange, DecimalInRangeGate, DecimalPositive,
    DecimalPrecision, DecimalPrecisionGate, DecimalScale, DecimalScaleGate, significant_digits,
};
#[cfg(all(feature = "decimal", verus_only))]
pub use boundary::decimal::{
    SpecDecimalError, spec_decimal_mantissa, spec_decimal_scale, spec_significant_digits,
};

#[cfg(feature = "unicode")]
pub use boundary::unicode;
#[cfg(feature = "unicode")]
pub use boundary::unicode::PrintableChar;
#[cfg(all(feature = "unicode", verus_only))]
pub use boundary::unicode::{spec_non_ascii_unicode_printable, spec_unicode_printable};

#[cfg(feature = "url")]
pub use boundary::url::{HTTP_URL_MAX_LEN, HttpUrl, HttpUrlError};
#[cfg(all(feature = "url", verus_only))]
pub use boundary::url::{
    spec_http_url_admits, spec_http_url_error, spec_map_len_error, spec_url_canonical_bytes,
    spec_url_has_fragment, spec_url_has_host, spec_url_has_userinfo, spec_url_is_http_scheme,
};

pub use algebra::{
    AdmittedSet, BranchKind, BranchList, CLOSED_SET_ERROR_MAX_CHARS, CharRange, CharRangeError,
    CharSet, CharSetError, ClosedSetError, DATETIME_TICKS_PER_SECOND, DecimalBound,
    DecimalInterval, DescribeAdmitted, DescribeOpaque, FloatInterval, IntInterval, IntScalarKind,
    IntSchemaValue, LabelSet, LenBound, LenBoundError, LenUnit, MAX_CHAR_SET_RANGES, Morphism,
    NotStrictlySeparatedError, ScalarInterval, Schema, SchemaChar, SchemaEqValue, SchemaError,
    SchemaInterval, SchemaOrdValue, SchemaRule, SchemaValue, SchemaView, SizeProfile,
    StrSchemaValue, StrictlySeparatedRanges, TotalMap, TotalMapError, TotalMapIter, char_pred,
    char_succ, integer_interval_from_bounds, is_strictly_separated, parse_closed_set,
    truncate_char_prefix,
};
#[cfg(verus_only)]
pub use algebra::{
    SpecDecimalBound, SpecDecimalInterval, SpecFloatInterval, SpecIntInterval, SpecScalarInterval,
    SpecSchema, SpecSchemaValue, lemma_decimal_interval_intersect_assoc,
    lemma_decimal_interval_intersect_comm, lemma_decimal_interval_intersect_self,
    lemma_spec_canonicalized_canonical, lemma_spec_collection_canonical,
    lemma_spec_decimal_interval_canonical, lemma_spec_int_interval_canonical,
    lemma_spec_schema_intersect_canonical, lemma_spec_schema_intersect_denotes,
    lemma_spec_schema_intersect_idempotent, lemma_spec_schema_intersect_nonempty_canonical,
    lemma_spec_schema_intersect_nonempty_denotes, lemma_spec_schema_union_canonical,
    lemma_spec_schema_union_denotes, lemma_spec_schema_union_idempotent,
    lemma_spec_string_canonical, spec_scalar_interval_valid, spec_schema_intersect,
    spec_schema_intersect_many, spec_schema_intersect_nonempty, spec_schema_union,
    spec_schemas_incompatible,
};
pub use composition::{
    All, AllLift, And, AndLift, Any, ErrorLift, IdLift, LiftErr, MapErr, Not, Or, OrCompatible,
    PipelineCompatible, Xor,
};
pub use kernel::{
    Check, Filter, Implies, Model, Opaque, PureFilter, Refined, Rejected, Rule, SpecRule,
    StableModel, VerifiedClone, VerifiedEq, VerifiedErrorMapper, VerifiedOrd, unwrap_proved_some,
};
pub use primitive::closed_set_core as closed_set;
pub use primitive::{
    AllItems, AllKeys, AllMap, AllValues, AndCollection, AnyOf, Ascii, AsciiAlphabetic,
    AsciiAlphanumeric, AsciiDigit, AsciiGraphic, AtLeast, AtMost, BoundedLine, BoundedText,
    CharCodeGate, CharEither, CharExcept, CharLiteral, CharPredicate,
    CharStableUnderAsciiLowercase, CharStableUnderAsciiUppercase, ClosedSet, ClosedSetTableError,
    CollectionError, CollectionLenLift, DURATION_MAX_NANOS, Distinct, DurationAtLeast,
    DurationAtMost, DurationError, DurationInRange, EachChar, EqualTo, FirstChar, GreaterThan,
    HostPort, IdentChar, IdentDashChar, IdentStart, IdentityKey, IndexBelow, IndexError,
    ItemPredicate, KeyFn, LenBytes, LenChars, LenEntries, LenGate, LenItems, LenItemsGate,
    LessThan, MapError, MapKeyLift, MapLenLift, MapValLift, NANOS_PER_SEC, Negative, NetError,
    NetErrorModel, NonControl, NonEmpty, NonEmptyCollection, NonEmptyMinGate, NonEmptyVec,
    NonLoopback, NonMulticast, NonUnspecified, NonZero, NoneOf, NormalRelativePath, NotEqualTo,
    Numeric, NumericError, OwnedStrCarrier, PathError, PathErrorModel, Positive, PrintableLine,
    PrintableMultiline, PushError, RejectsTrimWhitespace, RelativePath, Sorted,
    StableUnderElementMap, StrCarrier, StringError, UniqueByKey, VerifiedBTreeKey, Within,
    checked_duration_from_nanos, nanos_to_secs_subsec, str_cmp, verify_table,
};
#[cfg(feature = "hex")]
pub use primitive::{
    EvenHexLenGate, HexChar, HexFixedAny, HexFixedLower, HexFixedNormalized, HexLowerChar,
};
pub use transform::{
    PreservesAsciiLowercase, PreservesAsciiUppercase, PreservesTrimmed, StableUnderAsciiLowercase,
    StableUnderAsciiUppercase, StableUnderTrim, Trim,
};
pub use trusted_std::Gate;

#[cfg(feature = "literals")]
pub use vs_macros::{date, decimal, duration, float_range};

#[cfg(feature = "regex")]
pub use boundary::pattern::{Pattern, PatternError, RegexPattern};
#[cfg(feature = "regex")]
pub use vs_macros::define_pattern;

/// Placeholder kernel crate name constant.
pub const CRATE_NAME: &str = "vs-core";
