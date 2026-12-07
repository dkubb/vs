//! `vs` (versus) — Verus-verified, self-hosted parse-don't-validate
//! refinement types in Rust.
//!
//! See [`docs/IDEA.md`] and [`docs/ARCHITECTURE.md`] in the repository
//! root for the authoritative specifications.
//!
//! [`docs/IDEA.md`]: https://github.com/dkubb/vs/blob/main/docs/IDEA.md
//! [`docs/ARCHITECTURE.md`]: https://github.com/dkubb/vs/blob/main/docs/ARCHITECTURE.md
#![cfg_attr(
    feature = "literals",
    doc = "

## Compile-time literal macros (`literals` feature)

With the `literals` feature enabled, [`duration!`] validates nanosecond bounds
at compile time and expands directly through the `vs` facade:

```
use core::time::Duration;
use vs::{DurationError, Refined, duration};

type RetryBackoff = duration!(250ms..=30s);
type MinDelay = duration!(500us..);
type MaxTimeout = duration!(..=5m);

let ok = Refined::<Duration, RetryBackoff>::try_new(Duration::from_secs(2)).unwrap();
assert_eq!(ok.as_inner().as_secs(), 2);

let too_short = Duration::from_millis(100);
assert_eq!(
    Refined::<Duration, RetryBackoff>::try_new(too_short),
    Err(DurationError::OutOfRange { value: too_short }),
);

assert!(Refined::<Duration, MinDelay>::try_new(Duration::from_millis(1)).is_ok());
assert!(Refined::<Duration, MaxTimeout>::try_new(Duration::from_secs(60)).is_ok());
```

Inverted duration bounds fail at compile time:

```compile_fail
use core::time::Duration;
use vs::{Refined, duration};

type Inverted = duration!(30s..=250ms);
let _ = Refined::<Duration, Inverted>::try_new(Duration::from_secs(1));
```

Bounds exceeding `core::time::Duration::MAX` fail at compile time:

```compile_fail
use core::time::Duration;
use vs::{Refined, duration};

type Overflow = duration!(18446744073709551616s..);
let _ = Refined::<Duration, Overflow>::try_new(Duration::ZERO);
```

Missing unit suffixes fail at compile time:

```compile_fail
use core::time::Duration;
use vs::{Refined, duration};

type MissingUnit = duration!(10..=20);
let _ = Refined::<Duration, MissingUnit>::try_new(Duration::from_secs(15));
```

[`float_range!`] validates closed decimal bounds as exact `i64` rationals at
compile time and expands directly through the `vs` facade:

```
use vs::{FloatError, Refined, float_range};

type Probability = float_range!(0.0..=1.0);
type SignedBand = float_range!(-1.5..=2.5);

let p = Refined::<f64, Probability>::try_new(0.75_f64).unwrap();
assert_eq!(*p.as_inner(), 0.75_f64);
assert_eq!(
    Refined::<f64, Probability>::try_new(-0.01_f64),
    Err(FloatError::OutOfRange { value: -0.01_f64 }),
);
assert_eq!(
    Refined::<f64, Probability>::try_new(f64::NAN),
    Err(FloatError::IsNan),
);

let band = Refined::<f32, SignedBand>::try_new(-1.5_f32).unwrap();
assert_eq!(*band.as_inner(), -1.5_f32);
```

Inverted float ranges fail at compile time:

```compile_fail
use vs::{Refined, float_range};

type Inverted = float_range!(1.0..=0.0);
let _ = Refined::<f64, Inverted>::try_new(0.5_f64);
```

`NaN` bounds in `float_range!` fail at compile time:

```compile_fail
use vs::{Refined, float_range};

type BadNan = float_range!(0.0..=f64::NAN);
let _ = Refined::<f64, BadNan>::try_new(0.5_f64);
```

Infinite bounds in `float_range!` fail at compile time:

```compile_fail
use vs::{Refined, float_range};

type BadInf = float_range!(-inf..=1.0);
let _ = Refined::<f64, BadInf>::try_new(0.5_f64);
```

Open-ended `float_range!` forms fail at compile time:

```compile_fail
use vs::{Refined, float_range};

type Open = float_range!(..=1.0);
let _ = Refined::<f64, Open>::try_new(0.5_f64);
```

Half-open `float_range!` forms fail at compile time:

```compile_fail
use vs::{Refined, float_range};

type HalfOpen = float_range!(0.0..1.0);
let _ = Refined::<f64, HalfOpen>::try_new(0.5_f64);
```
"
)]
#![cfg_attr(
    feature = "regex",
    doc = "

## Compile-time regex patterns (`regex` feature)

With the `regex` feature enabled, [`define_pattern!`] validates whole-string
anchored (`\\A(?:RE)\\z`) regular expressions at compile time on stable Rust
and expands directly through the `vs` facade:

```
use vs::{PatternError, Refined, define_pattern};

define_pattern!(pub Name = r\"^(?:[A-Z])(?:-?[A-Za-z]+)*$\");
// Positive control: a trailing newline closes the extended-mode comment before `)\\z`.
define_pattern!(pub ExtendedOk = \"(?x)x #tail\\n\");

let ok = Refined::<String, Name>::try_new(String::from(\"A-Bc-De\")).unwrap();
assert_eq!(ok.as_inner(), \"A-Bc-De\");
assert_eq!(
    Refined::<&str, Name>::try_new(\"abc\"),
    Err(PatternError::NoMatch),
);
assert_eq!(*Refined::<&str, ExtendedOk>::try_new(\"x\").unwrap().as_inner(), \"x\");
```

An unterminated `(?x)` trailing comment fails at compile time through the `vs`
facade because `#tail` comments out `\\A(?:RE)\\z`'s closing `)\\z`:

```compile_fail
use vs::define_pattern;

define_pattern!(pub CommentHazard = r\"(?x)x #tail\");
```

Malformed regex syntax also fails at compile time:

```compile_fail
use vs::define_pattern;

define_pattern!(pub Unclosed = r\"[unclosed\");
```
"
)]
#![cfg_attr(
    all(feature = "chrono", feature = "literals"),
    doc = "

With `chrono` and `literals` enabled, [`date!`] validates proleptic Gregorian
ISO 8601 bounds at compile time and expands directly through the `vs` facade:

```
use chrono::{Datelike as _, NaiveDate};
use vs::{DateError, Refined, date};

type ReleaseWindow = date!(2020-01-01..=2030-12-31);
type SinceY2K = date!(2000-01-01..);
type ThisCentury = date!(..=2100-12-31);

let ok = Refined::<NaiveDate, ReleaseWindow>::try_new(
    NaiveDate::from_ymd_opt(2024, 5, 28).unwrap(),
)
.unwrap();
assert_eq!(ok.as_inner().year(), 2024);

let too_late = NaiveDate::from_ymd_opt(2031, 1, 1).unwrap();
assert_eq!(
    Refined::<NaiveDate, ReleaseWindow>::try_new(too_late),
    Err(DateError::OutOfRange { value: too_late }),
);

assert!(
    Refined::<NaiveDate, SinceY2K>::try_new(NaiveDate::from_ymd_opt(2000, 1, 1).unwrap()).is_ok()
);
assert!(
    Refined::<NaiveDate, ThisCentury>::try_new(NaiveDate::from_ymd_opt(2100, 12, 31).unwrap())
        .is_ok()
);
```

Inverted date bounds fail at compile time:

```compile_fail
use chrono::NaiveDate;
use vs::{Refined, date};

type Inverted = date!(2030-01-01..=2020-01-01);
let _ = Refined::<NaiveDate, Inverted>::try_new(NaiveDate::from_ymd_opt(2025, 1, 1).unwrap());
```

Invalid calendar dates (such as century non-leap Feb 29) fail at compile time:

```compile_fail
use chrono::NaiveDate;
use vs::{Refined, date};

type BadCenturyLeap = date!(1900-02-29..);
let _ = Refined::<NaiveDate, BadCenturyLeap>::try_new(NaiveDate::from_ymd_opt(2000, 1, 1).unwrap());
```

Half-open date ranges fail at compile time:

```compile_fail
use chrono::NaiveDate;
use vs::{Refined, date};

type HalfOpen = date!(2020-01-01..2030-12-31);
let _ = Refined::<NaiveDate, HalfOpen>::try_new(NaiveDate::from_ymd_opt(2025, 1, 1).unwrap());
```
"
)]
#![cfg_attr(
    all(feature = "decimal", feature = "literals"),
    doc = "

## Compile-time fixed-point decimal ranges (`decimal` + `literals` features)

With both `decimal` and `literals` enabled, [`decimal!`] validates closed
fixed-point decimal ranges at compile time and expands directly through the
`vs` facade:

```
use rust_decimal::Decimal;
use vs::{DecimalError, Refined, decimal};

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

Open-ended lower decimal ranges fail at compile time:

```compile_fail
use rust_decimal::Decimal;
use vs::{Refined, decimal};

type OpenLower = decimal!(0.01..);
let _ = Refined::<Decimal, OpenLower>::try_new(Decimal::ONE);
```

Open-ended upper decimal ranges fail at compile time:

```compile_fail
use rust_decimal::Decimal;
use vs::{Refined, decimal};

type OpenUpper = decimal!(..=999.99);
let _ = Refined::<Decimal, OpenUpper>::try_new(Decimal::ONE);
```

Unbounded decimal ranges fail at compile time:

```compile_fail
use rust_decimal::Decimal;
use vs::{Refined, decimal};

type Unbounded = decimal!(..);
let _ = Refined::<Decimal, Unbounded>::try_new(Decimal::ONE);
```

Inverted decimal ranges fail at compile time:

```compile_fail
use rust_decimal::Decimal;
use vs::{Refined, decimal};

type Inverted = decimal!(10.00..=5.00);
let _ = Refined::<Decimal, Inverted>::try_new(Decimal::ONE);
```
"
)]
#![no_std]

pub use vs_core::*;

#[cfg(all(
    doctest,
    feature = "serde",
    feature = "literals",
    feature = "chrono",
    feature = "decimal",
    feature = "regex",
))]
#[doc = include_str!("../README.md")]
mod readme_doctests {}
