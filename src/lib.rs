//! `vs` (versus) — Verus-verified, self-hosted parse-don't-validate
//! refinement types in Rust.
//!
//! See [`docs/IDEA.md`] and [`docs/ARCHITECTURE.md`] in the repository
//! root for the authoritative specifications.
//!
//! [`docs/IDEA.md`]: https://github.com/dkubb/whittle/blob/main/docs/IDEA.md
//! [`docs/ARCHITECTURE.md`]: https://github.com/dkubb/whittle/blob/main/docs/ARCHITECTURE.md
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
"
)]
#![no_std]

pub use vs_core::*;
