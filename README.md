# `vs` (versus)

Verus-verified, self-hosted parse-don't-validate refinement types in Rust.
Narrow untrusted inputs *versus* admissible domain invariants at construction,
and carry machine-checked invariants downstream.

`Refined<T, R>` is a zero-cost `#[repr(transparent)]` wrapper around `T` whose
sole public construction path (`Refined::try_new`) enforces `R: Rule<T>`. Under
ordinary `cargo`, Verus ghosts erase to zero runtime overhead; under Verus,
every refined value carries a machine-checked `#[verifier::type_invariant]`
exposing the exact carried set `carried(R)` to verified callers.

What sets `vs` apart from plain validation libraries:

- **Single audited construction boundary:** private fields, zero `unsafe`, and
  sealed `Implies` / `PureFilter` / `Gate` traits enforce invariants at
  construction in both ordinary Rust and Verus.
- **Zero-cost proof-preserving weakening:** widen types such as
  `Within<10, 20>` → `Within<0, 100>` or `NormalRelativePath` → `RelativePath`
  with `.weaken()` over compile-time-gated, Verus-proved edges.
- **DoS-capped wire deserialization:** `LenItems`, `LenEntries`, `LenBytes`,
  `LenChars`, `HexFixed*`, and `HttpUrl` enforce pre-allocation / pre-parse
  bounds across combinators (`And`, `Or`, `All`, `Any`, `MapErr`, `LiftErr`).
- **Self-hosted schema algebra:** sealed canonical `Schema` intersections,
  unions, runtime reflection (`admitted_set!`), and constructive `proptest`
  generation.
- **`#![no_std]` + `alloc` core:** zero default dependencies; only `regex` and
  `proptest` pull in `std`.

## Why

Primitive types remember nothing. Every callee either re-validates "just in
case" or trusts and panics at runtime:

```rust
fn apply_discount(percent: u8, price: u64) -> u64 {
    assert!(percent <= 100, "invalid percent");
    let discount = u64::try_from(u128::from(price) * u128::from(percent) / 100)
        .unwrap_or(price);
    price - discount
}

assert_eq!(apply_discount(15, 100), 85);
```

With `vs`, the boundary narrows the raw value once, and downstream code uses
the refined value without re-validating:

```rust
use vs::Refined;
use vs::primitive::Within;

type Percent = Refined<u8, Within<0, 100>>;

fn apply_discount(percent: Percent, price: u64) -> u64 {
    let p = u128::from(*percent.as_inner());
    let discount = u64::try_from(u128::from(price) * p / 100)
        .unwrap_or(price);
    price - discount
}

let p: Percent = Refined::try_new(15_u8).unwrap();
assert_eq!(apply_discount(p, 100), 85);
assert_eq!(apply_discount(p, u64::MAX), 15_679_732_462_653_118_873);
```

**Plain Rust vs. Verus:** Under ordinary `cargo`, `Refined::try_new` and every
compile-time gate still enforce all built-in rules, while custom `Rule`/`Check`
proof obligations remain unchecked unless your crate runs `cargo verus verify`
(see [`docs/verification.md`](docs/verification.md)).

## Workspace and Install

The `dkubb/vs` workspace ships three crates (`edition = "2024"`,
`rust-version = "1.99.1"`, zero `unsafe`, zero nightly features):

- **`vs`** — thin `#![no_std]` facade re-exporting `vs-core` and forwarding
  optional features.
- **`vs-core`** — `#![no_std]` + `alloc` Verus-verified kernel, primitives,
  self-hosted algebra, dual-target macros, and quarantined Layer 4 adapters.
- **`vs-macros`** — stable proc-macro crate providing compile-time validated
  literal and pattern helpers (`duration!`, `date!`, `float_range!`,
  `decimal!`, `define_pattern!`).

`vs` is currently unreleased (`0.0.0`); depend on it directly from git:

```toml
[dependencies]
vs = { git = "https://github.com/dkubb/vs" }

# Or opt into additive features as needed:
# vs = { git = "https://github.com/dkubb/vs", features = ["serde", "literals"] }
```

Default features are empty (`default = []`).

## Quick Start

### Named Domain Newtype (`refinement!`)

Applications wrap `Refined<T, R>` in a nominal newtype with a flat domain error
enum. One `refinement!` declaration generates the sealed struct, typed error
enum with `Display`/`Error`, `try_new`, `as_inner`, `into_inner`, `AsRef`,
`TryFrom`, opt-in `Display`, Verus specs, and feature-gated `serde` / `proptest`
impls:

```rust
use vs::primitive::{AsciiAlphanumeric, EachChar, LenChars, StringError};
use vs::{And, refinement};

refinement! {
    /// 3..=8 ASCII alphanumeric flight code.
    #[derive(Debug, Clone, PartialEq, Eq, Hash)]
    pub FlightCode: String, And<LenChars<3, 8>, EachChar<AsciiAlphanumeric>>;
    impl Display;
    impl TryFrom<&str>;
    impl AsRef<str>;

    /// Flat domain error returned by [`FlightCode::try_new`].
    #[derive(Clone, Copy)]
    error StringError => pub FlightCodeError {
        /// Length outside `3..=8`.
        StringError::CharCountOutOfRange { actual } => Length {
            /// Observed character count.
            actual: usize,
        }: "flight code length {actual} not in 3..=8",
        /// Non-alphanumeric character.
        StringError::BadChar { offset } => BadChar {
            /// Offending UTF-8 byte offset.
            offset: usize,
        }: "flight code char at byte offset {offset} is not ASCII alphanumeric",
        unreachable StringError::ByteLenOutOfRange { .. }
            | StringError::Empty
            | StringError::BadFirstChar
            | StringError::BadHexLength { .. },
    }
}

let code = FlightCode::try_from("BA2490").unwrap();
assert_eq!(code.as_ref(), "BA2490");
assert_eq!(FlightCode::try_from("AB").unwrap_err(), FlightCodeError::Length { actual: 2 });
```

Under Verus, every listed `unreachable` variant is proved dead by Z3; in both
ordinary and verified builds, catch-all wildcards and unqualified patterns are
rejected at compile time by a fail-closed allowlist grammar. **Plain-`rustc`
caveat:** without Verus, listing a *reachable* variant under `unreachable`
compiles and panics at runtime if hit; plain-`rustc` consumers should map every
error variant explicitly (omitting `unreachable`) unless verifying with
`cargo verus verify`.

### Bounded Wire Deserialization (`serde`)

With `serde` enabled, `Refined<T, R>` and `refinement!` newtypes deserialize
through the same verified boundary and enforce streaming / pre-allocation DoS
caps before buffering unbounded payloads:

```rust
use vs::Refined;
use vs::primitive::{LenBytes, LenItems};

type ShortTag = Refined<String, LenBytes<1, 8>>;
type SmallBatch = Refined<Vec<u16>, LenItems<1, 3>>;

let tag: ShortTag = serde_json::from_str(r#""alpha""#).unwrap();
assert_eq!(tag.as_inner(), "alpha");

// Rejected pre-allocation when the wire string exceeds 8 bytes.
assert!(serde_json::from_str::<ShortTag>(r#""way-too-long""#).is_err());

let batch: SmallBatch = serde_json::from_str("[10, 20, 30]").unwrap();
assert_eq!(batch.as_inner(), &[10, 20, 30]);

// Aborts immediately at MAX + 1 (4th element) without decoding tail items.
assert!(serde_json::from_str::<SmallBatch>("[1, 2, 3, 4, 5, 6]").is_err());
```

### Cross-Field Records (`record!`)

Use `record!` for static product invariants across owned fields:

```rust
use vs::record;

record! {
    /// Inclusive integer range (`from <= to`).
    #[derive(Debug, Clone, Copy, PartialEq, Eq)]
    pub struct IntRange {
        /// Lower endpoint.
        from: i32,
        /// Upper endpoint.
        to: i32,
    }

    rule(from, to) {
        if *from > *to {
            return Err(IntRangeError::Reversed);
        }
        Ok(())
    }

    /// Range construction error.
    error IntRangeError {
        /// Lower endpoint exceeds upper endpoint.
        Reversed => "from must be on or before to",
    }
}

let range = IntRange::try_new(1, 3).unwrap();
assert_eq!((*range.from(), *range.to()), (1, 3));
assert_eq!(range.into_parts(), (1, 3));
```

### Closed Sets, Total Maps, Weakening, and Schema Reflection

```rust
use vs::primitive::Within;
use vs::{Refined, TotalMap, admitted_set, closed_set};

closed_set! {
    /// Cabin fare class.
    pub enum CabinClass {
        /// Economy cabin.
        Economy = "economy",
        /// Business cabin.
        Business = "business",
    }
}

let fares = TotalMap::try_new([
    (CabinClass::Economy, 199_u32),
    (CabinClass::Business, 899_u32),
]).unwrap();
assert_eq!(fares[CabinClass::Business], 899);

// Zero-cost proof-preserving weakening over library-proved Implies edges.
let tight: Refined<u16, Within<10, 20>> = Refined::try_new(15).unwrap();
let wide: Refined<u16, Within<0, 100>> = tight.weaken();
assert_eq!(*wide.as_inner(), 15);

// Runtime schema reflection (`admitted_set!` falls back to "opaque" for
// hand-written rules without `SchemaRule`).
let desc = admitted_set!(u16, Within<0, 100>);
assert!(desc.contains("0..=100"));
```

### Compile-Time Literal and Pattern Macros

With `literals` (plus `chrono` / `decimal`) or `regex` enabled, compile-time
validated macros expand on 100% stable Rust:

```rust
// `literals` feature (+ `chrono` for `date!`, `decimal` for `decimal!`):
type Backoff   = vs::duration!(250ms..=30s);
type Prob      = vs::float_range!(0.0..=1.0);
type Release   = vs::date!(2020-01-01..=2030-12-31);
type UnitPrice = vs::decimal!(0.01..=999.99);

// `regex` feature (anchored whole-string `\A(?:RE)\z`, zero nightly):
vs::define_pattern!(pub FlightPattern = r"^[A-Z]{2}[0-9]{1,4}$");

assert!(vs::Refined::<core::time::Duration, Backoff>::try_new(
    core::time::Duration::from_secs(1),
).is_ok());
assert!(vs::Refined::<f64, Prob>::try_new(0.5).is_ok());
assert!(vs::Refined::<&str, FlightPattern>::try_new("BA2490").is_ok());
```

## Feature Flags

All optional features are off by default (`default = []`) and strictly
additive. Built-in numeric, `IndexBelow`, string (`LenChars`, `LenBytes`,
`Trim`, `AsciiLowercase`, `AsciiUppercase`, `PrintableLine`, `BoundedLine`,
`BoundedText`), `Vec`, `BTreeMap`, `Duration`, `IpAddr`/`SocketAddr`,
`RelativePath`, `NormalRelativePath`, `ClosedSet`, `TotalMap`, `Schema`,
`refinement!`, and `record!` require **zero** optional features.

| Feature | Dependencies | Surface |
| --- | --- | --- |
| `serde` | `serde` (`alloc`) | Gated codecs, streaming/pre-alloc DoS caps |
| `proptest` | `proptest` (`std`) | `ArbitraryRule`, `testing` oracles |
| `literals` | `vs-macros` | `duration!`, `float_range!`, `date!`, `decimal!` |
| `hex` | (none) | `HexChar`, `HexFixed{Lower,Any,Normalized}` |
| `url` | `url` | `HttpUrl` (`<= 2_048` byte cap) |
| `url-serde` | `url`, `serde` | `HttpUrl` serde (`StrBytes(2048)` cap) |
| `regex` | `regex`, `vs-macros` | `Pattern<P>`, `define_pattern!`, `try_regex` |
| `chrono` | `chrono` | `Date*`, `DateTime*` (`Utc`, leap-second aware) |
| `chrono-serde` | `chrono`, `serde` | `NaiveDate` / `DateTime<Utc>` serde |
| `decimal` | `rust_decimal` | `Decimal{Positive,Scale,Precision,InRange}` |
| `decimal-serde` | `rust_decimal`, `serde` | `DeserializeRule` for `Decimal` |
| `unicode` | `unicode-general-category` | `PrintableChar` allowlist |

`url-serde`, `chrono-serde`, and `decimal-serde` are split from `url`,
`chrono`, and `decimal` so enabling `serde` alongside a foreign carrier does
not pull in unnecessary serialization glue unless opted into. (`date!` requires
`literals` + `chrono`; `decimal!` requires `literals` + `decimal`.)

## `AllItems<R>` vs `Vec<Refined<T, R>>`

Choose based on how downstream code consumes collection elements:

- **`Refined<Vec<T>, AllItems<R>>`** stores a flat `Vec<T>` whose
  `as_inner().iter()` yields `&T` — ideal when passing `&[T]` directly to
  slice-based APIs while Verus callers still retain
  `forall|i| R::spec_carried(v.model()[i])`.
- **`Vec<Refined<T, R>>`** preserves each element's proof in its element type
  with identical memory layout (`#[repr(transparent)]`), so indexing,
  iteration, and extraction keep the refinement proof in ordinary non-Verus
  Rust.

See [`SKILL.md`](SKILL.md) and [`docs/DESIGN.md`](docs/DESIGN.md) for the full
decision guide.

## Stratified 5-Layer Architecture and Assurance

`vs-core` enforces a strictly acyclic module stack checked by `verus_syn` AST
hygiene on every `just verify` run:

- **Foundation TCB (`trusted_std`)** — minimal audited Verus/stdlib bridges
  (`RuleMarker`, sealed `Gate`/`force_gate`, unwind-safe `Vec` reserve/push,
  `Duration`/`IpAddr`/`f64`-bits/`Box<str>`/`char`/`BTreeMap::pop_first`, plus
  `AlwaysValidGate`).
- **Layer 0 (`kernel`)** — verified microkernel (`Model`, `StableModel`,
  `Opaque<T>`, `VerifiedClone`/`VerifiedEq`/`VerifiedOrd`, `SpecRule`, `Rule`,
  `Check`, `Filter`, sealed `PureFilter`/`Implies`, `Rejected`, `Refined`).
- **Layer 1 (`primitive`, `transform`, `composition`, `implies`,
  `macros_core`)** — verified numeric, `IndexBelow`, string, transformer,
  collection, `BTreeMap`, duration, network, `RelativePath`,
  `NormalRelativePath`, core `ClosedSet`, `NonNanCanonicalF64`, pure streaming
  and range engines (including monotone `O(MAX)` wire-entry caps on
  `StreamingMapBound`), and `record_core!`, plus **38** audited Layer 1
  `Gate::VALID` compile-time assertion sites.
- **Layer 2 (`algebra`)** — self-hosted "vs-on-vs" `LenBound`, `CharRange`,
  surrogate-aware `CharSet`, sealed canonical `Schema` (with per-endpoint
  reduced `DecimalBound`/`DecimalInterval`, `Schema::Empty`, and single audited
  `uninterp` `spec_regex_denotes`), Z3-proved `SchemaRule`, `ClosedSetError`,
  `TotalMap`, and `SizeProfile`.
- **Layer 3 (`macros`, `vs-macros`)** — dual-target `refinement!`, `record!`,
  `closed_set!`, `deserialize_rule!`, `serialize_flat!`, and compile-time
  literal/pattern proc-macros.
- **Layer 4 (`boundary`, TCB)** — quarantined external adapters (`serde`,
  `proptest`, `testing`, `float`, `url`, `pattern`, `date`, `datetime`,
  `decimal`, `unicode`, including `Schema::try_regex`, 15 Layer 4 `Gate::VALID`
  sites, and external `external_body`/`uninterp` bridges) with zero
  `Refined::from_proven` calls.
- **Consumer-supplied contracts** — user-written `Rule`/`Check` implementations
  and `refinement!` `unreachable` error arms are outside `vs-core`'s proofs and
  remain unchecked under plain `rustc` unless verified with Verus.

Verification gates enforce **13/13** Verus profiles with **0** auto-chosen
trigger notes, exact 1:1 `TCB_MANIFEST` (`135/135`) and `OPAQUE_SPEC_MANIFEST`
(`11/11`) reconciliation, **100.00%** 4-axis execution coverage (regions,
functions, lines, and branches), **53/53** negative-control `verify-gate`
tests, plus opt-in Kani (`17/17` TCB harnesses), `cargo-mutants` /
`cargo-verus-mutants`, and differential `cargo-fuzz` targets. See
[`docs/verification.md`](docs/verification.md) for the complete proved
contracts, TCB inventory, and non-goals audit (`VS-NG-01`..`VS-NG-07`).

## Documentation and Examples

- [`docs/README.md`](docs/README.md) — index of authoritative specifications
  and live engineering references.
- [`docs/verification.md`](docs/verification.md) — proved contracts, complete
  TCB & opaque-spec inventories, non-goals audit, and CI gate evidence.
- [`docs/DESIGN.md`](docs/DESIGN.md) — one-sitting narrative design overview.
- [`SKILL.md`](SKILL.md) — practitioner and AI-agent guide covering every rule
  family, macro, pitfall, and pattern.
- [`tests/`](tests/) — runnable integration test corpus covering every public
  family, macro, foreign carrier, and negative verification control.

## License

Dual-licensed under MIT or Apache-2.0, at your option.
