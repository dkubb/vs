# Whittle Architecture Specification

Status of This Memo

This document is an internal project specification written in an RFC-style
Markdown form. The document borrows structure and editorial discipline from
RFC 7322 and uses RFC 2026 as process vocabulary for maturity, review, and
applicability.

This document is the concrete architecture for Whittle and describes the
library as implemented. It is derived from [IDEA.md](IDEA.md), which is
authoritative for goals, scope, non-goals, and invariants. When this
document conflicts with [IDEA.md](IDEA.md), [IDEA.md](IDEA.md) takes
precedence. Designs that are required or admitted by [IDEA.md](IDEA.md)
but not yet built are collected in Section 15 with their evidence
triggers; every other section describes shipped code.

Abstract

This document specifies the architecture for the Whittle library: a Rust
parse-don't-validate engine that narrows raw input into refined values at
construction time and propagates the resulting proofs through ordinary
Rust types. The implementation is a Cargo workspace with a thin facade
package at the root and two member crates: `whittle-core`, a `no_std`
kernel holding the `Rule` trait, the `Refined` carrier, the composition
operators, the library-supplied primitive rules, the closed-set family,
the `TotalMap` carrier, the implication trait, and the declarative macros;
and `whittle-macros`, a proc-macro crate hosting the
compile-time-validated `pattern!` macro.
The kernel is dependency-free by default; `serde`, `proptest`, `regex`,
`rust_decimal`, `chrono`, `url`, and Unicode-category support are opt-in
Cargo features. The `serde` and `proptest` impls for `Refined<T, R>` live
inside `whittle-core` (rather than separate integration crates) because
implementing a foreign trait for `Refined` from any other crate would
violate Rust's orphan rule.

Table of Contents

- [Section 1: Introduction](#1-introduction)
- [Section 2: Requirements Language](#2-requirements-language)
- [Section 3: Sources](#3-sources)
- [Section 4: Foundations](#4-foundations)
- [Section 5: Toolchain and Gates](#5-toolchain-and-gates)
- [Section 6: Crate and Module Shape](#6-crate-and-module-shape)
- [Section 7: Dependency Direction](#7-dependency-direction)
- [Section 8: Core Traits](#8-core-traits)
- [Section 9: The Refined Carrier](#9-the-refined-carrier)
- [Section 10: Library-Supplied Primitive Rules](#10-library-supplied-primitive-rules)
  ([Numeric](#101-numeric), [Floating-Point](#102-floating-point),
  [Decimal](#103-decimal), [String Grammar](#104-string-grammar),
  [String Transformers](#105-string-transformers),
  [Collection](#106-collection), [Composition](#107-composition),
  [Date](#108-date), [DateTime](#109-datetime), [Path](#1010-path),
  [HTTP URL](#1011-http-url), [Pattern](#1012-pattern))
- [Section 11: Closed Sets](#11-closed-sets)
- [Section 12: Implication and Subtyping](#12-implication-and-subtyping)
- [Section 13: Macros](#13-macros)
- [Section 14: Testing Architecture](#14-testing-architecture)
- [Section 15: Planned Milestones](#15-planned-milestones)
- [Section 16: References](#16-references)

## 1. Introduction

Whittle is a Rust library that turns untrusted raw values into refined
values through a single user-defined rule per refinement. The refinement
runs at construction time; once a refined value exists, downstream code
trusts it without further checks.

The shipped surface comprises:

- the kernel: the `Rule<T>` trait and the `Refined<T, R>` carrier, with
  `try_new` as the sole public construction path;
- library-supplied primitive rules for numerics, floats, decimals,
  strings, collections, dates, datetimes, relative paths, parsed HTTP
  URLs, and regex patterns;
- composition operators (`And`, `Or`, `Not`, `Xor`, `MapErr`, and the
  n-ary `All`/`Any`) that keep error types flat;
- string transformers (`Trim`, `AsciiLowercase`, `AsciiUppercase`) that
  canonicalise before delegating;
- the closed-set family (`ClosedSet`, `closed_set!`) for parsing wire
  strings into plain enums;
- `TotalMap<K, V>` for total functions from a closed key set to a value
  type;
- the `Implies` trait and the `weaken` upcast;
- declarative macros (`refinement!`, `deserialize_rule!`,
  `closed_set!`, `record!`) and the procedural `pattern!` macro;
- behind the `serde` feature, deserialization gated through the rule,
  with streaming bound enforcement for length-bounded collections;
- behind the `proptest` feature, per-rule admissible-by-construction
  strategies and the `prop_total` / `prop_image_refines` test harness.

This document specifies the concrete mechanisms that realize the
requirements in [IDEA.md](IDEA.md). The architecture is a Technical
Specification in the RFC 2026 sense: it describes concrete procedures,
conventions, and formats for this library. Requirements that are stated
in [IDEA.md](IDEA.md) are cited, not restated; the practitioner guide in
the repository root `SKILL.md` covers usage patterns and is likewise not
duplicated here.

## 2. Requirements Language

The key words "MUST", "MUST NOT", "REQUIRED", "SHALL", "SHALL NOT",
"SHOULD", "SHOULD NOT", "RECOMMENDED", "NOT RECOMMENDED", "MAY", and
"OPTIONAL" in this document are to be interpreted as described in
BCP 14 [RFC2119] [RFC8174] when, and only when, they appear in all
capitals, as shown here.

Lowercase uses of these words have their ordinary English meanings.

## 3. Sources

The authoritative source is:

- [IDEA.md](IDEA.md), which is authoritative for goals, scope,
  non-goals, and invariants.

Reference inputs are:

- the `refined` crate, whose `Predicate::test(&T) -> bool` shape we
  deliberately diverge from in favour of consume-and-rebuild narrowing;
- the `witnessed` crate, whose contextual-witness pattern informs the
  planned contextual-rule design (Section 15);
- the `branded` crate, whose nominal-newtype structure informs the
  delegating surface domain newtypes expose;
- the Effect.Schema library, whose schema-as-value design informs the
  shipped schema reflection (Section 15.1);
- the [DESIGN.md](DESIGN.md) sketch that preceded this document, which
  this document supersedes for architectural commitments.

## 4. Foundations

The implementation uses these concrete foundations:

- Language: Rust, edition 2024; workspace `rust-version` 1.94.
- Toolchain: a pinned nightly via `rust-toolchain.toml` (with
  `rustfmt`, `clippy`, and `llvm-tools-preview` components). Nightly is
  required by the branch-coverage gate (Section 5) and, behind the
  `regex` feature, by the `adt_const_params` / `unsized_const_params`
  features that let a `&'static str` regex live in a const generic.
- Workspace shape: one Cargo workspace containing a thin facade package
  at the workspace root and two member crates under `crates/`.
- `whittle-core` is `#![no_std]` with `alloc`; it pulls in `std` only
  when the `regex` feature is enabled (the regex crate and its keyed
  compile cache require `std`).
- Async runtime: none. Whittle is synchronous; the constructor surface
  is `fn`, not `async fn`.
- Default feature set: **empty**. A default build of the kernel has no
  dependencies at all.

Optional dependencies, each behind the Cargo feature of the same name
unless noted:

| Feature    | Dependency                          | Notes               |
| ---------- | ----------------------------------- | ------------------- |
| `serde`    | `serde` (no default features)       | codec + gating      |
| `proptest` | `proptest` (`std` feature)          | strategies, harness |
| `decimal`  | `rust_decimal` (no default feats)   | decimal rules       |
| `chrono`   | `chrono` (no default features)      | date/datetime rules |
| `unicode`  | `unicode-general-category`          | `PrintableChar`     |
| `regex`    | `regex` + `whittle-macros`          | `Pattern`, needs std|
| `hex`      | (none)                              | hex string rules    |
| `url`      | `url` (no default features)         | parsed HTTP URLs    |

Error types are hand-written enums implementing `core::error::Error`;
the library does not depend on `thiserror`, and bounded carriers are
expressed as rules over `String` / `Vec<T>` rather than via external
bounded-container crates. Dev-dependencies (test-only) are `proptest`,
`serde` with derive, `serde_json`, `serde_test`, and `url`; the facade
additionally uses `thiserror` in its integration-test corpus.

There is no central limits module. Every bound is a const-generic
parameter on the rule that owns it (`LenBytes<MIN, MAX>`,
`LenItems<MIN, MAX>`, ...), so the bound's single determinant is the
rule instantiation at the use site. The only library-chosen numeric
limits are the closed-set diagnostic caps (Section 11).

## 5. Toolchain and Gates

The local gate vocabulary is provided by `just` recipes backed by cargo
aliases in `.cargo/config.toml`:

- `just ci` runs the full local gate, in order: `fmt-check`, `lint`,
  `test`, `test-default-build`, `docs`.
- `just fmt-check` runs `cargo fmt --all --check`.
- `just lint` runs
  `cargo clippy --workspace --all-features --all-targets`.
- `just test` runs `cargo test --workspace --all-features` (unit, doc,
  and integration tests).
- `just test-default-build` runs `cargo test -p whittle-core --no-run`.
  Every other gate runs `--all-features`, so a test that uses a
  feature-gated item without a `cfg` gate breaks only here.
- `just docs` runs `mado check` over `git ls-files '*.md'` using
  `.mado.toml`. The tracked-file list is the single determinant of the
  linted set: gitignored scratch documents are excluded and newly
  tracked Markdown joins the gate automatically.
- `just doc-build` builds the rustdoc tree
  (`cargo doc --workspace --all-features --no-deps`).

The `cargo coverage` alias runs `cargo llvm-cov nextest` over the whole
workspace with `--all-features` and `--branch`, and fails on any
uncovered region, function, or line (thresholds 0). Together with the
branch flag this enforces 100% coverage on four axes: regions,
functions, lines, and branches. `whittle-macros` is excluded from the
file filter because proc-macro code executes inside the compiler, where
coverage instrumentation cannot observe it; its expansion output is
covered by `whittle-core` and facade tests instead.

Git hooks are tracked in `scripts/hooks/` and installed into
`.git/hooks` by `scripts/install-hooks.sh`:

- `pre-commit` runs the rustfmt check (fast; per commit).
- `pre-push` runs the default-features test compile and the
  `cargo coverage` 100% gate (slow; once per push), pinning the
  toolchain from `rust-toolchain.toml` for every nested cargo
  invocation.

Continuous integration (`.github/workflows/ci.yml`) runs on pushes to
`main` and on pull requests, mirroring the local gates server-side:

- The `gates` job runs `just ci` on the nightly pinned by
  `rust-toolchain.toml`.
- The `coverage` job runs the `cargo coverage` alias, so the 100%
  gate the `pre-push` hook enforces locally also holds for anything
  that reaches the repository without the hook installed.
- The `msrv` job checks `whittle-core` on stable 1.94.0 twice: with
  no default features, and with every non-nightly feature (`serde`,
  `proptest`, `hex`, `unicode`, `decimal`, `chrono`, `url` — all but
  `regex`, which still requires nightly). This job is what turns the
  `rust-version = "1.94"` claim in `Cargo.toml` from an assertion
  into a verified property of the stable surface.

Mutation testing (`cargo mutants`, configured in
`.cargo/mutants.toml`) is a scheduled ratchet, not a per-push gate:
coverage measures whether the tests execute the code, mutation
measures whether they observe its behavior. The scope is the
high-value surface — `crates/whittle-core/src/primitive/*.rs` plus
the `composition`, `transform`, and `rule` modules — with
`#[cfg(test)]` items skipped automatically. `just mutants` runs it
locally (requires `cargo install cargo-mutants`);
`.github/workflows/mutants.yml` runs it weekly and on manual
dispatch, uploading `mutants.out` as an artifact for triage. It is
deliberately excluded from `just ci`: a full run takes hours.

Lint posture: workspace lints are declared in the root `Cargo.toml`.
Every Clippy group — `all`, `pedantic`, `nursery`, `cargo`, and
`restriction` — is denied, with a documented allow-back list (each
entry carries its reason as a comment). Every Rustdoc lint is denied.
Suppressions MUST use `#[expect(LINT, reason = "...")]`; an `expect`
whose lint does not fire is itself a build failure.
`.cargo/clippy.toml` carries the disallowed-methods configuration.

Dependency-license posture: `.cargo/deny.toml` allows the standard
permissive set (0BSD, Apache-2.0, Apache-2.0 WITH LLVM-exception,
BSD-3-Clause, BSL-1.0, CC0-1.0, CDLA-Permissive-2.0, ISC, MIT,
Unicode-3.0, Unlicense, Zlib); unknown registries and unknown git
sources are denied. `cargo deny check` is run ad hoc (it is wired via
the `[deny]` table in `.cargo/config.toml`) and is not part of
`just ci`.

## 6. Crate and Module Shape

The repository layout is:

```text
whittle/
├── Cargo.toml                  workspace + thin facade package
├── justfile                    gate recipes
├── rust-toolchain.toml         pinned nightly + components
├── .mado.toml                  Markdown lint configuration
├── .cargo/
│   ├── clippy.toml             disallowed-methods configuration
│   ├── config.toml             cargo aliases (coverage, test-all, ...)
│   └── deny.toml               license allowlist, registry rules
├── src/lib.rs                  facade: re-exports whittle-core (+ pattern!)
├── tests/                      integration corpus (feature-gated targets)
├── scripts/
│   ├── install-hooks.sh        copies tracked hooks into .git/hooks
│   └── hooks/                  pre-commit, pre-push
├── crates/
│   ├── whittle-core/           the no_std kernel
│   │   └── src/
│   │       ├── rule.rs         Rule, Refined, DeserializeRule, ArbitraryRule
│   │       ├── composition.rs  And, Or, Not, Xor, MapErr, All, Any
│   │       ├── transform.rs    Trim, AsciiLowercase/Uppercase, StableUnder*
│   │       ├── implies.rs      Implies, weaken, library edges
│   │       ├── closed_set.rs   ClosedSet, parse/as_str, codec, strategies
│   │       ├── total_map.rs    TotalMap carrier, codec, strategy
│   │       ├── macros.rs       refinement!, deserialize_rule!, closed_set!,
│   │       │                   record!
│   │       ├── testing.rs      prop_total, prop_image_refines (proptest)
│   │       └── primitive/      numeric, index, float, decimal, string,
│   │                           collection, path, url, pattern, date, datetime
│   └── whittle-macros/         proc-macro crate: pattern!
└── docs/
    ├── README.md
    ├── IDEA.md
    ├── ARCHITECTURE.md
    └── DESIGN.md
```

Unit and property tests live inline next to the rule they cover
(`mod tests` in each module file). Integration tests live in the root
`tests/` directory; targets that need optional features declare them
via `required-features` in the facade's `Cargo.toml`, so every feature
combination builds.

## 7. Dependency Direction

The dependency graph is one-way through the facade boundary:

- `whittle-core` depends only on the optional ecosystem crates listed
  in Section 4, plus (under the `regex` feature) `whittle-macros` for
  the `pattern!` re-export. It MUST NOT depend on the facade.
- `whittle-macros` is a leaf proc-macro crate (`proc-macro2`,
  `proc-macro-crate`, `quote`, `regex`, `syn`). It resolves the path
  its expansions emit through `proc-macro-crate`, preferring the
  `whittle` facade and falling back to `whittle-core`, so consumers of
  either crate can invoke `pattern!`.
- The root facade `whittle` re-exports `whittle-core`'s entire public
  surface (`pub use whittle_core::*`) and forwards each Cargo feature
  to the corresponding `whittle-core` feature. A consumer that wants
  only the `Rule`/`Refined` kernel pays nothing for the integrations
  they do not enable.

The `serde` and `proptest` impls for `Refined<T, R>` live inside
`whittle-core` behind their features. They cannot live in separate
crates without an orphan-rule violation: both the trait
(`serde::Deserialize`, `proptest::arbitrary::Arbitrary`) and the type
`Refined<T, R>` would be foreign to such a crate.

## 8. Core Traits

### 8.1. Rule

```rust
pub trait Rule<T>: Sized + 'static {
    type Error;
    fn refine(raw: T) -> Result<T, Self::Error>;
}
```

`refine` is the narrowing morphism: it consumes raw input, returns the
narrowed (and possibly canonicalised) value on success, or a typed
error on rejection. Rules whose narrowing is purely a predicate return
`Ok(raw)` unchanged. The soundness obligation — `Ok(y)` implies `y` is
admissible — is [IDEA.md](IDEA.md) §5.1 and is discharged by property
test for every library-supplied rule (Section 14).

The carrier `T` carries no `'static` bound on `Rule` or `try_new`:
borrowed carriers (`Refined<&str, R>`) are admissible, so refinement
does not force ownership (the R-D10 row-mapper cost). The integration
traits that genuinely need `T: 'static` — `SchemaRule` (Section
15.1), `DeserializeRule` (Section 8.2), `ArbitraryRule` (Section
8.3) — state the bound themselves; a borrowed-carrier refinement
simply lacks those derived integrations. The library-supplied string
validation rules are carrier-generic over the sealed `StrCarrier`
set (Section 10.4), so the same rule serves owned and borrowed
carriers.

There is no `schema()` method on `Rule` itself: schema reflection is
the additive per-rule `SchemaRule` trait (Section 15.1), so a rule
WITHOUT a schema is a compile-time fact — the [IDEA.md](IDEA.md)
§5.10 audit boundary — rather than a method returning an opaque
marker.

### 8.2. DeserializeRule (serde feature)

```rust
pub trait DeserializeRule<'de, T>: Rule<T>
where
    T: 'static,
{
    fn deserialize_refined<D>(deserializer: D) -> Result<Refined<T, Self>, D::Error>
    where
        D: serde::Deserializer<'de>;
}
```

`Refined<T, R>`'s `serde::Deserialize` impl delegates to this per-rule
hook, so each rule chooses *how* the wire value is consumed:

- Most rules use the default **parse-then-refine** path, exposed as the
  free function `parse_then_refine` and stamped as a one-line impl by
  the `deserialize_rule!` macro (Section 13.2): deserialize the raw
  `T`, then run `Refined::try_new`, surfacing rejections through
  `serde::de::Error::custom` (the rule error's `Display` output).
- Rules whose admissibility bounds the *size* of the input override the
  hook to enforce the bound **while** the wire value is decoded, so a
  hostile payload is rejected without materializing more than the rule
  admits. `LenItems<MIN, MAX>` over `Vec<T>` is the library's streaming
  override — the concrete mechanism behind [IDEA.md](IDEA.md) §5.13
  (bounded inputs) and the §7 requirement that the constructor surface
  be robust against resource-exhausting payloads.

Whatever the strategy, the accept/reject set MUST be identical to the
parse-then-refine path; only the allocation profile and, in narrow
corners, the rejection *diagnostic* may differ (a streaming
bounded-collection hook may report the length error where
parse-then-refine reports the element error for an over-`MAX` payload
whose drained tail is also malformed — both reject, always in the
over-rejecting direction). There remains no admissible code path that
produces a `Refined` without the rule's predicate holding
([IDEA.md](IDEA.md) §5.3).

Unknown-field policy belongs to `T`, not to whittle: serde's data model
gives outer adapters no field-level callbacks, so consumers who want
`deny_unknown_fields` put the attribute on the inner type.

### 8.3. ArbitraryRule (proptest feature)

```rust
pub trait ArbitraryRule<T>: Rule<T>
where
    T: 'static,
{
    type Strategy: proptest::strategy::Strategy<Value = T>;
    fn arbitrary_strategy() -> Self::Strategy;
}
```

Each rule supplies a strategy that emits admissible-by-construction
values. The blanket `Arbitrary` impl for `Refined<T, R>` maps the
rule's strategy through `try_new` and, on contract violation, panics
with the violating rule's `type_name` — a strategy bug surfaces as a
localized test-time panic, never as silently dropped samples.
`refinement!`-generated newtypes forward their `Arbitrary` impl to
that inner `Refined` carrier when the domain type implements `Debug`,
so `proptest::any::<DomainType>()` stays rule-derived. The blanket
impl performs no rejection sampling; composition rules MAY filter
their operands' strategies, primitive rules MUST be constructive.
Conjunction strategies (`And`, `All`) are bounded on `PureFilter` per
[IDEA.md](IDEA.md) §5.11 as amended: the cross-filter validates
candidates against individual operands, which is sound only when no
operand canonicalises, so the derived strategy is absent for
canonicalising compositions rather than wrong. This
is the per-rule mechanism sanctioned by
[IDEA.md](IDEA.md) §5.11 as amended; derivation from the shipped
reflected schema remains the destination, with the schema-derived
cross-check oracles in `whittle_core::testing` as the consistency
proof until each family converts (Section 15.1).

Bounded numeric strategies are edge-biased: samples concentrate on the
admissible region's boundaries, where off-by-one defects live.
Carrier-family helper traits (`ArbitraryNumeric`, `ArbitraryFloat`,
`ArbitraryDecimal`, `ArbitraryDate`, `ArbitraryDateTime`,
`ArbitraryChar`, `ArbitraryPredicate`) supply the per-carrier strategy
plumbing; see the rustdoc for each.

## 9. The Refined Carrier

### 9.1. Layout

```rust
#[repr(transparent)]
pub struct Refined<T, R> {
    inner: T,
    rule: PhantomData<fn() -> R>,
}
```

`#[repr(transparent)]` plus the zero-sized phantom guarantee that
`Refined<T, R>` has the same layout as `T`; niche optimisations on `T`
are preserved ([IDEA.md](IDEA.md) §5.4). The phantom is
`PhantomData<fn() -> R>` so the rule marker contributes neither
auto-trait obligations nor drop-check constraints. The struct does not
bound `R: Rule<T>`; the bound is applied on the impl blocks that need
it, so accessors and trait passes compile without restating it.

### 9.2. Construction

`Refined::<T, R>::try_new(raw: T) -> Result<Self, R::Error>` is the
sole public construction path ([IDEA.md](IDEA.md) §5.2). The inner
field is private; no `unsafe` construction shortcut exists, and the
library MUST NOT introduce one without a corresponding amendment to
[IDEA.md](IDEA.md) §5.2.

Two crate-private constructors exist for paths that have already
checked the invariant, each with a per-site soundness comment:
`from_inner` (used by the const constructors of Section 10.1 and the
streaming deserialization hooks of Section 8.2) and `as_inner_mut`
(used only by the checked mutation methods of Section 9.4, which verify
the rule's invariant before committing).

### 9.3. Accessors

- `as_inner(&self) -> &T` (a `const fn`) — proof-preserving borrow.
- `into_inner(self) -> T` — the proof-erasing morphism of
  [IDEA.md](IDEA.md) §5.2: the caller takes ownership but must re-run
  `try_new` to reconstruct a refined value.

There is no public mutable accessor; the general mutation path is
`into_inner` → mutate → `try_new`.

### 9.4. Proof-Preserving Operations

Beyond the accessors, the carrier offers operations whose outputs
remain proof-carrying:

- `try_map<U, S, F>(self, f: F) -> Result<Refined<U, S>, S::Error>` on
  any `Refined<T, R>`: transform the inner value and re-establish a
  (possibly different) rule by routing through `try_new`. No soundness
  debt — the target rule re-runs.
- On `Refined<Vec<T>, R>`:
  - `map_items` — an *infallible* element-wise map for rules marked
    `StableUnderElementMap` (length-only rules such as `LenItems`):
    the map preserves length, so the proof transfers without
    re-validation.
  - `try_push` / `try_extend` — checked mutation under
    `LenItems<MIN, MAX>` with the typed `CapacityFull` rejection that
    returns the rejected payload to the caller; `try_extend` is
    all-or-nothing.
  - `first` / `last` / `split_first` — **total** accessors available
    when the rule proves `MIN >= 1`: the non-empty proof makes the
    `Option` unnecessary.

### 9.5. Pass-Through Impls

`Debug`, `Display`, `Clone`, `Copy`, `Hash`, `PartialEq`, `Eq`,
`PartialOrd`, and `Ord` are implemented manually with `where T: ...`
bounds rather than via `#[derive]`, because derive macros bound on the
struct's type parameters (which would force `R: Hash` etc.). All
delegate to the inner value; the rule identity is part of the type, not
part of equality or ordering.

### 9.6. Serde

When the `serde` feature is enabled:

- `Serialize` delegates to the inner value's `Serialize`; refined
  values are indistinguishable from raw values on the wire.
- `Deserialize` routes through the rule's `DeserializeRule` hook
  (Section 8.2), so deserialization cannot bypass the narrowing
  morphism.

The round-trip law and its derivation from canonical-form stability are
[IDEA.md](IDEA.md) §5.12.

## 10. Library-Supplied Primitive Rules

The library provides the following primitive rule markers in
`whittle-core::primitive`. Every rule returns its module's flat error
enum (`NumericError`, `FloatError`, `DecimalError`, `StringError`,
`CollectionError`, `DateError`, `DateTimeError`, `PathError`,
`HttpUrlError`, `PatternError`); see the rustdoc for variant-level
detail.

### 10.1. Numeric

Standalone primitives, parameterised over `i128` const generics:

```rust
pub struct Within<const MIN: i128, const MAX: i128>;
pub struct AtLeast<const MIN: i128>;        // closed lower bound
pub struct AtMost<const MAX: i128>;         // closed upper bound
pub struct GreaterThan<const MIN: i128>;    // open lower bound
pub struct LessThan<const MAX: i128>;       // open upper bound
pub struct EqualTo<const N: i128>;          // singleton
```

Type aliases that name the conventional spelling of common rules:

```rust
pub type NotEqualTo<const N: i128> = Not<EqualTo<N>>;
pub type NonZero   = NotEqualTo<0>;
pub type Positive  = GreaterThan<0>;
pub type Negative  = LessThan<0>;
```

`Within<MIN, MAX>` rejects `MIN > MAX` at compile time through its
`VALID` const (`const { assert!(MIN <= MAX) }`, forced from `refine`
and the proptest strategy), so the empty range is unrepresentable in
instantiated types. Internally `Within` is a nominal newtype over
`And<AtLeast<MIN>, AtMost<MAX>>`; the composition does not leak into
the public error surface.

`Within` additionally provides const-capable constructors —
`try_new_i8` through `try_new_i128`, `try_new_u8` through `try_new_u64`,
`try_new_usize`, `try_new_isize` — so known protocol constants can be
expressed as `const` refined values without a runtime `unwrap`.

Numeric primitives are generic over the carrier via a `Numeric` trait
(`into_i128` / `from_i128`), implemented for `i8`, `i16`, `i32`, `i64`,
`i128`, `u8`, `u16`, `u32`, `u64`, `usize`, and `isize`. `u128` is not
covered because `i128` cannot represent values above `i128::MAX`;
consumers needing that band write a custom rule.

#### `usize`-native bounded indices

`IndexBelow<const N: usize>` is a standalone `Rule<usize>` family for
finite indices. It cannot be expressed as `LessThan<{ N as i128 }>` on
stable Rust because generic const expressions do not permit that cast.
The family therefore compares in `usize` directly and returns the flat
`IndexError::OutOfRange { value }` without an `i128` conversion seam.

Its private `VALID` const asserts `N > 0` and is forced from
`Rule::refine`, the const-capable `IndexBelow::try_new`, checked
arithmetic, and the proptest strategy. The constructor admits exactly
`0..N`. `checked_add` returns a typed result only when native addition
does not overflow and the sum remains below `N`; `checked_sub` returns a
typed result unless native subtraction underflows.

The type-level cross-carrier obligation is explicit: a Fin-like use is
sound only when the SAME `N` parameterizes both
`Refined<usize, IndexBelow<N>>` and the indexed table type (for example
`[State; N]`). Serde uses the plain `usize` wire shape and routes ingress
through the rule. `ArbitraryRule` is constructive and edge-biased over
`0..N`.

`IndexBelow` deliberately has no `SchemaRule<usize>` implementation.
The schema subsystem is frozen until a consumer pulls new reflection
surface; the executable predicate plus bidirectional boundary and wire
properties are the current source of truth (IDEA §5.9).

### 10.2. Floating-Point

```rust
pub struct NotNan;          // rejects NaN
pub struct NotInfinite;     // rejects ±inf
pub struct Finite;          // rejects NaN and ±inf
pub struct InClosedRange<
    const MIN_NUMERATOR: i64,
    const MIN_DENOMINATOR: i64,
    const MAX_NUMERATOR: i64,
    const MAX_DENOMINATOR: i64,
>;
```

Float-range endpoints are encoded as `(numerator, denominator)` ratios
because const-generic `f64` is not stable in Rust 2024; the endpoints
are reconstructed at refine time. `InClosedRange<0, 1, 1, 1>` is
`0.0..=1.0`. The rule's `VALID` const asserts at compile time that both
denominators are positive and that the range is non-empty. A single
definition serves both `f32` and `f64` through the sealed `Float`
trait. `Finite` is a nominal domain newtype over
`And<NotNan, NotInfinite>`; both share `FloatError`, so the composition
is invisible to callers.

### 10.3. Decimal

```rust
pub struct DecimalPositive;
pub struct DecimalScale<const S: u8>;           // digits after the point
pub struct DecimalPrecision<const P: u8>;       // total significant digits
pub struct DecimalInRange<const MIN_REPR: i128, const MAX_REPR: i128, const SCALE: u8>;
```

Behind the `decimal` Cargo feature, which pulls in `rust_decimal`.
Range constants are scaled `i128` mantissas with an explicit shared
scale — the same dodge `InClosedRange` uses for `f64`, because Rust
2024 does not yet allow `Decimal` const generics.

### 10.4. String Grammar

Validation rules, carrier-generic over the sealed `StrCarrier` set
(`String`, `&str`, `Box<str>`, `Cow<'_, str>`): validation only reads
the text, so one generic impl per rule serves owned and borrowed
carriers alike, and `Refined<&str, R>` refines without allocating.
The derived integrations (`SchemaRule`, `DeserializeRule`,
`ArbitraryRule`) stay on the owned `String` carrier; borrowed
carriers construct through `try_new` only. The trait is sealed
because each member is audited for the identity-`refine` posture the
`PureFilter` impls assert:

```rust
pub struct LenChars<const MIN: usize, const MAX: usize>;
pub struct LenBytes<const MIN: usize, const MAX: usize>;
pub struct NonEmpty;
pub struct EachChar<P>(PhantomData<P>);   // every char satisfies P
pub struct FirstChar<P>(PhantomData<P>);  // the first char satisfies P
```

`CharPredicate` is the per-character predicate trait. Library-supplied
implementations: `AsciiAlphabetic`, `AsciiAlphanumeric`, `AsciiDigit`,
`AsciiGraphic`, `AsciiLowercase`, `AsciiUppercase`, `IdentChar`,
`IdentStart`, `IdentDashChar`, `NonControl`, and the combinators
`CharLiteral<const CH: char>`, `CharEither<A, B>`, `CharExcept<A, B>`.
`HexChar` is behind the `hex` feature; `PrintableLine`,
`PrintableMultiline`, and `PrintableChar` are behind the `unicode`
feature — `PrintableChar` rejects the Unicode general categories
Cc/Cf/Cs/Co/Cn/Zl/Zp via `unicode-general-category`, while
`PrintableLine` / `PrintableMultiline` are dep-free hardcoded subsets.
Users may implement `CharPredicate` for their own predicates.

`RejectsTrimWhitespace` is a marker sub-trait for predicates that
reject every `char::is_whitespace()` character; it makes
`FirstChar<P>: StableUnderTrim` (Section 10.5) sound.

Fixed-length hex string rules (behind the `hex` feature):

```rust
pub struct HexFixedLower<const LEN: usize>;        // exactly LEN lowercase hex chars
pub struct HexFixedAny<const LEN: usize>;          // exactly LEN mixed-case hex chars
pub type HexFixedNormalized<const LEN: usize>
    = AsciiLowercase<HexFixedAny<LEN>>;            // admits any case, stores lowercase
```

### 10.5. String Transformers

In `whittle-core::transform` (not the primitive module): each
transformer normalises input *before* delegating to its inner rule, so
the stored carrier is the canonical form.

```rust
pub struct Trim<R>(PhantomData<fn() -> R>);           // str::trim, then delegate
pub struct AsciiLowercase<R>(PhantomData<fn() -> R>); // ASCII-lowercase, then delegate
pub struct AsciiUppercase<R>(PhantomData<fn() -> R>); // ASCII-uppercase, then delegate
```

Transformers are infallible themselves (`Error = R::Error`) and compose
with each other and with validation rules (`Trim<NonEmpty>` rejects
input that is empty *after* trimming). Use them only when canonical
form is part of the contract; for invariants where the input form must
be preserved verbatim, use validation-only rules.

Each transformer's proptest strategy applies the normalisation to an
inner-rule sample, which is sound only when the inner rule's admissible
region is invariant under the morphism. The `StableUnderTrim`,
`StableUnderAsciiLowercase`, and `StableUnderAsciiUppercase` marker
traits encode that proof obligation; the kernel provides the blanket
propagation impls for compositions, and the audit recipe for adding a
new `StableUnder*` marker is documented on `StableUnderTrim`'s rustdoc.

### 10.6. Collection

Rules over `Vec<T>` (other collection shapes land when a real consumer
needs them):

```rust
pub struct LenItems<const MIN: usize, const MAX: usize>;
pub struct AllItems<R>(PhantomData<R>);          // every item satisfies R
pub struct UniqueByKey<T, K>(PhantomData<(T, K)>);
pub type   Distinct<T> = UniqueByKey<T, IdentityKey<T>>;
pub struct Sorted<T, K>(PhantomData<(T, K)>);    // ascending by key
pub struct NoneOf<P>(PhantomData<P>);            // no item matches P
pub struct AnyOf<P>(PhantomData<P>);             // at least one item matches P
```

Companion traits: `KeyOf<T>` (key extraction; `IdentityKey<T>` is the
`T: Ord + Clone` identity) and `Predicate<T>` (pure item predicate).

`CollectionError<EI = Infallible>` is the shared flat error enum; the
`BadItem { index, source: EI }` variant carries the failing index and
the inner rule's error so callers can locate the offending element. The
standard pattern for a bounded list of refined items is:

```rust
Refined<Vec<T>, And<LenItems<1, 100>, AllItems<MyItemRule>>>
```

`LenItems` hand-writes its `DeserializeRule` hook to enforce the length
bound during decoding (Section 8.2). `StableUnderElementMap` marks
length-only rules for which `map_items` (Section 9.4) is sound.

### 10.7. Composition

Binary operators, generic over any carrier whose operands share the
same `Rule::Error` type:

```rust
pub struct And<A, B>(PhantomData<(A, B)>);   // both must accept; Error = E
pub struct Or<A, B>(PhantomData<(A, B)>);    // either may accept; Error = [E; 2]
```

`And` short-circuits on first failure and threads the previous
operand's (possibly canonicalised) output into the next. `Or`
short-circuits on first success and runs the right operand against a
clone of the original input; on full rejection both errors are
preserved positionally. Because the operands share an error type, no
positional `Left` / `Right` wrapper exists — domain newtypes
pattern-match the flat error enum directly.

Boolean inversion and exclusive-or, restricted to numeric carriers
(`T: Numeric + Copy`, operands sharing `Rule::Error = NumericError`)
because the rejection paths must fabricate an error variant:

```rust
pub struct Not<R>(PhantomData<fn() -> R>);   // admits exactly what R rejects
pub struct Xor<A, B>(PhantomData<(A, B)>);   // exactly one of A, B accepts
```

Both reuse `NumericError::OutOfRange { value }` for the fabricated
rejection. Other carrier families MAY add their own impls under the
same constraint. `NotEqualTo<N> = Not<EqualTo<N>>` is the canonical
use.

Error-codomain mapping:

```rust
pub trait ErrorMapper<E>: 'static {
    type Error;
    fn map_error(error: E) -> Self::Error;
}
pub struct MapErr<R, M>(PhantomData<(R, M)>);
```

`MapErr<R, M>` preserves `R`'s accepted values while mapping its
rejection error through `M`, so a domain type can expose only the
rejection cases reachable through its composition instead of the full
breadth of a shared primitive error enum.

N-ary tuple-based operators (same shared-error constraint):

```rust
pub struct All<TUPLE>(PhantomData<fn() -> TUPLE>); // every operand accepts; Error = E
pub struct Any<TUPLE>(PhantomData<fn() -> TUPLE>); // first acceptance wins; Error = [E; N]
```

Supported arities: 2..=8. `All<(A, B, C)>` runs three operands
sequentially (equivalent to `And<A, And<B, C>>` without the nesting);
`Any<(A, B, C)>` tries each in order against a clone and returns the
first acceptance or `[E; 3]` collecting every rejection. For arity 2
they reduce to the same shape as `And` / `Or`.

All composition operators forward the serde `DeserializeRule` hook
(`And` / `All` thread the streaming hooks of their first operand) and
provide `ArbitraryRule` impls; composition strategies MAY filter their
operands' strategies, with the conjunction impls (`And` / `All`)
bounded on `PureFilter` (Section 8.3). The `Not` / `Xor` complement
schemas drop pieces containing no carrier value, and a complement
that is empty over the carrier panics — the empty-admitted-set
posture (Section 15.1) applies at carrier level, not `i128` level.

### 10.8. Date

Behind the `chrono` Cargo feature. Carrier: `chrono::NaiveDate`.

```rust
pub struct DateAtLeast<const MIN_DAYS_FROM_CE: i32>;
pub struct DateAtMost<const MAX_DAYS_FROM_CE: i32>;
pub struct DateInRange<const MIN_DAYS_FROM_CE: i32, const MAX_DAYS_FROM_CE: i32>;
```

Bounds are encoded as `i32` days from CE (the value returned by
`NaiveDate::num_days_from_ce`) because Rust 2024 does not yet allow
`NaiveDate` const generics. Compile-time `const { ... }` blocks
validate that each bound is within `NaiveDate`'s representable range
and that the range is non-empty. Cross-field ordering (a `from <= to`
date-range struct) is multi-field and remains a downstream concern, not
a primitive.

### 10.9. DateTime

Behind the `chrono` Cargo feature. Carrier: `chrono::DateTime<Utc>`
only (`FixedOffset` / `Local` deliberately unsupported; convert to UTC
at the boundary).

```rust
pub struct DateTimeAtLeast<const MIN_SECS_SINCE_EPOCH: i64>;
pub struct DateTimeAtMost<const MAX_SECS_SINCE_EPOCH: i64>;
pub struct DateTimeInRange<const MIN_SECS_SINCE_EPOCH: i64, const MAX_SECS_SINCE_EPOCH: i64>;
```

Bounds are encoded as `i64` seconds since the Unix epoch
(`DateTime::<Utc>::timestamp`), with the same compile-time validation
pattern as `DateInRange`.

### 10.10. Path

```rust
pub struct RelativePath;
```

A portable, forward-slash-segmented relative-path check for the "this
string is a sandbox-relative path" guarantee: rejects empty input,
absolute paths (Unix `/`-rooted, Windows drive letters, UNC prefixes),
`..` parent traversal, and empty segments, with the offending segment
index in `PathError`. Full cross-platform path handling is out of
scope.

### 10.11. HTTP URL

Behind the `url` Cargo feature. Carrier: `url::Url`.

```rust
pub struct HttpUrl;
pub const HTTP_URL_MAX_LEN: usize = 2_048;
```

`HttpUrl` is a parsed-carrier rule, not a string validator. String
ingress goes through `HttpUrl::parse`: reject empty input, reject
inputs longer than `HTTP_URL_MAX_LEN` bytes before invoking the parser
(the resource-exhaustion guard of [IDEA.md](IDEA.md) §7), parse with
`url::Url::parse`, then refine the parsed `Url`.

The parsed-carrier rule requires a canonical form of at most
`HTTP_URL_MAX_LEN` bytes, a host, `http` or `https` scheme, no
username/password userinfo, and no fragment. The canonical-form check
inside `refine` is the [IDEA.md](IDEA.md) §5.13 carried-form bound:
parsing canonicalises by expanding (percent-encoding, punycode), and
`try_new` admits already-parsed `Url`s that never crossed the string
boundary, so the pre-parse cap alone cannot make the bound a type
invariant or keep the §5.12 round-trip law. `ParseError::EmptyHost` is
reported as `HttpUrlError::MissingHost`, so hostless HTTP syntax has
the same domain diagnostic whether it is caught by the parser or by
direct `Refined<Url, HttpUrl>::try_new` over an already parsed value.

Serde deserialization reads a string and routes through
`HttpUrl::parse`; serialization emits the parsed URL's string form.
The `url` dependency is built with default features disabled; enabling
Whittle's `serde` feature also enables `serde/alloc` and `url?/serde`
so URL string codecs work without enabling `std`. `HttpUrl` implements
`PureFilter` and `ArbitraryRule<Url>`. It deliberately does **not**
implement `SchemaRule`: Whittle's schema vocabulary cannot express the
WHATWG URL parser denotation exactly, and partial string schemas would
over-admit invalid URLs.

### 10.12. Pattern

Behind the `regex` Cargo feature (which requires `std` and the nightly
const-generics features per Section 4):

```rust
pub struct Pattern<const RE: &'static str>;
```

The regular expression lives in the type. A candidate is admissible
only when the regex matches the **entire** input: the rule compiles
and caches the anchored form `\A(?:RE)\z`, so admissibility is
membership in the anchored language itself. The non-capturing group
makes the anchors bind an entire alternation (`a|ab` admits `"ab"`;
a leftmost-first search with a span check would not), and `\A`/`\z`
are immune to an embedded `(?m)` flag. Unanchored and anchored
patterns behave identically. Compiled regexes are cached in a keyed
`OnceLock`. A bare
`Pattern<RE>` with a malformed `RE` panics on first construction;
prefer the `pattern!` macro (Section 13.5), which turns the malformed
pattern into a compile error. `Pattern` is the escape hatch for
positional grammars the composable character-class rules cannot express
ergonomically.

## 11. Closed Sets

The closed-set family satisfies [IDEA.md](IDEA.md) §5.6's closed-set
bullet as amended: a wire string is admitted against a single declared
injective string ↔ variant table and parsed into a plain Rust enum.
The enum is already constructive — its representable states are exactly
the admissible states — so no `Refined` carrier is involved.

```rust
pub trait ClosedSet: Copy + PartialEq + Sized + 'static {
    const MEMBERS: &'static [(&'static str, Self)];
    const VALID: ();   // compile-time witness: non-empty, injective
}
```

`MEMBERS` is the single determinant; everything else is derived:

- `closed_set::parse(&str) -> Result<E, ClosedSetError<E>>` — the
  boundary morphism;
- `closed_set::as_str(E) -> &'static str` — the lossless inverse;
- `ClosedSetError<E>` — a typed rejection carrying the offending value
  (truncated to 64 characters so error payloads stay bounded) and a
  `'static` borrow of the expected table (its `Display` renders at most
  8 members, then `… (N total)`);
- behind `serde`, `closed_set::serialize` / `deserialize` — the
  plain-wire-string codec (`Serialize` = `as_str`, `Deserialize` =
  `parse`), emitted automatically for macro-generated enums and usable
  via `#[serde(with)]` for hand-written impls;
- behind `proptest`, `closed_set::admissible()` (select-from-`MEMBERS`,
  support exactly the closed set) and `closed_set::rejects()` (a
  derived reject-input generator: case flips, truncations, extensions,
  the empty string, filtered arbitrary strings), so boundary tests need
  no hand-maintained reject list.

`VALID` is forced at monomorphisation by `parse` and `as_str` (the same
house pattern as `Within`'s `MIN <= MAX` gate), so a table with a
duplicate wire string is a compile error at first use. The
`closed_set!` macro (Section 13.3) additionally forces it at
declaration time and makes variant/table mismatches unrepresentable; a
hand-written impl instead carries the documented variant-coverage
obligation described in the module rustdoc.

Enum-side *subset* markers over an existing enum are deferred per the
[IDEA.md](IDEA.md) §5.6 amendment (Section 15).

### 11.1. Total maps

`TotalMap<K: ClosedSet, V>` is the constructive carrier for a total
function `K → V`. Its private `Vec<V>` is normalized into
`ClosedSet::MEMBERS` order and always has the same cardinality as that
table. Stable Rust cannot yet use `K::MEMBERS.len()` as a generic array
length, so the private vector is the array-backed representation's
implementation seam; no public operation can change its length.

`TotalMap::try_new` consumes keyed entries through one bounded builder.
The builder retains at most one value per closed-set member, rejects a
duplicate immediately, and rejects the first missing member in declaration
order at finish. `TotalMap::from_fn` is the infallible constructive path:
it evaluates a callback exactly once per member. `get` and `Index<K>` are
total because construction proves every key has a position.

`map` and `zip` preserve the key-set/cardinality proof by construction.
`PartialOrd` is pointwise product order, not the private vector's
lexicographic order: mixed less/greater dimensions and incomparable values
produce `None`.

With `serde`, egress is a map keyed by each member's declared wire string in
declaration order. Ingress parses every wire key through `closed_set::parse`
and shares the constructor's builder, so unknown, duplicate, and missing
keys are hard errors. With `proptest`, `Arbitrary` generates exactly
`K::MEMBERS.len()` arbitrary values and wraps the resulting private vector;
every sample is total by construction.

## 12. Implication and Subtyping

```rust
pub trait Implies<W>: Sized {
    const VALID: () = ();
}
```

`Self` is the stronger rule (`adm(Self) ⊆ adm(W)`). Declaring
`S: Implies<W>` unlocks the explicit upcast on the carrier:

```rust
impl<T: 'static, S: Rule<T>> Refined<T, S> {
    pub fn weaken<W>(self) -> Refined<T, W>
    where
        W: Rule<T>,
        S: Implies<W>;
}
```

`weaken` moves the inner value and re-runs neither rule's narrowing
morphism. It is a method rather than a blanket `From` impl because that
blanket would overlap with the reflexive `impl<X> From<X> for X` in
`core::convert` whenever `S = W`, which Rust's coherence checker
rejects regardless of any convention against reflexive edges.

`VALID` defaults to `()` for unconditional user-declared edges. The
const-generic family impls override it with an `assert!`-carrying body,
so a `weaken` call whose instantiation violates the side condition is a
compile error at monomorphisation rather than an unsound upcast.

Library-supplied edges (each side condition compile-checked through
`VALID`):

| Stronger         | Weaker           | Side condition     |
| ---------------- | ---------------- | ------------------ |
| `Within<A, B>`   | `Within<C, D>`   | `C <= A && B <= D` |
| `Within<A, B>`   | `AtLeast<C>`     | `C <= A`           |
| `Within<A, B>`   | `AtMost<D>`      | `B <= D`           |
| `AtLeast<A>`     | `AtLeast<C>`     | `C <= A`           |
| `AtMost<B>`      | `AtMost<D>`      | `B <= D`           |
| `GreaterThan<A>` | `GreaterThan<C>` | `C <= A`           |
| `LessThan<B>`    | `LessThan<D>`    | `B <= D`           |
| `LenChars<A, B>` | `LenChars<C, D>` | `C <= A && B <= D` |
| `LenBytes<A, B>` | `LenBytes<C, D>` | `C <= A && B <= D` |
| `LenItems<A, B>` | `LenItems<C, D>` | `C <= A && B <= D` |
| `LenChars<A, B>` | `NonEmpty`       | `A >= 1`           |
| `LenBytes<A, B>` | `NonEmpty`       | `A >= 1`           |
| `And<A, B>`      | `And<A2, B2>`    | operand edges; all pure |
| `AllItems<R>`    | `AllItems<W>`    | `R: Implies<W>`    |

The `And` congruence's purity bounds are load-bearing (a
canonicalising operand would re-canonicalise differently in the
weaker composition — the same gate as the composition schemas and
derived strategies); the congruence weakens BOTH operands, so
single-component weakening of a predicate-fixed conjunction awaits a
design round on degenerate identity edges (recorded in the `implies`
module docs).

The three-property implication contract, the irreflexivity requirement,
and its reading against the const-generic family impls (where the
degenerate same-parameters instantiation is a trivially valid
containment, not a declared self-edge) are [IDEA.md](IDEA.md) §5.7; the
contract discharge for every edge is documented in the `implies`
module rustdoc, along with the edges deliberately *not* supplied
(cross-shape strict/inclusive edges, `EqualTo` edges, transformer and
composition edges) and the reasoning for each deferral.

Transitive edges are not derived (OPTIONAL per [IDEA.md](IDEA.md)
§5.7): if `A: Implies<B>` and `B: Implies<C>` hold, `A: Implies<C>`
must be declared explicitly.

## 13. Macros

The declarative macros live in `whittle-core::macros` and are exported
with `#[macro_export]`; the only proc-macro is `pattern!` in
`whittle-macros`.

### 13.1. refinement!

The macro has two forms. The **simple form**:

```rust
refinement! {
    /// User-supplied display name. Always at least one char.
    #[derive(Debug, Clone, Hash, PartialEq, Eq)]
    pub Identifier: String, NonEmpty;
}
```

expands to a tuple struct wrapping `Refined<Inner, Rule>` and three
inherent methods — `try_new`, `as_inner`, `into_inner` — with the
inner field private, so the named newtype inherits the
smart-constructor guarantee ([IDEA.md](IDEA.md) §5.2). Standard trait
impls are forwarded from `Refined` and selected by the user-supplied
`#[derive(...)]` passthrough; `Display`, `AsRef`, serde impls, and the
rest of the delegating surface stay hand-written, and `try_new`
returns the rule's error unchanged. `Inner` and `Rule` are separated
by a comma because Rust's macro follow-set rules forbid `ty` followed
by `in`.

The **error-block form** appends an `error` mapping block:

```rust
refinement! {
    /// IATA-ish flight code: 3..=8 ASCII alphanumeric chars.
    #[derive(Debug, Clone, PartialEq, Eq, Hash)]
    pub FlightCode: String, And<LenChars<3, 8>, EachChar<AsciiAlphanumeric>>;
    impl Display;

    /// Flat domain error for [`FlightCode`].
    error StringError => pub FlightCodeError {
        /// Length (in characters) outside `3..=8`.
        StringError::CharCountOutOfRange { actual } => Length {
            /// Observed character count.
            actual: usize,
        }: "flight code length {actual} not in 3..=8",
        /// Character at the offset is not ASCII alphanumeric.
        StringError::BadChar { offset } => BadChar {
            /// UTF-8 byte offset of the rejected character.
            offset: usize,
        }: "flight code character at byte offset {offset} is not ASCII alphanumeric",
        unreachable StringError::ByteLenOutOfRange { .. }
            | StringError::Empty
            | StringError::BadFirstChar
            | StringError::BadHexLength { .. },
    }
}
```

and additionally generates the flat domain error enum
(`#[derive(Debug, PartialEq, Eq)]` plus attribute passthrough),
hand-rolled `Display` / `core::error::Error` impls from the per-arm
literals (no thiserror in generated code; a thiserror derive through
the passthrough is a documented conflict), and an
`impl ErrorMapper<SourceErr> for DomainErr` with `type Error = Self` —
the enum is **its own mapper**. The newtype wraps
`Refined<Inner, MapErr<Rule, DomainErr>>`, so the generated `try_new`
is `Refined::try_new(raw).map(Self)` with no mapping match in it:
the `ErrorMapper` impl is the single determinant, and construction,
serde deserialisation, and `ArbitraryRule` all inherit it through
`MapErr` (Section 8.2's default path runs the mapping at deserialize
time, so ingress rejections carry the domain `Display` text). The
error-block form also emits `impl AsRef<Inner>`, an opt-in carrier
`Display` behind the `impl Display;` token, and feature-gated glue
that forwards to the inner `Refined`: transparent `Serialize` /
`Deserialize` behind `serde`, and `Arbitrary` behind `proptest`.

The `unreachable` arm takes the explicit residual variant list, never
a `_` catch-all (rejected at expansion time): whittle's error enums
are closed sums, so a new source variant breaks every declaration at
compile time, and a residual pattern repeating a mapped variant trips
the `unreachable_patterns` deny emitted inside the generated mapper.
A total mapping omits the arm. For `Or<...>` compositions (`[E; 2]`)
a public domain API still hand-writes the newtype and collapses the
pair into named variants.

The narrowing pipeline is the composed rule type itself — transformer
and validation rules composed in declaration order — per
[IDEA.md](IDEA.md) §5.10 as amended; the macro accepts that composed
type as its single source of truth and has no step DSL. Schema
reflection ships as the per-rule `SchemaRule` trait that composed
rule types carry without macro generation (Section 15.1); generation
of the remaining IDEA §5.10 artifact (declared implication edges) is
queued (Section 15.3).

### 13.2. deserialize_rule!

```rust
deserialize_rule! {
    impl[const N: i64] DeserializeRule<i64> for MultipleOf<N>
}
```

Stamps a rule's `DeserializeRule` impl with the default
parse-then-refine body (Section 8.2). An optional `where [...]` clause
carries whatever extra bounds the rule's own `Rule` impl needs. Rules
that bound input size hand-write the hook instead.

### 13.3. closed_set!

```rust
closed_set! {
    /// Account activity status.
    pub enum ActivityStatus {
        Active = "active",
        Inactive = "inactive",
    }
}
```

Declarative codegen for the closed-set family (Section 11): generates
the enum (with the full forwarded derive set), the `ClosedSet` impl
whose `MEMBERS` table is in declaration order, a `const` forcing
`VALID` at declaration time, `FromStr` / `TryFrom<&str>` / `Display`
forwarding to `parse` / `as_str`, and — when the `serde` feature is
enabled — `Serialize` / `Deserialize` impls over the plain-wire-string
codec. Generating enum and table from one declaration list makes
"variant without a wire string", "wire string without a variant", and
"variant declared twice" unrepresentable in the declaration artifact.

### 13.4. record!

```rust
record! {
    /// Inclusive integer range.
    #[derive(Debug, Clone, PartialEq, Eq)]
    pub struct IntRange {
        from: i32,
        to: i32,
    }

    rule(from, to) {
        if from > to {
            return Err(IntRangeError::Reversed);
        }
        Ok(())
    }

    /// Range construction error.
    error IntRangeError {
        Reversed => "from must be on or before to",
    }
}
```

Declarative codegen for static product relations: generates an opaque
record wrapper around `Refined<(Field1, Field2, ...), Name>`, where the
record type itself is the tuple rule marker. The generated surface is
`try_new(named fields)`, named shared-reference accessors,
`into_parts`, an `impl Rule<(...)>` that binds the rule block's
field names to tuple positions, `PureFilter`, and a domain error enum
through the same error-block machinery used by `refinement!`.

When the `serde` feature is enabled, `record!` emits a flat object
codec whose field set and order come from the record declaration.
Deserialization rejects unknown, duplicate, and missing fields and then
routes through `try_new`; `Option` fields are still required keys, with
`null` representing `None`. When the `proptest` feature is enabled,
the record implements `ArbitraryRule` for its tuple and `Arbitrary` for
the record by generating fields independently and filtering through
the joint rule. That explicit filtering is confined to cross-field
relations, where Rust cannot construct arbitrary dependent products
without a predicate check. The generated strategy's acceptance rate is
the relation density over the independent field strategies, so very
sparse relations may still exhaust Proptest's filter budget.

`record!` is not a schema-reflection shortcut. A hand-written
cross-field relation has no `SchemaRule` impl unless the rule author
supplies one; absence is the honest representation for relations that
the current structural vocabulary cannot express.

### 13.5. pattern!

```rust
type Name = whittle::pattern!(r"^(?:[A-Z])(?:-?[A-Za-z]+)*$");
```

A function-like proc-macro (the `whittle-macros` crate's entire
surface) that parses its argument as a string literal, validates it as
a regular expression **at compile time**, and expands to the
const-generic rule type `Pattern::<"...">` (Section 10.12). A malformed
pattern is a compile error at the literal's span instead of a runtime
panic on first construction. The expansion resolves its path through
`proc-macro-crate`, so it works for consumers of the facade and of
`whittle-core` alike.

## 14. Testing Architecture

### 14.1. Core Tests

Unit and property tests are co-located with each rule (`mod tests` in
the module file). Every library-supplied rule has:

- accept/reject unit tests at the admissible region's boundaries;
- the property tests [IDEA.md](IDEA.md) §5.14 requires (admissibility,
  idempotence on admissible inputs, canonicalisation determinism,
  implication-edge admissibility preservation);
- doctests in the house style: each public item shows at least one
  admit and one reject example;
- `compile_fail` doctests for the compile-time gates (the `VALID`
  consts of `Within` / `InClosedRange` / `Implies` / `ClosedSet`, and
  malformed `pattern!` literals).

### 14.2. Property Harness (proptest feature)

`whittle-core::testing` ships the `f: A → B` harness: for a function
whose domain is a refined type, `prop_total(f)` asserts `f` never
panics over `Arbitrary`-generated admissible inputs, and
`prop_image_refines::<RB, _, _, _>(f)` additionally asserts `f`'s image
satisfies a stated output rule. When `f` already returns a refined `B`,
image-validity is discharged by the return type and `prop_total` alone
is the right call — the harness rustdoc states the obligations and the
"delete the test the type proves" rule. Entry points are closure-taking
functions (not strategy combinators) so the input set has exactly one
determinant: `A`'s `Arbitrary` impl.

### 14.3. Integration Tests

The root `tests/` corpus exercises the public surface as a consumer
would, including:

- serde round-trips and rejection fixtures proving invariant-violating
  payloads are rejected with typed errors ([IDEA.md](IDEA.md) §5.3);
- the closed-set codec and the derived reject-input generator;
- the `record!` macro's opaque product carrier, flat serde, and
  cross-field `Arbitrary` routing;
- the `Arbitrary` derivations and the property harness;
- the domain-newtype, transformer, and composition patterns;
- the `pattern!` macro (expansion and compile-fail).

Targets that need optional features declare `required-features`, and
`just test-default-build` plus the pre-push hook keep the
default-feature build compiling (Section 5).

### 14.4. Coverage

The pre-push hook enforces 100% coverage on four axes — regions,
functions, lines, and branches — via the `cargo coverage` alias
(Section 5). New code lands with its tests in the same commit or the
push fails.

## 15. Planned Milestones

This section collects the designs that [IDEA.md](IDEA.md) requires or
admits but that are not yet built, plus the shipped schema reflection
surface (Section 15.1) whose remaining follow-ups stay planned. Each
planned entry names its evidence trigger. Earlier revisions of this
document carried concrete sketches (a `StrategyFromSchema` trait, a
`RuleWith` family, a `refinement!` step DSL), which are retrievable
from git history but are not normative.

### 15.1. Schema Reflection (shipped)

[IDEA.md](IDEA.md) §5.9, SHIPPED. `whittle_core::schema` carries the
constructive description of a rule's admitted set: an opaque,
canonical-by-construction `Schema` value — intervals over a typed
scalar universe (integer, float, date, sub-second-exact datetime
ticks, decimal), string length × alphabet nodes, regex fragments
with whole-string semantics, enumerated label sets, collections,
unions, and intersections with interval / `Str` / `Collection`
fusion, plus canonicalisation morphisms whose carried set is the
morphism's fixed points within the inner set. Trees are read through
the borrowed closed-sum `SchemaView`, rendered via an UNSTABLE
`Display`, and compared by structural `Eq`/`Ord` (sound but
incomplete: canonical-equal implies equal sets, never the converse).

Rules opt in through `SchemaRule` (soundness obligation:
`⟦schema()⟧ = range(refine)`, the carried set); combinators compose
schemas over `PureFilter` operands; `SchemaInterval` feeds the
`Not`/`Xor` complement schemas; `SchemaChar` supplies per-character
vocabulary. Absence of an impl is the §5.10 audit boundary:
hand-written `refine` logic has no schema and renders as
`opaque (hand-written refine)` in the `admitted_set!`
residual-states report (R-S2). Derived consumers shipped with it:
the R-T1 boundary matrices and §5.11 cross-check oracles in
`whittle_core::testing` (scalar, string, closed-set, and collection
variants). The `whittle_core::schema` rustdoc is the authoritative
surface description.

Remaining follow-ups, planned with triggers:

- **Derived generation replacing hand-written strategies** (the
  §5.11 SHOULD's destination): per-family conversions once the
  generalized boundary-bias policy over `Interval` nodes is proven
  equal-or-better per family; until then the cross-check oracles are
  the consistency proof between the two determinants.
- **`schemars` export**: deferred with Section 15.6 (no consumer
  demand).
- **Lean export posture**: the designated rigorous-export shape — a
  derived view, optional dev-time tooling, never a required
  dependency. Triggers: the first non-decidable vocabulary addition,
  or the first fusion bug the proptest oracles miss.
  Decidable-fragment exact decision procedures in Rust are the
  cheaper upgrade if `Eq` incompleteness bites first.

### 15.2. Contextual Rules

[IDEA.md](IDEA.md) §5.8. A contextual companion to `Rule` with borrowed
and owned carriers (the `witnessed`-informed design). Evidence trigger:
the first dogfooding adoption that reaches a genuine
environment-dependent invariant — one candidate site is identified (the
symbiote consumer's `RecoveredParentInvocation`); implement when that
adoption lands rather than speculatively.

### 15.3. refinement! Generation-Completeness

[IDEA.md](IDEA.md) §5.10. The error-block form (Section 13.1)
generates the newtype, the named typed-error enum with mapped
variants, the `Deserialize` and `Arbitrary` impls, and the read-only
delegating surface from one declaration. Schema reflection has shipped
outside the macro (composed rule types carry `SchemaRule` impls
directly, Section 15.1); the remaining §5.10 artifact — declared
implication edges — is queued, generated from the same single
declaration when it lands.

### 15.4. Enum-Subset Markers

[IDEA.md](IDEA.md) §5.6(b) as amended. Subset rules over an existing
enum are deferred: a smaller local enum with a
`From<Local> for Foreign` impl strictly dominates in every observed
case. Evidence trigger: the documented hard case — overlapping
subsets of one
(typically foreign) enum where per-subset local enums explode
combinatorially.

### 15.5. PureFilter Marker

[IDEA.md](IDEA.md) §5.1 admits a marker trait (named `PureFilter`) for
rules whose `refine` is the identity on admissible inputs, so derived
integrations can exploit byte preservation. It is shipped with two
consumers: schema composition (`And`/`Or`/`All`/`Any` derive schemas
only over `PureFilter` operands, and canonicalizing transformer
schemas require the inner rule to preserve bytes on
already-admissible inputs) and the §5.11 conjunction-strategy gate
(`And`/`All` derive `ArbitraryRule` only over `PureFilter` operands,
Section 8.3). Future external consumers remain codec inversion or
JSON Schema generation.

### 15.6. Ecosystem Integrations

[IDEA.md](IDEA.md) §3 names `quickcheck`, `schemars`, and `sqlx` as
optional integration targets. None has consumer demand yet;
`schemars`'s dependency on schema reflection is now satisfied
(Section 15.1), so consumer demand is its only remaining trigger.
Each would be a Cargo feature, with impls hosted wherever the orphan
rule requires.

## 16. References

### 16.1. Normative References

[RFC2119] Bradner, S., "Key words for use in RFCs to Indicate
Requirement Levels", BCP 14, RFC 2119, March 1997,
<https://www.rfc-editor.org/rfc/rfc2119.html>.

[RFC8174] Leiba, B., "Ambiguity of Uppercase vs Lowercase in RFC 2119
Key Words", BCP 14, RFC 8174, May 2017,
<https://www.rfc-editor.org/rfc/rfc8174.html>.

### 16.2. Informative References

[RFC2026] Bradner, S., "The Internet Standards Process -- Revision 3",
BCP 9, RFC 2026, October 1996,
<https://www.rfc-editor.org/rfc/rfc2026.html>.

[RFC7322] Flanagan, H. and S. Ginoza, "RFC Style Guide", RFC 7322,
September 2014, <https://www.rfc-editor.org/rfc/rfc7322.html>.

[KING2019] King, A., "Parse, don't validate", November 2019,
<https://lexi-lambda.github.io/blog/2019/11/05/parse-don-t-validate/>.

[REFINED] "refined: Rust refinement types",
<https://crates.io/crates/refined>.

[WITNESSED] "witnessed: Type-level witness wrapper for carrying
validated invariants", <https://crates.io/crates/witnessed>.

[BRANDED] "branded: Branded types for Rust",
<https://crates.io/crates/branded>.

[EFFECT-SCHEMA] "Effect Schema: a TypeScript schema library",
<https://effect.website/docs/schema/introduction/>.

[NUTYPE] "nutype: A proc-macro for creating newtypes with sanitization
and validation",
<https://crates.io/crates/nutype>.
