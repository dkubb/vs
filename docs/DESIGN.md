# `vs`: High-Level Design Overview

> Status: high-level one-sitting narrative summarizing the shipped `vs`
> architecture. [`IDEA.md`](IDEA.md) is the authoritative requirements
> specification; [`ARCHITECTURE.md`](ARCHITECTURE.md) is the authoritative
> technical architecture; [`verification.md`](verification.md) tracks the
> ground-truth proved contracts and TCB inventory. Where this overview differs
> from those documents, they take precedence.

## What `vs` Is

**`vs`** (short for **versus**) is a Verus-verified, self-hosted
parse-don't-validate refinement library in Rust. Untrusted raw inputs cross a
single narrowing boundary (`try_new` or gated `Deserialize`) *versus*
admissible domain invariants; downstream code receives a zero-cost refined
carrier whose invariant holds at runtime by construction and at verification
time via a Verus `#[verifier::type_invariant]`.

From a single declaration (`refinement!`, `record!`, or `closed_set!`), `vs`
drives:

- the sealed nominal newtype or constructive enum;
- the narrowing smart constructor with optional canonicalisation;
- a flat domain error enum with `Display`/`Error` and Z3-proved dead residual
  arms (`VS-VERUS-05`);
- transparent, gated `serde` codecs (including streaming collection and map
  bounds);
- admissible-by-construction `proptest` generators (`ArbitraryRule`) with
  `SizeProfile` edge biasing;
- reflectable canonical `Schema` values with Z3-proved exactness
  (`SchemaRule::lemma_schema_exact`), driving boundary matrices, cross-checks,
  and `admitted_set!` residual reports; and
- tight, solver-friendly Verus specifications compiled from the exact same
  executable Rust source (zero shadow models, zero runtime ghost overhead).

## Stratified 5-Layer Architecture

`vs-core` (`#![no_std]` + `alloc`, zero `unsafe`, zero nightly features) is
organized as a strictly acyclic stack enforced by `verus_syn` AST auditing in
`scripts/verify`:

1. **Foundation TCB (`trusted_std`)** — minimal audited Verus/stdlib bridges
   (`RuleMarker<R>`, sealed `Gate`/`force_gate`, unwind-safe `Vec`
   reserve/push, `Duration`/`IpAddr`/`f64`-bits/`Box<str>`/`char`/
   `BTreeMap::pop_first`, and uninhabited `Infallible` elimination).
2. **Layer 0 (`kernel`)** — verified microkernel: local `Model` / `StableModel`
   traits, `Opaque<T>`, `VerifiedClone`/`VerifiedEq`/`VerifiedOrd`,
   `SpecRule<T>`, `Rule<T>`, `Check<T>` / `Filter<P>`, sealed `PureFilter<T>`
   and `Implies<T, W>`, proof-carrying `Rejected<T, R>`, `VerifiedErrorMapper`,
   and `Refined<T, R>`.
3. **Layer 1 (`primitive`, `transform`, `composition`, `implies`,
   `macros_core`)** — verified primitives (numeric + carrier-width gates,
   `IndexBelow`, carrier-generic strings, collections, `BTreeMap`, `Duration`,
   `IpAddr`/`SocketAddr`, `RelativePath`, core `ClosedSet`), canonicalising
   transformers (`Trim`, `AsciiLowercase`, `AsciiUppercase`), idempotence-checked
   composition (`And`/`Or`/`All`/`Any`/`Not`/`Xor`/`MapErr` plus
   coherence-safe `ErrorLift`/`LiftErr`/`AndLift`/`AllLift`), sealed
   implication edges + single-sided weakening, bit-level `NonNanCanonicalF64`,
   pure streaming/range engines, and `record_core!`.
4. **Layer 2 (`algebra`)** — self-hosted "vs-on-vs" algebra: `LenBound` and
   `CharRange` built with `record_core!`, surrogate-gap-aware `CharSet`, sealed
   regime-typed `Schema` with explicit `Schema::Empty` and proved `SchemaRule`,
   `ClosedSetError` (carrying a verified `Refined<String, LenChars<0, 64>>`
   snippet), `TotalMap<K, V>`, and `SizeProfile`.
5. **Layer 3 (`macros`, `vs-macros`)** — dual-target `refinement!`, `record!`,
   `closed_set!`, `deserialize_rule!`, `serialize_flat!`, and stable
   compile-time literal/pattern proc-macros (`duration!`, `date!`,
   `float_range!`, `decimal!`, `define_pattern!`).
6. **Layer 4 (`boundary`, TCB)** — explicitly quarantined optional ecosystem
   adapters (`serde`, `proptest`, `testing`, `float`, `url`, `pattern`, `date`,
   `datetime`, `decimal`, `unicode`). Zero `Refined::from_proven` calls exist
   in Layer 4: every adapter converges on Verus-verified Layer 0–2 entry
   points.

## The Kernel and Persistence Model

```rust
#[repr(transparent)]
pub struct Refined<T: StableModel, R: SpecRule<T>> {
    inner: T,
    rule: RuleMarker<R>,
}
```

Key design choices compared with the legacy runtime-only `whittle` prototype:

- **No `'static` bound on `SpecRule` or `Refined` (`VS-CORE-04`):** borrowed
  carriers such as `Refined<&str, R>` and `Refined<Vec<&str>, Distinct>` are
  first-class. Only downstream integrations that inherently require owned
  values (such as `SchemaRule` or `ArbitraryRule`) add `'static`.
- **Local `Model` and unsealed `StableModel` (`ARC-L0-01`):** `vstd::View`
  lacks impls for `f64`, `Duration`, `IpAddr`, and external types and models
  `Vec<String>` shallowly. `vs-core`'s local `Model` models all integers as
  `int` and containers deeply (`Vec<T: Model>` -> `Seq<T::M>`). `StableModel`
  is unsealed so consumer structs and generated domain types compose inside
  `Vec<DomainType>` and `record!` under the documented no-interior-mutability
  contract (`VS-CORE-02`).
- **Foreign carriers (`Opaque<T>` vs local newtypes):** `Opaque<T>` wraps any
  third-party type transparently (`Model::M = T`) with zero orphan-rule
  friction, supplying `StableModel` and `VerifiedClone` **only** when
  `T: Copy` (blocking owned interior-mutability types such as `Cell<T>` at
  compile time; consumers remain responsible for not wrapping shared references
  to interior-mutable state such as `&Cell<T>` or `&Atomic*` because stable
  Rust has no `Freeze` trait). Because foreign non-`Copy` `Clone`, `Eq`, and
  `Ord` need not preserve full identity `M = T`, consumers needing verified
  cloning, `Distinct`, or `Sorted` over a non-`Copy` foreign type define a
  small local newtype implementing `Model`, `StableModel`, and the verified law
  traits with per-type evidence.
- **Sealed trust boundaries (`VS-CORE-02`, `VS-API-02`):** `Gate`,
  `PureFilter`, `PipelineCompatible`, `OrCompatible`, and `Implies` (sealed
  across the full `(S, T, W)` triple) cannot be forged by external crates in
  ordinary non-Verus builds. User-defined pure filters implement `Check<T>` and
  wrap it in library-owned `Filter<P>`, which guarantees purity by returning
  `Ok(raw)` verbatim.
- **Whole-pipeline idempotence (`VS-CORE-01`):** `And<A, B>` requires
  `PipelineCompatible<T, A, B>` (blanket proved whenever `B: PureFilter<T>`).
  Putting a canonicaliser *after* a length check
  (`And<LenChars<3, 3>, Trim<NonEmpty>>`) is rejected at compile time.
- **Coherence-safe heterogeneous errors (`VS-API-01`):** instead of overlapping
  blanket `From` impls that collide at `Infallible`, zero-sized `ErrorLift`
  markers (`IdLift`, `CollectionLenLift`, `MapLenLift`, `MapKeyLift`,
  `MapValLift`) power `AndCollection` and `AllMap` cleanly.

## Key Representation Decisions

### `Refined<Vec<T>, AllItems<R>>` vs `Vec<Refined<T, R>>`

Both representations have identical memory layout (`Refined<T, R>` is
`#[repr(transparent)]`), so the choice is strictly about how downstream
ordinary-Rust callers consume elements (`VS-PRIM-04`):

- Choose **`Refined<Vec<T>, AllItems<R>>`** when callers pass `&[T]` directly
  to slice-based APIs (e.g., FFI, hashing, formatting, or third-party helpers
  taking `&[String]`). Iterating `as_inner().iter()` yields `&T` (erasing
  per-element proofs in ordinary Rust), while Verus callers still observe
  `forall|i| R::spec_carried(v.model()[i])`.
- Choose **`Vec<Refined<T, R>>`** (or `Refined<Vec<DomainType>, LenItems<..>>`)
  when callers extract, index, store, or pass individual elements onward and
  want the type system to retain each element's refinement proof without
  re-validating.

### `VerifiedBTreeKey` Key-Domain Scope

`BTreeMap<K, V>` rules (`LenEntries`, `AllKeys<R: PureFilter<K>>`,
`AllValues<R>`) verify exact ascending sorted-order error indices and
zero-`Clone` pure-filter identity by connecting Rust's `Ord::cmp_spec`
(`vstd::laws_cmp::obeys_cmp` + `obeys_concrete_eq`) to `VerifiedOrd::spec_lt`
via `VerifiedBTreeKey`.

Pinned `vstd = 0.0.0-2026-11-01-0251` supplies `OrdSpecImpl` for integers
(`i8..=i128`, `isize`, `u8..=u64`, `usize`), `Option<K>`, and tuples `2..=8`,
and `vs-core` implements `OrdSpecImpl` in pure Verus for `Refined<K, R>`.
Because pinned `vstd` omits `OrdSpecImpl` for `String`, `&str`, `char`,
`bool`, and `NonZeroUsize`, those types intentionally do not implement
`VerifiedBTreeKey` (avoiding unproved `Ord` axioms in the TCB).

### `Decimal` Quotient vs Representation Modeling

`rust_decimal::Decimal` compares values by mathematical rational equivalence
(`1.0 == 1.00`), whereas `DecimalScale<S>` and `DecimalPrecision<P>` observe
stored scale and mantissa digits (`(10, 1) != (100, 2)`). `vs` resolves this
honestly (`ARC-L4-02`):

- `Decimal::Model` is the exact representation pair `(mantissa: int, scale: nat)`
  so every rule — value-based (`DecimalPositive`, `DecimalInRange`) and
  representation-based (`DecimalScale`, `DecimalPrecision`) — has a sound
  specification.
- `Decimal` deliberately omits `VerifiedEq` and `VerifiedOrd` because
  `Decimal::eq`/`cmp` implements the rational quotient rather than structural
  model equality.
- `SchemaRule` is implemented for the value-invariant rules (`DecimalPositive`,
  `DecimalInRange`, with canonical scale reduction in Layer 2 `IntInterval`)
  and deliberately omitted for representation-sensitive `DecimalScale` and
  `DecimalPrecision`.

### Self-Hosted Schema and Constructive Carriers

- **Constructive carriers (`ClosedSet`, `TotalMap`):** when the domain is a
  finite set of wire tokens, `closed_set!` makes invalid states
  unrepresentable (`I_repr = ∅`) and proves injectivity and variant coverage in
  Z3. `TotalMap<K, V>` stores one value per member in declaration order,
  providing proved panic-free `get`/`Index` for verified closed sets plus
  `try_get` defending against buggy hand-written `index_of` callbacks.
- **Sealed regime-typed `Schema`:** `IntInterval`, `FloatInterval` (over Layer
  1 `NonNanCanonicalF64`), `LabelSet`, and `BranchList` carry Verus type
  invariants making cross-regime bounds, inverted endpoints, `NaN`, and
  unnormalized branches unrepresentable. Explicit `Schema::Empty` makes
  `Schema::intersection` total and panic-free. `SchemaRule::lemma_schema_exact`
  proves `⟦schema()⟧ = carried(R)` directly in Verus.

## End-to-End Example

```rust
use vs::primitive::{EachChar, LenChars, NonEmpty, PrintableLine, StringError};
use vs::transform::Trim;
use vs::{All, refinement};

type DocTitleRule = All<(Trim<NonEmpty>, LenChars<1, 200>, EachChar<PrintableLine>)>;

refinement! {
    /// 1..=200 single-line printable title, trimmed at construction.
    #[derive(Debug, Clone, PartialEq, Eq, Hash)]
    pub DocTitle: String, DocTitleRule;
    impl Display;
    impl TryFrom<&str>;
    impl AsRef<str>;
    no_proptest;

    /// Flat domain error returned by [`DocTitle::try_new`].
    #[derive(Clone, Copy)]
    error StringError => pub DocTitleError {
        /// Trimmed title is empty.
        StringError::Empty => Empty: "title must not be empty",
        /// Trimmed title exceeds 200 characters.
        StringError::CharCountOutOfRange { actual } => TooLong {
            /// Observed character count.
            actual: usize,
        }: "title length {actual} exceeds 200",
        /// Title contains a non-printable or control character.
        StringError::BadChar { offset } => BadChar {
            /// UTF-8 byte offset of offending character.
            offset: usize,
        }: "title contains non-printable character at byte offset {offset}",
        unreachable StringError::ByteLenOutOfRange { .. }
            | StringError::BadFirstChar
            | StringError::BadHexLength { .. },
    }
}
```

Extracting `type DocTitleRule = ...` keeps macro expansion concise and well
within Rust's default `recursion_limit = "128"`; `no_proptest;` suppresses
auto-derived `Arbitrary` when a composition includes a canonicalising operand
not covered by `PureFilter` conjunction generation. See [`../SKILL.md`](../SKILL.md)
for the complete practitioner guide and [`../tests/`](../tests/) for runnable
examples across every shipped family.
