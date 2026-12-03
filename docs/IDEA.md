# `vs` Idea Requirements

Status of This Memo

This document is an internal project specification written in an RFC-style
Markdown form. It borrows structure and editorial discipline from RFC 7322 and
uses RFC 2026 as process vocabulary for maturity, review, and applicability.

This document is authoritative for **`vs`** (short for **versus**), a
Verus-first Rust refinement library that narrows untrusted inputs *versus*
admissible domain invariants at construction and carries machine-checked
invariants downstream. When this document conflicts with any other project
artifact, this document takes precedence for goals, scope, non-goals, and
normative requirements. The companion [ARCHITECTURE.md](ARCHITECTURE.md)
document is authoritative for concrete architecture and implementation choices
only when those choices preserve every requirement identified here.

Abstract

This document defines the goals, scope, domain model, normative requirements,
formal invariants, trust boundaries, quality gates, and non-goals for `vs`
(the successor to `whittle`). A single declaration drives runtime
construction, runtime canonicalisation, wire deserialization gating,
reflectable schema semantics, property-test generation, and tight Verus
specifications from one executable Rust source of truth. Core algebraic laws,
subtyping implications, error reachability, and self-hosted internal
invariants are discharged by formal proof rather than unchecked marker
conventions, while minimal language/stdlib specification bridges and
non-SMT-friendly ecosystem integrations sit behind an explicit, auditable
Trusted Computing Base (TCB).

Table of Contents

- [Section 1: Introduction](#1-introduction)
- [Section 2: Requirements Language and Identifiers](#2-requirements-language-and-identifiers)
- [Section 3: Scope and Identity](#3-scope-and-identity)
- [Section 4: Product Model](#4-product-model)
- [Section 5: Normative Requirements](#5-normative-requirements)
  - [5.1 Core Narrowing and Carrier Model](#51-core-narrowing-and-carrier-model)
  - [5.2 Verus-First Formal Verification](#52-verus-first-formal-verification)
  - [5.3 Self-Hosted Stratified Invariants](#53-self-hosted-stratified-invariants)
  - [5.4 Library-Supplied Primitives](#54-library-supplied-primitives)
  - [5.5 Composition, Subtyping, and Declarative Declarations](#55-composition-subtyping-and-declarative-declarations)
  - [5.6 Schema Reflection and Property Generation](#56-schema-reflection-and-property-generation)
  - [5.7 Trust Boundary, Security, and Verification Policy](#57-trust-boundary-security-and-verification-policy)
- [Section 6: Non-Goals](#6-non-goals)
- [Section 7: References](#7-references)

## 1. Introduction

Substantial Rust code exists solely to turn untrusted boundary inputs into
typed domain values whose invariants downstream code can rely on. Conventional
patterns — hand-written newtypes, ad-hoc `try_new` constructors, and scattered
validation passes — duplicate work, drift across serialization and test
surfaces, and leave invariants invisible to formal verification tools.

The original `whittle` design solved the runtime half of this problem: one
declaration produced a zero-cost carrier, a smart constructor with optional
canonicalisation, typed per-rule errors, gated deserialization, constructive
closed sets, total maps, reflectable schemas, and admissible-by-construction
property generators. Yet runtime-only refinement left critical gaps:

- algebraic obligations (filter purity, subtyping implications, transformer
  stability, whitespace rejection, schema exactness, closed-set variant
  coverage, and residual error unreachability) rested on unchecked human
  discipline;
- internal library data structures (schema bounds, character sets, intervals,
  total maps, error snippets) relied on raw containers and panicking
  constructors instead of dogfooding the library's own invariants;
- downstream code verified with Verus could not observe the exact carried
  invariant inside a refined type without re-stating and re-proving it.

**`vs`** (short for **versus**) unifies the original `whittle` boundary-parsing
model with first-class **Verus** formal verification and self-hosted internal
invariants. The name reflects both its pairing with Verus and its core role:
narrowing raw inputs *versus* admissible domain invariants. Every verified
rule carries an exact Verus specification directly alongside its executable
Rust implementation, and `vs` uses its own lower-layer verified invariants to
build its higher-layer algebra and schema engine with minimal, auditable trust
boundaries.

## 2. Requirements Language and Identifiers

The key words "MUST", "MUST NOT", "REQUIRED", "SHALL", "SHALL NOT", "SHOULD",
"SHOULD NOT", "RECOMMENDED", "NOT RECOMMENDED", "MAY", and "OPTIONAL" in this
document are to be interpreted as described in BCP 14 [RFC2119] [RFC8174] when,
and only when, they appear in all capitals, as shown here.

Lowercase uses of these words have their ordinary English meanings.

Every normative requirement, formal invariant, quality policy, and non-goal in
this document carries a short, unique, grep-able identifier of the form
`VS-<GROUP>-<NN>`. Downstream artifacts (`ARCHITECTURE.md`, `plan.yaml`,
source comments, and verification reports) MUST reference these identifiers
verbatim so traceability and partial completion can be audited mechanically.

## 3. Scope and Identity

### VS-ID-01: Project Identity and Rename

The project MUST be named **`vs`** (short for **versus**), replacing the
legacy `whittle` identity across packages, documentation, and public surfaces.
Its defining mission is narrowing raw inputs *versus* admissible domain
invariants while serving as a first-class refinement foundation for both
ordinary Rust and Verus-verified Rust codebases.

### VS-ID-02: Single-Purpose Synchronous Library Boundary

`vs` MUST remain a single-purpose, synchronous Rust library focused exclusively
on the input-narrowing boundary and the invariants carried across it. It MUST
NOT own a network listener, retain persistent global state for domain values,
or require an async runtime. Its core MUST support `#![no_std]` with `alloc`
and MUST NOT pull in optional ecosystem crates unless explicitly selected by
feature flags.

### VS-ID-03: Adoption Ergonomics and Named Domain Surfaces

`vs` MUST be practical to adopt incrementally in existing Rust projects
(including projects with pre-existing smart-constructor conventions). Adopting
`vs` for a single named domain type MUST cost less code and maintenance than
hand-writing an equivalent smart constructor, typed error enum, and codec.
Named domain types MUST present an ergonomic surface whose callers need not
name the underlying rule type to construct, borrow, format, or deserialize the
domain value.

## 4. Product Model

The `vs` domain model consists of the following concepts:

- **Raw input type (`T`)**: an unconstrained carrier crossing a system
  boundary, equipped with an abstract specification view of its logical state.
- **Admissible state space (`adm(R)`)**: the subset of raw values that rule
  `R` accepts.
- **Canonical carried set (`carried(R)`)**: the image of admissible inputs
  after any canonicalisation performed by `R`. For pure filters,
  `carried(R) == adm(R)`. For canonicalisers, `carried(R)` is the subset of
  fixed points under `R`, so `carried(R) ⊆ adm(R)`.
- **Narrowing morphism**: a by-value total function mapping raw inputs either
  to a canonical value in `carried(R)` or to a deterministic typed rejection.
- **Refined carrier**: a zero-cost wrapper proving that its inner value lies
  in `carried(R)` — enforced at runtime by boundary construction and at
  verification time by a Verus type invariant.
- **Rule specification**: a machine-checked mathematical denotation of `R`'s
  well-formedness, admissibility predicate, canonicalisation function, carried
  set, and deterministic rejection outcome.
- **Named domain type**: a public newtype wrapping a refined carrier (or
  product relation) with flat domain errors, delegating traits, and
  solver-friendly Verus specifications.
- **Constructive closed set and total map**: finite wire-string-to-enum
  bijections and total functions over those finite key sets, where the
  representation itself excludes invalid states (`I_repr = ∅`).
- **Reflectable schema**: a canonical, runtime-introspectable value whose
  denotation is proved equal to `carried(R)` for rules in the expressible
  structural vocabulary.
- **Trusted Computing Base (TCB)**: the explicitly quarantined set of minimal
  stdlib/compiler bridges, external parsers, non-SMT-friendly arithmetic,
  codecs, property runners, and toolchains whose contracts cannot be
  discharged by Verus directly.

In state-space-minimization terms:

- `Refined<T, R>` is a predicative carrier (`S(Refined<T, R>) ≅ S(T)`) whose
  boundary morphism `try_new` enforces `I_reach = ∅` at runtime and whose
  Verus type invariant elevates `carried(R)` into a machine-checked static
  fact for verified callers.
- Constructive carriers (closed sets, total maps, and sealed schema nodes)
  eliminate invalid states structurally (`I_repr = ∅`).
- Subtyping (`weaken`) is a proof-preserving morphism; `into_inner` is a
  proof-erasing projection in ordinary Rust whose carried predicate remains
  known to Verus callers via its postcondition.

## 5. Normative Requirements

### 5.1. Core Narrowing and Carrier Model

#### VS-CORE-01: Type Narrowing as Primary By-Value Morphism

Every rule MUST define a narrowing morphism consuming its raw input by value
and returning either an admissible (possibly canonicalised) value or a typed
error. A rule MAY canonicalise multiple raw inputs onto a single canonical
representative, MUST NOT widen the state space, and MUST satisfy:

1. **Soundness**: whenever narrowing succeeds with `y`, `y ∈ carried(R)` and
   `y ∈ adm(R)`.
2. **Idempotence on carried values**: for every `y ∈ carried(R)`, re-running
   narrowing on `y` MUST succeed and return a value with the same logical view
   as `y`. Compositions that could break whole-pipeline idempotence (such as a
   length predicate followed by a length-changing canonicaliser) MUST be
   rejected statically unless a cross-operand fixed-point law is proved.
3. **Determinism**: identical raw inputs MUST yield identical logical
   canonical outputs or identical logical rejection outcomes.

Pure-predicate rules (whose narrowing leaves the input unchanged on every
admissible input) MUST be distinguished from canonicalising rules so derived
algebra, composition, and generators can rely on value preservation.

#### VS-CORE-02: Single Construction Path, Sealing, and Persistence

A refined carrier MUST be constructible externally ONLY through `try_new` (or
its named domain delegate) and through sound proof-preserving operations
(verified upcasting, checked in-place mutation that preserves the invariant,
or compile-time constructors whose checks match `try_new`).

- The inner value MUST be encapsulated privately; public APIs MUST NOT expose
  an unchecked mutable reference to it.
- `into_inner` MUST be proof-erasing in the ordinary Rust type system:
  reconstructing a refined carrier from an extracted raw value requires
  re-running `try_new`.
- Existence of a refined value IS the proof; the library MUST NOT introduce a
  separate `Witness` token paired alongside raw values.
- Infallible public constructors MUST NOT exist for rules whose narrowing can
  fail, and proof-only preconditions erased under ordinary `cargo` MUST NOT
  be exposed as public unchecked construction or upcast shortcuts.
- Persistent invariants hold unconditionally for immutable-through-`&self`
  built-in carriers (integers, floats, strings, containers of stable carriers,
  and refined types). Consumer-defined carriers and transparent wrappers over
  foreign types (`VS-CORE-04`) carry an explicit **conditional persistence
  contract**: callers MUST NOT wrap interior-mutability types (such as `Cell`
  or `RefCell`) or implement lawless `Clone` if they rely on post-construction
  invariant persistence.

#### VS-CORE-03: Zero-Cost Transparent Layout

The unconditional refined carrier MUST have identical memory layout,
alignment, and niche optimisations to its raw inner type `T`. Rule identity
markers MUST be zero-sized and MUST NOT impose drop-check or auto-trait
obligations on the carrier. Accessing the inner value MUST incur zero runtime
re-validation, bookkeeping, or indirection, and `const` read access MUST be
preserved. The borrowed contextual carrier (`VS-API-05`) MUST likewise be
zero-sized over its environment reference; only the owned contextual carrier
MAY store the environment value explicitly.

#### VS-CORE-04: Non-`'static` Carrier Generality

The core rule abstraction, refined carrier, proof-preserving transformations
(`try_map`), and string/collection rules (including uniqueness and ordering
rules over borrowed elements) MUST NOT require `T: 'static` unless a specific
downstream integration (such as owned deserialization, schema storage, or
property generation) inherently requires it. Borrowed carriers such as
`Refined<&str, R>` and `Refined<Vec<&str>, R>` MUST be first-class. For
third-party foreign carrier types that the core crate cannot directly cover
with local persistence traits, the library MUST provide a zero-cost
transparent opt-in wrapper so consumers can still refine foreign carriers and
collections of foreign elements cleanly.

#### VS-CORE-05: Per-Rule Structured Typed Errors

Every rule MUST declare a structured associated error type distinguishing each
specific failure mode (bounds violation, bad character offset, bad element
index, bad key, non-finite float, etc.) with enough data for callers to branch
or format actionable diagnostics. Stringified single-variant errors are NOT
RECOMMENDED for library-supplied rules. Named domain types MUST expose their
domain error type in the same module so callers never need to name the inner
rule type.

#### VS-CORE-06: Bidirectional Codecs and Deserialization Gating

Every deserialization path exposed by `vs` MUST enforce the exact admissible
set of `try_new`; no wire input MAY construct a refined value without obeying
the rule. Serialization MUST emit the canonical inner value directly so
refined values are wire-transparent.

For every format capable of representing the rule's carried set, under the
carrier's defined round-trip equivalence (structural `==` for `Eq` carriers,
and IEEE-754 total bit/class equivalence for float rules admitting `NaN` such
as `NotInfinite`):

1. **Round-trip law**: for every refined value `x`, `decode(encode(x))` MUST
   succeed and yield a value equivalent to `x`.
2. **Ingress canonicalisation stability**: for every admissible raw input `r`,
   `decode(encode(decode(r)))` MUST agree with `decode(r)`.

Where an external wire format cannot represent part of a rule's carried set
(for example, JSON cannot represent `NaN` or `±inf`), documentation MUST state
the representable subset, identify the stricter rule (`Finite`) that
round-trips unconditionally, and note any codec configuration required for
exact numeric recovery (such as `serde_json`'s `float_roundtrip` feature for
exact `f64` recovery).

#### VS-CORE-07: Bounded Inputs and Carried-Form Enforcement

Inputs crossing a bounded rule MUST be rejected with a typed error when they
exceed declared bounds; the library MUST NOT silently truncate domain values
to fit a bound. Bounds MUST apply recursively to collections and maps (both
container cardinality and element/entry rules).

When a rule canonicalises in a way that can expand representation size (such
as URL percent-encoding or punycode), declared size bounds MUST be enforced on
the **canonical carried form** on every construction path, not merely on raw
ingress, so carried values always satisfy the round-trip law (`VS-CORE-06`). A
separate pre-parse cap on raw ingress MAY additionally guard against resource
exhaustion (`VS-TCB-02`).

### 5.2. Verus-First Formal Verification

#### VS-VERUS-01: Single-Source-of-Truth Dual Compilation

The exact same executable Rust codebase MUST compile cleanly under ordinary
`cargo` (with zero runtime verification overhead) AND verify under Verus on
the pinned stable Rust toolchain without nightly compiler features. The
library MUST NOT maintain separate unlinked "model" or "shadow" copies of
executable rule logic for proof purposes. Verification tooling MUST isolate
verification artifacts from ordinary build outputs and MUST fail if zero
project-owned bodies are verified.

#### VS-VERUS-02: Machine-Checked Algebraic Rule Laws

Every rule in the verified fragment MUST carry a formal Verus specification
defining its well-formedness, admissibility predicate, canonicalisation
function over abstract views, exact carried set, and deterministic rejection
outcome.

Algebraic properties that were previously unchecked human marker traits MUST
be discharged as machine-checked proofs in the verified fragment:

- **Pure filter law**: admissible inputs pass unchanged and
  `carried(R) == adm(R)`.
- **Implication law**: every valid implication edge proves the three-part
  subtyping contract (`adm(S) ⊆ adm(W)`, `carried(S) ⊆ carried(W)`, and no
  observable divergence from skipping `W`'s narrowing) under an explicit
  edge-validity precondition.
- **Transformer stability and preservation**: stability under trimming, ASCII
  case folding, and element mapping, plus preservation of canonical output
  under inner rules, are proved rather than assumed.
- **Whitespace rejection**: predicates claiming to reject trim whitespace
  prove that every Unicode whitespace scalar is rejected.
- **Closed-set bijection**: wire strings and enum variants are proved to form
  a non-empty total bijection linked pointwise to the executable lookup table.
- **Error mapping soundness**: partial error mappers prove every reachable
  source error maps deterministically and no excluded branch is reachable.
- **Schema exactness**: verified structural schema providers prove that their
  schema denotation equals `carried(R)`.

#### VS-VERUS-03: Maximally Tight Generated Domain Invariants

Generated named domain types and constructors MUST deliver four tightness
guarantees to Verus callers:

1. **Exact carried-set invariant**: the generated type invariant MUST
   characterize the exact carried set `carried(R)` — including fixed-point
   canonicality for canonicalisers — never a weakened over-approximation.
2. **Biconditional deterministic constructor contracts**: `try_new` MUST prove
   zero slack on both outcomes: `Ok(v)` holds if and only if the input is
   admissible and `v` equals its exact canonical output; each `Err(variant)`
   holds if and only if its exact failure condition triggered according to the
   rule's deterministic short-circuit order, including exact offending offsets
   or indices where carried.
3. **Derived secondary facts and subtyping ergonomics**: generated
   specifications MUST expose tight derived facts (such as byte-length
   equality with character length for ASCII strings), emit coherent executable
   and specification predicates from a single product-record declaration, and
   support zero-check subtyping bridges between domain types within the
   supported implication fragment without bypassing ordinary Rust sealing.
4. **Solver-friendly specifications**: for declarations written in the
   supported structured rule grammar, macros MUST emit flat, directly usable
   Verus specifications without deep nested generic trait unfolding; for
   opaque aliases or user-defined custom rules, macros MUST emit sound
   projected specifications with explicit reveal/helper lemmas.

#### VS-VERUS-04: Strict Proof Hygiene for Verified Code

Across all verified library code and macro-generated domain code outside the
explicitly audited TCB (`VS-TCB-01`), the implementation MUST enforce:

- zero `admit()`, zero `assume()`, zero unverified `axiom` declarations, and
  zero `assume_specification` or `external*` bypasses;
- zero `unsafe` code anywhere in the workspace;
- zero reachable panics and zero unproved `unreachable!()` invocations;
- zero unchecked narrowing integer casts;
- zero unchecked algebraic marker traits;
- zero carrier construction outside verified blocks.

Hygiene enforcement MUST audit syntax structurally (not merely substring
matching) and MUST cover all claimed verified features and representative
consumer macro expansions.

#### VS-VERUS-05: Proof-Verified Dead-Arm Elimination

Domain error mapping in declarative refinement declarations MUST eliminate the
silent-panic footgun of hand-asserted unreachable arms for verified builds.
When a consumer runs Verus verification, every arm declared unreachable MUST
be proved genuinely dead code from the rule's exact error specification (or
avoided via minimal error types). Catch-all wildcards (`_`) in explicit
residual lists MUST remain rejected at compile time in both ordinary and
verified builds, and partial mappers MUST NOT expose a public ordinary-Rust
entry point that lets callers pass forged source errors into an unreachable
branch. Documentation MUST explicitly state that static panic absence for
residual arms is discharged by Verus verification of the consumer crate.

### 5.3. Self-Hosted Stratified Invariants

#### VS-SELF-01: Self-Hosted Internal Bounds and Character Sets

Internal length bounds (`lo <= hi`), character ranges (`lo <= hi`), and
character sets MUST be built using `vs`'s own verified carriers so invalid or
non-canonical states cannot exist. Character sets MUST enforce non-empty,
sorted, strictly separated canonical ranges across the Unicode scalar universe
(correctly merging across the surrogate gap `U+D7FF`/`U+E000`), with proved
exact, confluent set operations and panic-free complement sampling.

#### VS-SELF-02: Self-Hosted Regime-Typed Canonical Schema

Internal schema representations MUST enforce structural validity (`I_repr = ∅`)
for scalar intervals (making cross-regime float/integer mixing and inverted
endpoints unrepresentable via sealed regime-typed payloads), canonical branch
lists for unions and intersections (cardinality `>= 2`, strictly sorted,
distinct, flat with respect to branch kind), and non-empty distinct enumerated
label sets. Algebraic schema operations MUST be total and panic-free,
representing empty intersections explicitly rather than panicking.

#### VS-SELF-03: Self-Hosted Constructive Maps, Diagnostics, and Profiles

`TotalMap` MUST enforce exact key-set cardinality and total lookup backed by
the verified `ClosedSet` bijection rather than linear search, with panic-free
infallible lookup proved for Verus-verified closed sets (including
macro-generated enums) alongside a checked fallible lookup for unverified
hand-written closed sets. `ClosedSetError` MUST carry its bounded
offending-input snippet in a verified length-bounded string carrier rather
than an unconstrained string guarded only by comments. Property-test sizing
profiles (`SizeProfile`) and non-empty collection accessors (`first`, `last`,
`split_first`) MUST derive their totality from verified invariants rather than
unchecked indexing.

#### VS-SELF-04: Acyclic Stratification of Core and Self-Hosted Code

Self-hosting MUST maintain a strictly acyclic module-dependency graph from
verified foundations through primitives, self-hosted algebra, macro codegen,
and external boundary adapters. No lower module layer MAY import a higher
module layer. Where macros emit optional feature-gated glue referencing
higher-layer traits, the architecture MUST clearly separate static crate/
module dependencies from macro-expansion target dependencies.

### 5.4. Library-Supplied Primitives

#### VS-PRIM-01: Numeric Primitives and Finite Indices

The library MUST supply numeric bound rules over signed and unsigned integer
carriers (`Within`, `AtLeast`, `AtMost`, `GreaterThan`, `LessThan`, `EqualTo`,
plus aliases `NotEqualTo`, `NonZero`, `Positive`, `Negative`) with
compile-time rejection of empty ranges and carrier-width violations (such as
bounds outside `u8`'s representable range or impossible strict bounds) plus
`const`-capable construction where applicable.

The library MUST also supply `usize`-native finite indices (`IndexBelow<N>`,
rejecting `N == 0` at compile time) with proof-preserving `checked_add` and
`checked_sub` and direct Fin-like indexing (`get_from` and `get_mut_from`) on
fixed-size arrays `[T; N]` whose bounds safety is proved statically by Verus
with zero panics.

#### VS-PRIM-02: Floating-Point and Fixed-Point Decimal Primitives

The library MUST supply floating-point rules (`NotNan`, `NotInfinite`,
`Finite`, and rational-encoded closed range rules) over `f32`/`f64`, rejecting
non-positive denominators or inverted ranges at compile time.

Behind an optional feature, the library MUST supply fixed-point decimal rules
(`DecimalPositive`, `DecimalScale`, `DecimalPrecision`, `DecimalInRange`) with
compile-time bound validation.

#### VS-PRIM-03: String Grammar and Canonicalising Transformers

The library MUST supply carrier-generic string validation rules (`LenChars`,
`LenBytes`, `NonEmpty`, `EachChar`, `FirstChar`) supporting owned and borrowed
string carriers, a composable `CharPredicate` suite (ASCII classes, identifier
classes, non-control, character combinators, dep-free printable line/multiline
classes, plus optional hex and full Unicode printable classes), fixed-length
hex rules, bounded text aliases (`BoundedLine`, `BoundedText`), and explicit
canonicalising transformers (`Trim`, `AsciiLowercase`, `AsciiUppercase`).

Transformers MUST normalize before delegating to their inner rule, MUST
preserve whole-pipeline idempotence (`VS-CORE-01`), and MUST require proved
stability laws (`VS-VERUS-02`) whenever derived strategies or algebraic
rewrites rely on invariance.

#### VS-PRIM-04: Collection and Map Primitives

The library MUST supply rules over `Vec<T>` (`LenItems`, `AllItems`,
`UniqueByKey`, `Distinct`, `Sorted`, `NoneOf`, `AnyOf`) together with
proof-preserving operations (`map_items` for length-preserving rules, in-place
`&mut self` `try_push` and all-or-nothing `try_extend` returning the full
rejected payload on capacity overflow while preserving the original receiver
and separating allocation failure from domain-bound overflow, and total
`first`/`last`/`split_first` when `MIN >= 1`).

The library MUST supply rules over `BTreeMap<K, V>` (`LenEntries`, `AllKeys`
restricted to pure filters to prevent key-collision data loss, and
`AllValues` permitting value canonicalisation).

Documentation MUST clearly contrast `AllItems<R>` (flat `Vec<T>` storage where
iteration yields `&T`) against `Vec<Refined<T, R>>` (which preserves
per-element proofs across iteration and extraction).

#### VS-PRIM-05: Temporal, Network, Path, URL, and Pattern Primitives

The library MUST supply:

- `Duration` range rules (`DurationAtLeast`, `DurationAtMost`,
  `DurationInRange`) over `core::time::Duration` without external
  dependencies;
- network address rules (`NonLoopback`, `NonUnspecified`, `NonMulticast`,
  `HostPort`) over `core::net::{IpAddr, SocketAddr}` without external
  dependencies;
- portable forward-slash sandbox-relative path validation (`RelativePath`,
  checking empty input, then embedded backslashes and control characters
  including NUL with exact byte offsets, then absolute/drive/UNC roots, then
  left-to-right `/` segments rejecting `..` traversal and empty segments while
  preserving `.` acceptance);
- behind optional features: calendar `Date*` and UTC `DateTime*` range rules
  (preserving full sub-second instant ordering including leap seconds against
  whole-second bounds), parsed `HttpUrl` carrier with fixed request-URL policy
  and carried-form length cap, and whole-string regular-expression `Pattern`
  matching with compile-time pattern validation on stable Rust.

#### VS-PRIM-06: Constructive Closed Sets and Total Maps

The library MUST supply constructive closed-set parsing driven by a single
declared injective wire-string-to-variant table, providing lossless
parse/format, bounded diagnostic errors, table verification helpers for
hand-written impls, wire codecs, and admissible/reject property generators.

The library MUST supply `TotalMap<K, V>` for total functions from a closed key
set to `V`: construction MUST accept exactly one entry per member and reject
missing or duplicate keys; infallible lookup and indexing MUST be total and
proved panic-free for verified closed sets (with checked lookup available for
unverified hand-written closed sets); `map`, `zip`, and pointwise `PartialOrd`
MUST preserve totality without revalidation; wire ingress MUST enforce the
same bijection.

Enum-side subset markers over an existing foreign enum remain deferred until a
consumer hits overlapping subsets whose per-subset local enums explode
combinatorially.

### 5.5. Composition, Subtyping, and Declarative Declarations

#### VS-API-01: Homogeneous and Heterogeneous Composition Operators

The library MUST provide binary (`And`, `Or`, `Not`, `Xor`, `MapErr`) and
n-ary tuple (`All`, `Any`, arities 2..=8) composition operators keeping error
surfaces flat where operands share an error type, subject to whole-pipeline
idempotence constraints (`VS-CORE-01`).

The library MUST also provide **heterogeneous-error composition** so rules
with distinct error types or distinct error type parameters — notably
collection cardinality rules composed with element rules, and map entry-count
rules composed with key and value rules — compose cleanly without manual
boilerplate or Rust trait-coherence conflicts.

#### VS-API-02: Implication, Single-Sided Weakening, and Verified Subtyping

The library MUST support zero-cost, proof-preserving upcasting (`weaken`) for
library-proved implication edges without re-running either rule's narrowing
morphism and without permitting unsound upcasts in ordinary non-Verus Rust
builds.

- Library-supplied implication edges MUST cover standard range, length,
  element, and cross-shape numeric narrowings (`GreaterThan<A>` to
  `AtLeast<B>` where `B <= A + 1` and the target bound lies within the
  carrier's representable range) with compile-time side-condition enforcement.
- Conjunctions MUST support **single-sided weakening and projection**
  (`weaken_left`, `weaken_right`, `project_left`, `project_right`) under
  proved minimal preconditions.
- Zero-check `weaken` MUST be restricted to library-proved edges sealed across
  the full `(source, carrier, target)` triple so ordinary non-Verus crates
  cannot forge invalid upcasts. User-defined implications between custom rules
  MUST route through a sound `try_weaken` bridge that re-validates in ordinary
  Rust while Verus callers can prove it always returns `Ok` from their
  implication proof.
- Domain types generated from macros MUST expose sound cross-module subtyping
  bridges built over proof-carrying refined carriers for library-proved edges
  (and `try_weaken` bridges for custom user rules).

#### VS-API-03: Declarative Domain Type and Record Macros

From a single declaration, macros MUST generate every artifact a named domain
type needs:

- a refinement declaration macro generating the sealed newtype, typed error
  enum with `Display`/`Error` and single-determinant error mapper, `try_new`
  (plus `const` constructor forwarding where supported), `as_inner`,
  `into_inner`, `AsRef<Inner>`, concrete `TryFrom<Inner>`, opt-in `Display`,
  `serde` and `proptest` forwarding, declared implication bridges, and
  tight Verus specifications (`VS-VERUS-03`);
- a product-record macro generating a sealed cross-field carrier over named
  fields, joint exec + Verus spec rule, flat `serde` codec rejecting
  unknown/duplicate/missing fields, and documented filtered `Arbitrary`
  strategy;
- a closed-set declaration macro generating the enum, injective table,
  bijection proof, parse/format, and codec from one declaration list;
- codec helper macros (`deserialize_rule!`, `serialize_flat!`) for
  hand-written rules and newtypes.

Type-level rule composition IS the ordered narrowing pipeline; no secondary
macro step DSL is required. Hand-written `Rule` implementations MUST remain
supported as an explicit escape hatch visibly distinguishable at compile time
from schema-bearing compositions.

#### VS-API-04: Compile-Time Literal Helper Macros

The library MUST provide compile-time validated literal helper macros for
encoded const-generic and pattern rules (`duration!`, `date!`, `float_range!`,
`decimal!`, and `define_pattern!`) so consumers never hand-compute nanosecond
counts, CE day offsets, scaled mantissas, or unvalidated regex strings, while
remaining 100% compatible with pinned stable Rust and Verus. Open-ended range
syntax MUST be offered only for rule families that provide one-sided bound
rules.

#### VS-API-05: Contextual Rules (Deferred Normative Contract)

When an active consumer requires an invariant dependent on a runtime
environment, `vs` MUST provide a contextual rule companion distinguishing:

- a **borrowed** carrier carrying a zero-sized lifetime tie to `&'a Env`
  (honouring `VS-CORE-03`, valid while the relevant environment state cannot
  mutate through shared references); and
- an **owned** carrier storing the environment value as an explicit
  construction-time snapshot.

Contextual rules remain deliberately deferred until a real consumer adoption
triggers them, avoiding speculative API surface.

### 5.6. Schema Reflection and Property Generation

#### VS-SCH-01: Reflectable Canonical Schema with Proved Exactness

Every library-supplied rule with an expressible structural vocabulary MUST
expose a runtime-introspectable canonical `Schema` value unless a rule
family's schema integration is explicitly documented as absent/frozen (for
example, non-expressible network classifiers, opaque WHATWG URL parsing, or
frozen `IndexBelow`).

The schema surface MUST support:

- boundary matrices and executable-vs-schema cross-checks;
- residual-state reporting that visibly distinguishes opaque hand-written
  rules from structured rules;
- human-readable rule descriptions;
- sound structural equality and ordering on canonical forms;
- explicit representation of empty intersections.

In the verified fragment, `SchemaRule` MUST carry a formal proof of
denotational exactness (`⟦schema()⟧ = carried(R)`) over a well-typed value
denotation, eliminating the need for an external Lean export pipeline to
validate schema fusion or rule-to-schema correspondence. Any TCB regex schema
node MUST be explicitly documented as uninterpreted rather than SMT-proved.

#### VS-SCH-02: Property Generation and Future Schema Exports

When property-testing integration is enabled, every refined type whose rule
supports generation MUST expose an `ArbitraryRule` strategy; any strategy
emitting an inadmissible value MUST surface as an immediate test-time defect
rather than silent discard.

- Inhabited primitive rules MUST provide constructive
  admissible-by-construction generators (with optional sizing profiles such as
  `profiled_refined`). Primitive rules whose runtime parameter admits an empty
  set (such as an unsatisfiable regex `\b\B` or an always-false `AnyOf<P>`
  predicate) cannot emit an inhabitant and MUST either omit constructive
  generation or surface failure loudly rather than looping silently.
- Conjunction strategies MUST be statically restricted to pure-filter operands
  so canonicalising operands cannot produce unsound generators; bounded
  cross-filtering is permitted for pure conjunctions and MUST fail loudly on
  empty/uninhabitable intersections.
- Opaque custom rules MUST NOT receive a default rejection-sampling
  `Arbitrary` impl, and manual user impls MUST NOT be blocked.
- Product-record relations are the single documented cross-field exception
  where independent field generation filtered through the joint rule is
  permitted.

Schema-driven property generation (replacing per-rule hand-written generators
once boundary bias proves equal-or-better per family) and external schema
exports (SQL `CHECK` constraints, JSON Schema / `schemars`, `sqlx`,
`quickcheck`) MUST be derivable from `Schema` when consumer demand triggers
them.

### 5.7. Trust Boundary, Security, and Verification Policy

#### VS-TCB-01: Honest, Minimal, Auditable Trusted Computing Base

Every component Verus cannot discharge directly MUST sit behind an explicit,
minimal, audited TCB inventory documented in the project's verification guide:

- minimal language/stdlib specification bridges (such as zero-sized variance
  markers, unwind-safe stdlib wrappers, compile-time const-validation hooks,
  and stdlib types lacking `vstd` contracts);
- external domain parsers and non-SMT-friendly libraries (`url`, `regex`,
  `chrono`, `rust_decimal`, `unicode-general-category`, IEEE-754 float
  arithmetic beyond bit-level classification, `serde`, `proptest`);
- the Rust compiler, Verus verifier, Z3 solver, and `vstd` standard library.

Within any TCB-adjacent rule, every check that *is* SMT-amenable (such as byte
length caps on raw and canonical URL strings, distinct-key streaming state
machines, and integer range comparisons) MUST be verified outside the TCB.
Verification reports MUST never claim proofs for TCB bodies or unverified
feature configurations.

#### VS-TCB-02: Security and Resource-Exhaustion Boundary

`vs` sits at its consumers' security boundary: untrusted bytes enter `try_new`
and `Deserialize`; trusted values flow everywhere else.

- Pathological inputs (huge strings, over-long sequences and maps, duplicate
  keys under duplicate-forbidding rules, malformed syntax) MUST yield typed
  rejections — never panics, hangs, or aborts (subject to Rust's global
  allocator contract, under which an allocator may abort on exhaustion before
  reporting an allocation error); unbounded pre-allocation is avoided for
  cardinality-bounded rules directly and for compositions placing the
  cardinality bound as the leading operand.
- Bounded collection and map deserialization MUST enforce upper bounds while
  streaming from the wire (for cardinality-bounded rules directly and for
  compositions placing the cardinality bound as the leading operand;
  compositions placing an unbounded element rule first are documented as
  non-streaming), preserving exact map duplicate-key semantics (last-wins
  distinct-key count for `LenEntries`, where repeated keys within the
  distinct-key bound succeed while exceeding `MAX` distinct keys rejects;
  hard duplicate rejection for `TotalMap`) while clearly documenting
  transport-level byte and nesting limits that remain the caller's
  responsibility.
- Deserialization MUST NEVER interpret or execute rules supplied dynamically
  from untrusted runtime input.
- Rules MUST NOT silently apply meaning-altering canonicalisation unless the
  caller explicitly includes a canonicalising transformer in the rule pipeline.

#### VS-TEST-01: Offline Testability and Zero Test-Only Production Code

All unit tests, property tests, doctests, compile-fail tests, Verus proofs,
coverage checks, and mutation tests MUST execute completely offline once
pinned dependencies and toolchains are provisioned, without contacting any
external service, network, or live database. Every library-supplied rule MUST
be backed by boundary tests, property tests (or stronger Verus proofs covering
admissibility, idempotence, determinism, and implication soundness),
admit/reject doctests, and compile-fail tests for every compile-time gate.
Production code MUST NOT contain test-only branches, test-only environment
variables, or test-only behavioural switches.

#### VS-GATE-01: Project Quality, Coverage, Lint, and Documentation Policy

As a project-wide engineering policy enforced by local and CI gates:

- Workspace lints MUST forbid `unsafe` code, deny compiler/rustdoc warnings,
  and enforce strict Clippy groups with explicit per-site `#[expect]`
  rationales for any verified exception.
- Automated verification gates MUST run Verus across every feature claiming
  proofs, plus downstream consumer macro fixtures and negative fail-to-verify
  tests.
- Automated coverage gates MUST enforce 100% region, function, line, and
  branch coverage over non-proc-macro library code using a toolchain
  compatible with the package MSRV, complemented by scheduled mutation testing.
- User-facing documentation (`README.md`, `IDEA.md`, `ARCHITECTURE.md`,
  verification inventory, and practitioner skill guides) MUST remain
  synchronized with every shipped rule family and feature.

## 6. Non-Goals

- **VS-NG-01**: `vs` is NOT a runtime symbolic constraint solver or theorem
  prover executing inside consumer binaries (Verus verification runs purely at
  development/CI time).
- **VS-NG-02**: `vs` is NOT a replacement for nominal-only newtypes that
  enforce no invariant (such as `branded`).
- **VS-NG-03**: `vs` is NOT a wrapper around invariants the Rust standard
  library already enforces via constructive smart-constructor types (such as
  `NonZeroU16`, though numeric rules MAY still narrow such carriers further
  where a tighter bound adds genuine state-space reduction).
- **VS-NG-04**: `vs` is NOT an HTTP framework, wire format, ORM, or database
  adapter beyond narrow opt-in boundary codecs and schema exports.
- **VS-NG-05**: `vs` is NOT a general-purpose effect system (contextual rules
  cover one bounded case).
- **VS-NG-06**: `vs` is NOT an unbounded derive macro for arbitrary user trait
  synthesis.
- **VS-NG-07**: `vs` is NOT a standalone benchmarking framework (though
  zero-cost layout remains an enforced requirement under `VS-CORE-03`).

## 7. References

### 7.1. Normative References

[RFC2119] Bradner, S., "Key words for use in RFCs to Indicate Requirement
Levels", BCP 14, RFC 2119, March 1997,
<https://www.rfc-editor.org/rfc/rfc2119.html>.

[RFC8174] Leiba, B., "Ambiguity of Uppercase vs Lowercase in RFC 2119 Key
Words", BCP 14, RFC 8174, May 2017,
<https://www.rfc-editor.org/rfc/rfc8174.html>.

### 7.2. Informative References

[RFC2026] Bradner, S., "The Internet Standards Process -- Revision 3", BCP 9,
RFC 2026, October 1996, <https://www.rfc-editor.org/rfc/rfc2026.html>.

[RFC7322] Flanagan, H. and S. Ginoza, "RFC Style Guide", RFC 7322, September
2014, <https://www.rfc-editor.org/rfc/rfc7322.html>.

[KING2019] King, A., "Parse, don't validate", November 2019,
<https://lexi-lambda.github.io/blog/2019/11/05/parse-don-t-validate/>.

[VERUS] Lattuada, A. et al., "Verus: Verifying Rust Programs using Linear
Ghost Types", OOPSLA 2023, <https://github.com/verus-lang/verus>.

[REFINED] "refined: Rust refinement types",
<https://crates.io/crates/refined>.

[WITNESSED] "witnessed: Type-level witness wrapper for carrying validated
invariants", <https://crates.io/crates/witnessed>.

[BRANDED] "branded: Branded types for Rust",
<https://crates.io/crates/branded>.

[EFFECT-SCHEMA] "Effect Schema: a TypeScript schema library with derived codecs,
property generators, and JSON Schema",
<https://effect.website/docs/schema/introduction/>.

[NUTYPE] "nutype: A proc-macro for creating newtypes with sanitization and
validation", <https://crates.io/crates/nutype>.
