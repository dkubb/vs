# `vs` Architecture Specification

Status of This Memo

This document is an internal project specification written in an RFC-style
Markdown form. It borrows structure and editorial discipline from RFC 7322 and
uses RFC 2026 as process vocabulary for maturity, review, and applicability.

This document is the authoritative technical architecture for **`vs`** (short
for **versus**), specifying **HOW** the workspace, crates, Verus verification
kernel, self-hosted algebra, dual-target macros, and quarantined TCB adapters
realize every requirement in [IDEA.md](IDEA.md). When this document conflicts
with [IDEA.md](IDEA.md), [IDEA.md](IDEA.md) takes precedence.

Abstract

This document specifies the implementation architecture of `vs`, the
Verus-first, self-hosted successor to `whittle`. The workspace comprises a
thin root facade crate (`vs`), a `#![no_std]` + `alloc` verified core crate
(`vs-core`), and a proc-macro crate (`vs-macros`). The module hierarchy is a
strictly acyclic stack above an explicit, minimal `trusted_std` foundation
seam:

- **Foundation TCB (`trusted_std`)**: minimal audited bridges for Rust/stdlib
  items that Verus `0.2026.11.02` + `vstd` (`alloc`) cannot prove directly
  (`RuleMarker<R>`, `vec_try_reserve` + `vec_push_within_capacity`,
  `force_gate<G: Gate>()`, and `Duration` / `IpAddr` / `f64` bit
  projections).
- **Layer 0** (`ARC-L0-*`): ~1,900 non-witness LOC verified microkernel
  (`Refined<T, R>`, local `Model` / `StableModel` traits, `Opaque<T>`,
  `SpecRule<T>`, `Rule<T>`, `Check<T>` / `Filter<P>`, `VerifiedClone`,
  `Rejected<T, R>`, and machine-checked algebraic law traits).
- **Layer 1** (`ARC-L1-*`): verified primitives, transformers, whole-pipeline
  idempotence-checked composition, coherence-safe error lifts, single-sided
  conjunction weakening, core `ClosedSet` bijection contracts, bit-level
  `NonNanCanonicalF64`, pure verified state machines/range engines, and core
  declarative `record!` (`macros_core`).
- **Layer 2** (`ARC-L2-*`): self-hosted "vs-on-vs" algebra (`LenBound`,
  `CharRange`, surrogate-aware `CharSet`, sealed regime-typed `Schema` with
  explicit `Schema::Empty` and proved `SchemaRule`, `TotalMap`,
  `ClosedSetError`, `SizeProfile`).
- **Layer 3** (`ARC-L3-*`): dual-target macro codegen (`refinement!`,
  `record!`, `closed_set!`, `deserialize_rule!`, `serialize_flat!`, and
  `vs-macros` compile-time literal helpers).
- **Layer 4** (`ARC-L4-*`): explicitly quarantined external ecosystem boundary
  (TCB) for opt-in crates (`serde`, `proptest`, `url`, `regex`, `chrono`,
  `rust_decimal`, `unicode-general-category`, and IEEE-754 float arithmetic).

Table of Contents

- [Section 1: Introduction and Architecture Identifiers](#1-introduction-and-architecture-identifiers)
- [Section 2: Requirements Language](#2-requirements-language)
- [Section 3: Workspace Rename, Crate Layout, and Dependency Direction](#3-workspace-rename-crate-layout-and-dependency-direction)
- [Section 4: Pinned Toolchain, Dual Compilation, and Verification Gates](#4-pinned-toolchain-dual-compilation-and-verification-gates)
- [Section 5: Stratification and Acyclicity Proof](#5-stratification-and-acyclicity-proof)
- [Section 6: Layer 0 — Verified Microkernel and `trusted_std` Seam](#6-layer-0--verified-microkernel-and-trusted_std-seam)
- [Section 7: Layer 1 — Verified Primitives, Composition, and Pure Engines](#7-layer-1--verified-primitives-composition-and-pure-engines)
- [Section 8: Layer 2 — Self-Hosted Algebra and Verified Schema](#8-layer-2--self-hosted-algebra-and-verified-schema)
- [Section 9: Layer 3 — Dual-Target Macro Codegen](#9-layer-3--dual-target-macro-codegen)
- [Section 10: Layer 4 — Quarantined External Boundary (TCB)](#10-layer-4--quarantined-external-boundary-tcb)
- [Section 11: Testing, Documentation Parity, and Deferred Milestones](#11-testing-documentation-parity-and-deferred-milestones)
- [Section 12: Legacy `whittle` Surface Preservation and Migration](#12-legacy-whittle-surface-preservation-and-migration)
- [Section 13: Traceability Matrix](#13-traceability-matrix)
- [Section 14: References](#14-references)

## 1. Introduction and Architecture Identifiers

This specification translates every normative requirement in
[IDEA.md](IDEA.md) (`VS-*`) into concrete Rust modules, traits, Verus
contracts, macro expansions, build scripts, and verification gates. Each
architectural subsystem carries a unique identifier (`ARC-<AREA>-<NN>`).
Prospective execution tasks in `plan.yaml` (created once this specification is
approved) map directly onto these identifiers.

Requirements defined in [IDEA.md](IDEA.md) are cited by ID rather than
restated.

## 2. Requirements Language

The key words "MUST", "MUST NOT", "REQUIRED", "SHALL", "SHALL NOT", "SHOULD",
"SHOULD NOT", "RECOMMENDED", "NOT RECOMMENDED", "MAY", and "OPTIONAL" in this
document are to be interpreted as described in BCP 14 [RFC2119] [RFC8174] when,
and only when, they appear in all capitals, as shown here.

## 3. Workspace Rename, Crate Layout, and Dependency Direction

### ARC-WS-01: Workspace Rename and Crate Topology

Satisfies: `VS-ID-01`, `VS-ID-02`, `VS-ID-03`, `VS-SELF-04`.

The workspace is renamed from `whittle` to **`vs`** while keeping the host
repository directory unchanged on disk until any external remote rename. The
Cargo workspace declares three packages, each setting `edition = "2024"` and
`rust-version = "1.99.1"` in `Cargo.toml`:

- **`vs`** (root facade package at `Cargo.toml`): re-exports `vs_core::*`
  and forwards Cargo features (`serde`, `proptest`, `hex`, `unicode`,
  `decimal`, `chrono`, `url`, `regex`, `literals`) to `vs-core`.
- **`vs-core`** (`crates/vs-core`): `#![no_std]` with `extern crate alloc`,
  hosting `trusted_std`, Layers 0–2, declarative macros, and orphan-rule-
  required `serde` / `proptest` impls for `Refined<T, R>`. Pulls in `std` ONLY
  when a feature explicitly requires it (`regex`, `proptest`).
- **`vs-macros`** (`crates/vs-macros`): leaf proc-macro crate providing
  compile-time literal helpers (`duration!`, `date!`, `float_range!`,
  `decimal!`, `define_pattern!`), resolving paths through `proc-macro-crate`
  (preferring `::vs`, falling back to `::vs_core`). Default builds of
  `vs-core` do not depend on `vs-macros`; `refinement!` flat-spec unfolding
  uses declarative TT-matching inside `vs-core`.

Repository layout:

```text
<repo-root>/
├── Cargo.toml                  workspace + thin `vs` facade
├── rust-toolchain.toml         pinned stable Rust 1.99.1 (Verus-aligned)
├── justfile                    local verification and CI gate recipes
├── plan.yaml                   dag-chart execution DAG
├── .mado.toml                  Markdown lint configuration
├── .cargo/
│   ├── clippy.toml             disallowed-methods configuration
│   ├── config.toml             cargo aliases (coverage, test-all, ...)
│   ├── deny.toml               license allowlist and registry policy
│   └── mutants.toml            mutation-testing scope
├── scripts/
│   ├── bootstrap-verus         SHA-256-verified Verus installer
│   ├── check-coverage          fail-closed 4-axis branch coverage gate
│   ├── verify                  isolated target/verus runner + AST audit
│   ├── verus-mutants-oracle    zero-compile Verus mutation-testing oracle
│   ├── support.rs              shared script runner helpers
│   ├── install-hooks.sh        copies tracked hooks into .git/hooks
│   └── hooks/                  pre-commit, pre-push
├── src/lib.rs                  facade re-exporting vs-core + README doctests
├── tests/
│   ├── ...                     integration corpus (feature-gated targets)
│   ├── verus_downstream/       separate consumer fixture crate
│   └── verify_gate.rs          gate + negative-proof tests (just verify-gate)
├── crates/
│   ├── vs-core/
│   │   └── src/
│   │       ├── lib.rs          crate root + `#![no_std]` + feature wiring
│   │       ├── trusted_std.rs  Foundation TCB: minimal Verus/stdlib bridges
│   │       ├── kernel/         Layer 0: traits, laws, carrier, carriers, sealed
│   │       ├── primitive/      Layer 1: numeric (incl. Not, Xor), index,
│   │       │                   string, collection, map, duration, net, path,
│   │       │                   closed_set_core, float_bits, pure_engines
│   │       ├── transform.rs    Layer 1: Trim, AsciiLowercase, AsciiUppercase
│   │       ├── composition.rs  Layer 1: And, Or, All, Any, MapErr, LiftErr,
│   │       │                   AndLift, AllLift
│   │       ├── implies.rs      Layer 1: sealed Implies, weaken_left/right,
│   │       │                   project_left/right
│   │       ├── macros_core.rs  Layer 1: core record! targeting Layer 0 only
│   │       ├── algebra/        Layer 2: len_bound, char_range, char_set,
│   │       │                   schema, schema_rules, total_map,
│   │       │                   closed_set_error, size_profile
│   │       ├── macros/         Layer 3: refinement!, record!, closed_set!,
│   │       │                   deserialize_rule!, serialize_flat!, dispatch
│   │       └── boundary/       Layer 4 (TCB): serde, proptest, testing,
│   │                           float, decimal, date, datetime, url, pattern,
│   │                           unicode
│   └── vs-macros/
│       └── src/lib.rs          Layer 3: duration!, date!, float_range!,
│                               decimal!, define_pattern!
└── docs/
    ├── IDEA.md                 authoritative WHY/WHAT specification
    ├── ARCHITECTURE.md         this document (authoritative HOW)
    ├── verification.md         proved contracts and TCB inventory
    └── PLAN-OPERATIONS.md      review sessions and dag-chart commands
```

Optional Cargo feature matrix (all features OFF by default):

| Feature    | Dependency                          | Layer | Notes              |
| ---------- | ----------------------------------- | ----- | ------------------ |
| `serde`    | `serde` (no default features, alloc)| L4    | codec + streaming  |
| `proptest` | `proptest` (`std` feature)          | L4    | strategies, tests  |
| `decimal`  | `rust_decimal` (no default feats)   | L4    | decimal rules      |
| `chrono`   | `chrono` (no default features)      | L4    | date/datetime      |
| `unicode`  | `unicode-general-category`          | L4    | `PrintableChar`    |
| `regex`    | `regex` + `vs-macros/regex`         | L4    | `Pattern`, std     |
| `hex`      | (none)                              | L1    | hex string rules   |
| `url`      | `url` (no default features)         | L4    | parsed `HttpUrl`   |
| `literals` | `vs-macros`                         | L3    | literal macros     |

Default build dependency posture (`VS-ID-02`, `VS-VERUS-01`): `vs-core` has
zero non-Verus runtime or ecosystem dependencies by default. Its sole
unconditional dependency is pinned `vstd` (`default-features = false`,
`features = ["alloc"]`), which pulls in Verus proc-macro crates at build time
(`verus_builtin_macros`, `verus_syn`, `syn`, `quote`) and erases to zero
runtime code under ordinary `cargo` while providing single-source-of-truth
verification under `cargo verus verify`.

## 4. Pinned Toolchain, Dual Compilation, and Verification Gates

### ARC-TC-01: Verus Toolchain, Dual Compilation, and Verification Gates

Satisfies: `VS-ID-02`, `VS-VERUS-01`, `VS-VERUS-04`, `VS-TCB-01`,
`VS-TEST-01`, `VS-GATE-01`.

The verification toolchain matches the host environment's pinned Verus stack:

- **Rust**: `channel = "1.99.1"`, edition 2024, `rust-version = "1.99.1"` in
  `rust-toolchain.toml` (`profile = "minimal"`, components `rustfmt`,
  `clippy`). Zero nightly compiler features are used anywhere in the
  workspace (including `regex`).
- **Verus**: release `0.2026.11.02.8bf68ee` installed under `.tools/` by
  `scripts/bootstrap-verus` with SHA-256 archive verification.
- **`vstd`**: pinned exact version `=0.0.0-2026-11-01-0251` with
  `default-features = false` and `features = ["alloc"]`.
- **`verusfmt`**: pinned exact version `0.7.4` installed under `.tools/bin/`.
- **Crate opt-in**: `vs-core/Cargo.toml` and `tests/verus_downstream/`
  declare `[package.metadata.verus] verify = true`. The `vs` facade re-exports
  `vs-core` and has no separate bodies of its own unless explicitly verified.

Dual-compilation and gate mechanics:

- Verified modules wrap specifications, proofs, and executable code inside
  `verus! { ... }`. Under ordinary `cargo`, `verus_builtin_macros` erases all
  ghost/spec/proof syntax with zero runtime overhead. Under `scripts/verify`,
  Verus sets `cfg(verus_only)` and `cfg(verus_keep_ghost)` and discharges
  proof obligations through Z3.
- `scripts/verify` enforces:
  - `[package.metadata.verus] verify = true` on `vs-core` and the downstream
    consumer fixture crate;
  - **13** isolated per-job `CARGO_TARGET_DIR` directories under
    `<repo>/target/verus/` (`profile-<label>` for each of the 10 `vs-core`
    profiles, `arch-blocks`, `downstream-default`, and
    `downstream-all-features`), with `cargo clean` of the verified project
    package before each run;
  - `cargo verus verify --locked --offline` across **all 13** verification
    jobs:
    - 10 `vs-core` feature profiles: default (`#![no_std]` + `alloc`, Layers
      0–2 + pure engines), `--features hex`, `--features serde`,
      `--features proptest`, `--features url`, `--features chrono`,
      `--features decimal`, `--features unicode`,
      `--features regex,literals`, and `--all-features`;
    - `arch-blocks`: the **7/7** active verbatim `docs/ARCHITECTURE.md` Verus
      blocks (hygiene-audited before verification); and
    - 2 standalone `tests/verus_downstream` consumer fixture profiles
      (`default` and `--all-features`, depending on `vs` and pinned `vstd`,
      exercising `refinement!`, `record!`, `closed_set!`, cross-module
      `weaken`, and negative fail-to-verify fixtures via
      `tests/verify_gate.rs` / `just verify-gate`);
  - per-profile verified-body floors: the parser inspects the final
    crate-specific `verification results:: N verified, 0 errors` line for each
    verified job and enforces non-trivial per-profile minimum body floors
    (not merely `N > 0`), so dependency counts from `vstd` or accidental
    silent verification drops can never mask an unverified crate;
  - **AST-based proof hygiene audit** (implemented via `verus_syn` in
    `scripts/verify`, not naive text grep) scanning **all** modules across
    `crates/`, `src/`, `tests/verus_downstream/src`, and extracted
    `docs/ARCHITECTURE.md` blocks — **including TCB modules**
    (`trusted_std.rs` and `boundary/*.rs`, never skipping TCB) — and
    recursively auditing `macro_rules!` bodies and non-`verus!` macro
    arguments, rejecting:
    - `admit`, `assume`, `axiom`, `assume_specification`, `assume_new`,
      `exec_allows_no_decreases_clause`, `assume_termination`,
      `assume_unsupported_attributes`, `no_unwind`, and `unsafe` everywhere
      (including inside TCB modules);
    - any construction of `Refined { ... }` or `impl` accessing `Refined.inner`
      outside `verus! { ... }`, and any `Refined::from_proven` call/path in
      `boundary/`;
    - any `uninterp`, `external`, `external_body`, `external_fn_specification`,
      `external_type_specification`, `external_trait_specification`, or
      `Gate::VALID` site outside the exact 1:1 `TCB_MANIFEST` +
      `docs/verification.md` ledger (`trusted_std.rs`, `boundary/`, and
      audited `Gate::VALID` `#[verifier::external_body]`
      `const VALID: () = assert!(...);` sites paired with a `gate_wf()` spec
      and tested by full `cargo build` compile-fail fixtures so
      post-monomorphisation `E0080` errors are verified).

Lint, formatting, coverage, and mutation posture (`VS-GATE-01`):

- Workspace Rust lints set `unsafe_code = "forbid"`, `warnings = "deny"`,
  `missing_docs = "deny"`, `rustdoc::all = "deny"`, and `unexpected_cfgs` at
  `deny` (`verus_only`, `verus_keep_ghost`, `coverage`, `coverage_nightly`).
- Clippy denies `all`, `pedantic`, `nursery`, `cargo`, and `restriction` with
  a minimal allow-back list; `as_conversions`, `indexing_slicing`,
  `arithmetic_side_effects`, and `unreachable` have no blanket allow in Layers
  0–3 (per-site `#[expect(..., reason = "...")]` is permitted only where Verus
  discharges the safety obligation or inside Layer 4 TCB).
- `.tools/bin/verusfmt --check` checks `verus!` blocks alongside
  `cargo fmt --all --check`.
- Coverage (`just coverage`, `scripts/hooks/pre-push`, and `ci.yml`): invokes
  `scripts/check-coverage`, running `cargo +nightly-2026-09-03 llvm-cov` with
  `nextest --workspace --all-features --branch` (a nightly at
  `1.100.0-nightly >= 1.99.1`, compatible with `rust-version = "1.99.1"`), and
  mechanically enforcing **100.00% across all 4 axes** (`0` missed regions,
  functions, lines, and **branches** — fail-closed on the `TOTAL` summary row,
  since `cargo-llvm-cov 0.8.7` has no `--fail-uncovered-branches` flag).
  `crates/vs-macros/` is explicitly excluded via `--ignore-filename-regex`
  because proc-macro code executes inside `rustc` during expansion rather than
  inside test binaries; `vs-macros` is gated instead by `just mutants`
  (`133/133` mutants, `0` missed) and its unit/compile-fail test suite.
- Offline provisioning (`VS-TEST-01`): CI and local verification pre-populate
  the Cargo vendor/cache directory and `.tools/` so `just ci` and
  `scripts/verify` run with `--offline`.
- `just ci` runs: `fmt-check`, `verusfmt-check`, `lint`, `verify`, `test`,
  `test-default-build`, `doc-build`, `docs`. `just mutants` runs weekly
  mutation testing via `.cargo/mutants.toml`.

## 5. Stratification and Acyclicity Proof

### ARC-STRAT-01: Acyclic Module Stratification and Expansion Boundaries

Satisfies: `VS-SELF-04`.

Static module dependencies inside `vs-core` and across the workspace form a
strictly acyclic DAG:

```text
Foundation TCB: trusted_std (minimal Verus/stdlib bridges)
   │
   ▼
Layer 0: kernel/{traits, laws, carrier}
   │
   ▼
Layer 1: primitive/{numeric, index, string, collection, map,
         duration, net, path, closed_set_core, float_bits,
         pure_engines} + transform + composition + implies
         + macros_core (record! core targeting Layer 0 only)
   │
   ▼
Layer 2: algebra/{len_bound, char_range, char_set, schema,
         closed_set_error, total_map, size_profile}
   │
   ▼
Layer 3: macros (refinement!, record!, closed_set!,
         deserialize_rule!, serialize_flat!)
         + vs-macros (leaf crate: compile-time literal proc-macros)
   │
   ▼
Layer 4 (External TCB): boundary/{serde, proptest, float,
         decimal, date, datetime, url, pattern, unicode}
   │
   ▼
Verification & Test Surface: testing.rs + tests/ + verus_downstream
```

Static module dependencies vs macro-expansion targets:

- **Static module graph**: strictly top-down (`trusted_std` -> L0 -> L1 -> L2
  -> L3 -> L4). No lower module imports a higher module:
  - `float_bits` (`NonNanCanonicalF64` via `f64::to_bits` `u64` masks) lives
    in Layer 1, so Layer 2 `Schema` has zero dependency on Layer 4
    `boundary/float.rs`.
  - `macros_core` (`record!` core form) lives in Layer 1 and expands solely to
    Layer 0 (`Refined`, `SpecRule`, `Rule`, `PureFilter`), so Layer 2
    (`LenBound`, `CharRange`) invokes it with zero cycles.
  - Schema-specific internal rules (`BranchList`, `StrictlySeparatedRanges`)
    live inside Layer 2 (`algebra/schema.rs`, `algebra/char_set.rs`) right
    beside the types they govern.
  - Pure verification state machines and integer range engines
    (`StreamingSeqBound`, `StreamingMapBound`, URL byte-length guard,
    Date/DateTime tick bounds, Decimal integer range logic) live in
    unconditional Layer 1 `primitive/pure_engines.rs` so they verify under
    default features as well as feature-enabled builds.
- **Macro-expansion output targets**: macros in Layer 3 (`macros.rs` and
  `vs-macros`) are syntax transformers whose *expanded output at a consumer
  call site* MAY name Layer 4 traits (`DeserializeRule`, `ArbitraryRule`,
  `DateInRange`, `InClosedRange`, `DecimalInRange`, `Pattern`). Feature-gated
  codec and property impls emitted by `refinement!`, `record!`, and
  `closed_set!` MUST dispatch through `#[doc(hidden)]` helper macros selected
  inside `vs-core` (`__vs_emit_serde!`, `__vs_emit_proptest!`) rather than
  emitting `#[cfg(feature = "...")]` at the consumer call site (which would
  inspect the consumer's own Cargo features instead of `vs`'s). Because macro
  definitions do not import Layer 4 modules at compile time, the static
  crate/module dependency graph remains strictly acyclic.

## 6. Layer 0 — Verified Microkernel and `trusted_std` Seam

### ARC-L0-01: Foundation TCB (`trusted_std`) and the `Refined<T, R>` Carrier

Satisfies: `VS-CORE-02`, `VS-CORE-03`, `VS-CORE-04`, `VS-VERUS-01`,
`VS-VERUS-04`, `VS-TCB-01`, `VS-API-03`.

The foundation TCB (`trusted_std.rs`) holds the smallest possible audited set
of Verus/stdlib bridges (enumerated in `docs/verification.md`):

- `RuleMarker<R>`: 3-line `#[verifier::external_body]`
  `#[verifier::reject_recursive_types(R)]` `#[repr(transparent)]` wrapper
  around `PhantomData<fn() -> R>`. Preserves zero-size, `#[repr(transparent)]`,
  niche optimizations, zero drop-check, and unconditional `Send`/`Sync`/
  `Unpin` (`VS-CORE-03`) while working around Verus `0.2026.11.02` lacking
  function-pointer type support in datatypes.
- `spec_capacity<T>(v: &Vec<T>) -> nat`,
  `vec_try_reserve<T>(&mut Vec<T>, usize) -> Result<(), TryReserveError>`, and
  `vec_push_within_capacity<T>(&mut Vec<T>, T)`: minimal
  `#[verifier::external_body]` `no_unwind` bridges in `trusted_std` (because
  pinned `vstd` lacks a `Vec::capacity` spec):
  - `spec_capacity` is an `uninterp spec fn` audited in `docs/verification.md`.
  - `vec_try_reserve` ensures `final(v)@ == old(v)@` on BOTH `Ok` and `Err`,
    and `Ok(()) ==> spec_capacity(final(v)) >= old(v)@.len() + additional`.
  - `vec_push_within_capacity` requires
    `spec_capacity(old(v)) >= old(v)@.len() + 1`, ensures
    `final(v)@ == old(v)@.push(item)` and
    `spec_capacity(final(v)) >= spec_capacity(old(v))`, and is genuinely
    `no_unwind` because spare capacity is already proved.
- Sealed `Gate` and `force_gate<G: Gate>()`: compile-time validation bridge
  restricted exclusively to sealed library-owned gates (`sealed::GateSealed`)
  so no downstream crate can forge a gate with `VALID = ()` and
  `gate_wf() = false` to prove `false`:

```rust
verus! {

pub trait Gate: sealed::GateSealed {
    const VALID: ();
    spec fn gate_wf() -> bool;
}

#[verifier::external_body]
pub(crate) const fn force_gate<G: Gate>()
    ensures G::gate_wf(),
{
    const { G::VALID }
}

} // verus!
```

  Each audited library `Gate` impl carries `#[verifier::external_body]`
  `const VALID: () = assert!(...);` paired with a matching `gate_wf()` spec
  (enumerated in `docs/verification.md` and exercised by full `cargo build`
  compile-fail tests plus a downstream negative fixture verifying that external
  crates cannot implement `Gate`).

- Minimal representation bridges for `core::time::Duration` (`as_secs`,
  `subsec_nanos`, `new`), `core::net::{IpAddr, SocketAddr}` (octet/port
  projections plus `external_type_specification` where `vstd` omits them),
  `f64::to_bits` / `from_bits`, `box_str_clone` (`Box<str>` clone preserving
  `out@ == value@`), and `btree_map_pop_first<K: Ord, V>` (1-line
  `#[verifier::external_body]` wrapping stable `BTreeMap::pop_first`, guarded
  by `vstd::laws_cmp::obeys_cmp::<K>()`, because pinned `vstd` omits
  `BTreeMap::into_iter`/`pop_first` specs and its `CursorMut` specs require
  unstable `btree_cursors`). All range, predicate, and traversal proofs above
  those bridges are verified in Layer 1.

Local projection, persistence, and foreign-type wrapper (`Model`,
`StableModel`, `Opaque<T>`):

Because `vstd::View` is a foreign trait lacking impls for `f32`, `f64`,
`Duration`, `IpAddr`, `SocketAddr`, `NonZeroUsize`, `Url`, `NaiveDate`,
`DateTime`, and `Decimal` — and gives `Vec<String>` a shallow `Seq<String>`
view — Layer 0 defines `vs-core`-owned `Model`, `StableModel`, and
`Opaque<T>`:

```rust
verus! {

/// Logical specification model of a value. Local to `vs-core`, with deep
/// elementwise modeling for containers (`Vec<T: Model>` -> `Seq<T::M>`).
/// All integer carriers (including `usize`) model uniformly as `int`.
pub trait Model {
    type M;
    spec fn model(&self) -> Self::M;
}

/// Persistence marker for carriers whose logical model cannot change through
/// `&self`. Implemented in `vs-core` for immutable built-in carriers (integers,
/// floats, strings, `Duration`, `IpAddr`, `SocketAddr`, `Vec<T: StableModel>`,
/// `BTreeMap<K: StableModel, V: StableModel>`, `Option<T: StableModel>`,
/// tuples, `Refined<T, R>`, and `Opaque<T>`), and emitted by `refinement!`,
/// `record!`, and `closed_set!` so consumer domain types compose inside
/// `Vec<DomainType>` and multi-field records. Unsealed so consumer structs
/// may implement it under the documented no-interior-mutability contract
/// (`VS-CORE-02`, audited in `docs/verification.md`).
pub trait StableModel: Model {}

/// Zero-cost transparent wrapper enabling consumers to refine third-party
/// foreign types (such as `uuid::Uuid`) or `Vec<Opaque<Uuid>>` without
/// hitting Rust's orphan rule (`VS-CORE-04`).
#[repr(transparent)]
pub struct Opaque<T>(pub T);

impl<T> Model for Opaque<T> {
    type M = T;
    open spec fn model(&self) -> T { self.0 }
}

impl<T: Copy> StableModel for Opaque<T> {}

} // verus!
```

`Opaque<T>` forwards `Serialize` / `Deserialize` transparently when `serde`
is enabled. Because `Clone`, `Eq`, and `Ord` on arbitrary foreign types need
not preserve full structural identity `M = T` (for example, a lawful `Clone`
may clear a cached field, or `Eq` may compare only an ID field), `vs-core`
provides `StableModel` and `VerifiedClone` ONLY when `T: Copy` (where bitwise
`Copy` preserves exact value identity and Rust structurally forbids `Copy` on
owned interior-mutability types such as `UnsafeCell`, `Cell`, `RefCell`,
`Mutex`, and atomics — blocking `Opaque<Cell<i32>>` and `Opaque<Rc<Cell<u8>>>`
at compile time) and does NOT supply blanket `StableModel` or `VerifiedClone`
for non-`Copy` `T`, nor blanket `VerifiedEq` or `VerifiedOrd` impls on
`Opaque<T>`. Consumers needing verified persistence, cloning, `Distinct`, or
`Sorted` over a non-`Copy` foreign type define a local newtype implementing
`Model`, `StableModel`, and the corresponding verified law traits with per-type
evidence. Because shared references are `Copy` and stable Rust has no `Freeze`
trait, consumers must still uphold the documented conditional persistence
contract (`VS-CORE-02`) by not wrapping shared references to interior-mutable
state (such as `&Cell<T>` or `&Atomic*`) inside `Opaque<T>` or implementing a
custom `StableModel` over interior-mutable state.

The Layer 0 carrier (empirically verified against pinned Verus `0.2026.11.02`
and Rust `1.99.1`):

```rust
verus! {

#[verifier::reject_recursive_types(R)]
#[repr(transparent)]
pub struct Refined<T: StableModel, R: SpecRule<T>> {
    inner: T,
    rule: RuleMarker<R>,
}

impl<T: StableModel, R: SpecRule<T>> Model for Refined<T, R> {
    type M = T::M;
    closed spec fn model(&self) -> T::M {
        self.inner.model()
    }
}

impl<T: StableModel, R: SpecRule<T>> StableModel for Refined<T, R> {}

impl<T: StableModel, R: SpecRule<T>> Refined<T, R> {
    pub closed spec fn spec_inner(self) -> T {
        self.inner
    }

    #[verifier::type_invariant]
    closed spec fn wf(self) -> bool {
        R::rule_wf() && R::spec_carried(self.inner.model())
    }

    pub(crate) const fn from_proven(inner: T) -> (out: Self)
        requires
            R::rule_wf(),
            R::spec_carried(inner.model()),
        ensures
            out.model() == inner.model(),
    {
        Self { inner, rule: RuleMarker::new() }
    }

    pub fn try_new(raw: T) -> (res: Result<Self, R::Error>)
        where R: Rule<T>,
        requires R::rule_wf(),
        ensures
            res.is_ok() <==> R::spec_admits(raw.model()),
            match res {
                Ok(v) => v.model() == R::spec_canon(raw.model())
                    && R::spec_carried(v.model()),
                Err(e) => e.model() == R::spec_error(raw.model()),
            },
    {
        match R::refine(raw) {
            Ok(inner) => Ok(Self::from_proven(inner)),
            Err(err) => Err(err),
        }
    }

    /// Const-compatible, proof-carrying borrow of the inner value.
    pub const fn as_inner(&self) -> (ret: &T)
        ensures
            ret.model() == self.model(),
            R::rule_wf(),
            R::spec_carried(ret.model()),
    {
        proof { use_type_invariant(self); }
        &self.inner
    }

    /// Proof-erasing move in ordinary Rust; Verus retains carried invariant.
    pub fn into_inner(self) -> (ret: T)
        ensures
            ret == self.spec_inner(),
            ret.model() == self.model(),
            R::rule_wf(),
            R::spec_carried(ret.model()),
    {
        proof { use_type_invariant(&self); }
        self.inner
    }

    /// Re-establish a rule without `T: 'static`.
    pub fn try_map<U: StableModel, S: Rule<U>, F: FnOnce(T) -> U>(
        self,
        f: F,
    ) -> (res: Result<Refined<U, S>, S::Error>)
        requires
            S::rule_wf(),
            forall|x: T| #[trigger] R::spec_carried(x.model())
                ==> f.requires((x,)),
        ensures
            exists|u: U| f.ensures((self.spec_inner(),), u) && match res {
                Ok(v) => S::spec_admits(u.model())
                    && v.model() == S::spec_canon(u.model())
                    && S::spec_carried(v.model()),
                Err(e) => !S::spec_admits(u.model())
                    && e.model() == S::spec_error(u.model()),
            },
    {
        let inner = self.into_inner();
        let u = f(inner);
        Refined::<U, S>::try_new(u)
    }
}

} // verus!
```

Carrier traits and sealing decisions:

- `from_inner` and `as_inner_mut` from legacy `whittle` are removed. Checked
  in-place mutations (`try_push`, `try_extend`) are implemented inside
  `vs-core` on `Refined` using Verus's `&mut self` type-invariant check,
  fallible `vec_try_reserve`, and `vec_push_within_capacity`.
- `AsRef<T>`: `AsRef<T>` for `Refined<T, R>` (`T: StableModel`,
  `R: SpecRule<T>`) delegates to `self.as_inner()`.
- `TryFrom<T>`: NO blanket `impl<T, R> TryFrom<T> for Refined<T, R>` (which
  violates Rust coherence E0119 against `core`'s blanket `TryFrom<U> for T`
  for `U: Into<T>`). Generic construction uses `Refined::try_new`; concrete
  `impl TryFrom<Inner> for DomainType` is emitted by `refinement!`.
- `Clone`, `Copy`, and persistence (`VS-CORE-02`): `Clone` on `Refined<T, R>`
  requires `T: VerifiedClone` (`verified_clone(&self)` ensuring
  `out.model() == self.model()`, implemented in Layer 1 for standard carriers
  and for `Opaque<T: Copy>`); `Copy` requires `T: Copy + VerifiedClone` to
  match its `Clone` supertrait. Built-in library carriers enforce
  immutability-through-`&self` structurally; consumer `StableModel` impls and
  `Opaque<T>` carry the conditional persistence contract (`VS-CORE-02`).
- Pass-through impls (`Debug`, `Display`, `Hash`, `PartialEq`, `Eq`,
  `PartialOrd`, `Ord`) are implemented manually with bounds on `T` only.

### ARC-L0-02: Model-Based Rule Traits and Machine-Checked Algebraic Laws

Satisfies: `VS-CORE-01`, `VS-CORE-04`, `VS-CORE-05`, `VS-VERUS-02`,
`VS-VERUS-04`, `VS-VERUS-05`.

`SpecRule<T>` carries NO `'static` bound (`VS-CORE-04`), operates over
`T: StableModel` (using deep `T::M` for nested heap carriers such as
`Vec<String>` -> `Seq<Seq<char>>`), and specifies a **deterministic**,
variant-distinguishing error projection `spec_error(raw: T::M)` returning
`<Self::Error as Model>::M` (every library error enum implements an injective
`Model` preserving exact variants and payloads):

```rust
verus! {

pub trait SpecRule<T: StableModel>: Sized {
    type Error: Model;

    spec fn rule_wf() -> bool;
    open spec fn is_pure_filter() -> bool { false }
    spec fn spec_admits(raw: T::M) -> bool;
    spec fn spec_canon(raw: T::M) -> T::M;
    spec fn spec_carried(val: T::M) -> bool;
    spec fn spec_error(raw: T::M) -> <Self::Error as Model>::M;

    proof fn lemma_canon_carried(raw: T::M)
        requires Self::rule_wf(), Self::spec_admits(raw),
        ensures Self::spec_carried(Self::spec_canon(raw));

    proof fn lemma_carried_admits(val: T::M)
        requires Self::rule_wf(), Self::spec_carried(val),
        ensures Self::spec_admits(val);

    proof fn lemma_carried_idempotent(val: T::M)
        requires Self::rule_wf(), Self::spec_carried(val),
        ensures Self::spec_canon(val) == val;
}

pub trait Rule<T: StableModel>: SpecRule<T> {
    fn refine(raw: T) -> (res: Result<T, Self::Error>)
        requires Self::rule_wf(),
        ensures
            res.is_ok() <==> Self::spec_admits(raw.model()),
            match res {
                Ok(out) => out.model() == Self::spec_canon(raw.model())
                    && Self::spec_carried(out.model())
                    && (Self::is_pure_filter() ==> out == raw),
                Err(e) => e.model() == Self::spec_error(raw.model()),
            };

    fn accepts(raw: T) -> (ok: bool)
        requires Self::rule_wf(),
        ensures ok <==> Self::spec_admits(raw.model()),
    {
        Self::refine(raw).is_ok()
    }
}

/// Sealed pure-filter capability: implemented solely inside `vs-core` (for
/// library filters and the `Filter<P>` adapter below). Generic callers invoke
/// `lemma_pure_filter` to obtain `Self::is_pure_filter() == true`, proving
/// `out == raw` directly on the single authoritative `Rule::refine` method.
pub trait PureFilter<T: StableModel>: Rule<T> + sealed::PureSealed<T> {
    proof fn lemma_pure_filter(x: T::M)
        requires Self::rule_wf(),
        ensures
            Self::is_pure_filter(),
            Self::spec_admits(x) ==> Self::spec_canon(x) == x,
            Self::spec_carried(x) <==> Self::spec_admits(x);
}

/// Borrowed-predicate escape hatch for consumer custom filters and `record!`.
/// Because `check` borrows `&T`, `vs-core`'s `Filter<P>` adapter returns
/// `Ok(raw)` verbatim — guaranteeing `PureFilter` purity by construction even
/// in ordinary non-Verus Rust builds while keeping `PureFilter` sealed.
pub trait Check<T: StableModel>: Sized {
    type Error: Model;

    spec fn rule_wf() -> bool;
    spec fn spec_admits(raw: T::M) -> bool;
    spec fn spec_error(raw: T::M) -> <Self::Error as Model>::M;

    fn check(v: &T) -> (res: Result<(), Self::Error>)
        requires Self::rule_wf(),
        ensures
            res.is_ok() <==> Self::spec_admits(v.model()),
            match res {
                Ok(()) => true,
                Err(e) => e.model() == Self::spec_error(v.model()),
            };
}

/// Library-owned adapter turning any `P: Check<T>` into a `Rule<T>` + sealed
/// `PureFilter<T>` + sealed `PipelineCompatible<T, A, Filter<P>>`.
#[verifier::reject_recursive_types(P)]
pub struct Filter<P>(RuleMarker<P>);

/// Sealed across the FULL `(Self, T, W)` triple via `EdgeSealed<T, W>` so
/// downstream crates cannot implement bogus edges for local target rules.
pub trait Implies<T: StableModel, W: SpecRule<T>>:
    SpecRule<T> + sealed::EdgeSealed<T, W>
{
    type EdgeGate: Gate;

    spec fn edge_valid() -> bool;

    proof fn lemma_gate_implies_edge()
        requires <Self::EdgeGate as Gate>::gate_wf(),
        ensures Self::edge_valid();

    proof fn lemma_implies_wf()
        requires Self::rule_wf(), Self::edge_valid(),
        ensures W::rule_wf();

    proof fn lemma_implies_admits(x: T::M)
        requires Self::rule_wf(), Self::edge_valid(), Self::spec_admits(x),
        ensures W::spec_admits(x);

    proof fn lemma_implies_carried(x: T::M)
        requires Self::rule_wf(), Self::edge_valid(), Self::spec_carried(x),
        ensures W::spec_carried(x) && W::spec_canon(x) == x;
}

/// Owns the actual rejection produced by `R::refine`, binding the error
/// payload to the ghost input so callers cannot pass forged errors to a
/// partial `VerifiedErrorMapper`. Constructible solely inside `MapErr`.
pub struct Rejected<T: StableModel, R: SpecRule<T>> {
    err: R::Error,
    raw: Ghost<T::M>,
}

impl<T: StableModel, R: SpecRule<T>> Rejected<T, R> {
    pub closed spec fn spec_raw(self) -> T::M {
        self.raw@
    }

    #[verifier::type_invariant]
    closed spec fn wf(self) -> bool {
        R::rule_wf()
            && !R::spec_admits(self.raw@)
            && self.err.model() == R::spec_error(self.raw@)
    }

    /// Consumes the rejection and returns the error while preserving the
    /// exact link to `self.spec_raw()` so `MapErr` proves exact `spec_error`.
    pub fn into_err(self) -> (err: R::Error)
        ensures
            R::rule_wf(),
            !R::spec_admits(self.spec_raw()),
            err.model() == R::spec_error(self.spec_raw()),
    {
        proof { use_type_invariant(&self); }
        self.err
    }
}

} // verus!
```

Sealing and ordinary-Rust safety (`VS-CORE-02`, `VS-VERUS-05`):

- `Implies<T, W>` is sealed across the full `(Self, T, W)` triple via
  `sealed::EdgeSealed<T, W>` (implemented solely inside `vs-core`). Every
  `weaken` entry point forces `force_gate::<S::EdgeGate>()` at compile time
  in ordinary Rust AND proves `S::edge_valid()` and `W::spec_carried` in
  Verus. Downstream user-defined implications between custom rules use
  `Refined::try_weaken<W>(self) -> Result<Refined<T, W>, W::Error>` (which
  re-runs `W::refine` in ordinary Rust while Verus callers can prove `Ok`
  statically from their user implication lemma).
- `Rejected<T, R>` carries a `#[verifier::type_invariant]` enforcing
  `R::rule_wf()`, `!R::spec_admits(self.raw@)`, and
  `self.err.model() == R::spec_error(self.raw@)` and is constructible ONLY
  inside `MapErr::refine` immediately upon `R::refine` returning `Err(err)`.
  `VerifiedErrorMapper::map_error` takes ONLY `rejected: Rejected<T, R>` — no
  independent error argument exists to forge. When a consumer verifies with
  Verus, Z3 proves every excluded residual arm dead (`proof { assert(false); }`
  before `unreachable!()`); without consumer Verus verification, residual arms
  remain compile-time-exhaustiveness-checked against new upstream variants (no
  `_` catch-all) while static panic absence is discharged only under Verus.
- Stability traits (`StableUnderTrim`, `StableUnderAsciiLowercase`,
  `StableUnderAsciiUppercase`, `StableUnderElementMap`), transformer
  preservation traits (`PreservesTrimmed`, `PreservesAsciiLowercase`,
  `PreservesAsciiUppercase`), pipeline compatibility traits
  (`PipelineCompatible`, `OrCompatible`), and `RejectsTrimWhitespace` carry
  mandatory `proof fn` obligations.

## 7. Layer 1 — Verified Primitives, Composition, and Pure Engines

All Layer 1 modules obey `VS-VERUS-04` (only explicit `trusted_std` bridges
are outside Z3). Every rule forces its compile-time `VALID` gate on every
public construction path.

### ARC-L1-01: Numeric and Finite-Index Primitives

Satisfies: `VS-PRIM-01`, `VS-CORE-01`, `VS-CORE-05`, `VS-VERUS-02`,
`VS-VERUS-04`.

- **Numeric** (`primitive/numeric.rs`): `Within<MIN, MAX>`, `AtLeast<MIN>`,
  `AtMost<MAX>`, `GreaterThan<MIN>`, `LessThan<MAX>`, `EqualTo<N>`, plus
  aliases `NotEqualTo<N>`, `NonZero`, `Positive`, `Negative`.
  - Preserves carrier-specific width checks: `Within<0, 300>` on `u8` and
    `GreaterThan<255>` on `u8` remain compile-time errors via `VALID` AND
    `rule_wf()` checks `MIN <= MAX` and `T::MIN <= bound <= T::MAX` (with
    strict-bound emptiness rejected when `MIN >= T::MAX` or `MAX <= T::MIN`).
  - `Numeric` trait remains implementable for `i8..=i128`, `u8..=u64`,
    `isize`, `usize`, and `core::num::NonZeroUsize` (plus verified `Numeric`
    extension laws for custom fixed-width carriers; `u128` excluded per
    `i128` widening).
  - `const fn` constructors (`try_new_i8`..`try_new_usize`) call
    `Refined::from_proven` directly inside `verus!` and force `VALID`.
- **Finite Indices** (`primitive/index.rs`): `IndexBelow<const N: usize>` over
  `usize` (`VALID` asserts `N > 0`; `rule_wf() == (N > 0)`;
  `spec_admits(v) == (v < N)`).
  - `const fn try_new`, proof-preserving `checked_add` and `checked_sub`.
  - Verified Fin-like indexing (empirically verified against Verus
    `0.2026.11.02`):

```rust
verus! {

impl<const N: usize> Refined<usize, IndexBelow<N>> {
    /// Statically proved panic-free array lookup (`usize::M = int`).
    pub fn get_from<'a, T>(&self, array: &'a [T; N]) -> (item: &'a T)
        ensures *item == array@[self.model() as int],
    {
        let idx = *self.as_inner();
        &array[idx]
    }

    /// Statically proved panic-free mutable array lookup.
    pub fn get_mut_from<'a, T>(&self, array: &'a mut [T; N]) -> (item: &'a mut T)
        ensures
            old(array)@[self.model() as int] == *item,
            final(array)@ == old(array)@.update(self.model() as int, *final(item)),
    {
        let idx = *self.as_inner();
        &mut array[idx]
    }
}

} // verus!
```

  Verus proves bounds safety (zero panics); machine-code bounds-check
  elimination remains an LLVM backend optimization, not a formal claim.

### ARC-L1-02: String Grammar and Canonicalising Transformers

Satisfies: `VS-PRIM-03`, `VS-CORE-01`, `VS-CORE-04`, `VS-VERUS-02`,
`VS-VERUS-03`, `VS-VERUS-04`.

- **String validation** (`primitive/string.rs`): `LenChars<MIN, MAX>`,
  `LenBytes<MIN, MAX>`, `NonEmpty`, `EachChar<P>`, `FirstChar<P>`.
  - Carrier-generic over sealed `StrCarrier` (`String`, `&str`, `Box<str>`,
    `Cow<'_, str>`) with zero `'static` bound (`VS-CORE-04`).
  - `CharPredicate` keeps legacy method name `test(c: char) -> (ok: bool)`
    alongside `spec fn spec_matches(c: char) -> bool` with
    `ensures ok == Self::spec_matches(c)`.
  - ASCII predicates (`Ascii`, `AsciiAlphabetic`, `AsciiAlphanumeric`,
    `AsciiDigit`, `AsciiGraphic`, `AsciiLowercase`, `AsciiUppercase`,
    `IdentChar`, `IdentStart`, `IdentDashChar`, `NonControl`,
    `CharLiteral<CODE>` (with `char_literal!('-')` helper), `CharEither<A, B>`,
    `CharExcept<A, B>`, `HexChar`,
    dep-free `PrintableLine`, `PrintableMultiline`, plus `BoundedLine` and
    `BoundedText` aliases) are implemented via direct `u32` scalar range checks
    verified completely inside Verus (zero `assume_specification` required).
    `PrintableLine` and `PrintableMultiline` move from feature `unicode` into
    unconditional Layer 1 (and remain re-exported when `unicode` is enabled).
  - `RejectsTrimWhitespace: CharPredicate` proves `!Self::spec_matches(c)`
    for all `vstd::std_specs::char::is_white_space(c)`.
  - Pure spec-level broadcast lemma `lemma_ascii_bytes_eq_chars(s: &str)`
    proves that when every char satisfies `c as u32 <= 0x7f`,
    `s.spec_bytes().len() == s@.len()` (connecting runtime `s.len()` via
    `vstd`'s `str::len` postcondition).
- **String transformers** (`transform.rs`): `Trim<R>`, `AsciiLowercase<R>`,
  `AsciiUppercase<R>`.
  - Trim and ASCII case conversion are implemented as verified byte/char loops
    using `vstd::std_specs::char::is_white_space` and ASCII scalar arithmetic
    so `spec_canon` matches executable output without `assume_specification`.
  - Whole-pipeline idempotence (`VS-CORE-01`) and Rust coherence:
    `Trim<R>` requires `R: PreservesTrimmed<T>`, `AsciiLowercase<R>` requires
    `R: PreservesAsciiLowercase<T>`, and `AsciiUppercase<R>` requires
    `R: PreservesAsciiUppercase<T>`. `AsciiLowercase` and `AsciiUppercase`
    operate on owned/copy-on-write string carriers (`String`, `Box<str>`,
    `Cow<str>`, never `&str`, which cannot return newly case-folded text
    without leaking). To avoid blanket-impl overlap (E0119), implementations
    are written per concrete carrier for library pure rules, `Filter<P>` (so
    `Trim<Filter<P>>` composes cleanly), and stacked transformers; stacked
    transformer impls propagate the preservation requirement to their inner
    rule (`PreservesTrimmed<String>` for `AsciiLowercase<R>` requires
    `R: PreservesTrimmed<String>`), preventing an inner rule from
    reintroducing whitespace after case folding.
  - Exact carried-set specs include fixed-point canonicality.

### ARC-L1-03: Collection and Map Primitives

Satisfies: `VS-PRIM-04`, `VS-CORE-04`, `VS-VERUS-02`, `VS-VERUS-04`.

- **Collections** (`primitive/collection.rs`): rules over `Vec<T>` with NO
  `T: 'static` bound (`VS-CORE-04`). `UniqueByKey<K>`, `Distinct`, and
  `Sorted<K>` drop the redundant `T` parameter from the marker struct (and
  `SpecRule` drops `'static`), so `Refined<Vec<&'a str>, Distinct>` and
  `Refined<Vec<&'a str>, Sorted<IdentityKey>>` compile and verify cleanly.
  - `CollectionError<EI = Infallible>` carries `LenOutOfRange { actual }`,
    `BadItem { index, source: EI }`, `DuplicateKey { index }`,
    `Unsorted { index }`, `ForbiddenItem { index }`, `NoneMatched`.
  - Proof-preserving operations on `Refined<Vec<T>, R>`:
    - `map_items` bounded on verified `StableUnderElementMap`;
    - `&mut self` `try_push` and all-or-nothing `try_extend` under
      `LenItems<MIN, MAX>`, returning `Result<(), PushError<T>>` /
      `Result<(), PushError<Vec<T>>>` (`PushError::CapacityFull` carrying the
      full rejected payload vs `PushError::AllocFailed` on allocator-reported
      `try_reserve` failure — subject to Rust's global allocator contract):
      `try_extend` stages the caller iterator into a local `Vec<T>` fallibly
      via `try_reserve` first (protecting `self` if the iterator panics or
      allocation fails), checks `batch.len() <= MAX - self.inner.len()`
      (overflow-free even for zero-sized elements because
      `self.inner.len() <= MAX`), calls `trusted_std::vec_try_reserve`
      (preserving `self` on `Err`), and appends element-by-element via
      `trusted_std::vec_push_within_capacity` (`no_unwind`, maintaining
      `spec_capacity` across iterations);
    - total `first`, `last`, and `split_first` when `MIN >= 1` (or `R` implies
      `LenItems<1, MAX>`) with Verus proving `vec.len() >= 1`.
  - `Distinct`, `Sorted`, and `UniqueByKey` require `VerifiedEq` /
    `VerifiedOrd` (agreeing with an injective element/key `Model`).
  - Documentation explicitly contrasts `AllItems<R>` (flat `Vec<T>`, borrows
    `&T`) with `Vec<Refined<T, R>>` (preserves per-element proofs across
    iteration).
- **Maps** (`primitive/map.rs`): rules over `BTreeMap<K, V>` (`LenEntries`,
  `AllKeys<R>` requiring `R: PureFilter<K>`, `AllValues<R>`).
  - `MapError<EK = Infallible, EV = Infallible>` carries `LenOutOfRange`,
    `BadKey { index, source: EK }`, `BadValue { index, source: EV }`.
  - Owned `AllValues<R>` traversal consumes entries in ascending key order via
    the audited 1-line `trusted_std::btree_map_pop_first` bridge without adding
    `Clone` bounds on `K` or `V` (proved in `SPIKE-04`).
  - `BTreeMap` verification requires `K: Ord + VerifiedOrd` paired with the
    pure-Verus `OrdSpec` agreement proof (`obeys_cmp::<K>()`,
    `obeys_concrete_eq::<K>()`, and `cmp_spec` matching `VerifiedOrd::spec_lt`,
    which derives `K::model()` injectivity and exact sorted-order error
    indices); audited and documented in `docs/verification.md`.

### ARC-L1-04: Duration, Net, RelativePath, and Core `ClosedSet`

Satisfies: `VS-PRIM-05`, `VS-PRIM-06`, `VS-VERUS-02`, `VS-VERUS-04`.

- **Duration** (`primitive/duration.rs`): `DurationAtLeast<MIN_NANOS>`,
  `DurationAtMost<MAX_NANOS>`, `DurationInRange<MIN_NANOS, MAX_NANOS>` over
  `core::time::Duration`, verifying `u128` nanosecond bounds <=
  `Duration::MAX.as_nanos()` and lossless `(u64, u32)` arithmetic above
  `trusted_std` `Duration` projections.
- **Net** (`primitive/net.rs`): `NonLoopback`, `NonUnspecified`,
  `NonMulticast`, `HostPort` over `core::net::{IpAddr, SocketAddr}`, verifying
  CIDR/octet/port predicates directly over `trusted_std` octet/port views.
- **Path** (`primitive/path.rs`): `RelativePath` preserves all legacy checks
  in exact shipped order: (1) empty check, (2) character scan rejecting
  embedded backslashes (`\`) and control characters including NUL (`\0`) with
  exact byte offsets, (3) root checks rejecting leading `/`, Windows drive
  prefixes, and UNC prefixes, and (4) left-to-right `/` segment scan
  rejecting `..` parent traversal and empty segments with segment indices
  while accepting `.` segments (pinned by mixed-failure fixtures such as
  `"/a\\b"` -> `Backslash { offset: 2 }`).
- **Core `ClosedSet` trait** (`primitive/closed_set_core.rs`):

```rust
verus! {

pub trait ClosedSet: Copy + PartialEq + Sized + 'static {
    spec fn spec_members() -> Seq<(Seq<char>, Self)>;
    spec fn spec_index(self) -> int;

    /// Single authoritative executable table linked directly to
    /// `spec_members()` (no separate `const MEMBERS` that could diverge).
    fn members() -> (table: &'static [(&'static str, Self)])
        ensures
            table@.len() == Self::spec_members().len(),
            forall|i: int|
                #![trigger table@[i]]
                #![trigger Self::spec_members()[i]]
                0 <= i < table@.len() ==>
                    table@[i].0@ == Self::spec_members()[i].0
                    && table@[i].1 == Self::spec_members()[i].1;

    /// Total fallible indexed access (no erased bounds precondition).
    fn member_at(idx: usize) -> (entry: Option<(&'static str, Self)>)
        ensures
            match entry {
                Some((s, v)) => idx < Self::spec_members().len()
                    && s@ == Self::spec_members()[idx as int].0
                    && v == Self::spec_members()[idx as int].1,
                None => idx >= Self::spec_members().len(),
            },
    {
        let table = Self::members();
        if idx < table.len() { Some(table[idx]) } else { None }
    }

    /// Parameterless non-emptiness and table injectivity.
    proof fn lemma_table_wf()
        ensures
            Self::spec_members().len() > 0,
            forall|i: int, j: int|
                0 <= i < j < Self::spec_members().len() ==>
                    (#[trigger] Self::spec_members()[i]).0 != (#[trigger] Self::spec_members()[j]).0
                    && Self::spec_members()[i].1 != Self::spec_members()[j].1;

    /// Total variant coverage (`Self <-> 0..spec_members().len()`).
    proof fn lemma_bijection(v: Self)
        ensures
            0 <= Self::spec_index(v) < Self::spec_members().len(),
            Self::spec_members()[Self::spec_index(v)].1 == v;

    /// Verified total index lookup (`0..spec_members().len()`).
    fn index_of(self) -> (idx: usize)
        ensures
            idx as int == Self::spec_index(self),
            idx < Self::spec_members().len();

    /// Verified total lossless wire-string inverse.
    fn as_str(self) -> (s: &'static str)
        ensures s@ == Self::spec_members()[Self::spec_index(self)].0;
}

} // verus!
```

  `closed_set::verify_table` remains available for hand-written `ClosedSet`
  impls in non-Verus consumer tests; panic-free `TotalMap::get` / `Index`
  require a verified `ClosedSet` bijection (discharged automatically by
  `closed_set!` under Verus), while `TotalMap::try_get` defends specifically
  against a faulty `index_of` callback by locating the key directly in
  `K::members()` (relying on deterministic, non-panicking `K::members()` with
  stable key-to-slot order across construction, wire ingress, and lookup, plus
  faithful, non-panicking `PartialEq` on `K`).

### ARC-L1-05: Composition, Error Lifts, and Single-Sided Weakening

Satisfies: `VS-CORE-01`, `VS-API-01`, `VS-API-02`, `VS-VERUS-02`.

- **Whole-pipeline idempotence enforcement (`VS-CORE-01`)**:
  - `And<A, B>` / `All<TUPLE>` / `AndLift` / `AllLift` require sealed
    `PipelineCompatible<T, A, B>` (`sealed::PipelineSealed<T, A, B>`, so
    ordinary non-Verus crates cannot forge a mutating filter and break
    `project_left`) proving that every carried output
    `y = B::spec_canon(A::spec_canon(x))` of an admissible `x` is a fixed
    point of both stages (`A::spec_admits(y)`, `A::spec_canon(y) == y`,
    `B::spec_admits(y)`, and `B::spec_canon(y) == y`).
  - Blanket proved impl: whenever `B: PureFilter<T>`, `PipelineCompatible`
    holds automatically for ANY `A` (so `And<Trim<NonEmpty>, LenChars<3, 3>>`
    compiles and verifies cleanly).
  - Counterexample `And<LenChars<3, 3>, Trim<NonEmpty>>` has NO
    `PipelineCompatible` impl and is rejected at compile time, becoming an
    explicit `compile_fail` acceptance test.
  - `Or<A, B>` / `Any<TUPLE>` require `T: VerifiedClone` and
    `OrCompatible<T, A, B>` (blanket proved impl whenever `A: PureFilter<T>`).
  - `Not<R>` and `Xor<A, B>` operate on numeric `Copy` carriers.
- **Coherence-safe heterogeneous error lifting (`VS-API-01`)**:
  - No overlapping blanket `From` converting `CollectionError<Infallible>`
    into `CollectionError<E>` (which collides with `From<T> for T` when
    `E = Infallible`).
  - Instead, explicit zero-sized lift markers implement `ErrorLift<Src, Dst>`:
    - `IdLift`: identity `E -> E`;
    - `CollectionLenLift`: `CollectionError<Infallible> -> CollectionError<E>`;
    - `MapLenLift`: `MapError<Infallible, Infallible> -> MapError<EK, EV>`;
    - `MapKeyLift`: `MapError<EK, Infallible> -> MapError<EK, EV>`;
    - `MapValLift`: `MapError<Infallible, EV> -> MapError<EK, EV>`.
  - `LiftErr<R, L, E>`, `AndLift<A, LA, B, LB, E>`, and `AllLift` compose
    arbitrary heterogeneous rules cleanly (including identity cases where
    `E = Infallible`), with ergonomic type aliases `AndCollection<A, B, EI>`
    and `AllMap<(Len, Keys, Vals), EK, EV>` so common collection/map
    compositions need zero lift boilerplate.
- **Implication and single-sided weakening (`VS-API-02`)**:
  - `Refined<T, S>::weaken<W>(self) -> Refined<T, W>` (where
    `S: Implies<T, W>`) forces `force_gate::<S::EdgeGate>()` and proves
    `W::spec_carried(inner.model())`.
  - Library-supplied proved edges include numeric range narrowings,
    cross-shape numeric narrowings (`GreaterThan<A>` -> `AtLeast<B>`,
    `LessThan<A>` -> `AtMost<B>`, etc., enforcing BOTH target carrier-width
    validity and overflow-safe bound comparison (`B <= A + 1` in `edge_valid()`
    and const-stable `match B.checked_sub(1)` checking `None => true` and
    `Some(p) => p <= A` in `EdgeGate::VALID`), length narrowings,
    `LenChars`/`LenBytes` -> `NonEmpty`, `AllItems<R>` -> `AllItems<W>`, and
    pure `And` congruence.
  - User-defined implications between custom rules use `Refined::try_weaken`
    (re-validating in ordinary Rust while Verus proves `Ok` statically).
  - Single-sided operations on `Refined<T, And<A, B>>`:
    - `project_right(self) -> Refined<T, B>` (unconditional);
    - `project_left(self) -> Refined<T, A>` (unconditional: `And<A, B>`'s
      `PipelineCompatible<T, A, B>` already proves `A::spec_carried(y)`);
    - `weaken_left<A2>(self) -> Refined<T, And<A2, B>>` (requires
      `A: PureFilter<T> + Implies<T, A2>`, `A2: PureFilter<T>`,
      `B: PureFilter<T>`);
    - `weaken_right<B2>(self) -> Refined<T, And<A, B2>>` (requires
      `B: PureFilter<T> + Implies<T, B2>`, `B2: PureFilter<T>`).

### ARC-L1-06: Bit-Level Floats, Pure Verification Engines, and `macros_core`

Satisfies: `VS-CORE-07`, `VS-SELF-04`, `VS-TCB-01`, `VS-TCB-02`,
`VS-VERUS-04`.

Unconditional Layer 1 modules verified on default features (never hidden
behind unverified feature flags):

- **`primitive/float_bits.rs`**: `NonNanCanonicalF64`, verifying the IEEE-754
  non-NaN bit mask (exponent bits `0x7ff0_0000_0000_0000` not all set, or
  mantissa bits `0x000f_ffff_ffff_ffff` zero), `-0.0` canonicalisation to
  `+0.0`, and total ordering over `u64` bit patterns. Feeds Layer 2 `Schema`
  without importing Layer 4.
- **`primitive/pure_engines.rs`**:
  - `StreamingSeqBound<MIN, MAX>`: pure verified state machine for `LenItems`
    wire decoding (`step_item`, `finish`), proving buffer count never exceeds
    `MAX`, `Draining` is monotonic, and `finish` accepts iff
    `MIN <= count <= MAX`.
  - `StreamingMapBound<MIN, MAX>`: pure verified state machine for
    `LenEntries` preserving distinct-key last-wins semantics (tracking
    distinct key insertion vs overwrite, draining past `MAX` distinct keys,
    preserving legacy duplicate-key and error-precedence fixtures), distinct
    from `TotalMap`'s duplicate-rejecting builder.
  - `HttpUrlLenGuard`: pure verified byte-cap predicate (`1..=2048`) applied
    to both raw ingress and canonical carried output.
  - `DateDaysBound` (`i32` CE days), `DateTimeTicksBound` (`i128` ticks at
    `2_000_000_000` ticks/sec preserving full sub-second + leap-second
    instant order against whole-second bounds), and `DecimalRangeBound`
    (`i128` scaled mantissa + `u8` scale/precision checks).
- **`macros_core.rs`**: core `record!` declarative macro expanding solely to
  Layer 0 (`Refined`, `Check`, `Filter`, `Model`, `StableModel`), enabling
  Layer 2 `LenBound` and `CharRange` without circularity and keeping
  `PureFilter` sealed across consumer crates.

## 8. Layer 2 — Self-Hosted Algebra and Verified Schema

Every Layer 2 module obeys `VS-VERUS-04` (zero panics, zero `admit()`, zero
`assume()`, zero `unsafe`, zero `external_body`).

### ARC-L2-01: Self-Hosted `LenBound`, `CharRange`, and `CharSet`

Satisfies: `VS-SELF-01`, `VS-SELF-04`, `VS-VERUS-04`.

- `LenBound` (`algebra/len_bound.rs`): built via Layer 1 `macros_core`
  `record!` over `(lo: usize, hi: usize)` with `lo <= hi`; intersection
  returns `Option<LenBound>`.
- `CharRange` (`algebra/char_range.rs`): built via Layer 1 `macros_core`
  `record!` over `(lo: char, hi: char)` with `lo <= hi`.
- `CharSet` (`algebra/char_set.rs`): built over Layer 1 `Refined` wrapping
  `Vec<CharRange>` (`AndLift` combining `LenItems<1, MAX>` and
  `StrictlySeparatedRanges`) using a Unicode scalar successor function
  `char_succ(c)` mapping `'\u{D7FF}'` to `Some('\u{E000}')`, `'\u{10FFFF}'`
  to `None`, and every other scalar to `char::from_u32(c as u32 + 1)`.
  Adjacent ranges satisfy `char_succ(r[i].hi)` matching `Some(s)` with
  `s < r[i + 1].lo`, which both merges `U+D7FF`/`U+E000` across the surrogate
  gap and rejects overlap after `char::MAX` (`U+10FFFF`, where `char_succ`
  returns `None`). Both surrogate-gap and maximum-scalar overlap fixtures are
  tested.
  - `union` (`-> Self`), `intersection` (`-> Option<Self>`), and `difference`
    (`-> Option<Self>`) are proved exact, canonical, and confluent.
  - `complement_sample(&self) -> Option<char>` is total and panic-free.

### ARC-L2-02: Sealed Regime-Typed Canonical `Schema` and Verified `SchemaRule`

Satisfies: `VS-SELF-02`, `VS-SCH-01`, `VS-VERUS-02`, `VS-VERUS-04`.

`Schema` (`algebra/schema.rs`) guarantees structural validity (`I_repr = ∅`)
and total, panic-free algebraic operations:

- **Sealed regime-typed intervals**: `IntInterval` (private `kind`, `lo`, `hi`
  with `#[verifier::type_invariant]` enforcing `lo <= hi`) and `FloatInterval`
  (private `lo`, `hi` over Layer 1 `NonNanCanonicalF64` with `lo <= hi`) are
  wrapped inside `ScalarInterval` — callers read them through borrowed
  `SchemaView` and can never construct cross-regime or inverted bounds.
- **Explicit `Schema::Empty`**: `Schema` includes a canonical `Empty` node
  denoting `∅` (`Empty ∩ X = Empty`, `Empty ∪ X = X`). Thus
  `Schema::intersection` is total and panic-free even for disjoint
  intersections such as `And<EqualTo<0>, EqualTo<1>>`, while
  `Schema::try_interval` returns `Result<Schema, SchemaError>` for invalid
  user-supplied bounds.
- **Recursive branch lists**: to satisfy Verus's non-cyclic datatype rules,
  `Schema::Union(BranchList)` and `Schema::Intersection(BranchList)` wrap a
  dedicated opaque Layer 2 struct `BranchList` (`kind: BranchKind`,
  `items: Vec<Schema>`) whose own `#[verifier::type_invariant]` enforces
  `items.len() >= 2`, strict canonical ordering (`items[i] < items[i + 1]`),
  and flatness with respect to `kind` (no nested `Union` inside `Union`, no
  nested `Intersection` inside `Intersection`, no `Empty` children).
- **Enumerated label sets (`LabelSet`)**: an opaque Layer 2 struct wrapping a
  private `Vec<String>` with a `#[verifier::type_invariant]` enforcing
  `items.len() >= 1` and strict canonical ordering (`items[i] < items[i + 1]`,
  guaranteeing duplicate-free distinct labels) for `Schema::enumerated`.
- **Well-typed `SchemaValue` denotation and `SchemaRule` exactness**:

```rust
verus! {

pub trait SchemaValue: StableModel {
    spec fn to_schema_val(v: Self::M) -> SpecSchemaValue;

    open spec fn spec_in_domain(_v: Self::M) -> bool {
        true
    }
}

pub trait SchemaRule<T: SchemaValue + 'static>: SpecRule<T> {
    spec fn spec_schema() -> SpecSchema;

    fn schema() -> (s: Schema)
        requires Self::rule_wf(),
        ensures s.model() == Self::spec_schema();

    /// Machine-checked equivalence replacing external Lean export (`VS-SCH-01`).
    proof fn lemma_schema_exact(v: T::M)
        requires
            Self::rule_wf(),
            T::spec_in_domain(v),
        ensures Self::spec_schema().denotes(T::to_schema_val(v))
            <==> Self::spec_carried(v);
}

} // verus!
```

  `SchemaInterval` (feeding `Not`/`Xor` complement schemas) and `SchemaChar`
  remain supported. `Pattern`'s `SchemaView::Regex` node is explicitly marked
  as an uninterpreted Layer 4 TCB denotation in `docs/verification.md` (not
  claimed as SMT-proved exactness).

### ARC-L2-03: Self-Hosted `TotalMap`, `ClosedSetError`, and `SizeProfile`

Satisfies: `VS-SELF-03`, `VS-PRIM-06`, `VS-CORE-05`, `VS-VERUS-04`.

- **`ClosedSetError<E>`** (`algebra/closed_set_error.rs`): carries its bounded
  offending snippet as `Refined<String, LenChars<0, 64>>`, built by a verified
  char-prefix truncation helper (never panicking on UTF-8 boundaries).
- **`TotalMap<K: ClosedSet, V>`** (`algebra/total_map.rs`):
  - `#[verifier::type_invariant]` enforces
    `self.values@.len() == K::spec_members().len()`.
  - Because stable Rust 1.99.1 does not support `IndexBelow<{K::COUNT}>` as a
    generic const expression, `get` and `Index<K>` use `K::index_of(key)`
    together with `K::lemma_bijection(key)` to prove `idx < self.values.len()`
    statically in Verus (total, O(1) for macro-generated enums, zero panics
    for verified closed sets). `try_get(&self, key: K) -> Option<&V>` defends
    specifically against a faulty `index_of` callback by locating the slot
    directly via `K::members()` and bounds-checking against `self.values`;
    its correctness still requires deterministic, non-panicking `K::members()`
    preserving the same key-to-slot order across construction, wire ingress,
    and lookup, plus faithful, non-panicking `PartialEq` on `K`.
  - `try_new` validates keys in one bounded pass (rejecting duplicates
    immediately and first missing key in declaration order); `from_fn`, `map`,
    `zip`, and pointwise `PartialOrd` prove invariant preservation.
- **`SizeProfile`** (`algebra/size_profile.rs`): wraps verified Layer 2
  `LenBound` so inverted or degenerate sizing bands are unrepresentable;
  `profiled_refined` continues to consume `SizeProfile`.

## 9. Layer 3 — Dual-Target Macro Codegen

### ARC-L3-01: Dual-Target `refinement!` Macro

Satisfies: `VS-ID-03`, `VS-VERUS-03`, `VS-VERUS-04`, `VS-VERUS-05`,
`VS-API-02`, `VS-API-03`, `VS-CORE-02`, `VS-CORE-05`.

`refinement!` preserves both the simple form and the error-block form and
provides:

- **Two-tier Verus spec generation (`VS-VERUS-03`)**:
  - **Structured flat-spec grammar** (handled inside `vs-core` via
    declarative TT-matching on explicit built-in rule syntax — requiring zero
    `vs-macros` dependency in default builds — covering `Within`, `AtLeast`,
    `AtMost`, `GreaterThan`, `LessThan`, `EqualTo`, `IndexBelow`, `LenChars`,
    `LenBytes`, `NonEmpty`, `EachChar`, `FirstChar`, `Trim`, `AsciiLowercase`,
    `AsciiUppercase`, `LenItems`, `And`, `Or`, `All`, `Any`, `AndLift`,
    `AllLift`, handling Rust's `>>` right-shift token splitting on nested
    generic closes): unfolds directly into flat `open spec fn spec_admits` /
    `spec_carried` predicates on the generated domain type without nested
    generic trait projection, plus a pure spec-level broadcast proof function
    `lemma_carried_derived(v: InnerModel)` (spec parameter, verified by Verus)
    surfacing derived facts (such as ASCII `bytes_len == chars_len`).
  - **Opaque aliases and custom user rules** (such as `Positive`,
    `BoundedLine<80>`, or hand-written `Rule` impls): emits sound trait-
    projected `spec_admits` / `spec_carried` delegating to
    `<Rule as SpecRule<Inner>>`, plus an explicit non-broadcast
    `pub proof fn lemma_wf(tracked &self)` and reveal helpers.
- **Exact `Model`, `type_invariant`, and biconditional `try_new`**: `try_new`
  proves exact `Ok` canonical output and exact deterministic `Err` variant
  matching in short-circuit order.
- **Owned-rejection `VerifiedErrorMapper` and Verus-proved dead arms
  (`VS-VERUS-05`)**: residual `unreachable` arms emit `proof { assert(false); }`
  followed by `unreachable!()` inside `map_error(rejected: Rejected<Inner, Rule>)`;
  `_` catch-alls remain a compile error.
- **Sound cross-module `weaken` and `try_weaken` bridges (`VS-API-02`,
  `VS-CORE-02`)**:
  - Every `refinement!` type emits `pub fn from_refined` accepting
    `Refined<Inner, Rule>` (a safe proof-carrying constructor accepting an
    already verified `Refined`, never a raw `Inner`).
  - Declared `weaken => TargetType;` emits `pub fn into_target(self)`
    returning `TargetType`, implemented via
    `TargetType::from_refined(self.0.weaken())`, enforcing sealed
    `Implies::EdgeGate::VALID` in ordinary Rust AND `lemma_implies_carried` in
    Verus across module and crate boundaries.
  - Declared `try_weaken => TargetType;` supports custom user rules by
    re-running `TargetType::try_new` in ordinary Rust while Verus proves `Ok`
    from user-supplied implication lemmas.
- **Ergonomic bridges, `Model`/`StableModel`, and downstream hygiene**:
  - Emits `impl Model` + `impl StableModel` on the generated domain type (so
    domain types compose directly inside `Vec<DomainType>` and `record!`
    fields without wrapping in `Opaque`), `impl AsRef<Inner>`, concrete
    `impl TryFrom<Inner>`, opt-in `impl Display`, optional `const try_new`
    forwarding for const-capable rules, and feature-gated `serde` / `proptest`
    forwarding dispatched via `vs-core`-internal helper macros
    (`__vs_emit_serde!`, `__vs_emit_proptest!`) so consumers never need
    mirrored feature names.
  - Hygienically imports required `vstd::prelude::*` items inside generated
    `verus! { ... }` blocks; downstream crates that run Verus MUST declare the
    matching pinned `vstd` dependency (verified by `tests/verus_downstream`).

### ARC-L3-02: Dual-Target `record!`, `closed_set!`, and Codec Macros

Satisfies: `VS-VERUS-03`, `VS-VERUS-04`, `VS-PRIM-06`, `VS-API-03`,
`VS-CORE-06`.

- **`record!`**:
  - Extends Layer 1 `macros_core` `record!` (which expands to `Check` +
    `Filter<RecordCheck>` + `Model` + `StableModel`, so generated record rules
    satisfy sealed `PureFilter` in consumer crates) with optional
    feature-selected flat `serde` object codec (rejecting unknown, duplicate,
    and missing fields) and documented filtered `proptest` `Arbitrary` strategy
    via `__vs_emit_*` helpers.
  - Supports two predicate forms:
    - **Single-source pure form**: `rule(f1, f2) { ... }` restricted to
      Verus-admissible pure expressions, emitted as both executable check and
      flat `open spec fn spec_admits` / `#[verifier::type_invariant]` /
      biconditional `try_new` postcondition.
    - **Split exec/spec escape hatch**: `exec_rule(...)`, `spec_rule(...)`,
      and `proof_equiv` for predicates calling exec-only helpers, requiring
      Verus to prove executable-to-spec equivalence and exact error order.
- **`closed_set!`**:
  - Generates the enum, `impl Model` + `impl StableModel`, `ClosedSet` impl
    (`members()`, `member_at()`, O(1) `match` `index_of` and `as_str`, and
    Z3-discharged `lemma_table_wf` + `lemma_bijection`), declaration-time
    `const _: () = assert!(...);` check for ordinary Rust builds (no `Gate`
    axiom), `parse` returning Layer 2 `ClosedSetError<Self>`, `FromStr`,
    `TryFrom<&str>`, `Display`, and feature-selected `serde` / `proptest`
    impls via `__vs_emit_*` helpers.
- **`deserialize_rule!`** and **`serialize_flat!`**:
  - `deserialize_rule!` stamps default `parse_then_refine` hooks for custom
    rules.
  - `serialize_flat!` is preserved verbatim for hand-written wrapper types
    needing flat serde delegation.

### ARC-L3-03: Compile-Time Literal Proc-Macros (`vs-macros`)

Satisfies: `VS-ID-03`, `VS-API-04`, `VS-PRIM-02`, `VS-PRIM-05`, `VS-VERUS-01`.

`vs-macros` expands compile-time validated literals into stable, Verus-
compatible `vs-core` rule types (zero nightly features):

| Macro | Example | Expands To |
| --- | --- | --- |
| `duration!` | `duration!(250ms..=30s)` | `DurationInRange<250M, 30G>` |
| `date!` | `date!(2020-01-01..=2030-12-31)` | `DateInRange<lo, hi>` |
| `float_range!` | `float_range!(0.0..=1.0)` | `InClosedRange<0, 1, 1, 1>` |
| `decimal!` | `decimal!(0.01..=999.99)` | `DecimalInRange<1, 99999, 2>` |
| `define_pattern!` | `define_pattern!(pub Id = r"...")` | `Pattern<Id>` |

- Open-ended forms (`..=hi`, `lo..`) are supported ONLY for `duration!` and
  `date!`, which have `*AtMost` / `*AtLeast` rules; `float_range!` and
  `decimal!` accept closed ranges `lo..=hi` exclusively.
- `define_pattern!` replaces legacy nightly `pattern!(r"...")` (breaking
  migration documented in Section 12). `define_pattern!` validates the **exact
  anchored runtime expression** (`\A(?:RE)\z` with the runtime engine flags
  and limits, catching trailing-comment hazards such as `(?x)x #tail` at
  compile time) via `regex::Regex::new` and emits a `#[doc(hidden)]`
  `RegexPattern` impl by convention. Because consumer-side macro expansions
  cannot hold a truly sealed constructor against handwritten impls, runtime
  compilation in `Pattern::refine` is **fallible**, returning
  `PatternError::InvalidPattern` instead of panicking if a handwritten
  `RegexPattern` supplies a malformed regex.

## 10. Layer 4 — Quarantined External Boundary (TCB)

Every item in Layer 4 resides under `crates/vs-core/src/boundary/` and is
enumerated in `docs/verification.md`. No external TCB adapter is claimed as
Verus-proved beyond the Layer 1 pure engine it delegates to.

### ARC-L4-01: Quarantined `serde` and `proptest` Integrations

Satisfies: `VS-CORE-06`, `VS-CORE-07`, `VS-SCH-02`, `VS-TCB-01`, `VS-TCB-02`.

- **`serde` (`boundary/serde.rs`)**:
  - `DeserializeRule<'de, T>` routes wire values through `parse_then_refine`
    (including a library-supplied impl for `Filter<P>` so consumers never hit
    orphan-rule E0117) or through thin `SeqAccess` / `MapAccess` adapters
    driven by Layer 1's verified `StreamingSeqBound` and `StreamingMapBound`
    state machines.
  - `LenEntries` preserves exact last-wins distinct-key counting and
    error-precedence fixtures; `TotalMap` rejects duplicate wire keys
    immediately. Documentation explicitly records that transport-level byte
    and nesting depth limits remain the caller's codec responsibility.
  - `And` / `All` / `LiftErr` / `AndLift` / `AllLift` / `AllMap` / `MapErr`
    preserve streaming bounds order-independently whenever every preceding stage
    preserves wire streaming bounds (`FAB-02`, `POL-02`), and `Or` / `Any`
    enforce the loosest same-unit streaming cap across bounded branches
    (`max(MAX_i) + 1`) while surfacing genuine `[E; N]` rejections.
    Compositions without a finite wire streaming cap decode via
    `parse_then_refine`.
  - `Serialize` delegates transparently to `inner`.
- **`proptest` (`boundary/proptest.rs`)**:
  - `ArbitraryRule<T>` supplies constructive generators for inhabited
    primitive rules (with edge-biasing and `SizeProfile` / `profiled_refined`
    support), plus an opt-in `ArbitraryCheck<T>` bridge forwarding to
    `Filter<P>` so consumer custom checks can participate without hitting
    orphan-rule E0117. Uninhabitable primitive instantiations (such as regex
    `\b\B` or an unsatisfiable user `AnyOf<P>` predicate) cannot emit an
    inhabitant and surface failure loudly rather than claiming constructive
    totality.
  - Blanket `Arbitrary for Refined<T, R>` maps through `try_new` and panics
    loudly on strategy violation.
  - Conjunction strategies (`And`, `All`, `AndLift`, `AllLift`) require
    verified `PureFilter` operands and use bounded cross-filtering
    (`prop_filter_map`), surfacing empty/uninhabitable intersections loudly.
  - `record!` uses documented cross-field filtering over field strategies.

### ARC-L4-02: Quarantined External Domain Rules

Satisfies: `VS-CORE-06`, `VS-CORE-07`, `VS-PRIM-02`, `VS-PRIM-05`,
`VS-TCB-01`, `VS-TCB-02`.

- **`Float` (`boundary/float.rs`)**: `NotNan`, `NotInfinite`, `Finite`,
  `InClosedRange<N1, D1, N2, D2>`. Non-NaN and canonical-bit checks reuse
  Layer 1 `float_bits`; positive denominators and ratio ordering are verified
  via `i128` cross-multiplication; runtime IEEE-754 float division and
  comparison sit at the explicit float TCB. Round-trip equivalence for
  `NotInfinite` (which admits `NaN`) is defined via `f64::total_cmp` / format-
  specified bit equivalence; JSON docs specify `Finite` plus `serde_json`'s
  `float_roundtrip` feature for exact `f64` recovery, backed by precision-
  sensitive finite float fixtures (`VS-CORE-06`).
- **`HttpUrl` (`boundary/url.rs`, feature `url`)**: raw ingress cap and
  post-parse canonical carried cap (`<= 2_048` bytes, `VS-CORE-07`) delegate
  to Layer 1 `HttpUrlLenGuard`; `url::Url::parse` and component inspection
  sit in the TCB. No `SchemaRule`.
- **`Pattern` (`boundary/pattern.rs`, feature `regex`)**: `Pattern<P>` (for
  `P: RegexPattern`) defined via `define_pattern!` on stable Rust 1.99.1,
  retaining `\A(?:RE)\z` whole-string semantics and keyed `OnceLock` cache
  with fallible `PatternError::InvalidPattern` on malformed handwritten
  sources (never panicking). Regex engine execution and `SchemaView::Regex`
  denotation sit in the TCB.
- **`Date` / `DateTime` (`boundary/date.rs`, `boundary/datetime.rs`, feature
  `chrono`)**: delegates range comparisons to Layer 1 `DateDaysBound` (`i32`
  CE days) and `DateTimeTicksBound` (`i128` at `2_000_000_000` ticks/sec,
  preserving sub-second and leap-second ordering against whole-second bounds);
  `chrono` field extraction sits in the TCB.
- **`Decimal` (`boundary/decimal.rs`, feature `decimal`)**: delegates
  mantissa/scale/precision checks to Layer 1 `DecimalRangeBound`;
  `rust_decimal` internals sit in the TCB.
- **`Unicode` (`boundary/unicode.rs`, feature `unicode`)**: `PrintableChar`
  delegates category lookup to `unicode-general-category` in the TCB;
  `PrintableLine` and `PrintableMultiline` are re-exported from Layer 1.

## 11. Testing, Documentation Parity, and Deferred Milestones

### ARC-TEST-01: Test Corpus, Documentation Parity, and Deferred Surface

Satisfies: `VS-ID-03`, `VS-PRIM-04`, `VS-PRIM-06`, `VS-API-05`, `VS-SCH-02`,
`VS-TEST-01`, `VS-GATE-01`.

- **Test corpus** (not part of the TCB):
  - Inline unit and property tests in every module (`mod tests`);
  - `testing.rs` (`prop_total`, `prop_image_refines`, boundary matrices,
    schema cross-check oracles);
  - Admit/reject doctests and `compile_fail` doctests (built with full
    `cargo build` for post-monomorphisation `E0080` checks) covering
    `And<LenChars<3, 3>, Trim<NonEmpty>>`, carrier-width numeric bounds,
    invalid `Gate::VALID`, `PureFilter` bounds, rejected `_` in `refinement!`,
    invalid literal macro arguments (including `(?x)x #tail`), and sealed
    `Gate` / `Implies` / `PureFilter` / `PipelineCompatible`, plus runtime
    tests for `PatternError::InvalidPattern` on malformed handwritten
    `RegexPattern` impls and downstream fixtures for `Vec<DomainType>`, a
    `record!` with a domain-type field, `And<Len, Filter<CustomCheck>>`, and
    `Opaque<CopyThirdParty>` with `Clone` (plus a local newtype fixture for
    non-`Copy` foreign `Distinct`/`Sorted`);
  - Integration corpus in `tests/`, plus `tests/verus_downstream/` (consumer
    Verus crate) and `tests/verify_gate.rs` (`just verify-gate`, verifying
    negative fail-to-verify fixtures and AST hygiene rejections).
- **Documentation parity (`VS-GATE-01`)**:
  - `README.md`, `docs/IDEA.md`, `docs/ARCHITECTURE.md`, `docs/verification.md`,
    and root `SKILL.md` MUST cover every shipped rule family (`map`,
    `duration`, `net`, `index`, `total_map`, `algebra/schema`, `pure_engines`,
    `boundary/*`) and TCB item.
- **Deferred milestones (evidence-triggered)**:
  - **Contextual rules (`VS-API-05`)**: borrowed ZST `RefinedRef` (`&'a Env`)
    and owned snapshot `RefinedOwned` (`Env`), triggered by the first real
    consumer needing an environment-dependent invariant.
  - **Enum-subset markers (`VS-PRIM-06`)**: triggered by overlapping subsets of
    a single foreign enum where local enums explode combinatorially.
  - **Schema-driven generation and external exports (`VS-SCH-02`)**:
    `StrategyFromSchema` replacing per-family direct strategies once boundary
    bias parity is proved, plus SQL `CHECK`, JSON Schema (`schemars`), `sqlx`,
    and `quickcheck` when consumer demand arrives.

## 12. Legacy `whittle` Surface Preservation and Migration

### ARC-MIG-01: Legacy Surface Disposition Table

Satisfies: `VS-ID-01`, `VS-PRIM-01`, `VS-PRIM-03`, `VS-PRIM-04`,
`VS-PRIM-05`, `VS-PRIM-06`, `VS-API-03`, `VS-API-04`.

- `whittle`, `whittle-core`, `whittle-macros` — **Rename**: `vs`, `vs-core`,
  `vs-macros`.
- `Refined::from_inner`, `as_inner_mut` — **Remove**: replaced by
  `from_proven` and verified `&mut self` methods.
- `Refined::as_inner` (`const fn`) — **Keep**: preserved as `const fn` with
  Verus `ensures`.
- `Rule::accepts` — **Keep**: verified default boolean projection on `Rule`.
- `CharPredicate::test` — **Keep**: retains legacy method name alongside
  `spec_matches`.
- `ClosedSet::MEMBERS` — **Change**: replaced by single authoritative
  `ClosedSet::members()` linked directly to `spec_members()` (eliminating
  shadow-table divergence); `TotalMap::try_get` added alongside `get`/`Index`.
- Third-party foreign carriers (e.g., `uuid::Uuid`) — **Change**: wrapped in
  zero-cost `#[repr(transparent)]` `Opaque<T>` (`StableModel` and
  `VerifiedClone` supplied only for `T: Copy`, blocking owned
  interior-mutability types at compile time while requiring consumers not to
  wrap shared references to interior-mutable state under `VS-CORE-02`;
  non-`Copy` persistence/`VerifiedClone`/`VerifiedEq`/`VerifiedOrd` use a local
  newtype with per-type evidence) without orphan-rule conflicts; custom filters
  implement `Check<T>` + `Filter<P>`.
- `Refined::try_push`, `try_extend` (`&mut self`) — **Change**: returns
  `PushError<P>` (`CapacityFull` vs `AllocFailed`), preserving original
  receiver and separating fallible `try_reserve` from domain-bound overflow.
- `serialize_flat!` — **Keep**: re-exported in Layer 3 `macros.rs`.
- `BoundedLine`, `BoundedText` — **Keep**: Layer 1 string aliases.
- `PrintableLine`, `PrintableMultiline` — **Move**: unconditional Layer 1
  (also re-exported under `unicode`).
- `profiled_refined`, `SizeProfile` — **Keep**: self-hosted `SizeProfile` in
  Layer 2.
- `SchemaInterval`, `SchemaChar` — **Keep**: sealed regime-typed `Schema` in
  Layer 2.
- `closed_set::verify_table` — **Keep**: helper for hand-written non-Verus
  implementations.
- `Numeric` (including `NonZeroUsize` and width gates) — **Keep**: preserves
  carrier-width compile-time rejection plus verified trait laws.
- `Distinct<T>`, `Sorted<T, K>`, `UniqueByKey<T, K>` — **Change**: drop `T`
  from marker so borrowed `Vec<&'a T>` works without `'static`.
- `pattern!(r"...")` (nightly `adt_const_params`) — **Change**: replaced by
  stable `define_pattern!(pub Id = r"...")` + fallible `Pattern::refine`
  (`PatternError::InvalidPattern`).
- `And<LenChars<3, 3>, Trim<NonEmpty>>` — **Remove**: rejected at compile
  time by `PipelineCompatible` (`VS-CORE-01`).
- `DateTime` `2_000_000_000` ticks/sec order — **Keep**: verified in Layer 1
  `DateTimeTicksBound`.
- `RelativePath` backslash, control-char, NUL, and `.` rules — **Keep**:
  preserves exact byte-offset and segment-index errors.

## 13. Traceability Matrix

Every normative identifier in [IDEA.md](IDEA.md) maps to the exact
`ARCHITECTURE.md` sections whose `Satisfies:` header names it:

- `VS-ID-01`: `ARC-WS-01`, `ARC-MIG-01`
- `VS-ID-02`: `ARC-WS-01`, `ARC-TC-01`
- `VS-ID-03`: `ARC-WS-01`, `ARC-L3-01`, `ARC-L3-03`, `ARC-TEST-01`
- `VS-CORE-01`: `ARC-L0-02`, `ARC-L1-01`, `ARC-L1-02`, `ARC-L1-05`
- `VS-CORE-02`: `ARC-L0-01`, `ARC-L3-01`
- `VS-CORE-03`: `ARC-L0-01`
- `VS-CORE-04`: `ARC-L0-01`, `ARC-L0-02`, `ARC-L1-02`, `ARC-L1-03`
- `VS-CORE-05`: `ARC-L0-02`, `ARC-L1-01`, `ARC-L2-03`, `ARC-L3-01`
- `VS-CORE-06`: `ARC-L3-02`, `ARC-L4-01`, `ARC-L4-02`
- `VS-CORE-07`: `ARC-L1-06`, `ARC-L4-01`, `ARC-L4-02`
- `VS-VERUS-01`: `ARC-TC-01`, `ARC-L0-01`, `ARC-L3-03`
- `VS-VERUS-02`: `ARC-L0-02`, `ARC-L1-01`, `ARC-L1-02`, `ARC-L1-03`,
  `ARC-L1-04`, `ARC-L1-05`, `ARC-L2-02`
- `VS-VERUS-03`: `ARC-L1-02`, `ARC-L3-01`, `ARC-L3-02`
- `VS-VERUS-04`: `ARC-TC-01`, `ARC-L0-01`, `ARC-L0-02`, `ARC-L1-01`,
  `ARC-L1-02`, `ARC-L1-03`, `ARC-L1-04`, `ARC-L1-06`, `ARC-L2-01`,
  `ARC-L2-02`, `ARC-L2-03`, `ARC-L3-01`, `ARC-L3-02`
- `VS-VERUS-05`: `ARC-L0-02`, `ARC-L3-01`
- `VS-SELF-01`: `ARC-L2-01`
- `VS-SELF-02`: `ARC-L2-02`
- `VS-SELF-03`: `ARC-L2-03`
- `VS-SELF-04`: `ARC-WS-01`, `ARC-STRAT-01`, `ARC-L1-06`, `ARC-L2-01`
- `VS-PRIM-01`: `ARC-L1-01`, `ARC-MIG-01`
- `VS-PRIM-02`: `ARC-L3-03`, `ARC-L4-02`
- `VS-PRIM-03`: `ARC-L1-02`, `ARC-MIG-01`
- `VS-PRIM-04`: `ARC-L1-03`, `ARC-TEST-01`, `ARC-MIG-01`
- `VS-PRIM-05`: `ARC-L1-04`, `ARC-L3-03`, `ARC-L4-02`, `ARC-MIG-01`
- `VS-PRIM-06`: `ARC-L1-04`, `ARC-L2-03`, `ARC-L3-02`, `ARC-TEST-01`,
  `ARC-MIG-01`
- `VS-API-01`: `ARC-L1-05`
- `VS-API-02`: `ARC-L1-05`, `ARC-L3-01`
- `VS-API-03`: `ARC-L0-01`, `ARC-L3-01`, `ARC-L3-02`, `ARC-MIG-01`
- `VS-API-04`: `ARC-L3-03`, `ARC-MIG-01`
- `VS-API-05`: `ARC-TEST-01`
- `VS-SCH-01`: `ARC-L2-02`
- `VS-SCH-02`: `ARC-L4-01`, `ARC-TEST-01`
- `VS-TCB-01`: `ARC-TC-01`, `ARC-L0-01`, `ARC-L1-06`, `ARC-L4-01`, `ARC-L4-02`
- `VS-TCB-02`: `ARC-L1-06`, `ARC-L4-01`, `ARC-L4-02`
- `VS-TEST-01`: `ARC-TC-01`, `ARC-TEST-01`
- `VS-GATE-01`: `ARC-TC-01`, `ARC-TEST-01`
- `VS-NG-01`, `VS-NG-02`, `VS-NG-03`, `VS-NG-04`, `VS-NG-05`, `VS-NG-06`,
  `VS-NG-07`: enforced by exclusion across `ARC-WS-01` through `ARC-MIG-01`

## 14. References

### 14.1. Normative References

[RFC2119] Bradner, S., "Key words for use in RFCs to Indicate Requirement
Levels", BCP 14, RFC 2119, March 1997,
<https://www.rfc-editor.org/rfc/rfc2119.html>.

[RFC8174] Leiba, B., "Ambiguity of Uppercase vs Lowercase in RFC 2119 Key
Words", BCP 14, RFC 8174, May 2017,
<https://www.rfc-editor.org/rfc/rfc8174.html>.

### 14.2. Informative References

[RFC2026] Bradner, S., "The Internet Standards Process -- Revision 3", BCP 9,
RFC 2026, October 1996, <https://www.rfc-editor.org/rfc/rfc2026.html>.

[RFC7322] Flanagan, H. and S. Ginoza, "RFC Style Guide", RFC 7322, September
2014, <https://www.rfc-editor.org/rfc/rfc7322.html>.

[VERUS] Lattuada, A. et al., "Verus: Verifying Rust Programs using Linear
Ghost Types", OOPSLA 2023, <https://github.com/verus-lang/verus>.
