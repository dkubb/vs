# `vs` Verification Coverage and TCB Inventory

This document records the pinned Verus toolchain, verified executable contracts,
and the complete, explicitly audited Trusted Computing Base (TCB) for `vs`
(`VS-VERUS-01`, `VS-VERUS-04`, `VS-TCB-01`, `ARC-TC-01`).

## 1. Pinned Toolchain and Verification Gates

- **Rust:** `1.99.1` (`edition = "2024"`, `rust-version = "1.99.1"`, zero
  nightly compiler features).
- **Verus:** `0.2026.11.02.8bf68ee` (installed under
  `.tools/verus-arm64-macos/` on Apple Silicon macOS or
  `.tools/verus-x86-linux/` on Linux `x86_64` by `scripts/bootstrap-verus` with
  SHA-256 archive verification).
- **`vstd`:** `=0.0.0-2026-11-01-0251` (`default-features = false`,
  `features = ["alloc"]`).
- **`verusfmt`:** `0.7.4` (installed under `.tools/bin/verusfmt`).
- **Crate opt-in:** `crates/vs-core/Cargo.toml` and
  `tests/verus_downstream/Cargo.toml` set
  `[package.metadata.verus] verify = true`. `tests/verus_downstream` declares
  zero mirrored upstream feature names (using `downstream_codecs`,
  `downstream_props`, `downstream_all` with `unexpected_cfgs = "deny"`).
- **Gate command:** `scripts/verify` (invoked by `just verify` and `just ci`)
  enforces crate opt-in, fails closed if `crates/vs-core/src` or
  `tests/verus_downstream` is missing (requiring explicit
  `VS_VERIFY_ALLOW_MISSING_DOWNSTREAM=1` only for isolated sentinel fixtures),
  runs `verus_syn` AST proof hygiene across `crates/`, `src/`,
  `tests/verus_downstream/src`, and extracted `docs/ARCHITECTURE.md` blocks
  (permitting only the single verbatim `ARC-L0-01` `force_gate`
  `#[verifier::external_body]` in `docs/ARCHITECTURE.md`), enforces
  lower-to-higher layer-import acyclicity (normalizing both `crate::` and
  relative `super::` prefixes against each file's module path and inline `mod`
  nesting), enforces the mechanical **1:1 TCB ledger cardinality
  reconciliation** across all **135** live Verus TCB sites in
  `crates/vs-core/src` against `TCB_MANIFEST` and file-scoped backticked code
  spans in this document's TCB inventory section, enforces the separate
  mechanical **1:1 `OPAQUE_SPEC_MANIFEST` bijection** across all **11** audited
  `#[verifier::opaque]` specification functions in `crates/vs-core/src`
  (reconciled against Section 3b below while forbidding unlisted
  `#[verifier::opaque]` sites anywhere in `crates/`, `src/`,
  `tests/verus_downstream/src`, or `docs/ARCHITECTURE.md`), and then executes
  all **13**
  isolated Verus jobs concurrently across a bounded worker pool (default `4`
  workers, configurable via `VS_VERIFY_JOBS`, clamped to `1..=jobs`): all 10
  `vs-core` feature profiles (`default`, `hex`, `serde`, `proptest`, `url`,
  `chrono`, `decimal`, `unicode`, `regex,literals`, `all-features`) in
  dedicated `target/verus/profile-<sanitized-label>` directories (each running
  a fresh `cargo clean --package vs-core` before
  `cargo verus verify --locked --offline`), the **7/7** active verbatim
  `docs/ARCHITECTURE.md` blocks in `target/verus/arch-blocks`, and the 2
  standalone `tests/verus_downstream` fixture profiles (`default` and
  `all-features`) in `target/verus/downstream-default` and
  `target/verus/downstream-all-features` (each running a fresh
  `cargo clean --package verus_downstream`). Each job's stdout/stderr is
  buffered and flushed deterministically in job order, and `scripts/verify`
  enforces per-profile verified-body floors (`vs-core:* >= 3,000`,
  `vs-core:all-features >= 3,300`, `arch-blocks >= 10`,
  `verus_downstream:* >= 200`, with fail-closed `VS_VERIFY_MIN_BODIES_OVERRIDE`
  for tiny sentinel fixtures), and fails closed if any Verus job emits any
  `automatically chose triggers` diagnostic on stdout or stderr (`DOG-05`,
  `0` trigger notes across all `13/13` jobs). Current verified counts across
  all 13 jobs (`0` errors and `0` trigger notes across all jobs):
  `vs-core:default` (`3,428`), `vs-core:hex` (`3,482`), `vs-core:serde`
  (`3,428`), `vs-core:proptest` (`3,497`), `vs-core:url` (`3,437`),
  `vs-core:chrono` (`3,534`), `vs-core:decimal` (`3,462`), `vs-core:unicode`
  (`3,431`), `vs-core:regex,literals` (`3,447`), `vs-core:all-features`
  (`3,722`), `arch-blocks` (`14`), `verus_downstream:default` (`446`), and
  `verus_downstream:all-features` (`456`).
- **AST hygiene & mechanical TCB discipline:** `scripts/verify` never skips
  forbidden-construct checks inside TCB modules (`trusted_std.rs` and
  `boundary/*.rs`): `assume(...)`, `admit()`, `assume_new()`, desugared
  `verus_builtin` intrinsics (`assume_(...)`, `assume_new_fallback(...)`,
  `inline_air_stmt(...)`, `no_unwind(...)`, `no_unwind_when(...)`), `axiom fn`,
  `#[verifier::axiom]`, `#[verifier::exec_allows_no_decreases_clause]`,
  `#[verifier::assume_termination]` (enforced across all AST attribute
  positions including functions, closures, and loops),
  `#[verifier::assume_unsupported_attributes]`, `assume_specification`, and
  `unsafe` are strictly banned everywhere. To keep `verus! { ... }` plus
  canonical `#[verifier::...]` as the single audited Verus syntax (`FIX-10`,
  `FIX-12`, `FIX-14`, `FIX-15`, `FAB-01`), `scripts/verify` normalizes every
  AST identifier by stripping leading `r#` raw-identifier prefixes
  (`ident_name` / `ident_eq`) across macros, attributes, `cfg_attr` predicates
  (`not`/`all`/`any`), `coverage(off)`, `use` trees, `extern crate` aliases,
  calls (peeling surrounding parentheses), method/path/field checks,
  layer-import paths, and TCB symbol extraction; runs a fail-closed recursive
  `verus_syn::buffer::Cursor` token-stream scanner from `visit_macro` across
  all `macro_rules!` bodies and non-`verus!` macro arguments (descending into
  all delimited groups, banning hidden forbidden calls, directives, alternate
  Verus macros/attributes, `Refined { ... }` struct literals, unauthorized
  `from_proven`, `verus::...`, `vstd::contrib`, Verus renames, and
  non-`verifier::allow(...)` directives, while auditing concrete nested
  `verus!` blocks through `FileAuditor`); fails closed on every unparsed
  `verus_syn::*::Verbatim` AST drop (`Item::Verbatim` — including braced
  leading-`::` `use` groups such as
  `use {::vstd::prelude::verus as v, ::vstd::prelude::admit as ok};` —
  `ImplItem::Verbatim`, `TraitItem::Verbatim`, `ForeignItem::Verbatim`,
  `Expr::Verbatim`, `Type::Verbatim`, `Pat::Verbatim`, and
  `TypeParamBound::Verbatim`); structurally rejects legacy keywordless bodyless
  functions (`semi_token.is_some()` on `Item::Fn` and `ImplItem::Fn` without
  `Publish::Uninterp` or `FnMode::ProofAxiom`) both outside and inside TCB
  modules so every uninterpreted spec function must use canonical
  `uninterp spec fn` and pass 1:1 `TCB_MANIFEST` accounting (while continuing
  to allow bodyless `TraitItem::Fn` declarations); enforces a 1:1
  `OPAQUE_SPEC_MANIFEST` ledger over every `#[verifier::opaque]` and
  `#[verifier::opaque_outside_module]` item across the workspace (keeping sound
  `opaque` spec functions separate from unsound `TCB_MANIFEST`, rejecting
  non-item verifier TCB/opaque attributes fail-closed, scoping `Gate::VALID`
  strictly to `crates/vs-core/src`, banning non-direct `FORBIDDEN_CALLS`
  function-value paths and `extern crate self` inside `vs-core`, and scoping
  `coverage(off)` to top-level `kernel/laws.rs::unwrap_proved_some`) AND
  forbids disguised `uninterp` stubs (`#[verifier::opaque]` /
  `#[verifier::opaque_outside_module]` spec functions whose body reduces to a
  constant boolean `true` or `false` after peeling leading `let`/`const`/
  discarded statements, typed/parenthesized bindings, blocks, `as bool` casts,
  references/derefs, `return`, unary `!`, constant boolean binary/Verus
  `&&&`/`|||` ops, and agreeing `if`/`match` branches, across free, `impl`, and
  trait default methods); parses `#[cfg_attr(...)]`
  fail-closed (supporting Rust 1.88+ `cfg_boolean_literals` such as `true`,
  `not(false)`, `all(...)`, and `any(...)`, recursively descending into nested
  `cfg_attr(...)`, and emitting an explicit hygiene violation on any
  unparseable `cfg_attr(...)` form); rejects list-form `#[verifier(...)]`
  attributes outright (including inside `#[cfg_attr(...)]`, while still
  extracting inner names so forbidden/TCB directives are doubly caught),
  `#[verus::...]` tool attributes, alternate Verus attribute proc-macros
  (`#[verus_spec]`, `#[verus_verify]`, `#[vstd::contrib::...]`,
  `#[verus_builtin_macros::...]`, `#[auto_spec]`, `#[is_variant*]`,
  `#[make_spec_type]`, `#[self_view]`, `#[verus_enum_synthesize]`), alternate
  Verus bang macros (`verus_keep_ghost!`, `verus_erase_ghost!`, `verus_impl!`,
  `verus_trait_impl!`, `verus_proof_expr!`, `verus_exec_expr*!`,
  `verus_*_macro_exprs!`, `proof!`, `proof_decl!`, `proof_with!`,
  `struct_with_invariants!`, `vstd::contrib::*!`, `verus_builtin_macros::*!`)
  across all macro AST positions (while descending into `verus!` in
  statement/item positions), transitive Verus module/item renaming under `vstd`
  / `__vstd` / `verus_builtin` (except the single audited top-level
  `crates/vs-core/src/lib.rs` `pub use vstd as __vstd;`),
  `extern crate verus_builtin_macros`, aliasing `extern crate` on `vstd` /
  `__vstd` / `verus_builtin`, and defense-in-depth renaming of `verus` or any
  forbidden Verus macro/attribute/call identifier even outside a Verus path.
  Every live `#[verifier::external_body]`,
  `#[verifier::external_type_specification]`,
  `#[verifier::external_trait_specification]`,
  `#[verifier::external_trait_extension]`,
  `#[verifier::external_fn_specification]`, `#[verifier::external]`, `uninterp`,
  and `Gate::VALID` site in `crates/vs-core/src` is collected as a
  `(rel_path, kind, symbol)` tuple and reconciled for exact 1:1 set equality
  (zero duplicates, zero unlisted sites, zero stale manifest entries) against
  `TCB_MANIFEST`, and every manifest symbol must be explicitly mentioned inside
  a backticked code span scoped to its owning file in `docs/verification.md`'s
  TCB inventory section.
- **Verify-gate negative controls (`just verify-gate`):** runs all **53/53**
  control tests in `tests/verify_gate.rs` via `cargo nextest` (triggered in
  `.github/workflows/ci.yml` on `push` to `main` and on `pull_request` in the
  pinned `ubuntu-24.04` `verify-gate` job alongside all **37/37**
  `rust-script --test scripts/verify` unit tests), covering AST hygiene
  rejections (including `assume(false)` inside TCB files, unlisted
  `#[verifier::external_body]` inside TCB files, `macro_rules!` hiding
  `external_body` / `admit()` / `Refined { ... }` forgeries, non-`verus!`
  macro invocations such as `vec![{ admit(); 1 }]`, list-form
  `#[verifier(external_body)]`, `#[cfg_attr(true, verifier::external_body)]`
  and `#[cfg_attr(not(false), verifier::external_body)]` boolean-literal
  bypasses, raw-identifier `r#verus!` / `#[r#verifier::external_body]` /
  `r#admit()` bypasses, desugared `assume_(false)` calls,
  `#[verifier::assume_termination]` on functions and loops, alternate Verus
  macro entrypoints such as `verus_keep_ghost!`, two-step `vstd::prelude` alias
  smuggling, `extern crate vstd as v`, `Item::Verbatim` braced leading-`::`
  `use` group bypasses, legacy bodyless free and impl `spec fn` declarations
  without `uninterp`, unlisted `#[verifier::opaque]` spec functions and
  multi-statement/constant-boolean disguised `uninterp` stubs,
  `Refined::from_proven` inside `boundary/`, and
  unauthorized `#[coverage(off)]`), fail-closed missing
  `tests/verus_downstream`, under-floor verified body counts, Verus
  `automatically chose triggers` diagnostics (`DOG-05`), `admit()` inside
  `docs/ARCHITECTURE.md`, layer-import violation rejections (both `crate::` and
  relative `super::` imports), Verus negative fail-to-verify fixtures
  (including dead-arm unsoundness), and downstream proof-bypass controls.
- **Isolated mutation testing (`just mutants`):** runs
  `cargo mutants --workspace --no-shuffle -j 2` (accepting extra CLI flags via
  positional arguments) with `env -u CARGO_TARGET_DIR` and
  `TMPDIR="$PWD/target/mutants-tmp"` so parallel workers never share a target
  directory (preventing Cargo's 1-second mtime freshness false-`MISSED` race)
  even when invoked from a worktree with `CARGO_TARGET_DIR` exported.
  `.cargo/mutants.toml` sets `cap_lints = true` (preventing `-D warnings`
  `unused_variables`/`dead_code` lints from falsely marking viable mutants as
  `unviable`) and includes `crates/vs-macros/src/*.rs` (`FIX-05`: 133/133
  mutants — 107 caught, 26 unviable, 0 missed) alongside `crates/vs-core/src/`
  (`FIX-06`: full `boundary/testing.rs` + `boundary/proptest.rs` sweep closed
  at 856/856 — 288 caught, 568 unviable, 0 missed, 0 timeouts).
- **Verus-aware mutation testing (`just verus-mutants`, `VERUS-MUT-02`, `FM-01`):**
  complements `cargo-mutants` inside `verus! { ... }` executable bodies via
  `cargo-verus-mutants` (`v0.3.2`), scoped by `.verus-mutants.toml`
  (`include_packages = ["vs-core"]`, excluding `target/`, `tests/`, and
  `**/*_witnesses.rs`, discovering `2,396` exec mutants and `54` `dead-refusal`
  redundancy probes across `vs-core`) and guarded by the accepted-survivor
  `verus-mutants` baseline ratchet `.verus-mutants-baseline.toml` (`7` triaged
  equivalent entries across `boundary/float.rs`, `algebra/char_set.rs`, and
  `algebra/schema.rs` after `FAB-03` retired `fuse_int_intervals`).
  `just verus-mutants` unsets `CARGO_TARGET_DIR`, isolates worker sandboxes
  under `target/verus-mutants-tmp`, defaults to
  `run --baseline .verus-mutants-baseline.toml` (supporting `--file`,
  `--in-diff`, `--operator`, `--redundancy`, and `list`), and routes each
  oracle call through the zero-compile bash wrapper
  `scripts/verus-mutants-oracle` (auto-detecting `Darwin/arm64` ->
  `.tools/verus-arm64-macos` and `Linux/x86_64` -> `.tools/verus-x86-linux`,
  cleaning only `$TARGET_DIR/verus-partial` for the mutated package, and
  invoking `RUSTFLAGS="--cap-lints=warn" cargo verus focus --locked --offline`
  with `--verify-module` for exec mutants and whole-package verification for
  redundancy operators). `.github/workflows/verus-mutants.yml` runs both the
  `dead-refusal` sweep and the exec campaign weekly (`cron: "0 8 * * 1"`) and
  on `workflow_dispatch` on pinned `ubuntu-24.04`. The `FM-01` core sweep
  covered all `1,918` pre-fix mutants (`998` exec + `920` redundancy across
  `kernel/*.rs`, `boundary/float.rs`, `algebra/total_map.rs`,
  `algebra/char_set.rs`, and `algebra/schema.rs`) with `0` timeouts and `0`
  infrastructure failures: `10/18` raw exec survivors were eliminated or killed
  by tightening `i64_sign_and_abs_exec`, `TotalMap::try_new`'s `decreases`
  measure, `fuse_int_intervals`, `cmp_string_vecs`, `cmp_branch_items`,
  `LabelSet::try_from_strs`, and two `schema.rs` proof witnesses; `10` unused
  private `requires` clauses (`drain_slots`, `6` `char_set.rs` helpers,
  `fuse_two_schemas`) and `2` redundant `ensures` clauses
  (`i64_sign_and_abs_exec`) were removed; `lemma_insert_label_at_preserves`
  rlimit sensitivity was fixed; a `compile_fail` doctest was added for
  `InClosedRange::schema`; and the remaining `8` provably equivalent exec
  survivors were recorded in `.verus-mutants-baseline.toml`.
- **Opt-in Kani/CBMC TCB MIR verification (`just kani`, `FM-03`):**
  independently audits the compiled Rust MIR of `vs-core`'s high-risk
  `#[verifier::external_body]` TCB bridges without trusting Verus axioms, via
  pinned `kani-verifier 0.68.0` (`CBMC 6.11.0`, bundled Kani toolchain
  `nightly-2026-08-21` / `rustc 1.100.0-nightly (8925ea358 2026-08-20)`). The
  harness crate lives in workspace-excluded `kani-proofs/` (with its own
  committed `Cargo.lock`) so `scripts/verify`'s `assume` ban, `just coverage`'s
  100.00% 4-axis gate, `just ci`, and `pre-push` stay strictly isolated.
  `just kani` runs `cargo kani --manifest-path kani-proofs/Cargo.toml`
  against an isolated `target/kani` directory, and `.github/workflows/kani.yml`
  `.github/workflows/kani.yml` runs the suite weekly (`cron: "0 10 * * 1"`) and
  on `workflow_dispatch` on pinned `ubuntu-24.04`. All **17/17** public-API
  harnesses verify (`0` failures across `3,478` CBMC checks, zero `vs-core`
  bugs found; loop-bearing harnesses use bounded `#[kani::unwind(6)]` or
  `#[kani::unwind(10)]` on `verify_decimal_precision_tcb`,
  `verify_decimal_in_range_cross_scale_tcb`,
  `verify_utf8_relative_path_and_string_rules_mir`, and
  `verify_utf8_multi_segment_relative_path_mir`): IEEE-754 `f32`/`f64` bit
  predicates (`NotNan`, `NotInfinite`, `Finite`, `NonNanCanonicalF64`,
  `InClosedRange`), `f32 -> f64` widening axioms (`lemma_f32_finite_range`,
  `lemma_f32_normal_or_zero_into_f64`, `FINITE_MAX`, pairwise order),
  high-precision ratios (`> 2^24` / `> 2^53` and `i64::MIN`/`i64::MAX`),
  `NaiveDate` (`naive_date_days_from_ce`, `DateAtLeast`/`AtMost`/`InRange`,
  `VerifiedEq`/`VerifiedOrd`), `DateTime<Utc>` (`datetime_secs`,
  `datetime_subsec_nanos` including leap seconds `1_000_000_000..2_000_000_000`,
  `DateTimeTicksBound`, `VerifiedEq`/`VerifiedOrd`), `Decimal` (full 96-bit
  `decimal_to_scaled` bounds, `DecimalPositive`, `DecimalScale`,
  `DecimalPrecision`, cross-scale `DecimalInRange`), `IpAddr`/`SocketAddr`
  (`VerifiedEq`/`VerifiedOrd`, `NonLoopback`/`NonUnspecified`/`NonMulticast`,
  `HostPort`), `Duration` (`VerifiedEq`/`VerifiedOrd`, bounds,
  `nanos_to_secs_subsec`), Unicode scalar `char_succ`/`char_pred` +
  `PrintableChar`, UTF-8 `RelativePath`/`Trim`/`LenChars`/`LenBytes`, and
  `IndexBelow`. Explicitly uncovered by Kani MIR proofs (audited by unit,
  property, and differential fuzz suites instead): `boundary/url.rs` (`url`
  parser/accessors), `boundary/pattern.rs::check_anchored` (external `regex`
  engine), and stdlib allocator/container helpers in `trusted_std.rs`
  (`vec_try_reserve`, `vec_push_within_capacity`, `btree_map_pop_first`,
  `box_str_clone`, `box_str_as_str`, `string_into_boxed_str`). Two upstream
  Kani/CBMC 0.68.0 / 6.11.0 tool limitations are explicitly documented in
  `kani-proofs/src/lib.rs`: CBMC 6.11.0's constant folder mis-evaluates
  `2^116_u128 / (2^64 - 2)_u128` (`from_ratio(1, i64::MAX)`), and Kani 0.68.0's
  `GotocCtx::codegen_get_discriminant` panics with
  `TryFromIntError(PosOverflow)` on `Result<(), DateTimeCheckError>` (which
  wraps `RangeBoundError<i128>`), so `verify_datetime_leap_second_and_bounds`
  audits `chrono` projections and `timestamp_to_ticks` /
  `DateTimeTicksBound::contains` directly.
- **Opt-in coverage-guided differential fuzzing (`just fuzz`, `FM-04`):**
  exercises `vs-core`'s highest-risk runtime boundaries, Layer 2 schema algebra,
  and live `scripts/verify` AST-hygiene gate via pinned `cargo-fuzz 0.13.2`
  (`libFuzzer` + `arbitrary`) under the qualified nightly pin
  `nightly-2026-09-03`. Harnesses live in workspace-excluded `fuzz/` (with
  `fuzz/corpus/`, `fuzz/artifacts/`, and `fuzz/target/` gitignored and
  `fuzz/Cargo.lock` committed) so `scripts/verify`, `just coverage`, `just ci`,
  and `pre-push` stay strictly isolated. `just fuzz` runs all three targets for
  `30s` each by default (or `just fuzz <target> <seconds>`), and
  `.github/workflows/fuzz.yml` runs the suite weekly (`cron: "0 12 * * 1"`) and
  on `workflow_dispatch` on pinned `ubuntu-24.04`. Local 60s+ campaigns across
  all three targets (`3,377,870` total executions): `fuzz_serde_streaming`
  (`boundary/serde.rs` raw-byte and `arbitrary`-JSON differential oracle across
  strings, bounded `Vec`/`BTreeMap`, `Pattern`, numerics, floats, `Decimal`,
  `NaiveDate`, `DateTime<Utc>`, `HttpUrl`, `IpAddr`/`SocketAddr`, `Duration`,
  and `RelativePath`) ran `786,239` executions in `61s` (`12,889` exec/s,
  `cov: 11,012`, `ft: 26,488`, `corp: 3,323`, `0` crashes/discrepancies);
  `fuzz_schema_proptest` (`algebra/schema.rs` + `algebra/char_set.rs` +
  `boundary/proptest.rs` + live `strip_outer_anchors` extracted by
  `fuzz/build.rs` from `boundary/pattern.rs`) exposed two genuine cross-scale
  `Decimal` `i128`-overflow fusion bugs in `spec_fuse_int_intervals` /
  `fuse_int_intervals` (returning `Incompatible` on mathematically disjoint and
  half-open subsumed cross-scale `Decimal` intervals, breaking
  `Schema::intersect` associativity); `FAB-03` subsequently redesigned decimal
  intervals into per-endpoint canonically reduced `DecimalBound` /
  `DecimalInterval` with Verus-proved structural associativity
  (`lemma_decimal_interval_intersect_assoc`), while full `Schema::intersect`'s
  structural associativity is fuzz-checked in `fuzz_schema_proptest` with
  `has_unrepresentable_decimal_pair` removed so there is zero decimal exception
  (expanded decimal scales `0..=28`, `29`, `30`, `38`, `39`, `100`, `255` and
  extreme `i128` mantissas; `1.91M` 60s executions, `0` failures);
  and `fuzz_verify_ast` (`scripts/verify` in-process AST-hygiene fuzzer
  compiling the exact live `audit_source_file` via `fuzz/build.rs` over raw
  UTF-8 inputs and a structure-aware Rust/Verus cheat generator) ran
  `1,002,935` executions in `61s` (`16,441` exec/s, `cov: 5,539`, `ft: 18,802`,
  `corp: 1,912`, `0` crashes/bypasses).
- **Branch-coverage gate (`SPIKE-05`, `FAB-05`):** `just coverage`,
  `scripts/hooks/pre-push`, and `.github/workflows/ci.yml` (`coverage` job)
  invoke `scripts/check-coverage`, running `cargo +nightly-2026-09-03 coverage`
  (`1.100.0-nightly >= 1.99.1`, `cargo-llvm-cov 0.8.7` + `nextest --branch`)
  and mechanically enforcing **100.00% across all 4 axes** (`0` missed regions,
  functions, lines, and **branches** — fail-closed on the `TOTAL` summary row
  because `cargo-llvm-cov 0.8.7` has no `--fail-uncovered-branches` flag;
  observed total: `35,826` regions, `2,374` functions, `25,879` lines, `1,488`
  branches, `0` missed). `crates/vs-macros/` is explicitly excluded via
  `--ignore-filename-regex` in `.cargo/config.toml` because proc-macro code
  executes inside `rustc` during expansion rather than inside test binaries,
  and is gated instead by `just mutants` (`133/133` mutants, `0` missed) and
  its macro/compile-fail test suite. `vs-core` enables
  `#![cfg_attr(coverage_nightly, feature(coverage_attribute))]` exclusively
  under `cfg(coverage_nightly)` (inactive under stable `1.99.1` and Verus).
  `scripts/verify` mechanically bans `#[coverage(off)]` (direct or inside
  `cfg_attr`) everywhere across `crates/`, `src/`, and `tests/verus_downstream`
  except the single exact audited Layer 0 item `unwrap_proved_some` in
  `crates/vs-core/src/kernel/laws.rs`, whose `None` branch carries
  `requires opt.is_some()` and `assert(false)`.
- **Layer 4 construction discipline:** `scripts/verify` mechanically bans any
  call, path, or import of `from_proven` anywhere under
  `crates/vs-core/src/boundary/`; every Layer 4 adapter converges on
  Verus-verified Layer 0–2 entry points.

## 2. Verified Executable Code

### Layer 0 Microkernel (`L0-02`, `L0-03`, `L0-04`)

- `crates/vs-core/src/kernel/sealed.rs`: sealed Layer 0 supertraits
  `PureSealed<T>` and `EdgeSealed<T, W>` preventing downstream crates from
  forging `PureFilter` or `Implies` edges in ordinary non-Verus builds.
- `crates/vs-core/src/kernel/traits.rs`: `Model`, `StableModel`,
  `VerifiedClone`, `VerifiedEq`, `VerifiedOrd`, `Opaque<T>` (`Copy`-only
  `StableModel` and `VerifiedClone`, blocking owned interior-mutability types
  such as `Opaque<Cell<i32>>` at compile time while consumers must still uphold
  the documented contract against wrapping shared references to interior-mutable
  state such as `&Cell<T>` or `&Atomic*`, since stable Rust has no `Freeze`
  trait), `SpecRule<T>`, `Rule<T>`
  (authoritative `refine` and `accepts`), `Check<T>`, and library-owned
  `Filter<P>`.
- `crates/vs-core/src/kernel/laws.rs`: sealed `PureFilter<T>`, sealed
  `Implies<T, W>`, proof-carrying `Rejected<T, R>` (`wf`, `new`, `into_err`),
  `VerifiedErrorMapper<T, R>`, and the single Layer-0 proved-dead helper
  `unwrap_proved_some<T>`.
- `crates/vs-core/src/kernel/carrier.rs`: `Refined<T, R>` (`wf`,
  `from_proven`, `try_new`, `as_inner`, `into_inner`, `lemma_carried`,
  `weaken` forcing `EdgeGate`, `try_weaken`, `try_map` with explicit
  `#[trigger]` and no `T: 'static`, `try_reserve_vec`,
  `push_vec_within_capacity`, `VerifiedClone`, `VerifiedEq`, `VerifiedOrd`,
  `PartialEqSpecImpl`/`PartialOrdSpecImpl`/`OrdSpecImpl`, `Clone`, `Copy`,
  `AsRef<T>`, and manual pass-through formatting/hashing/comparison impls).
- `crates/vs-core/src/kernel/carriers.rs`: `Model`, `StableModel`,
  `VerifiedClone`, and scalar `VerifiedEq`/`VerifiedOrd` impls for built-in
  carriers (integers, `NonZeroUsize`, `bool`, `char`, `f32`/`f64` omitting
  `VerifiedEq`/`VerifiedOrd`, `String`/`&str`/`Box<str>`/`Cow<'_, str>`,
  `Duration`, `IpAddr`/`SocketAddr`, `Vec<T>`, `BTreeMap<K, V>`, `Option<T>`,
  and tuples `2..=8`).
- **Verbatim `docs/ARCHITECTURE.md` blocks:** `scripts/verify` extracts and
  Verus-verifies all 7 verbatim Rust blocks across `ARC-L0-01` (3 blocks),
  `ARC-L0-02` (1 block), `ARC-L1-01` (1 block), `ARC-L1-04` (1 block), and
  `ARC-L2-02` (1 block) on every run. The `BOOT-02` sentinel proof has been
  retired.
- **Mutation-testing note:** `cargo-mutants` skips `syn` macro invocations
  (`verus! { ... }`), reporting `0 mutants` on files whose executable bodies
  live inside `verus!`. Non-macro modules remain covered by `cargo-mutants`,
  while executable `verus!` bodies are covered by `cargo-verus-mutants`
  (`just verus-mutants`) alongside Z3 contract discharge and 100% 4-axis branch
  coverage (`just coverage`).

### Layer 1 Composition and Heterogeneous Error Lifts (`L1-00`)

- `crates/vs-core/src/composition.rs`: homogeneous `And`, `Or`, n-ary `All`
  and `Any` (`2..=8`), sealed `PipelineCompatible` (blanket proved impl for
  right-hand `PureFilter`, statically rejecting non-idempotent
  `And<LenChars<3, 3>, Trim<NonEmpty>>`), sealed `OrCompatible`, proof-carrying
  `MapErr` (`try_new_refined` constructing `Rejected<T, R>` solely on `Err`),
  and coherence-safe zero-sized `ErrorLift` markers (`IdLift`, `LiftErr`,
  `AndLift`, n-ary `AllLift` `2..=8`).

### Layer 1 Numeric and Finite-Index Primitives (`L1-01`)

- `crates/vs-core/src/primitive/numeric.rs`: verified `Numeric` trait over
  `i8..=i128`, `u8..=u64`, `isize`, `usize`, and `NonZeroUsize` (excluding
  `u128`), `NumericError`, sealed carrier-width gates (`PointerWidthFitsI128Gate`,
  `WithinGate`, `AtLeastGate`, `AtMostGate`, `GreaterThanGate`, `LessThanGate`,
  `EqualToGate`), pure-filter rules `Within`, `AtLeast`, `AtMost`,
  `GreaterThan`, `LessThan`, `EqualTo`, boolean numeric combinators `Not` and
  `Xor`, aliases `NotEqualTo`, `NonZero`, `Positive`, `Negative`, and `const`
  constructors (`try_new_i8`..`try_new_usize`).
- `crates/vs-core/src/primitive/index.rs`: `usize`-native `IndexBelow<N>`
  (sealed `IndexBelowGate<N>` rejecting `N == 0`), `IndexError`,
  `const try_new`, proof-preserving `checked_add` and `checked_sub`, and
  Z3-proved panic-free array indexing `get_from` / `get_mut_from` on `[T; N]`.

### Layer 1 Core `ClosedSet`, Bit Floats, Pure Engines, and `macros_core`

- `crates/vs-core/src/primitive/closed_set_core.rs`: `ClosedSet` trait with
  single authoritative `members()` table linked pointwise to `spec_members()`,
  total `member_at`, `lemma_table_wf`, `lemma_bijection`, `index_of`,
  `as_str`, `ClosedSetTableError`, and `verify_table` for hand-written
  non-Verus implementations.
- `crates/vs-core/src/primitive/float_bits.rs`: `NonNanCanonicalF64` bit-level
  IEEE-754 `f64` non-NaN check, `-0.0 -> +0.0` canonicalisation, and total
  order over `u64` bits feeding Layer 2 `Schema` with zero Layer 4 dependency.
- `crates/vs-core/src/primitive/pure_engines.rs`: unconditional default-feature
  verified engines `BoundOrderGate`, `StreamingSeqBound`, `StreamingMapBound`,
  `HttpUrlLenGuard`, `DateDaysBound`, `DateTimeTicksBound` (`2_000_000_000`
  ticks/sec order isomorphism), and `DecimalRangeBound` / `ScaledDecimal` /
  `mantissa_digits`.
- `crates/vs-core/src/macros_core.rs`: Layer 1 declarative `record_core!`
  expanding strictly to Layer 0 (`Refined`, `Check`, `Filter`, `Model`,
  `StableModel`, optional `verified(Clone, Eq, Ord)`), enabling Layer 2
  `LenBound` and `CharRange` acyclically.

### Layer 1 String Grammar and Canonicalising Transformers (`L1-02`)

- `crates/vs-core/src/primitive/string.rs`: sealed `StrCarrier` and
  `OwnedStrCarrier` (no `'static`), pure-Verus lexicographic `VerifiedEq` /
  `VerifiedOrd` across `String`, `&str`, `Box<str>`, and `Cow<'_, str>`,
  `StringError` / `SpecStringError`, `LenGate` / `CharCodeGate` / `EvenHexLenGate`,
  `CharPredicate`, `RejectsTrimWhitespace`, `CharStableUnderAsciiLowercase`,
  `CharStableUnderAsciiUppercase`, all verified scalar-range ASCII/ident/
  control/combinator predicates, unconditional dep-free `PrintableLine` /
  `PrintableMultiline`, `LenChars`, `LenBytes`, `NonEmpty`, `EachChar`,
  `FirstChar`, `BoundedLine`, `BoundedText`, `#[cfg(feature = "hex")]`
  `HexChar` / `HexFixedLower` / `HexFixedAny` / `HexFixedNormalized`, and
  broadcast `lemma_ascii_bytes_eq_chars`.
- `crates/vs-core/src/transform.rs`: pure-Verus `Trim<R>`, owned/CoW
  `AsciiLowercase<R>` and `AsciiUppercase<R>` (excluding `&str`),
  concrete-carrier `PreservesTrimmed` / `PreservesAsciiLowercase` /
  `PreservesAsciiUppercase` covering library pure rules, `Filter<P>`,
  combinators (`And`, `Or`, `All`, `Any`, `MapErr`, `LiftErr`, `AndLift`,
  `AllLift`), and stacked transformers with inner-rule propagation, plus
  proved `StableUnderTrim` / `StableUnderAsciiLowercase` /
  `StableUnderAsciiUppercase`.

### Layer 1 Collections (`L1-03a`)

- `crates/vs-core/src/primitive/collection.rs`: `VerifiedEq` and `VerifiedOrd`
  for `Vec<T>` (lexicographical over `Seq<T::M>`, no `T: 'static`),
  `CollectionError<EI>`, `CollectionLenLift`, `AndCollection<A, B, EI>`,
  `PushError<P>`, `LenItems<MIN, MAX>` (with sealed `MIN <= MAX` compile-time
  `LenItemsGate`), `NonEmptyVec<MAX>`, `AllItems<R>` (deep elementwise
  canonicalisation and first-failing-index error), `KeyFn<T>`, `IdentityKey`,
  `UniqueByKey<K>`, `Distinct`, `Sorted<K>`, `ItemPredicate<T>`, `NoneOf<P>`,
  `AnyOf<P>`, sealed `StableUnderElementMap` + `Refined::map_items`, sealed
  `NonEmptyCollection` + panic-free `first`/`last`/`split_first`, and
  unwind-safe checked `&mut self` `try_push`/`try_extend` proving
  `final(self).model() == old(self).model()` on every capacity-overflow and
  allocator-failure path.

### Layer 1 Duration, Net, and RelativePath (`L1-04b`)

- `crates/vs-core/src/primitive/duration.rs`: `VerifiedEq` and `VerifiedOrd`
  for `core::time::Duration` (proved purely over `trusted_std`'s
  `duration_as_secs` + `duration_subsec_nanos`, zero new TCB bridges), lossless
  `u128 -> (u64, u32)` conversion (`nanos_to_secs_subsec` and
  `checked_duration_from_nanos`), sealed compile-time gates
  `DurationBoundGate<NANOS>` and `DurationRangeGate<MIN_NANOS, MAX_NANOS>`, and
  pure-filter rules `DurationAtLeast`, `DurationAtMost`, and `DurationInRange`
  (delegating via `And`).
- `crates/vs-core/src/primitive/net.rs`: `VerifiedEq` and `VerifiedOrd` for
  `core::net::IpAddr` and `core::net::SocketAddr` (proved purely over
  `trusted_std`'s `ip_to_octets`, `socket_addr_ip`, `socket_addr_port`,
  `socket_addr_flowinfo`, and `socket_addr_scope_id`; `FIX-03` upgraded
  `SocketAddr::Model` to the bijective `SocketAddrModel` enum
  `V4 { ipv4, port } | V6 { ipv6, port, flowinfo, scope_id }`, matching Rust
  `std`'s exact `PartialEq`/`Ord` order
  `V4(ip, port) < V6(ip, port, flowinfo, scope_id)` and eliminating invalid
  IPv4 `flowinfo`/`scope_id` specification states), and pure-filter rules
  `NonLoopback`, `NonUnspecified`, `NonMulticast`, and
  `HostPort<R: PureFilter<IpAddr>>` (returning `raw` untouched so ports, IPv6
  flow info, and scope IDs are preserved without `set_ip` bridges).
- `crates/vs-core/src/primitive/path.rs`: `RelativePath` and
  `NormalRelativePath` (`DOG-06`) pure filters over `String`, `&str`, and
  `Cow<'_, str>` proving exact 4-stage precedence (empty -> left-to-right
  control-char/backslash UTF-8 byte-offset scan -> Unix `/` and Windows drive
  `X:` root checks -> left-to-right `/` segment scan rejecting `..` / empty
  segments, admitting `.` in `RelativePath` and rejecting `.` as
  `PathError::CurrentDir` in `NormalRelativePath`), plus the formal
  mixed-failure witness `"/a\\b"` -> `Backslash { offset: 2 }` and pure-Verus
  sealed `Implies<S, RelativePath>` weakening for `NormalRelativePath` with
  zero TCB.

### Layer 1 `BTreeMap` Laws, Rules, and Heterogeneous Lifts (`L1-03b`)

Implemented in `crates/vs-core/src/primitive/map.rs` (with proof and runtime
witnesses in `crates/vs-core/src/primitive/map_witnesses.rs`, retiring the
throwaway `SPIKE-04` prototype):

- `VerifiedBTreeKey`: pure-Verus order-authority contract connecting
  `Ord::cmp_spec` (`vstd::laws_cmp::obeys_cmp` +
  `vstd::laws_eq::obeys_concrete_eq`) to `VerifiedOrd::spec_lt`, deriving
  `K::model()` injectivity, exact `btree_map_model` lookup correspondence, and
  `m.model().len() == m@.len()`. Implemented for integers (`i8..=i128`,
  `isize`, `u8..=u64`, `usize`), `Option<K>`, tuples `2..=8`, and
  `Refined<K, R>` (via verified `PartialEqSpecImpl`/`PartialOrdSpecImpl`/
  `OrdSpecImpl` on `Refined` in `kernel/carrier.rs`).
- Lexicographical `VerifiedEq` and `VerifiedOrd` for `BTreeMap<K, V>` over
  sorted `(K, V)` pairs with zero `Clone` bounds on `K` or `V`.
- Existence and uniqueness proofs for `spec_sorted_keys::<K>(dom)`,
  `spec_first_bad_key_index`, and `spec_first_bad_value_index`.
- Map rules with zero `Clone` bounds on `K` or `V`: `LenEntries<MIN, MAX>`
  (enforcing `MIN <= MAX` via sealed `BoundOrderGate` + `PureFilter`),
  `AllKeys<R: PureFilter<K>>` (pure filter rejecting key-collision
  canonicalisation and reporting exact 0-based ascending sorted-order error
  indices), and `AllValues<R: Rule<V>>` (owned-map traversal over
  `trusted_std::btree_map_pop_first`, preserving exact key set, pointwise value
  canonicalisation, and `PureFilter` when `R: PureFilter<V>`).
- Coherence-safe heterogeneous error plumbing: `MapError<EK, EV>` (injective
  `Model`), zero-sized `ErrorLift` markers (`MapLenLift`, `MapKeyLift`,
  `MapValLift`, coexisting with `IdLift` at `Infallible`), and `AllMap` for
  2-tuple and 3-tuple map compositions (including canonicalising value rules).
- Toolchain note: pinned `vstd = 0.0.0-2026-11-01-0251` supplies `OrdSpecImpl`
  for integers, tuples, `&T`, and `Option<T>`, while local structs (including
  `Refined<K, R>`) can implement `OrdSpecImpl` in pure Verus. `NonZero<T>`
  (`NonZeroUsize`), `String`, `&str`, `char`, and `bool` currently lack
  `OrdSpecImpl` in `vstd` (`vstd/std_specs/nonzero.rs` omits `OrdSpecImpl` due
  to the `Destruct` bound), so `NonZeroUsize` cannot satisfy `obeys_cmp`
  without an external spec.

### Layer 1 Sealed Implications and Single-Sided Weakening (`L1-05`)

Implemented in `crates/vs-core/src/implies.rs` (with Verus and runtime
witnesses in `crates/vs-core/src/implies_witnesses.rs` and updated production
`SPIKE-02` witnesses in `crates/vs-core/src/string_witnesses.rs`, retiring the
superseded `spike02_witnesses.rs` prototype):

- Sealed `Implies<T, W>` edges with matching compile-time `EdgeGate` assertions
  for numeric range narrowings (`Within`, `AtLeast`, `AtMost`, `GreaterThan`,
  `LessThan`, `EqualTo`, and `Not<EqualTo<N>>` / `NonZero`), cross-shape
  numeric narrowings (`GreaterThan -> AtLeast`, `LessThan -> AtMost`,
  `AtLeast -> GreaterThan`, `AtMost -> LessThan` with target carrier-width
  checks and overflow-safe `checked_sub(1)` / `checked_add(1)` const gates),
  string length and non-empty edges (`LenChars`, `LenBytes`, `NonEmpty`),
  transformer congruence (`Trim`, `AsciiLowercase`, `AsciiUppercase`),
  collection and map narrowings (`LenItems`, `AllItems`, `LenEntries`,
  `AllKeys`, `AllValues`), duration narrowings (`DurationInRange`,
  `DurationAtLeast`, `DurationAtMost`), and pure `And` / `AndLift` congruence.
- Unconditional `project_left` (via `PipelineCompatible`) and `project_right`,
  plus single-sided `weaken_left` and `weaken_right` on
  `Refined<T, And<A, B>>` and `Refined<T, AndLift<A, LA, B, LB, E>>`.
- Production `SPIKE-02` `AllItems<Trim<NonEmpty>>` deep-model and round-trip
  idempotence witnesses now execute against the production `AllItems` and
  `Trim` rules directly.

### Layer 2 Self-Hosted Algebra (`L2-01a`, `L2-01b`, `L2-02a`, `L2-02b`, `L2-03`)

- `crates/vs-core/src/algebra/len_bound.rs`: `LenBound` and `LenBoundError`
  built via Layer 1 `record_core!` (`lo <= hi`, `VerifiedClone`, `VerifiedEq`,
  `VerifiedOrd`), plus verified `exact`, `up_to`, `unbounded`, `contains`,
  `is_subset_of`, exact panic-free `intersect`, and lattice-join `hull`.
- `crates/vs-core/src/algebra/char_range.rs`: `CharRange` and `CharRangeError`
  built via Layer 1 `record_core!` (`lo <= hi`, `VerifiedClone`, `VerifiedEq`,
  `VerifiedOrd`), verified surrogate-gap-aware `char_succ`
  (`U+D7FF -> Some(U+E000)`, `U+10FFFF -> None`) and `char_pred`
  (`U+E000 -> Some(U+D7FF)`, `U+0000 -> None`) with partial-inverse proofs over
  existing `trusted_std::char_from_u32` (zero new TCB bridges), `single`,
  `full`, `contains`, exact `intersect`, `is_adjacent_or_overlapping`, and
  exact `merge_if_touching`.
- `crates/vs-core/src/algebra/char_set.rs`: self-hosted canonical non-empty
  `CharSet` (`#[repr(transparent)]` over Layer 0
  `Refined<Vec<CharRange>, CanonicalCharRanges>` combining
  `StrictlySeparatedRanges` and `LenItems<1, 556_032>` via `AndLift`, with
  zero new TCB bridges), proved sharp pigeonhole range bound
  (`MAX_CHAR_SET_RANGES == 556_032` via `spec_scalar_ordinal`), pure filter
  `StrictlySeparatedRanges` + `NotStrictlySeparatedError` enforcing
  surrogate-gap-aware separation (`spec_strictly_separated` via `char_succ`)
  and rejecting post-`char::MAX` ranges, canonical uniqueness
  (`lemma_canonical_unique`, `lemma_charset_extensional`), `try_new`,
  `from_range`, `single`, `full`, confluent `from_ranges`, `as_ranges`,
  total `first_range`/`last_range`, `O(log n)` `contains`, exact confluent
  `union`/`intersection`/`difference`/`complement`/`is_subset_of`, exact
  `O(1)` least-non-member `complement_sample`, human-readable `Display`, and
  `Model`/`StableModel`/`VerifiedClone`/`VerifiedEq`/`VerifiedOrd`.
- `crates/vs-core/src/algebra/schema.rs`: sealed regime-typed canonical schema
  engine replacing and retiring throwaway
  `crates/vs-core/src/spike03_witnesses.rs` with zero new TCB bridges and zero
  new `coverage(off)` annotations: sealed `IntInterval` (`lo <= hi`, covering
  integer, duration, date, and datetime regimes), sealed `DecimalBound` /
  `DecimalInterval` (`FAB-03`: per-endpoint canonically reduced decimal bounds
  ordered overflow-free via Layer 1 `ScaledDecimal::cmp_value`, with
  Verus-proved structural associativity
  `lemma_decimal_interval_intersect_assoc`, commutativity, and idempotence),
  sealed `FloatInterval` over Layer 1 `NonNanCanonicalF64` (no `NaN`, canonical
  `-0.0 -> +0.0`, `lo <= hi`), wrapped `ScalarInterval`, opaque `LabelSet`
  (`len >= 1`, strictly sorted, `O(log n)` `contains`, exact two-pointer
  `intersect` linked to `spec_labelset_intersect`), opaque recursive
  `BranchList` (`BranchKind`, `len >= 2`, flat, strictly sorted under concrete
  non-trait `spec_schema_lt`), sealed `Schema` with explicit `Schema::Empty`
  (with `FIX-02`, `FM-02`, and `FAB-03` enforcing complete recursive
  `SpecSchema::is_canonical` in `Schema::wf` and `BranchList::wf`, including
  `spec_scalar_interval_valid`, `spec_label_set_valid`, pairwise
  `spec_schemas_incompatible` checked by `schemas_incompatible_exec` in
  `BranchList::try_new`, cascading re-scan fusion in
  `spec_intersect_push_atomic_scan` / `intersect_push_atomic_exec`, cross-unit
  `Str` disjoint collapse (`4 * c_hi < b_lo` or `b_hi < c_lo`, disjoint
  alphabets) plus pure-ASCII exact fusion in both spec and exec, and collapsing
  uninhabited `Collection` / `Canonicalized` nodes and `hi == 0` collections
  via `spec_collection` / `spec_canonicalized`), borrowed `SchemaView`,
  human-readable `Display`, canonical `Eq`/`Ord`/`Hash`/`Clone`, total
  panic-free `union`/`union_pair`/`intersect`/`intersect_nonempty`/
  `intersect_many` proved exact against `spec_schema_union` and
  `spec_schema_intersect*` (with unconditional
  `lemma_spec_schema_union_denotes`, `lemma_spec_schema_intersect_denotes`,
  `lemma_spec_schema_intersect_nonempty_denotes`, explicit smart-constructor
  canonical-preservation proofs `lemma_spec_int_interval_canonical` /
  `lemma_spec_string_canonical` / `lemma_spec_collection_canonical` /
  `lemma_spec_canonicalized_canonical` / `lemma_spec_schema_union_canonical` /
  `lemma_spec_schema_intersect_canonical`, and algebraic idempotence theorems
  `lemma_spec_schema_union_idempotent` and
  `lemma_spec_schema_intersect_idempotent`), `SchemaValue` (including
  `spec_in_domain` carrier-domain representability), verbatim `ARC-L2-02`
  `SchemaRule`, `SchemaInterval` + `integer_interval_from_bounds` +
  `duration_interval_from_bounds`, `SchemaChar` (`Option<CharSet>` so empty
  character differences remain total while preserving `CharSet`'s non-empty
  invariant), ledgered `uninterp` `spec_regex_denotes` (keeping regex
  denotation in Layer 4 TCB), and `AdmittedSet` / `DescribeAdmitted` /
  `DescribeOpaque` / `admitted_set!` autoref residual reporting.
- `crates/vs-core/src/algebra/schema_rules.rs` (`L2-02b`): machine-checked
  `SchemaRule::lemma_schema_exact`
  (`SpecSchema::denotes(T::to_schema_val(v)) <==> Self::spec_carried(v)` for
  all `v` in `T::spec_in_domain`) across every Layer 1 structural rule family
  with zero `assume`/`admit`/`external_body`, zero new TCB bridges, and zero
  new `coverage(off)` annotations: pure-ghost capability traits
  (`IntSchemaValue`, `StrSchemaValue`, `SchemaEqValue`, `SchemaOrdValue`);
  De Morgan `CharSet` algebra (`spec_charset_complement`,
  `spec_charset_difference`, `spec_charset_union`); numeric bounds and
  combinators (`AtLeast`, `AtMost`, `Within`, `GreaterThan`, `LessThan`,
  `EqualTo` implementing both `SchemaRule` and `SchemaInterval`, covering
  `Positive` and `Negative`, plus `Not` covering `NotEqualTo`/`NonZero` and
  `i128::MIN`/`i128::MAX` extremes, and flat canonical `Xor`); duration bounds
  (`DurationAtLeast`, `DurationAtMost`, `DurationInRange`); `SchemaChar` for
  all 16 unconditional predicates (`Ascii`, `AsciiGraphic`, `AsciiAlphabetic`,
  `AsciiAlphanumeric`, `AsciiUppercase`, `AsciiLowercase`, `AsciiDigit`,
  `IdentChar`, `IdentStart`, `IdentDashChar`, `NonControl`, `PrintableLine`,
  `PrintableMultiline`, `CharLiteral`, `CharEither`, `CharExcept`) plus
  `#[cfg(feature = "hex")]` `HexChar` / `HexLowerChar`; string grammar rules
  (`LenChars`, `LenBytes`, `NonEmpty`, `EachChar`, `FirstChar`, covering
  `BoundedLine` and `BoundedText`, plus `#[cfg(feature = "hex")]`
  `HexFixedLower`, `HexFixedAny`, `HexFixedNormalized`); collection rules
  (`LenItems` / `NonEmptyVec`, `AllItems`, `Distinct`,
  `UniqueByKey<IdentityKey>`, `Sorted<IdentityKey>`, covering `AndCollection`);
  compositions (`And`, `Or`, `All` `2..=8`, `Any` `2..=8`, `LiftErr`,
  `AndLift`, `AllLift` `2..=8`, `MapErr`); and canonicalising string
  transformers (`Trim`, `transform::AsciiLowercase`,
  `transform::AsciiUppercase`) across all supported carriers. Intentionally
  absent, frozen, and opaque families (`VS-SCH-01`) — `IndexBelow`,
  `NonLoopback` / `NonUnspecified` / `NonMulticast` / `HostPort`,
  `RelativePath`, custom-key `UniqueByKey<K>` / `Sorted<K>` (`K != IdentityKey`),
  `NoneOf` / `AnyOf`, `BTreeMap` rules (`LenEntries`, `AllKeys`, `AllValues`,
  `AllMap`), `Filter<Check>`, hand-written `Rule` implementations, and Layer 4
  TCB rules — deliberately omit `SchemaRule`, and `admitted_set!` gracefully
  falls back to `"opaque (hand-written refine)"` for all of them.
- `crates/vs-core/src/algebra/size_profile.rs`: `SizeProfile` wrapping
  `LenBound` (`#[repr(transparent)]`) so inverted sizing bands are statically
  unrepresentable, with `FULL_BOUNDARY`, `small_valid`, `from_bound`,
  `try_bounded`, `band`/`min_len`/`max_len`, verified subset-preserving
  `clamp_bound`, and `Model`/`StableModel`/`VerifiedClone`/`VerifiedEq`/`VerifiedOrd`.
- `crates/vs-core/src/algebra/closed_set_error.rs`: self-hosted
  `ClosedSetError<E: ClosedSet>` (`#[repr(transparent)]` over
  `Refined<String, LenChars<0, 64>>` + zero-sized `RuleMarker<E>`, zero
  redundant slice state), verified UTF-8-safe scalar-prefix truncation
  `truncate_char_prefix` (zero TCB bridges, exact prefix preservation),
  verified `parse_closed_set` with exact `as_str` round-trip proof,
  `Model`/`StableModel`/`VerifiedClone`/`VerifiedEq`/`VerifiedOrd`, and
  bounded monomorphic `Display` formatting (`<= 8` listed members + overflow
  count).
- `crates/vs-core/src/algebra/total_map.rs`: self-hosted
  `TotalMap<K: ClosedSet, V>` and `TotalMapError<K>` with
  `#[verifier::type_invariant]` enforcing `values@.len() == K::spec_members().len()`,
  zero new TCB bridges, `O(1)` verified `get` and `Index<K>` (via `IndexSpecImpl`
  with `index_req == true`), `members()`-scanning `try_get` defending
  specifically against faulty hand-written `index_of` callbacks (proved
  `Some(self.get(key))` under `obeys_concrete_eq::<K>()`), single-pass bounded
  `try_new` (terminating in `<= |K| + 1` steps even on infinite iterators,
  rejecting duplicates immediately and first missing key in declaration order),
  `from_fn`, `map`, `zip` (routing the proved-non-empty second iterator step
  through Layer 0's `unwrap_proved_some`), `values`, `into_values`, `iter` /
  `TotalMapIter`, verified pointwise product `PartialOrd` + `pointwise_cmp`,
  and `Model`/`StableModel`/`VerifiedClone`/`VerifiedEq`/`VerifiedOrd`
  (lexicographical total order in declaration order).

### Layer 3 Dual-Target `refinement!` Macro (`L3-01`)

Implemented in `crates/vs-core/src/macros/refinement.rs` (with proof and runtime
witnesses in `crates/vs-core/src/macros/refinement_witnesses.rs`, integration
tests in `tests/{smart_constructor_newtype,flat_domain_error,transformer_newtype,adoption_ergonomics}.rs`,
and downstream Verus witnesses in `tests/verus_downstream/src/lib.rs` and
`tests/verify_gate.rs`):

- **Two-tier Verus specs (`ARC-L3-01`, `VS-VERUS-03`):** Tier 1 promotes the
  5-phase CPS TT-matcher (`@split_rule` handling nested `>>` / `>>>` closes
  including inside tuple groups, `@parse_rule` AST builder, `@emit_canon` /
  `@emit_admits` / `@emit_carried` flat generators, and `@is_ascii_rule` static
  analysis) across all Layer 1 primitives, combinators, and transformers,
  emitting flat `spec_admits`, `spec_canon`, `spec_carried`, proved equivalence
  lemmas (`lemma_flat_spec_equiv`), and pure spec-level
  `broadcast proof fn lemma_carried_derived` for all-ASCII rules. Tier 2 falls
  back cleanly to trait-projected `SpecRule<Inner>` specs and
  `lemma_reveal_spec` for opaque type aliases (`Positive`, etc.) and custom
  rules (`Filter<Check>`, hand-written `Rule`).
- **Biconditional `try_new` and Z3-proved dead error arms (`VS-CORE-05`,
  `VS-VERUS-05`):** simple and error-block forms wrap `Refined<Inner, Rule>`
  uniformly with `from_refined`, `as_refined`, `into_refined`, `as_inner`,
  `into_inner`, default `AsRef<Inner>` (suppressed automatically whenever one
  or more explicit `impl AsRef<Target>;` clauses such as `impl AsRef<str>;` are
  declared so unannotated `.as_ref()` resolves without `E0282`/`E0283`,
  `DOG-04`), concrete `TryFrom<Inner>`, opt-in `Display`, `TryFrom<&str>`,
  `verified(Clone, Eq, Ord)`, and optional
  `const try_new` (auto-resolved for `Within` / `IndexBelow` or explicit
  `const try_new = path;`). Error blocks route construction through
  `MapErr::try_new_refined` (pure Verus in `crates/vs-core/src/composition.rs`)
  and `VerifiedErrorMapper`, forbid `_` wildcards across all `|`-separated
  `unreachable` arms, and route partial error mappings through Layer 0's audited
  `unwrap_proved_some` (zero `unreachable!()` and zero new `coverage(off)`).
  `crates/vs-core/src/implies.rs` adds the sealed `MapErr<R, M>: Implies<T, R>`
  edge (`EdgeGate = AlwaysValidGate`), and `kernel/carrier.rs` adds pure ghost
  `Refined::lemma_carried` so downstream `refinement!` expansions discharge
  their carrier postconditions cleanly without exposing `Refined::wf`.
- **Cross-module weakening & hygienic imports (`VS-API-02`, `VS-VERUS-04`):**
  `weaken [name] => Target;` delegates to `Target::from_refined(self.0.weaken())`
  and `try_weaken [name] => Target;` delegates to `Target::try_new(self.into_inner())`
  without naming or accessing `Target`'s rule or private field. All Verus
  imports route hygienically through `$crate::__vstd`, and feature dispatch
  hooks invoke `$crate::__vs_emit_serde!` (`L4-01`, active under `serde`) and
  `$crate::__vs_emit_proptest!` (`L4-02`, active under `proptest`), expanding
  to no-ops when their respective features are disabled.
- **Downstream verification & negative control (`VS-VERUS-04`, `VS-VERUS-05`,
  `FIX-04`):** `tests/verus_downstream` verifies all **11/11** public macros
  (`vs::refinement!`, `vs::record!`, `vs::closed_set!`, `vs::duration!`,
  `vs::date!`, `vs::float_range!`, `vs::decimal!`, `vs::define_pattern!`,
  `vs::admitted_set!`, `vs::serialize_flat!`, and `vs::deserialize_rule!`) plus
  `vs_core::refinement!` (nested `>>>` flat specs, ASCII broadcast, partial
  error blocks, cross-module `weaken`, Tier-2 alias) under both `default` and
  `--all-features` via `scripts/verify`, with zero mirrored Cargo features.
  `refinement!` total and partial error blocks route serde ingress through
  `DeserializeRule::deserialize_refined_with_err` + `MappedWireError` so
  streaming DoS caps are preserved while emitting mapped flat domain errors.
  `tests/verify_gate.rs` includes a two-stage dead-arm negative proof control
  (`downstream_rejects_unsound_unreachable_arm_in_verus_after_cargo_check`)
  confirming ordinary `cargo check` succeeds while Verus rejects putting a
  reachable error variant into `unreachable`.
- **TCB & coverage discipline:** zero new TCB bridges in `trusted_std.rs` and
  zero new `coverage(off)` annotations.

### Layer 3 Dual-Target `record!`, `closed_set!`, and Codec Macros (`L3-02`)

Implemented in `crates/vs-core/src/macros/record_closed_set.rs` (with proof and
runtime witnesses in `crates/vs-core/src/macros/record_closed_set_witnesses.rs`,
integration tests in `tests/{closed_set,total_map,record_macro}.rs`, and
downstream Verus witnesses in `tests/verus_downstream/src/lib.rs`):

- **Dual-target `record!` (`ARC-L3-02`, `VS-API-03`, `VS-VERUS-03`):** extends
  Layer 1 `record_core!` (`Check` + `Filter<Error>` + `Model` + `StableModel`,
  pure single-source `rule(...)` and split `exec_rule`/`spec_rule`/`proof_equiv`
  escape hatch, optional `verified(Clone, Eq, Ord)`, all visibilities, and
  arities `2..=8`) with `from_refined`, `as_inner`, and `into_inner` carrier
  bridges plus feature-selected flat `serde` (`__vs_emit_serde!(record_fields ...)`)
  and `proptest` (`__vs_emit_proptest!(record ...)`) dispatch. `macros_core.rs`
  now relies directly on `Refined`'s type invariant via `self.0.lemma_carried()`
  (matching `refinement!`), allowing `#[derive(Clone)]` on non-`Copy` records
  (such as `Vec<T>` and `String` fields) to verify cleanly under Verus.
  `feature_dispatch.rs`'s `record_fields` codec adds field-level `Serialize` /
  `Deserialize<'de>` `where` bounds, hygienic `__vs_*` visitor locals, and
  (`FIX-04`) trailing sequence element rejection in `visit_seq` via
  `IgnoredAny` and `invalid_length`.
- **Dual-target `closed_set!` (`ARC-L3-02`, `VS-PRIM-06`, `VS-VERUS-04`):**
  generates the closed unit-variant enum, `Model` / `StableModel` /
  `VerifiedClone` / `VerifiedEq` / `VerifiedOrd`, `ClosedSet` (`members`,
  `member_at`, O(1) `index_of` and `as_str`, plus Z3-discharged `lemma_table_wf`
  via `vstd::string::axiom_new_strlit_view_id` and `lemma_bijection` with zero
  `assume`/`admit`/`external_body`), declaration-time `const _: () = assert!(...)`
  duplicate-wire rejection via structural `__closed_set_wires_unique` (without
  any `Gate` axiom), inherent `COUNT`, verified `parse` returning Layer 2
  `ClosedSetError<Self>`, verified `schema() -> Schema` proving exact denotation
  against `spec_closed_set_parse`, `FromStr`, `TryFrom<&str>`, `Display`,
  `AsRef<str>`, and feature-selected `serde` / `proptest` dispatch.
- **`deserialize_rule!` and `serialize_flat!` (`ARC-L3-02`, `ARC-MIG-01`,
  `VS-CORE-04`, `VS-CORE-06`):** feature-gated under `#[cfg(feature = "serde")]`;
  `deserialize_rule!` stamps `parse_then_refine` `DeserializeRule<'de, Carrier>`
  impls without requiring `Carrier: 'static` (supporting borrowed `&'de str`
  carriers alongside owned carriers), and `serialize_flat!` is preserved
  verbatim for hand-written wrapper types.
- **Downstream verification (`VS-VERUS-04`):** `tests/verus_downstream`
  verifies `vs::record!` (both pure single-source and split loop-based
  `exec_rule`/`spec_rule`/`proof_equiv` with non-`Copy` `#[derive(Clone)]`) and
  `vs::closed_set!` (shared-prefix wire strings, `parse`/`as_str` round-trip,
  exact `schema()` denotation, and panic-free `TotalMap`) under both `default`
  and `--all-features` via `scripts/verify`.
- **TCB & coverage discipline:** zero new TCB bridges in `trusted_std.rs` and
  zero new `coverage(off)` annotations.

### Layer 3 Feature Dispatch and Compile-Time Literal Proc-Macros (`L3-00`, `L3-03`)

- `crates/vs-core/src/macros/feature_dispatch.rs`: `#[doc(hidden)]`
  `__vs_emit_serde!` and `__vs_emit_proptest!` dispatch macros selected inside
  `vs-core` so downstream crates never need mirrored `serde`/`proptest` Cargo
  feature names (`ARC-STRAT-01`).
- `crates/vs-macros/src/{lib,date,decimal,duration,float_range,parse_util,pattern}.rs`:
  100% stable-Rust compile-time validated proc-macros (`duration!`, `date!`,
  `float_range!`, `decimal!`, and `#[cfg(feature = "regex")]`
  `define_pattern!`) resolving `::vs` / `::vs_core` via `proc-macro-crate` and
  expanding directly into verified Layer 1 / Layer 4 rule types (`ARC-L3-03`).
  Covered by `.cargo/mutants.toml` (`cap_lints = true`, `FIX-05`: 133/133
  mutants — 107 caught, 26 unviable, 0 missed).

### Layer 4 Pure Decision Procedures Lifted into Verus (`FM-02`)

Two pure Layer 4 algorithmic decision procedures were lifted into `verus! { ... }`
with zero new TCB sites and zero `#[verifier::external_body]` annotations:

- `crates/vs-core/src/boundary/proptest.rs`: UTF-8 width-reachability and
  Diophantine decomposition (`mask_min_width`, `mask_max_width`,
  `mask_popcount`, `tail_widths_reachable`, `peel_width_count`,
  `finish_tail_widths`, `decompose_tail_widths`) verified under both
  `vs-core:proptest` and `vs-core:all-features`, proving biconditional
  completeness (`ok <==> spec_tail_widths_reachable(mask, m, rem)`),
  decomposition soundness (`spec_valid_utf8_width_decomp`), exact functional
  refinement, and overflow/panic freedom for all `m, rem: usize`.
- `crates/vs-core/src/boundary/pattern.rs`: outer anchor-stripping byte-slice
  bounds (`outer_anchor_strip_bounds`, called by `strip_outer_anchors`)
  verified under both `vs-core:regex,literals` and `vs-core:all-features`,
  proving `0 <= start <= end <= bytes.len()`, ASCII UTF-8 boundary safety,
  and exact leading `^`/`\A` and even-backslash trailing `$`/`\z` stripping
  (`spec_outer_anchor_strip_bounds`).

## 3. Trusted Computing Base (TCB) Inventory

The following components are outside direct Z3 discharge. Across
`crates/vs-core/src`, `scripts/verify` mechanically reconciles all **135**
live Verus TCB sites (`54` `gate_valid`, `45` `external_body`, `22` `uninterp`,
`12` `external_type_specification`, `2` `external_trait_specification`) 1:1
against `TCB_MANIFEST` and confirms every symbol below appears in a file-scoped
backticked code span in this section:

1. **Toolchain & Verifier:** `rustc 1.99.1`, LLVM backend, Verus
   `0.2026.11.02.8bf68ee`, Z3, and `vstd = 0.0.0-2026-11-01-0251`.
2. **Foundation TCB (`crates/vs-core/src/trusted_std.rs`, `L0-01`, `FIX-03`,
   40 Verus TCB sites):**
   - `RuleMarker<R>`: `#[verifier::external_body]`,
     `#[verifier::reject_recursive_types(R)]`, `#[repr(transparent)]` over
     `PhantomData<fn() -> R>` with `RuleMarker::new`, `RuleMarker::clone`,
     `Copy`, and ghost-only `lemma_rule_marker_unique` (`a == b`, restoring the
     single-inhabitant ZST equality of `PhantomData` needed for
     `obeys_concrete_eq::<Refined<K, R>>()`).
   - `Gate` (`sealed::GateSealed`) + `AlwaysValidGate` + `force_gate<G>()`:
     forces `const { G::VALID }` and establishes `G::gate_wf()`.
   - `spec_capacity<T>(&Vec<T>) -> nat` (`uninterp`), `vec_try_reserve`
     (`no_unwind`, preserving `v@` on `Ok`/`Err` and ensuring spare capacity on
     `Ok`), and `vec_push_within_capacity` (`no_unwind`, pushing into
     pre-reserved capacity while preserving `spec_capacity`).
   - `Duration` bridges: `spec_duration_secs`, `spec_duration_subsec_nanos`
     (`uninterp`), `duration_as_secs`, `duration_subsec_nanos`
     (`< 1_000_000_000`), and `duration_new`.
   - Network bridges (`FIX-03`): `#[verifier::external_type_specification]`
     wrappers `ExIpv4Addr`, `ExIpv6Addr`, `ExIpAddr`, `ExSocketAddrV4`,
     `ExSocketAddrV6`, `ExSocketAddr`; bijective `SocketAddrModel` enum
     (`V4 { ipv4, port } | V6 { ipv6, port, flowinfo, scope_id }`); `uninterp`
     projections `spec_ip_octets`, `spec_socket_ip`, `spec_socket_port`,
     `spec_socket_flowinfo`, `spec_socket_scope_id`; exec accessors
     `ip_to_octets`, `socket_addr_ip`, `socket_addr_port`,
     `socket_addr_flowinfo`, `socket_addr_scope_id`.
   - Bit-level `f64` bridges: `f64_to_bits_exec` and `f64_from_bits_exec`
     linked directly to `vstd::float::f64_to_bits`.
   - `Box<str>` bridges (`L0-04`, `L1-02`): `box_str_clone`, `box_str_as_str`,
     and `string_into_boxed_str` (each `ensures out@ == value@`) because
     `vstd`'s `Box<T>` specs require `T: Sized` and omit
     `String::into_boxed_str`. String equality and lexicographic ordering
     (`VerifiedEq`, `VerifiedOrd`) over `String`, `&str`, `Box<str>`, and
     `Cow<'_, str>`, as well as `Trim`, `AsciiLowercase`, `AsciiUppercase`, and
     all string validation rules, verify completely in pure Verus with zero
     additional TCB bridges.
   - Unicode scalar conversion bridge (`SPIKE-03` / `L2-01a` / `ARC-L2-01`):
     `char_from_u32` (total `Option<char>` linked to `vstd::utf8::is_scalar`)
     because `vstd = 0.0.0-2026-11-01-0251` omits `char::from_u32`,
     `char::try_from`, and safe `core::str::from_utf8` while `vs-core` forbids
     `unsafe`.
   - `BTreeMap` owned-entry bridge (`SPIKE-04`, `ARC-L1-03`):
     `btree_map_pop_first<K: Ord, V>(&mut BTreeMap<K, V>) -> Option<(K, V)>`
     (1-line `#[verifier::external_body]` delegating to stable
     `BTreeMap::pop_first`, zero `Clone` bounds on `K`/`V`, zero auxiliary
     allocation, zero `uninterp`/axioms). Required because pinned
     `vstd = 0.0.0-2026-11-01-0251` omits `BTreeMap::into_iter` and
     `BTreeMap::pop_first` specs, while its `CursorMut` specs target unstable
     `#![feature(btree_cursors)]` (forbidden under stable Rust `1.99.1`).
     Audited postcondition is guarded by `vstd::laws_cmp::obeys_cmp::<K>()`
     (matching `vstd::std_specs::btree`): `None` implies empty `old(map)@` and
     `final(map)@`; `Some((k, v))` implies `old(map)@.contains_key(k)`,
     `old(map)@[k] == v`, `final(map)@ == old(map)@.remove(k)`, and
     `k.cmp_spec(&other) == Ordering::Less` for every remaining key `other`.
   - Sealed `Gate::VALID` compile-time assertions (**54** total across the
     workspace; each `#[verifier::external_body]` `const VALID: ()` assertion
     is paired with a matching `gate_wf()` spec and covered by compile-fail
     tests):
     - `trusted_std.rs` (1): `AlwaysValidGate`.
     - `primitive/numeric.rs` (7): `PointerWidthFitsI128Gate`, `WithinGate`,
       `AtLeastGate`, `AtMostGate`, `GreaterThanGate`, `LessThanGate`,
       `EqualToGate`.
     - `primitive/index.rs` (1): `IndexBelowGate`.
     - `primitive/string.rs` (3): `CharCodeGate`, `LenGate`, `EvenHexLenGate`
       (`hex`).
     - `primitive/collection.rs` (2): `LenItemsGate`, `NonEmptyMinGate`.
     - `primitive/duration.rs` (2): `DurationBoundGate`, `DurationRangeGate`.
     - `primitive/pure_engines.rs` (1): `BoundOrderGate`.
     - `implies.rs` (22): `PairGate`, `NumericWithinToWithinGate`,
       `NumericLowerToAtLeastGate`, `NumericUpperToAtMostGate`,
       `NumericGreaterToGreaterGate`, `NumericLessToLessGate`,
       `NumericGreaterToAtLeastGate`, `NumericLessToAtMostGate`,
       `NumericAtLeastToGreaterGate`, `NumericAtMostToLessGate`,
       `NumericGreaterToNotEqualGate`, `NumericLessToNotEqualGate`,
       `NumericAtLeastToNotEqualGate`, `NumericAtMostToNotEqualGate`,
       `NumericWithinToNotEqualGate`, `NumericEqualToWithinGate`,
       `NumericEqualToNotEqualGate`, `LenNarrowGate`, `LenNonEmptyGate`,
       `DurationRangeNarrowGate`, `DurationLowerNarrowGate`,
       `DurationUpperNarrowGate`.
     - `boundary/float.rs` (2): `FloatRangeGate`, `FloatRangeNarrowGate`.
     - `boundary/date.rs` (5): `DateBoundGate`, `DateRangeGate`,
       `DateRangeNarrowGate`, `DateLowerNarrowGate`, `DateUpperNarrowGate`.
     - `boundary/datetime.rs` (5): `DateTimeBoundGate`, `DateTimeRangeGate`,
       `DateTimeRangeNarrowGate`, `DateTimeLowerNarrowGate`,
       `DateTimeUpperNarrowGate`.
     - `boundary/decimal.rs` (3): `DecimalScaleGate`, `DecimalPrecisionGate`,
       `DecimalInRangeGate`.
   - Ghost-only empty-type elimination (`L1-03b`, `ARC-L1-05`):
     `lemma_infallible_absurd(_never: core::convert::Infallible)`
     (`ensures false`, zero runtime code). Restores the zero-variant
     uninhabitedness of `core::convert::Infallible` hidden by
     `vstd::std_specs::control_flow::ExInfallible`
     (`#[verifier::external_body]`), allowing `MapLenLift`/`MapKeyLift`/
     `MapValLift` to omit unreachable `Infallible` arms in runtime code with
     100% branch coverage.
   - Ghost-only `BTreeMap` view extensionality (`L1-03b`, `ARC-L1-03`):
     `lemma_btree_map_ext_eq<K: Ord, V>(a, b)`
     (`requires obeys_cmp::<K>(), obeys_concrete_eq::<K>(), a@ == b@`,
     `ensures a == b`, zero runtime code).
     Unlike `Vec`, `BTreeMap` exposes no `capacity()` or raw-buffer API in safe
     Rust or `vstd`; every safe observer depends solely on `m@`. Allows owned
     `BTreeMap` pure-filter traversals (`AllKeys<R>` and `AllValues<Pure>`) to
     discharge `PureFilter`'s `out == raw` contract with zero `Clone` bounds on
     `K` or `V`.
   - `Infallible` elimination bridge (`L1-03a`, `#[cfg(verus_only)]`):
     `absurd_infallible<T>(never: Infallible) -> T` (`ensures false`,
     `no_unwind`) because `vstd` models `core::convert::Infallible` opaquely and
     Verus does not support zero-arm `match` over uninhabited enum payloads;
     inactive in standard Rust builds where the compiler eliminates uninhabited
     variants statically.
3. **Layer 4 External Boundary (`crates/vs-core/src/boundary/`):**
   - `crates/vs-core/src/boundary/serde.rs` (`L4-01`, `#[cfg(feature = "serde")]`,
     `ARC-L4-01`, `VS-CORE-06`, `VS-CORE-07`, `VS-TCB-01`, `VS-TCB-02`):
     quarantined `serde` adapter providing `DeserializeRule<'de, T>` (without
     `T: 'static`), `parse_then_refine`, transparent `Serialize`/`Deserialize`
     on `Refined<T, R>` and `Opaque<T>`, `Filter<P>` deserialization,
     `DeserializeRule` across all Layer 1–2 rule families and compositions
     (`And`, `All` `2..=8`, `LiftErr`, `AndLift`, `AllLift` `2..=8`, `Or`,
     `Any` `2..=8`, `MapErr`, `AllMap`), `ClosedSet` wire helpers
     (`serialize_closed_set`, `deserialize_closed_set`, `closed_set`), and
     `TotalMap<K, V>` `Serialize`/`Deserialize`.
     - **Trusted boundary contract:** `serde` trait plumbing (`Serializer`,
       `Deserializer`, `Visitor`, `SeqAccess`, `MapAccess`) sits outside Z3.
       Zero `Refined::from_proven` calls or `Refined` struct literals exist in
       `boundary/serde.rs`: every constructed value converges on Verus-verified
       Layer 0–2 entry points (`Refined::try_new`, `And::refine_after_first`,
       `All::refine_after_first`, `LiftErr::from_inner_refined`,
       `AndLift::refine_after_first`, `AllLift::refine_after_first`,
       `AllMap::refine_after_len`, `parse_closed_set`, and `TotalMap::try_new`).
     - **Streaming & resource-exhaustion posture (`FIX-04`, `FAB-02`, `POL-02`):**
       `LenItems` and `LenEntries` visitors drive Layer 1's verified
       `StreamingSeqBound` and `StreamingMapBound` state machines;
       `LenItemsSeqVisitor` clamps wire `SeqAccess::size_hint` pre-allocation
       to a `1 MiB` budget via `cautious_vec_capacity` (defending against
       forged hints on wide elements and ZSTs), preserves last-wins
       distinct-key counting for `LenEntries`, and aborts immediately at
       `MAX + 1` without buffering tails. `TotalMap::deserialize` streams
       `MapAccess` directly into `TotalMap::try_new` for hard duplicate
       rejection in `<= |K| + 1` steps. `FAB-02` makes streaming DoS caps
       order-independent across `And`, `AndLift`, `All` (`2..=8`), `AllLift`
       (`2..=8`), `LiftErr`, `AllMap`, and `MapErr` via `STREAMING_CAP` /
       `HAS_STREAMING_CAP`, `PRESERVES_STREAMING_BOUND`, and
       `deserialize_capped_raw`, enforcing trailing and wrapped streaming caps
       before full materialization while preserving exact declared-order
       validation and error precedence on non-overflow payloads. `POL-02` adds
       unit-tagged `StreamingCap` (`Seq`/`Map`) and witness-carrying
       `deserialize_capped_with_witness` so disjunctions (`Or` and `Any`
       `2..=8`) enforce the loosest same-unit streaming cap across all bounded
       branches (aborting unbounded wire payloads at `max(MAX_i) + 1` while
       surfacing genuine `[E; N]` rejections) and `MapErr` overflow routes
       through `Self::refine` so `VerifiedErrorMapper::map_error` always runs
       on genuine Verus-verified `Rejected` witnesses (and `LiftErr` applies
       `ErrorLift::lift` consistently). `FIX-04` adds
       `DeserializeRule::deserialize_refined_with_err` and `MappedWireError`
       (for `LenItems`, `LenEntries`, `AllMap`, `And`, `LiftErr`, `AndLift`,
       `All`, `AllLift`, `Or`, `Any`, `MapErr`, and `HttpUrl`), routing
       `refinement!` total and partial error blocks through it so streaming
       DoS caps are preserved while emitting mapped flat domain errors without
       forging `Rejected` witnesses or panicking on wire-only residuals
       (`HttpUrlError::Parse`). `DOG-06` wires `DeserializeRule` for
       `NormalRelativePath` across `String`, `&str`, and `Cow<'_, str>` via
       `parse_then_refine`. Transport-level byte caps and nesting depth limits
       remain the caller's codec responsibility (`VS-TCB-02`).
     - **Feature-selected macro dispatch:** `crates/vs-core/src/macros/feature_dispatch.rs`
       activates `__vs_emit_serde!` under `#[cfg(feature = "serde")]` via
       crate-root re-exports (`__serde`, `DeserializeRule`,
       `serialize_closed_set`, `deserialize_closed_set`) while preserving
       strict Layer 3 -> Layer 4 static import acyclicity.
   - `crates/vs-core/src/boundary/proptest.rs` (`L4-02`,
     `#[cfg(feature = "proptest")]`, `ARC-L4-01`, `VS-SCH-02`, `VS-TCB-01`,
     `VS-TEST-01`): quarantined `proptest` adapter providing `ArbitraryRule<T>`,
     `ArbitraryCheck<T>` (forwarding to `Filter<P>` without orphan-rule
     conflicts), `ArbitraryNumeric`, `ArbitraryChar`, `ArbitraryPredicate`,
     `profiled_refined` honoring Layer 2 `SizeProfile` (plus `Default` for
     `SizeProfile` -> `SizeProfile::FULL_BOUNDARY`), `strategy_from_char_set`,
     transparent `Arbitrary` for `Refined<T, R>`, `Opaque<T>`, and
     `TotalMap<K, V>`, `arbitrary_record` for `record!` cross-field filtering,
     `arbitrary_closed_set` / `arbitrary_closed_set_invalid` /
     `arbitrary_total_map`, edge-biased constructive generators across all
     inhabited Layer 1–2 rule families (`numeric`, `index`, `string`,
     `transform`, `collection`, `map`, `duration`, `net`, `path`,
     `closed_set`, `total_map`), and `PureFilter`-gated conjunctions (`And`,
     `All` `2..=8`, `AndLift`, `AllLift` `2..=8`) that fuse verified schemas
     when available (gating `Sorted<K>` and `UniqueByKey<K>` schema fusion
     strictly to `K == IdentityKey`, delegating `AllItems<R>` element fusion to
     `R::strategy_from_fused_schema`, forwarding
     `strategy_constrained_by_schema` across `AndLift`/`All`/`AllLift`,
     propagating `None` in `AndCollection::schema_hint` for opaque element
     rules, aligning `schema_hint() == Some(schema())` across every
     `SchemaRule` family including `HexFixedLower`, `HexFixedAny`, `Trim`,
     `AsciiLowercase`, and `AsciiUppercase`, and short-circuiting `{[]}` and
     `EachChar<EmptyPred>` cleanly) and fail loudly on uninhabited domains or
     empty intersections. `FAB-04` scaled coupled-string `FULL_BOUNDARY` byte
     caps by alphabet max UTF-8 width (`coupled_byte_caps`), snapped bounded
     multi-byte gaps downward via `largest_reachable_byte_len` so lengths
     never exceed `p_hi`, and unified bounded snap scans into monomorphic
     `snap_in_window`. `FIX-06` closed the full lint-capped
     `boundary/testing.rs` + `boundary/proptest.rs` mutation sweep at **856/856**
     mutants (288 caught, 568 unviable, 0 missed, 0 timeouts).
     - **Trusted boundary contract:** `proptest` strategy construction and
       shrinking sit outside Z3. Zero `Refined::from_proven` calls or
       `Refined` struct literals exist in `boundary/proptest.rs`: every
       generated `Refined<T, R>` converges on Verus-verified
       `Refined::try_new` (panicking loudly on inadmissible strategy output
       rather than silently discarding samples), and every generated
       `TotalMap<K, V>` converges on `TotalMap::try_new`. Opaque custom rules
       omit default rejection-sampling `Arbitrary` impls without blocking
       manual user impls (`no_proptest;` clause on `refinement!`).
     - **Feature-selected macro dispatch:** `crates/vs-core/src/macros/feature_dispatch.rs`
       activates `__vs_emit_proptest!` under `#[cfg(feature = "proptest")]`
       via crate-root re-exports (`__proptest`, `ArbitraryRule`,
       `profiled_refined`, `arbitrary_record`, `arbitrary_closed_set`) while
       expanding to an exact no-op when `proptest` is disabled and preserving
       strict Layer 3 -> Layer 4 static import acyclicity.
   - `crates/vs-core/src/boundary/testing.rs` (`L4-02`,
     `#[cfg(feature = "proptest")]`, re-exported as `vs_core::testing` /
     `vs::testing`, `ARC-TEST-01`, `VS-SCH-01`, `VS-TEST-01`): quarantined
     property-testing harness and oracle surface providing `prop_total`,
     `prop_image_refines`, `SchemaProbe` / `schema_denotes` (mirroring Layer 2
     `SpecSchema::denotes`, evaluating `SchemaView::Regex` via Layer 4's
     anchored regex matcher under `feature = "regex"` and returning `false`
     when `regex` is disabled),
     non-vacuous boundary matrices (`assert_schema_boundary_matrix`,
     `assert_int_boundary_matrix`, `assert_string_boundary_matrix`,
     `assert_collection_boundary_matrix`), and runtime-vs-schema cross-check
     oracles (`prop_schema_cross_check`, `prop_rule_schema_cross_check`,
     `prop_string_schema_cross_check`). Zero `Refined::from_proven` calls;
     all oracle checks route through `Refined::try_new` / `Rule::refine`.
   - `crates/vs-core/src/boundary/date.rs` (`L4-07a`,
     `#[cfg(feature = "chrono")]`, `ARC-L4-02`, `ARC-MIG-01`, `VS-CORE-06`,
     `VS-PRIM-05`, `VS-SCH-01`, `VS-SCH-02`, `VS-TCB-01`): quarantined
     `chrono::NaiveDate` adapter implementing `Model`/`StableModel`/
     `VerifiedClone`/`VerifiedEq`/`VerifiedOrd` for `NaiveDate`, flat
     `DateError`, pure-filter rules `DateAtLeast<MIN_DAYS_FROM_CE>`,
     `DateAtMost<MAX_DAYS_FROM_CE>`, and
     `DateInRange<MIN_DAYS_FROM_CE, MAX_DAYS_FROM_CE>` (matching `date!`),
     sealed `Implies` widening edges, `SchemaValue`/`SchemaEqValue`/
     `SchemaOrdValue` + `SchemaRule<NaiveDate>` (`IntScalarKind::Date` with
     Z3-discharged `lemma_schema_exact`), `DeserializeRule` (`serde`), and
     edge-biased schema-fusing `ArbitraryRule` (`proptest`).
     - **Minimal `chrono` TCB seam:** `ExNaiveDate`
       (`#[verifier::external_type_specification]` + `#[verifier::external_body]`),
       `spec_naive_date_days` (`uninterp`), and 1-line
       `#[verifier::external_body]` `naive_date_days_from_ce` delegating to
       `chrono::Datelike::num_days_from_ce` and ensuring membership in
       `[NAIVE_DATE_MIN_DAYS, NAIVE_DATE_MAX_DAYS]` (pinned at compile time via
       `const _: () = assert!(...)` against `NaiveDate::MIN`, `NaiveDate::MAX`,
       and `from_num_days_from_ce_opt` ±1 out-of-range checks), plus sealed
       compile-time `Gate::VALID` assertions (`DateBoundGate`,
       `DateRangeGate`, `DateRangeNarrowGate`, `DateLowerNarrowGate`,
       `DateUpperNarrowGate`). All range comparisons delegate to Layer 1's
       Verus-verified `DateDaysBound` engine.
     - **Codec & generator boundary:** `DeserializeRule` (via
       `deserialize_rule!`, with `vs-core`'s `serde` feature forwarding
       `chrono?/serde` so `Refined<NaiveDate, R>` and `refinement!` date
       newtypes round-trip transparently whenever both `chrono` and `serde` are
       enabled) and `ArbitraryRule`
       (via `date_from_ce_days`, `edge_biased_date`, and
       `strategy_from_date_schema`) sit outside Z3 with zero
       `Refined::from_proven` calls — every constructed `Refined<NaiveDate, R>`
       converges on `Refined::try_new`. Zero new `trusted_std.rs` bridges and
       zero new `coverage(off)` annotations.
   - **Float TCB (`crates/vs-core/src/boundary/float.rs`, `L4-04`, unconditional
     Layer 4 module, `ARC-L4-02`, `ARC-MIG-01`, `VS-CORE-06`, `VS-PRIM-02`,
     `VS-SCH-01`, `VS-SCH-02`, `VS-TCB-01`):** quarantined IEEE-754
     floating-point boundary providing sealed `Float` (`f32` and `f64`),
     `FloatError` / `FloatErrorModel`, pure-filter rules `NotNan`,
     `NotInfinite`, `Finite` (delegating to `And<NotNan, NotInfinite>`), and
     `InClosedRange<MIN_NUMERATOR, MIN_DENOMINATOR, MAX_NUMERATOR, MAX_DENOMINATOR>`
     (matching `vs_macros::float_range!`), sealed `Implies` edges
     (`Finite -> NotNan`/`NotInfinite`, `InClosedRange -> Finite`/`NotNan`/
     `NotInfinite`/`InClosedRange`), `SchemaRule` for `NotNan`/`Finite`/
     `InClosedRange` (with `NotInfinite` intentionally schema-less),
     `#[cfg(feature = "serde")]` `DeserializeRule`, and
     `#[cfg(feature = "proptest")]` constructive `ArbitraryFloat` /
     `ArbitraryRule` with schema-fused conjunction support.
     - **Verified outside the Float TCB (Z3-discharged inside
       `boundary/float.rs`):** all bit-level `NaN`, infinity, finiteness,
       canonical-zero, and total-order interval comparisons reuse Layer 1
       `primitive/float_bits.rs` and Layer 2
       `Schema::try_float_canonical_interval` directly; `FIX-01` replaced
       double-rounded `(num as F) / (den as F)` conversions with pure-Verus
       `u128` exact single-rounding IEEE-754 round-to-nearest-even conversion
       (`msb_u64`, `i64_sign_and_abs_exec`, `round_pos_ratio_mag_exec`,
       `f64_from_ratio_exec`, `f32_from_ratio_exec`) and discharged both
       `lemma_f64_ratio_ordered` and `lemma_f32_ratio_ordered` directly inside
       Verus with zero rational-ordering axioms (retiring the 6 former ratio
       TCB items for a net **-4** reduction -> **9** Verus TCB items);
       bit-vector lemmas (`lemma_not_nan_iff_in_inf_interval`,
       `lemma_finite_iff_non_nan_and_not_infinite`,
       `lemma_f64_finite_iff_in_max_interval`, `lemma_f32_max_bits_valid`,
       `lemma_closed_range_implies_finite`), `SpecRule`/`Rule`/`PureFilter`,
       `Implies`, and `SchemaRule::lemma_schema_exact` verify in Verus with
       zero new bridges in `trusted_std.rs` and zero new `#[coverage(off)]`.
     - **Float TCB inventory (9 Verus TCB items outside Z3, plus
       `serde`/`proptest` adapters):**
       - `spec_f32_into_f64_bits` (`uninterp`), `f32_from_bits_exec`
         (`f32::from_bits`), `f32_into_f64_exec` (`f64::from(x)`),
         `lemma_f32_finite_range` (`#[verifier::external_body]`, IEEE-754
         binary32-to-binary64 class preservation and `[-f32::MAX, +f32::MAX]`
         finite range bound without assuming platform-dependent NaN payload
         bits), and `lemma_f32_normal_or_zero_into_f64`
         (`#[verifier::external_body]`, exact IEEE-754 exponent-bias `+896`
         and 29-bit mantissa zero-extension widening for `+0.0_f32` and normal
         binary32 values).
       - `f32::FINITE_MAX` and `f64::FINITE_MAX` associated constants on
         `Float` (`#[verifier::external_body]` derived directly from verified
         `POS_F32_MAX_F64_BITS` / `POS_F64_MAX_BITS` via `f64_from_bits_exec`).
       - Sealed compile-time `Gate::VALID` assertions (`FloatRangeGate` and
         `FloatRangeNarrowGate`, overflow-free `i128` cross-multiplication
         enforcing `den > 0` and rational order, backed by `compile_fail`
         doctests with positive controls).
       - `#[cfg(feature = "serde")]` `DeserializeRule` impls (all delegating to
         `parse_then_refine` -> `Refined::try_new`; zero `Refined::from_proven`
         calls; JSON round-trip documented and tested on `Finite` with
         `serde_json/float_roundtrip` precision-sensitive fixtures; binary
         IEEE-754 total-order/bit round-trip fixture for `NotInfinite`
         preserving `NaN` payloads and `-0.0`).
       - `#[cfg(feature = "proptest")]` `ArbitraryFloat` and `ArbitraryRule`
         impls (constructive proptest float-class bitflag strategies with zero
         rejection filtering and zero `Refined::from_proven` calls).
   - **`HttpUrl` TCB** (`crates/vs-core/src/boundary/url.rs`, `L4-05`,
     `#[cfg(feature = "url")]`, `ARC-L4-02`, `VS-CORE-06`, `VS-CORE-07`,
     `VS-PRIM-05`, `VS-SCH-02`, `VS-TCB-01`, `VS-TCB-02`): quarantined
     `url::Url` carrier (`Model`, `StableModel`, `VerifiedClone`) and pure
     filter rule `HttpUrl` (`HTTP_URL_MAX_LEN == HttpUrlLenGuard::MAX_LEN == 2_048`,
     `HttpUrlError`).
     - **Verified outside the TCB:** both pre-parse raw-ingress length guarding
       in `HttpUrl::parse` and post-parse canonical carried length guarding in
       `HttpUrl::refine` delegate directly to Layer 1's verified
       `HttpUrlLenGuard::check_str` (so raw strings `<= 2048` whose WHATWG
       percent-encoding or IDN punycode expansion exceeds `2048` bytes are
       rejected identically on `parse`, `try_new`, and `serde` ingress), and
       Verus discharges `HttpUrl::refine`'s deterministic 5-stage precedence
       (`HttpUrlLenGuard` -> `MissingHost` -> `UnsupportedScheme` ->
       `HasUserinfo` -> `HasFragment`) and `PureFilter<Url>` identity law
       (`out == raw`).
     - **Explicitly quarantined TCB items (`boundary/url.rs` only, 14 Verus
       TCB sites; zero additions to `trusted_std.rs`):**
       `#[verifier::external_type_specification]` wrappers `ExUrl(url::Url)`
       and `ExParseError(url::ParseError)`; uninterpreted projections
       `spec_url_canonical_bytes`, `spec_url_has_host`,
       `spec_url_is_http_scheme`, `spec_url_has_userinfo`, and
       `spec_url_has_fragment`; thin `#[verifier::external_body]` wrappers
       `url_as_str`, `url_has_host`, `url_is_http_scheme`, `url_has_userinfo`,
       `url_has_fragment`, `parse_raw_url` (mapping `ParseError::EmptyHost` to
       `HttpUrlError::MissingHost`), and `Url::verified_clone`; plus the
       `#[cfg(feature = "serde")]` `DeserializeRule<'de, Url>` visitor
       (including `FIX-04` `deserialize_refined_with_err` + `MappedWireError`
       preserving pre-parse streaming length caps inside `refinement!` error
       blocks) and `#[cfg(feature = "proptest")]` constructive
       `ArbitraryRule<Url>` strategy.
     - **Opaque schema & single construction point:** `HttpUrl` deliberately
       omits `SchemaRule` (`admitted_set!(Url, HttpUrl)` falls back to
       `"opaque (hand-written refine)"`), contains zero `Refined::from_proven`
       calls (converging `parse`, `DeserializeRule`, and `ArbitraryRule` on
       `Refined::try_new`), and adds zero `#[coverage(off)]` annotations.
   - **`DateTime` TCB** (`crates/vs-core/src/boundary/datetime.rs`, `L4-07b`,
     `#[cfg(feature = "chrono")]`, `ARC-L4-02`, `ARC-MIG-01`, `VS-CORE-06`,
     `VS-PRIM-05`, `VS-SCH-01`, `VS-SCH-02`, `VS-TCB-01`): quarantined
     `chrono::DateTime<chrono::Utc>` carrier (`Model`, `StableModel`,
     `VerifiedClone`, `VerifiedEq`, `VerifiedOrd`, `SchemaValue`) and pure
     filter rules `DateTimeAtLeast<MIN_SECS>`, `DateTimeAtMost<MAX_SECS>`, and
     `DateTimeInRange<MIN_SECS, MAX_SECS>` (`DateTimeError`,
     `DATETIME_MIN_SECS == -8_334_601_228_800`,
     `DATETIME_MAX_SECS == 8_210_266_876_799`, checked at compile time against
     `DateTime::<Utc>::MIN_UTC.timestamp()`, `MAX_UTC.timestamp()`, exact
     `from_timestamp` representability, and `FIX-03` leap-second supremum
     assertions pinning `(DATETIME_MAX_SECS, 1_999_999_999).is_some()` and
     `(DATETIME_MAX_SECS, 2_000_000_000).is_none()`).
     - **Verified outside the TCB:** Layer 1's `DateTimeTicksBound`,
       `whole_second_ticks`, and `lemma_timestamp_ticks_order_iso` verify the
       `2_000_000_000` ticks/sec monotonic order isomorphism preserving both
       sub-second (`0..1_000_000_000`) and leap-second
       (`1_000_000_000..2_000_000_000`) ordering against whole-second bounds.
       Verus discharges `VerifiedClone`, `VerifiedEq`, `VerifiedOrd`,
       `SpecRule`, `Rule`, `PureFilter`, exact `SchemaRule`
       (`IntScalarKind::DateTime`, `lemma_schema_exact`), and sealed `Implies`
       widening edges (`DateTimeInRange -> DateTimeInRange/AtLeast/AtMost`,
       `DateTimeAtLeast -> DateTimeAtLeast`, `DateTimeAtMost -> DateTimeAtMost`).
     - **Explicitly quarantined TCB items (`boundary/datetime.rs` only; zero
       additions to `trusted_std.rs`):** `#[verifier::external_trait_specification]`
       wrappers `ExOffset(chrono::Offset)` and `ExTimeZone(chrono::TimeZone)`;
       `#[verifier::external_type_specification]` wrappers `ExUtc(chrono::Utc)`
       and `ExDateTime<Tz>(chrono::DateTime<Tz>)`; uninterpreted projections
       `spec_datetime_secs` and `spec_datetime_subsec_nanos`; thin 1-line
       `#[verifier::external_body]` accessors `datetime_secs` and
       `datetime_subsec_nanos`; sealed `Gate::VALID` compile-time assertions
       (`DateTimeBoundGate`, `DateTimeRangeGate`, `DateTimeRangeNarrowGate`,
       `DateTimeLowerNarrowGate`, `DateTimeUpperNarrowGate`);
       `#[cfg(feature = "serde")]` `DeserializeRule<'de, DateTime<Utc>>`
       (`chrono?/serde` RFC 3339 ingress converging on `parse_then_refine` ->
       `Refined::try_new`); and `#[cfg(feature = "proptest")]` constructive
       edge-biased `ArbitraryRule` strategies with fused-schema conjunction
       support.
     - **Single construction point & coverage discipline:** zero
       `Refined::from_proven` calls exist in `boundary/datetime.rs`
       (`DeserializeRule` and `ArbitraryRule` converge on `Refined::try_new`),
       and zero new `#[coverage(off)]` annotations are added.
   - `crates/vs-core/src/boundary/pattern.rs` (`L4-06`,
     `#[cfg(feature = "regex")]`, `ARC-L4-02`, `ARC-L3-03`, `ARC-MIG-01`):
     quarantined stable-Rust regular-expression boundary (`Pattern<P>`,
     `RegexPattern`, `PatternError`, `SchemaRule`, `DeserializeRule`,
     `ArbitraryRule`); detailed in **Pattern TCB** below.
   - `crates/vs-core/src/boundary/decimal.rs` (`L4-08`,
     `#[cfg(feature = "decimal")]`, `ARC-L4-02`, `ARC-L3-03`, `VS-CORE-06`,
     `VS-PRIM-02`, `VS-SCH-01`, `VS-SCH-02`, `VS-TCB-01`): quarantined
     `rust_decimal::Decimal` boundary (`DecimalPositive`, `DecimalScale`,
     `DecimalPrecision`, `DecimalInRange`, `DecimalError`, `SchemaRule`,
     `DeserializeRule`, `ArbitraryRule`); detailed in **Decimal TCB** below.
   - `crates/vs-core/src/boundary/unicode.rs` (`L4-09`,
     `#[cfg(feature = "unicode")]`, `ARC-L4-02`, `ARC-MIG-01`):
     quarantined Unicode General Category boundary (`PrintableChar`,
     `ArbitraryChar`, plus Layer 1 `PrintableLine`/`PrintableMultiline`
     re-exports); detailed in **Unicode TCB** below.
4. **Development Scripts (`scripts/`):** `scripts/bootstrap-verus`,
   `scripts/verify`, and `scripts/support.rs` run via `rust-script` and are
   covered by `rust-script --test` (`37/37`) and `tests/verify_gate.rs`
   (`53/53`, `just verify-gate`); `scripts/check-coverage` is a fail-closed
   bash + POSIX `awk` 4-axis branch-coverage wrapper invoked by `just coverage`,
   `scripts/hooks/pre-push`, and `ci.yml`; `scripts/verus-mutants-oracle` is a
   pure-bash zero-compile Verus oracle wrapper invoked by `cargo-verus-mutants`.

### Pattern TCB

`crates/vs-core/src/boundary/pattern.rs` (`L4-06`, `#[cfg(feature = "regex")]`,
`VS-CORE-06`, `VS-PRIM-05`, `VS-SCH-01`, `VS-SCH-02`, `VS-TCB-01`, `VS-TCB-02`,
`ARC-L4-02`, `ARC-L3-03`, `ARC-MIG-01`) quarantines external regular-expression
execution in Layer 4:

- **Uninterpreted denotation (`crates/vs-core/src/algebra/schema.rs`):**
  `spec_regex_denotes(pattern, input)` is declared as a ledgered
  `uninterp spec fn` in `crates/vs-core/src/algebra/schema.rs` (registered 1:1
  in `TCB_MANIFEST`). `Pattern<P>` implements `SpecRule<S>` (for all
  `StrCarrier`s: `String`, `&str`, `Box<str>`, `Cow<'_, str>`) and
  `SchemaRule<S>` (routing through `Schema::try_regex(P::PATTERN)`, collapsing
  malformed handwritten `RegexPattern`s to `Schema::empty()`, and exposing
  `SchemaView::Regex` only for validated patterns) against
  `spec_regex_denotes`, while public regex schema construction routes through
  validated `Schema::try_regex` (raw `Schema::regex` is `pub(crate)`). In Z3,
  `SchemaRule::lemma_schema_exact` proves only syntactic agreement between
  `SpecSchema::Regex(P::PATTERN@)` and `Pattern::<P>::spec_carried`, never
  regex-engine semantics: regular-expression denotation is explicitly
  **uninterpreted** and outside SMT proof claims (`VS-SCH-01`, `VS-TCB-01`).
- **Engine bridge (`spec_regex_valid`, `check_anchored`)**: `spec_regex_valid`
  is an `uninterp spec fn` in Layer 4, and `check_anchored` is a single
  `#[verifier::external_body]` wrapper delegating to `check_anchored_runtime`
  and the external `regex` crate. `Pattern<P>` proves `PureFilter`,
  `PreservesTrimmed`, `PreservesAsciiLowercase`, and `PreservesAsciiUppercase`
  in pure Verus above that bridge because `refine` returns `raw` untouched.
- **Keyed `OnceLock` cache and fallible compilation**: compiled `regex::Regex`
  handles (`Arc`-backed, zero `Box::leak`) are memoized outside the lock in a
  process-global `OnceLock<Mutex<HashMap<&'static str, Option<Regex>>>>` with
  non-panicking lock recovery (`PoisonError::into_inner`). Runtime compilation
  validates BOTH standalone `RE` (defeating group-breakout delimiter injection
  such as `a)(?:b`) AND whole-string `\A(?:RE)\z` (defeating `(?m)` multiline
  escapes and unterminated `(?x)x #tail` comments, matching `define_pattern!`
  1:1). Malformed handwritten `RegexPattern` implementations cache `None` and
  return `Err(PatternError::InvalidPattern)` — never panicking.
- **Boundary codecs and property generation**: `DeserializeRule` (`serde`
  feature) delegates to `parse_then_refine` -> `Refined::try_new` across owned
  and borrowed `StrCarrier`s (zero `Refined::from_proven`). `ArbitraryRule`
  (`proptest` feature) checks `cached_regex(P::PATTERN)` up front, strips only
  outermost `^`, `\A`, and unescaped `$` / `\z` anchors (with even
  trailing-backslash parity, preserving escaped `\$` and `\\z`), maps
  through `Refined::try_new` (zero `Refined::from_proven`), and fails loudly on
  malformed handwritten patterns, interior anchors (`^a$|^b$`), and uninhabited
  patterns (`\b\B`, `[^\s\S]`) rather than hanging or forging invalid values.

### Decimal TCB

`crates/vs-core/src/boundary/decimal.rs` (`L4-08`, `#[cfg(feature = "decimal")]`,
`VS-CORE-06`, `VS-PRIM-02`, `VS-SCH-01`, `VS-SCH-02`, `VS-TCB-01`, `ARC-L4-02`,
`ARC-L3-03`) quarantines external `rust_decimal::Decimal` representation
extraction in Layer 4 while discharging all sign, precision, range, and schema
proofs in Verus above Layer 1 `pure_engines`:

- **Verified outside the TCB:** All four rules (`DecimalPositive`,
  `DecimalScale<S>`, `DecimalPrecision<P>`,
  `DecimalInRange<MIN_REPR, MAX_REPR, SCALE>`) verify in pure Verus above
  `decimal_to_scaled`, proving `PureFilter<Decimal>` (`out == raw`) and exact
  deterministic `SpecDecimalError` outcomes. `DecimalPositive` delegates to
  Layer 1 `ScaledDecimal::is_positive`, `DecimalPrecision` delegates non-zero
  mantissa digit counting to Layer 1 `mantissa_digits` (treating `0` as `0`
  significant digits so zero is admitted for every `P`), and `DecimalInRange`
  delegates overflow-free cross-scale rational bounds checking to Layer 1
  `DecimalRangeBound::try_new_same_scale` + `DecimalRangeBound::contains`
  (never calling `Decimal::from_i128_with_scale` at runtime in `refine`).
- **Machine-checked schema exactness (`VS-SCH-01`, `FAB-03`):**
  `DecimalPositive` and `DecimalInRange` prove exact `SchemaRule<Decimal>`
  denotation (`SchemaRule::lemma_schema_exact`) in pure Verus over Layer 2
  `ScalarInterval::Decimal(DecimalInterval)` with per-endpoint canonically
  reduced `DecimalBound` endpoints (`[1e-28, +inf)` and
  `[MIN_REPR / 10^SCALE, MAX_REPR / 10^SCALE]`, linked to
  `lemma_decimal_interval_intersect_assoc`), with zero `assume`/`admit`.
  `DecimalScale` and `DecimalPrecision` constrain stored representation rather
  than mathematical value and deliberately omit `SchemaRule` (`admitted_set!`
  falls back to `"opaque (hand-written refine)"`).
- **Explicitly quarantined TCB items (`boundary/decimal.rs` only; zero additions
  to `trusted_std.rs`):** `#[verifier::external_type_specification]` wrapper
  `ExDecimal(Decimal)`; uninterpreted projections `spec_decimal_mantissa` and
  `spec_decimal_scale` (`Model::M = (int, nat)`); thin
  `#[verifier::external_body]` wrappers `decimal_to_scaled` (delegating to
  `Decimal::mantissa()` and `Decimal::scale()`, with compile-time assertions
  pinning `DECIMAL_MAX_SCALE`, `DECIMAL_MAX_MANTISSA`, and
  `DECIMAL_MIN_MANTISSA` against `Decimal::MAX_SCALE`/`MAX`/`MIN`) and
  `Decimal::verified_clone` (`Copy`); sealed compile-time `Gate::VALID`
  assertions `DecimalScaleGate<S>` (`S <= 28`), `DecimalPrecisionGate<P>`
  (`P <= 29`), and `DecimalInRangeGate<MIN_REPR, MAX_REPR, SCALE>`
  (`SCALE <= 28`, `MIN_REPR <= MAX_REPR`, 96-bit mantissa bounds);
  `#[cfg(feature = "serde")]` `DeserializeRule<'de, Decimal>` impls (enabled
  via `rust_decimal?/serde`, delegating to `parse_then_refine` ->
  `Refined::try_new`); and `#[cfg(feature = "proptest")]` constructive
  `ArbitraryRule<Decimal>` strategies (including fused-schema strategy support
  and loud rejection on empty intersections).
- **Honest carrier law scope & single construction point:** `Decimal`
  deliberately omits `VerifiedEq` and `VerifiedOrd` because `Decimal::eq` and
  `Decimal::cmp` compare mathematical rational equivalence (`1.0 == 1.00`),
  whereas `Decimal::M = (mantissa, scale)` distinguishes representation scale
  and precision (`(10, 1) != (100, 2)`). Zero `Refined::from_proven` calls and
  zero `#[coverage(off)]` annotations exist in `boundary/decimal.rs`;
  `boundary/testing.rs` evaluates both `ScalarInterval::Decimal` intervals and
  `Collection { sorted: true }` ordering (`schema_probe_lt`, omitting derived
  `PartialOrd`/`Ord` on `SchemaProbe`) cross-scale via Layer 1
  `ScaledDecimal::cmp_value` to match Layer 2 `SpecSchema::denotes`.

### Unicode TCB

`crates/vs-core/src/boundary/unicode.rs` (`L4-09`, `#[cfg(feature = "unicode")]`,
`VS-CORE-06`, `VS-PRIM-03`, `VS-SCH-01`, `VS-SCH-02`, `VS-TCB-01`, `ARC-L4-02`,
`ARC-MIG-01`) quarantines external Unicode General Category classification in
Layer 4 (`unicode-general-category = 1.1.0`, Unicode 16.0.0, `#![no_std]`):

- **Verified outside the TCB:** 7-bit ASCII classification (`c <= '\u{7F}'`,
  admitting `' '..='~'` and rejecting C0 controls `U+0000..=U+001F` and DEL
  `U+007F`) executes and verifies directly inside `verus!` without calling
  the external table, discharging `CharStableUnderAsciiLowercase` and
  `CharStableUnderAsciiUppercase` on `PrintableChar` axiom-free in Z3 (so
  `Trim<EachChar<PrintableChar>>`, `AsciiLowercase<EachChar<PrintableChar>>`,
  and `AsciiUppercase<EachChar<PrintableChar>>` all verify cleanly). An
  exhaustive unit test over all 128 ASCII scalars confirms 1:1 agreement with
  `unicode_general_category::get_general_category`.
- **Explicitly quarantined TCB items (`boundary/unicode.rs` only; zero additions
  to `trusted_std.rs`):** uninterpreted predicate
  `spec_non_ascii_unicode_printable(c: char) -> bool` (used only for
  `c > '\u{7F}'`), a single `#[verifier::external_body]` bridge
  `is_non_ascii_printable` (`requires c > '\u{7F}'`) delegating to
  `is_non_ascii_printable_runtime` and `is_printable_category` (a fail-closed
  23-variant allowlist over `#[non_exhaustive]`
  `unicode_general_category::GeneralCategory` admitting all letters `L*`, marks
  `M*`, numbers `N*`, punctuation `P*`, symbols `S*`, and `SpaceSeparator` `Zs`,
  and rejecting `Control` `Cc`, `Format` `Cf`, `Surrogate` `Cs`, `PrivateUse`
  `Co`, `Unassigned` `Cn`, `LineSeparator` `Zl`, `ParagraphSeparator` `Zp`, and
  any future unknown category; Rust `char` structurally excludes `Cs` while
  `is_printable_category` rejects it defensively), plus the
  `#[cfg(feature = "proptest")]` `ArbitraryChar` generator.
- **Opaque schema & whitespace policy (`VS-SCH-01`):** `PrintableChar`
  deliberately omits `SchemaChar` (so `admitted_set!` falls back to
  `"opaque (hand-written refine)"` for `EachChar<PrintableChar>` and
  `FirstChar<PrintableChar>`) and deliberately omits `RejectsTrimWhitespace`
  (because `SpaceSeparator` `Zs` characters `' '`, `U+00A0`, and `U+3000` are
  printable). Layer 1's dependency-free `PrintableLine` and `PrintableMultiline`
  remain re-exported from `boundary::unicode`, `primitive`, and crate roots
  `vs_core`/`vs` with full verified `SchemaChar`/`SchemaRule` exactness and
  `testing` oracle cross-checks.
- **Boundary codecs, proptest, and coverage discipline:** `EachChar<PrintableChar>`
  and `FirstChar<PrintableChar>` inherit Layer 4 `serde` gating via
  `DeserializeRule` (zero `Refined::from_proven`). `boundary/proptest.rs`
  decouples `EachChar`/`FirstChar` `ArbitraryRule` from `SchemaChar` via
  `ArbitraryChar::char_set_hint()` and adds
  `ArbitraryRule::strategy_constrained_by_schema` so conjunctions such as
  `And<LenChars<1, 64>, EachChar<PrintableChar>>` generate constructively
  without `TooManyGlobalRejects` while still converging every sample on
  `Refined::try_new`. Zero new `trusted_std.rs` bridges and zero new
  `#[coverage(off)]` annotations.

## 3b. Audited Opaque Specification Functions

Sound `#[verifier::opaque]` specification functions do **not** weaken soundness
(their bodies remain real, checkable Verus definitions revealed explicitly via
`reveal(...)`), so they are tracked separately from the **135** unsound TCB
sites in Section 3. To prevent disguised `uninterp` stubs (multi-statement,
tautological, const-path, or transitive constant bodies) from entering the
codebase unlisted, `scripts/verify` reconciles all **11** live
`#[verifier::opaque]` specification functions in `crates/vs-core/src` 1:1
against `OPAQUE_SPEC_MANIFEST` and this section, forbids `#[verifier::opaque]`
outside `crates/vs-core/src` (`src/`, other `crates/`,
`tests/verus_downstream/src`, and `docs/ARCHITECTURE.md`), and additionally bans
constant-boolean bodies even on manifest-listed functions:

- `crates/vs-core/src/kernel/carriers.rs` (1): `btree_map_model` (controls Z3
  quantifier/map-comprehension fuel over `BTreeMap<K, V>` domain projections).
- `crates/vs-core/src/algebra/schema.rs` (6): `spec_decimal_interval_intersect`,
  `SpecSchema::is_canonical`, `spec_schemas_incompatible`,
  `spec_branch_models_canonical`, `spec_fuse_str_schemas`, and
  `spec_charset_is_ascii` (bound recursive SMT unfolding and trigger expansion
  across canonical schema normalization and fusion proofs).
- `crates/vs-core/src/boundary/proptest.rs` (4):
  `spec_tail_widths_reachable_formula`, `spec_peel_width_count`,
  `spec_decompose_tail_widths_acc`, and `spec_peel_precond` (isolate non-linear
  UTF-8 Diophantine width-decomposition formulas from surrounding Z3 queries).

## 4. Non-Goals Disposition (`VS-NG-01`..`VS-NG-07`)

Every non-goal declared in [`docs/IDEA.md`](IDEA.md) Section 6 has been
audited against the shipped workspace (`vs`, `vs-core`, `vs-macros`) and
documentation:

| ID | Non-Goal | Status |
| --- | --- | --- |
| `VS-NG-01` | Runtime SMT solver / theorem prover | **Upheld** |
| `VS-NG-02` | Nominal-only newtypes without invariants | **Upheld** |
| `VS-NG-03` | Duplicating stdlib smart-constructor types | **Upheld** |
| `VS-NG-04` | HTTP framework, wire format, or ORM | **Upheld** |
| `VS-NG-05` | General-purpose effect system | **Upheld** |
| `VS-NG-06` | Unbounded arbitrary-trait derive macro | **Upheld** |
| `VS-NG-07` | Standalone benchmarking framework | **Upheld** |

Audit evidence per non-goal:

- **`VS-NG-01`:** `vstd` ghosts erase to zero runtime code under ordinary
  `cargo`; Z3 executes only at development/CI time via `scripts/verify`.
- **`VS-NG-02`:** Every `Refined<T, R>` requires a `Rule<T>`; `SKILL.md` and
  `DESIGN.md` explicitly route invariant-free nominal IDs away from `vs`.
- **`VS-NG-03`:** `NonZeroUsize` is supported as a `Numeric` carrier for
  tighter sub-ranges; `SKILL.md`'s least-power table prefers `NonZeroU16` over
  `Within<1, 65535>`.
- **`VS-NG-04`:** Zero network listeners, async runtimes, or database drivers
  exist in `Cargo.toml`; `serde` is narrow opt-in codec gating only.
- **`VS-NG-05`:** Only pure synchronous `Rule<T>` is shipped; bounded
  contextual rules (`VS-API-05`) remain deferred.
- **`VS-NG-06`:** `refinement!`, `record!`, and `closed_set!` emit only fixed
  domain-boundary traits (`verified(Clone, Eq, Ord)` rejects arbitrary traits
  such as `Hash` at compile time).
- **`VS-NG-07`:** Zero benchmark harness crates or runners are shipped;
  zero-cost layout (`VS-CORE-03`) is enforced via `size_of` / `align_of` tests.

## 5. Deferred Milestones and Evidence Triggers

The following capabilities from [`docs/IDEA.md`](IDEA.md) and
[`docs/ARCHITECTURE.md`](ARCHITECTURE.md) Section 11 are intentionally deferred
until concrete consumer evidence triggers them (avoiding speculative API
surface):

1. **Contextual Rules (`VS-API-05`):**
   - *Design contract:* borrowed zero-sized `RefinedRef<'a, T, Env, R>` tied to
     `&'a Env` (`VS-CORE-03`, valid under immutable-through-`&Env` persistence)
     paired with owned snapshot `RefinedOwned<T, Env, R>` storing `Env`
     explicitly, with no default `SchemaRule`.
   - *Evidence trigger:* first active consumer requiring an invariant dependent
     on a runtime environment (e.g., configuration or schema registry) that
     cannot be expressed as an owned `record!`.
2. **Enum-Subset Markers (`VS-PRIM-06`):**
   - *Design contract:* marker rules narrowing subsets of an existing foreign
     enum.
   - *Evidence trigger:* a consumer encountering overlapping subsets of one
     foreign enum where smaller local enums plus `From<Local> for Foreign`
     explode combinatorially.
3. **Schema-Driven Generation and External Exports (`VS-SCH-02`):**
   - *Design contract:* `StrategyFromSchema` replacing per-family direct
     `ArbitraryRule` strategies once boundary-bias parity is demonstrated per
     family, plus external schema exports (SQL `CHECK` constraints, JSON Schema
     / `schemars`, `sqlx`, `quickcheck`) derived from Layer 2 `Schema`.
   - *Evidence trigger:* demonstrated boundary-bias parity for
     `StrategyFromSchema`, and concrete consumer adoption demanding SQL `CHECK`,
     `schemars`, `sqlx`, or `quickcheck` integration.
