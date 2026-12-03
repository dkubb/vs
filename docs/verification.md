# `vs` Verification Coverage and TCB Inventory

This document records the pinned Verus toolchain, verified executable contracts,
and the complete, explicitly audited Trusted Computing Base (TCB) for `vs`
(`VS-VERUS-01`, `VS-VERUS-04`, `VS-TCB-01`, `ARC-TC-01`).

## 1. Pinned Toolchain and Verification Gates

- **Rust:** `1.99.1` (`edition = "2024"`, `rust-version = "1.99.1"`, zero
  nightly compiler features).
- **Verus:** `0.2026.11.02.8bf68ee` (installed under `.tools/verus-arm64-macos/`
  by `scripts/bootstrap-verus` with SHA-256 archive verification).
- **`vstd`:** `=0.0.0-2026-11-01-0251` (`default-features = false`,
  `features = ["alloc"]`).
- **`verusfmt`:** `0.7.4` (installed under `.tools/bin/verusfmt`).
- **Crate opt-in:** `crates/vs-core/Cargo.toml` sets
  `[package.metadata.verus] verify = true`.
- **Gate command:** `scripts/verify` (invoked by `just verify` and `just ci`)
  runs isolated in `target/verus`, cleans project artifacts before verification,
  enforces `verus_syn` AST proof hygiene and lower-to-higher layer-import
  acyclicity, runs `cargo verus verify --locked --offline` across all feature
  profiles, and rejects zero verified project library bodies.
- **Branch-coverage gate (`SPIKE-05`):** `just coverage` and
  `scripts/hooks/pre-push` run `cargo +nightly-2026-09-03 coverage --offline`
  (`1.100.0-nightly >= 1.99.1`, `cargo-llvm-cov nextest --branch`, 100%
  thresholds on regions, functions, lines, and branches). `vs-core` enables
  `#![cfg_attr(coverage_nightly, feature(coverage_attribute))]` exclusively
  under `cfg(coverage_nightly)` (inactive under stable `1.99.1` and Verus).
  Verus-proved dead `unreachable!()` arms route through a single Layer-0
  `#[cfg_attr(coverage_nightly, coverage(off))]` helper (`unwrap_proved_some`)
  whose `None` branch carries `requires opt.is_some()` and `assert(false)`,
  keeping all reachable classification and mapping logic 100% instrumented and
  covered.

## 2. Verified Executable Code

### Bootstrap Sentinel (`BOOT-02`)

- `vs_core::sentinel_non_negative_increment` (`crates/vs-core/src/lib.rs`):
  proves exact increment semantics below `u32::MAX` and `None` at `u32::MAX`.
  Replaced as Layer 0–2 verified modules land.

## 3. Trusted Computing Base (TCB) Inventory

The following components are outside direct Z3 discharge:

1. **Toolchain & Verifier:** `rustc 1.99.1`, LLVM backend, Verus
   `0.2026.11.02.8bf68ee`, Z3, and `vstd = 0.0.0-2026-11-01-0251`.
2. **Foundation TCB (`crates/vs-core/src/trusted_std.rs`):** not yet populated
   (lands in `L0-01`). Every bridge added in `L0-01` will be enumerated here.
3. **Layer 4 External Boundary (`crates/vs-core/src/boundary/`):** not yet
   populated (lands in `L4-01`..`L4-09`). Every external adapter will be
   enumerated here.
4. **Development Scripts (`scripts/`):** `scripts/bootstrap-verus`,
   `scripts/verify`, and `scripts/support.rs` run via `rust-script` and are
   covered by `rust-script --test` and `tests/test_verify_gate.py`.
