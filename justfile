# vs development recipes.
#
# Each recipe runs one gate from the verify set used in `ci`. The
# recipe set tracks `docs/ARCHITECTURE.md` §4 ("ARC-TC-01").

# Default: list recipes.
default:
    @just --list

# Run every gate in `ci` order.
ci: fmt-check verusfmt-check lint verify test test-default-build doc-build docs

# Markdown lint over the committed Markdown set. Redirect stdin from
# /dev/null so `mado` never blocks waiting on stdin in non-interactive
# shells.
docs:
    mado check $(git ls-files '*.md') </dev/null

# Rustfmt drift check; fails if anything is unformatted.
fmt-check:
    cargo fmt --all --check

# Verusfmt drift check over `verus!` blocks (outside-macro code is owned by
# edition-2024 `cargo fmt`).
verusfmt-check:
    .tools/bin/verusfmt --verus-only --check $(git ls-files 'crates/vs-core/src/*.rs')

# Clippy across the full workspace, all features, all targets.
lint:
    cargo clippy --workspace --all-features --all-targets

# Verus formal verification, AST hygiene, and layer-import gate.
verify:
    scripts/verify

# Verify-gate and downstream negative-control fixtures (parallel via nextest).
verify-gate:
    cargo nextest run --test verify_gate --run-ignored only

# Mutation testing over the verified surface scoped by .cargo/mutants.toml.
mutants:
    cargo mutants --workspace --no-shuffle -j 2

# Unit, doc, and integration tests across the workspace.
test:
    cargo test --workspace --all-features

# Default-features test compile for vs-core.
test-default-build:
    cargo test -p vs-core --no-run

# Build the rustdoc tree without dependencies.
doc-build:
    cargo doc --workspace --all-features --no-deps

# 100% 4-axis branch coverage gate on the qualified >=1.99.1 nightly pin
# (SPIKE-05: nightly-2026-09-03, offline).
coverage:
    #!/usr/bin/env bash
    set -euo pipefail
    export RUSTUP_TOOLCHAIN="nightly-2026-09-03"
    HOST="$(rustc -vV | sed -n 's/^host: //p')"
    export PATH="${RUSTUP_HOME:-$HOME/.rustup}/toolchains/$RUSTUP_TOOLCHAIN-$HOST/bin:${CARGO_HOME:-$HOME/.cargo}/bin:$PATH"
    SYSROOT="$(rustc --print sysroot)"
    LLVM_BIN="$SYSROOT/lib/rustlib/$HOST/bin"
    LLVM_COV="$LLVM_BIN/llvm-cov" LLVM_PROFDATA="$LLVM_BIN/llvm-profdata" cargo coverage --offline
