# vs development recipes (3-tier verification cadence):
#   - Fast dev loop: `fmt-check`, `verusfmt-check`, `lint`, `test`, `docs`.
#   - PR / CI gates: `ci`, `verify-gate`, `coverage`.
#   - Opt-in / scheduled deep gates: `mutants`, `verus-mutants`, `kani`, `fuzz`.
# The CI and verification recipe set tracks `docs/ARCHITECTURE.md` §4 ("ARC-TC-01").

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
# Unsets CARGO_TARGET_DIR and isolates TMPDIR inside target/mutants-tmp so
# parallel workers never share a target directory (avoiding Cargo's 1-second
# mtime freshness false-MISSED race) even when a worktree exports CARGO_TARGET_DIR.
[positional-arguments]
mutants *args:
    #!/usr/bin/env bash
    set -euo pipefail
    MUTANTS_TMP="$PWD/target/mutants-tmp"
    mkdir -p "$MUTANTS_TMP"
    exec env -u CARGO_TARGET_DIR TMPDIR="$MUTANTS_TMP" cargo mutants --workspace --no-shuffle -j 2 "$@"

# Verus-aware mutation testing over `verus!` blocks scoped by .verus-mutants.toml.
# Unsets CARGO_TARGET_DIR and isolates worker sandboxes inside
# target/verus-mutants-tmp so parallel workers never collide on Cargo target
# state. Defaults to `run --baseline .verus-mutants-baseline.toml` unless a
# subcommand (`list`, `run`, `help`) or explicit `--baseline` flag is passed.
[positional-arguments]
verus-mutants *args:
    #!/usr/bin/env bash
    set -euo pipefail
    MUTANTS_TMP="$PWD/target/verus-mutants-tmp"
    mkdir -p "$MUTANTS_TMP"
    subcmd=""
    if [[ $# -eq 0 ]]; then
        subcmd="run"
    else
        case "$1" in
            list|run|help|-h|--help|-V|--version)
                subcmd="$1"
                shift
                ;;
            *)
                subcmd="run"
                ;;
        esac
    fi
    if [[ "$subcmd" == "run" ]]; then
        has_baseline=false
        wants_help=false
        for arg in "$@"; do
            case "$arg" in
                --baseline|--baseline=*)
                    has_baseline=true
                    ;;
                -h|--help)
                    wants_help=true
                    ;;
            esac
        done
        if [[ "$has_baseline" == false && "$wants_help" == false && -f "$PWD/.verus-mutants-baseline.toml" ]]; then
            set -- --baseline "$PWD/.verus-mutants-baseline.toml" "$@"
        fi
    fi
    exec env -u CARGO_TARGET_DIR TMPDIR="$MUTANTS_TMP" cargo verus-mutants "$subcmd" "$@"

# Opt-in Kani/CBMC MIR proof harnesses auditing vs-core TCB bridges (excluded
# from `ci` and `pre-push`). Requires `kani-verifier` 0.68.0
# (`cargo install --locked kani-verifier --version 0.68.0 && cargo kani setup`).
[positional-arguments]
kani *args:
    #!/usr/bin/env bash
    set -euo pipefail
    KANI_TARGET="$PWD/target/kani"
    mkdir -p "$KANI_TARGET"
    exec env CARGO_TARGET_DIR="$KANI_TARGET" cargo kani --manifest-path "$PWD/kani-proofs/Cargo.toml" "$@"

# Opt-in coverage-guided differential cargo-fuzz harnesses (excluded from `ci`
# and `pre-push`, `FM-04`). Runs all three targets for `seconds` each by default
# (`just fuzz`, `just fuzz all 60`, or `just fuzz fuzz_verify_ast 60`). Requires
# `cargo-fuzz` 0.13.2 and `nightly-2026-09-03`.
fuzz target="all" seconds="30":
    #!/usr/bin/env bash
    set -euo pipefail
    export RUSTUP_TOOLCHAIN="nightly-2026-09-03"
    run_target() {
        local bin="$1"
        env -u CARGO_TARGET_DIR cargo fuzz run "$bin" -- -max_total_time="{{seconds}}" -rss_limit_mb=4096
    }
    if [[ "{{target}}" == "all" ]]; then
        run_target fuzz_serde_streaming
        run_target fuzz_schema_proptest
        run_target fuzz_verify_ast
    else
        run_target "{{target}}"
    fi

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
# (SPIKE-05: nightly-2026-09-03, offline by default; mechanically enforces
# 0 missed branches via scripts/check-coverage).
[positional-arguments]
coverage *args:
    #!/usr/bin/env bash
    set -euo pipefail
    if [[ $# -eq 0 ]]; then
        exec scripts/check-coverage --offline
    fi
    exec scripts/check-coverage "$@"
