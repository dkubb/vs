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

# Verusfmt drift check over `verus!` blocks.
verusfmt-check:
    .tools/bin/verusfmt --check $(git ls-files 'crates/vs-core/src/*.rs')

# Clippy across the full workspace, all features, all targets.
lint:
    cargo clippy --workspace --all-features --all-targets

# Verus formal verification, AST hygiene, and layer-import gate.
verify:
    scripts/verify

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
