# `vs` Repository Rules

## Tiered Verification Commands

- **Fast dev loop:** `cargo test`, `just lint`, targeted `cargo verus focus`.
- **PR / milestone gates:** `just ci`, `just coverage`, `just verify-gate`,
  `cargo deny`.
- **Opt-in / scheduled deep checks:** `just mutants`, `just verus-mutants`,
  `just kani`, `just fuzz`. Never add these to `just ci` or
  `scripts/hooks/pre-push`.

## Non-Negotiable Repository Invariants

- **Task graph:** Mutate `plan.yaml` strictly through the `dag-chart` CLI.
- **No Python:** Keep `vs` free of Python scripts; use Rust / `rust-script`
  or minimal POSIX/bash wrappers.
- **Coverage:** Maintain 100.00% coverage (0 missed regions, functions,
  lines, and branches). Restrict `#[coverage(off)]` solely to
  `crates/vs-core/src/kernel/laws.rs::unwrap_proved_some`.
- **Layer & TCB discipline:** Zero `Refined::from_proven` in Layer 4
  (`boundary/`); zero unrecorded TCB sites outside `TCB_MANIFEST` and
  `docs/verification.md`; zero mirrored upstream Cargo features in
  `tests/verus_downstream`.
- **Worktrees:** Symlink `.tools -> /Users/dkubb/workspace/dkubb/vs/.tools`
  and isolate `CARGO_TARGET_DIR` inside every new task worktree.
