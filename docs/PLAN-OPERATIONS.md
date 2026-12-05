# `vs` Plan Operations Guide

This guide records the operational details for managing the `vs` redesign plan
in `plan.yaml` and resuming the adversarial review peers that audited
`docs/IDEA.md`, `docs/ARCHITECTURE.md`, and `plan.yaml`.

## 1. Pre-Execution Baseline Commit Hygiene

Do not claim or execute `BOOT-01` until the planning deliverables are committed
to Git on `main`:

- `docs/IDEA.md`
- `docs/ARCHITECTURE.md`
- `docs/PLAN-OPERATIONS.md`
- `plan.yaml`

Committing these files first records the clean-slate pivot in Git history and
keeps the pre-redesign `whittle` implementation intact at the parent commit
before `BOOT-01` resets `vs-core/src`, `vs-macros/src`, root `src/lib.rs`
doctests, legacy `tests/*.rs`, and legacy `Cargo.toml` `[[test]]` entries.

If this repository will be pushed to a public remote, review Section 2 before
committing `docs/PLAN-OPERATIONS.md`: it records local session IDs, local paths,
and non-interactive permission-bypass flags. Commit a redacted copy of
`docs/PLAN-OPERATIONS.md` (to satisfy `BOOT-01`) and move unredacted session
details into a separate file listed in `.git/info/exclude` if you prefer not to
publish them.

## 2. Adversarial Review Peer Sessions

Both peer reviewers retain full context of the specification audit
(`docs/IDEA.md` and `docs/ARCHITECTURE.md`, unanimous approval) and the
multi-round `plan.yaml` audit. Resume these sessions whenever a design question,
proof regression, or plan amendment needs independent verification.

### 2.1 Fable (Claude Code)

- **Binary:** `/Users/dkubb/.local/bin/claude`
- **Model:** `claude-opus-5-5` (default `"opus"` in `~/.claude/settings.json`)
- **Session ID:** `06f14a28-d2c2-4268-a2c8-f456b983b1ee`
- **Verified checks in session:** Five-round spec review (approved at Round 5),
  two-crate `cargo verus verify` consumer simulation (5 verified, 0 errors), and
  multi-round `plan.yaml` review.

Interactive resume:

```bash
/Users/dkubb/.local/bin/claude \
  --resume 06f14a28-d2c2-4268-a2c8-f456b983b1ee \
  --dangerously-skip-permissions
```

Non-interactive follow-up query:

```bash
/Users/dkubb/.local/bin/claude -p \
  --resume 06f14a28-d2c2-4268-a2c8-f456b983b1ee \
  --dangerously-skip-permissions \
  --output-format json \
  "Your prompt here"
```

### 2.2 Astra (Codex)

- **Binary:** `/Users/dkubb/.local/bin/codex`
- **Model:** `gpt-6.2-astra` with `-c model_reasoning_effort='"high"'`
- **Session ID:** `01a23988-721c-7f83-a8a8-800af24e92eb`
- **Verified checks in session:** Six-round spec review (unanimous approval),
  verbatim Verus verification of all architecture code blocks including
  `Opaque<T: Copy>` clone proofs (22 verified, 0 errors), and multi-round
  `plan.yaml` review.

Interactive resume:

```bash
/Users/dkubb/.local/bin/codex resume \
  01a23988-721c-7f83-a8a8-800af24e92eb \
  --dangerously-bypass-approvals-and-sandbox
```

Non-interactive follow-up query:

```bash
/Users/dkubb/.local/bin/codex exec resume \
  01a23988-721c-7f83-a8a8-800af24e92eb \
  --dangerously-bypass-approvals-and-sandbox \
  -m gpt-6.2-astra \
  -c model_reasoning_effort='"high"' \
  --json \
  "Your prompt here"
```

## 3. `dag-chart` Plan Management

Always mutate `/Users/dkubb/workspace/dkubb/vs/plan.yaml` through the
`dag-chart` CLI rather than hand-editing YAML.

- **Required skills (load in every task/session's instructions):**
  1. **`dag-chart`:** `/Users/dkubb/workspace/dkubb/dag-chart/SKILL.md` (with
     modular references in
     `/Users/dkubb/workspace/dkubb/dag-chart/references/cli-and-locking.md` and
     `/Users/dkubb/workspace/dkubb/dag-chart/references/git-and-commits.md`).
     Every newly spawned agent working on `plan.yaml` must load `SKILL.md`
     first and follow its goal-driven, 1:1 dedicated task-worktree/branch
     convergence loop (`git -C "$worktree"`, live re-observation via
     `dag-chart git inspect`, atomic ownership via `claim`, and
     `overview`/`build-checkout` checks).
  2. **`data-modelling`:**
     `/Users/dkubb/workspace/dkubb/skills/skills/data-modelling/SKILL.md`
     (version `2026-12-v2`, globally available as `data-modelling`, with
     progressive reference modules under
     `/Users/dkubb/workspace/dkubb/skills/skills/data-modelling/references/`).
     Every new task/session must load `data-modelling` to **Steer** new code
     (allowlist contracts, continuous state-space narrowing, canonical
     representations, single audited construction points, dual-mode
     exclusivity, proof-carrying rejection witnesses, minimal TCB, ratcheted
     verification + execution coverage + mutation evidence) and to **Audit**
     existing code (reconstructing per-observer contracts, challenging claims
     with concrete witnesses, verifying post-construction transitions and TCB
     seams). Capture any evidence-backed skill-refinement candidates for the
     owner without auto-editing `data-modelling`.
- **Binary:** `/Users/dkubb/workspace/dkubb/dag-chart/target/debug/dag-chart`
- **Verified version:** `dag-chart 0.1.0` (revision
  `12131bb3b6a1016e60184469c8c7c84072deeb61`)
- **Coordinator repo:** `/Users/dkubb/workspace/dkubb/vs`
- **Task worktree root:** `/Users/dkubb/workspace/dkubb/vs-wt` (1:1 per-task
  worktrees under `/Users/dkubb/workspace/dkubb/vs-wt/<TASK-ID>`)
- **Plan file:** `/Users/dkubb/workspace/dkubb/vs/plan.yaml`

Rebuild `dag-chart` if its repository advances:

```bash
cd /Users/dkubb/workspace/dkubb/dag-chart \
  && CARGO_TARGET_DIR="$PWD/target" cargo build --locked \
  && ./target/debug/dag-chart --version
```

Define shell helpers before running plan commands:

```bash
DAG=/Users/dkubb/workspace/dkubb/dag-chart/target/debug/dag-chart
PLAN=/Users/dkubb/workspace/dkubb/vs/plan.yaml
```

Common operational commands:

```bash
# Validate graph integrity and invariants
"$DAG" --file "$PLAN" validate

# List tasks whose prerequisites are satisfied and ready to claim
"$DAG" --file "$PLAN" ready

# List all tasks and current statuses
"$DAG" --file "$PLAN" list

# Inspect a single task (full JSON record)
"$DAG" --file "$PLAN" show BOOT-01

# Atomically claim a ready task for a worker (use a namespaced assignee ID)
"$DAG" --file "$PLAN" claim BOOT-01 --assignee codex://worker/1

# Update task status: pending | active | completed | error
"$DAG" --file "$PLAN" status BOOT-01 completed
"$DAG" --file "$PLAN" status BOOT-01 error --error "Short failure summary"

# Edit a task field (title, description, assignee, git-branch,
# git-worktree-path, evidence, qualification-evidence)
"$DAG" --file "$PLAN" edit BOOT-01 evidence --value "cargo test + verify green"
"$DAG" --file "$PLAN" edit BOOT-01 assignee --clear

# Add a new task and wire or remove direct dependencies
"$DAG" --file "$PLAN" add NEW-01 --title "Task title" --description "Details"
"$DAG" --file "$PLAN" dependency add NEW-01 BOOT-01
"$DAG" --file "$PLAN" dependency remove NEW-01 BOOT-01

# Render visual graph outputs
"$DAG" --file "$PLAN" render --format html > /tmp/vs-plan.html
"$DAG" --file "$PLAN" render --format svg > /tmp/vs-plan.svg
```

## 4. Specification & Plan Traceability Summary

The redesign artifacts maintain 100% bidirectional traceability:

- **`docs/IDEA.md`:** 43 unique requirement and non-goal IDs (`VS-ID-01..03`,
  `VS-CORE-01..07`, `VS-VERUS-01..05`, `VS-SELF-01..04`, `VS-PRIM-01..06`,
  `VS-API-01..05`, `VS-SCH-01..02`, `VS-TCB-01..02`, `VS-TEST-01`,
  `VS-GATE-01`, and `VS-NG-01..07`).
- **`docs/ARCHITECTURE.md`:** 21 unique architectural sections (`ARC-WS-01`,
  `ARC-TC-01`, `ARC-STRAT-01`, `ARC-L0-01..02`, `ARC-L1-01..06`,
  `ARC-L2-01..03`, `ARC-L3-01..03`, `ARC-L4-01..02`, `ARC-TEST-01`, and
  `ARC-MIG-01`) mapped many-to-many to all 43 `VS-*` IDs in Section 13.
- **`plan.yaml`:** Initial baseline defined 42 transitively-reduced atomic
  tasks covering 43/43 `VS-*` IDs and 21/21 `ARC-*` sections with zero missing
  IDs, zero extra IDs, and zero redundant edges (subsequent execution
  refinements added/split `BOOT-03`/`BOOT-04`, `L4-03a/b`, `L4-07a/b`, and
  `GATE-01a/b` directly in `plan.yaml`):
  - Bootstrap & Toolchain: `BOOT-01`..`BOOT-04`
  - Qualification Spikes: `SPIKE-01`..`SPIKE-05` (`SPIKE-05` gates `L0-01`)
  - Layer 0 Microkernel: `L0-01`..`L0-04`
  - Layer 1 Primitives & Combinators: `L1-00`, `L1-01`, `L1-02`, `L1-03a`,
    `L1-03b`, `L1-04a`, `L1-04b`, `L1-05`, `L1-06a`, `L1-06b`
  - Layer 2 Self-Hosted Algebra: `L2-01a`, `L2-01b`, `L2-02a`, `L2-02b`,
    `L2-03`
  - Layer 3 Dual-Target Macros: `L3-00`, `L3-01`, `L3-02`, `L3-03`
  - Layer 4 Facade, Exports & Boundary: `L4-01`..`L4-09`
  - Final Gates & Documentation: `GATE-01a`, `GATE-01b`, `GATE-02`, `GATE-03`

## 5. Key Verified Nuances & Gotchas

The following constraints were empirically verified during peer review and must
be respected throughout implementation:

1. **Pinned Verus toolchain:** Rust `1.99.1`, `edition = "2024"`,
   `rust-version = "1.99.1"`, Verus `0.2026.11.02.8bf68ee` (already present at
   `/Users/dkubb/workspace/dkubb/dag-chart/.tools/verus-arm64-macos/`),
   `vstd = "=0.0.0-2026-11-01-0251"` (`default-features = false`,
   `features = ["alloc"]`), and `verusfmt = "0.7.4"`. Zero nightly compiler
   features are allowed in the workspace.
2. **Branch-coverage nightly pin:** Use `nightly-2026-09-03`
   (`1.100.0-nightly >= 1.99.1`). The older `nightly-2026-05-27` toolchain is
   `1.98.0-nightly` and fails `rust-version = "1.99.1"`. `SPIKE-05` qualifies
   `cargo llvm-cov --branch` against `verus!` and proved-dead `unreachable!()`
   arms before `L0-01` begins.
3. **`RuleMarker<R>` in `trusted_std.rs`:** Verus rejects `PhantomData<fn() -> R>`
   directly and requires `#[verifier::type_invariant]` bounds to match the
   struct bounds. Keep `Refined<T: StableModel, R: SpecRule<T>>` bounded and
   store `RuleMarker<R>` (`#[verifier::external_body]`,
   `#[verifier::reject_recursive_types(R)]`, `#[repr(transparent)]` over
   `PhantomData<fn() -> R>`).
4. **Local `Model`, unsealed `StableModel`, and `Opaque<T>`:** `vstd::View`
   lacks `f64`/`Duration`/`IpAddr`/external carriers and gives shallow
   `Vec<String>`. Use the local `Model` trait (uniform `int` for integers, deep
   elementwise `Seq<T::M>` for `Vec<T>`). Keep `StableModel` unsealed so
   consumer domain types work inside `Vec<Domain>` and `record!`, and provide
   `VerifiedClone` on `Opaque<T>` only for `T: Copy` (no blanket non-`Copy`
   `Clone`, `Eq`, or `Ord`).
5. **Sealed trust boundaries:** Keep `Gate` (`sealed::GateSealed` plus
   `pub(crate) force_gate`), `PureFilter<T>`, `PipelineCompatible`, and
   `Implies<T, W>` (`sealed::EdgeSealed<T, W>` plus `EdgeGate: Gate`) sealed.
   User-defined pure filters use `Check<T>` plus the library-owned `Filter<P>`
   adapter so purity holds by construction even in ordinary Rust builds.
6. **Coherence-safe errors & conversions:** Do not add blanket
   `TryFrom<T> for Refined<T, R>` or blanket
   `From<CollectionError<Infallible>>` (Rust E0119). Emit concrete `TryFrom` in
   `refinement!` and compose heterogeneous errors with zero-sized `ErrorLift`
   markers (`IdLift`, `CollectionLenLift`, `Map*Lift`).
7. **Unwind-safe `Vec` growth:** `Vec::push` is not `no_unwind` in `vstd` and
   `Vec::capacity` lacks a `vstd` spec. Use `trusted_std.rs`
   `spec_capacity<T>(&Vec<T>) -> nat`, `vec_try_reserve` (preserving `v` on
   both `Ok` and `Err`), and `vec_push_within_capacity`, plus `PushError<P>`
   distinguishing `CapacityFull` from `AllocFailed`.
8. **Const-stable bounds & Unicode scalar gaps:** Never write
   `B.checked_sub(1) <= Some(A)` in `const` (E0658); use
   `match B.checked_sub(1) { None => true, Some(p) => p <= A }`. For `CharSet`
   adjacency across the `U+D7FF`/`U+E000` surrogate gap and `char::MAX`, use
   `char_succ(hi) matches Some(s) && s < next_lo`.
9. **Markdown linting with `mado`:** Always redirect stdin when running `mado`
   in scripted or non-interactive shells so it never hangs waiting on stdin:

```bash
mado check $(git ls-files '*.md') </dev/null
```

## 6. Verification, Worktree, and Mutation Operations

- **Parallel `scripts/verify` execution (`BOOT-04`):** `just verify` runs all
  13 isolated Verus jobs (`10` `vs-core` profiles + `1` `arch-blocks` verifying
  `7/7` verbatim `docs/ARCHITECTURE.md` blocks + `2` `tests/verus_downstream`
  profiles) concurrently across a bounded worker pool (`VS_VERIFY_JOBS`,
  default `4`, clamped to `1..=13`) with disjoint `target/verus/<job>`
  directories and deterministic job-ordered output. Run `just verify-gate` to
  execute all 28 negative-control and hygiene tests in `tests/verify_gate.rs`
  in parallel via `cargo nextest`.
- **Isolated mutation testing (`just mutants` and `just verus-mutants`):**
  `just mutants` unsets `CARGO_TARGET_DIR` and sets
  `TMPDIR="$PWD/target/mutants-tmp"` before invoking
  `cargo mutants --workspace --no-shuffle -j 2` so parallel workers never
  collide on Cargo's 1-second mtime freshness window even from worktrees
  exporting `CARGO_TARGET_DIR`. Always remove `mutants.out*` before committing.
  `just verus-mutants` applies the same isolation (`target/verus-mutants-tmp`)
  for `cargo-verus-mutants` (`v0.3.2`) over `verus!` bodies using
  `.verus-mutants.toml`, `.verus-mutants-baseline.toml`, and
  `scripts/verus-mutants-oracle` (writing logs and `summary.json` under
  `target/verus-mutants/`).
- **Worktree build isolation:** Always run `cargo` / `just` commands inside the
  task worktree with `export CARGO_TARGET_DIR="$PWD/target"` so build artifacts
  stay isolated per worktree.
