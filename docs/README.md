# `vs` Documentation

This directory holds the specifications, verification inventory, design
overview, and operational notes for **`vs`** (short for **versus**) — a
Verus-verified, self-hosted parse-don't-validate refinement library in Rust.

## Document Index

### Immutable Specification Baselines

These two RFC-style specifications define the project's normative baseline.
Downstream code, proofs, and tests trace back to their `VS-*` and `ARC-*`
identifiers:

- [`IDEA.md`](IDEA.md) — authoritative project specification (WHY/WHAT):
  identity, product model, normative requirements (`VS-*`), trust-boundary
  policy, and non-goals (`VS-NG-01`..`VS-NG-07`).
- [`ARCHITECTURE.md`](ARCHITECTURE.md) — concrete technical architecture (HOW):
  workspace topology, pinned Verus toolchain, acyclic 5-layer stratification,
  Layers 0–4, migration table (`ARC-MIG-01`), and traceability matrix. Its 7
  verbatim Rust code blocks are extracted and Verus-verified by
  `scripts/verify` on every CI run and must not be altered casually.

### Live Engineering References

These documents stay synchronized with the shipped codebase as code and gates
evolve:

- [`verification.md`](verification.md) — proved executable contracts across
  Layers 0–3, complete audited TCB inventory (`trusted_std.rs`, all 53
  `Gate::VALID` assertions, and every Layer 4 `boundary/` adapter), CI gate
  metrics, non-goals disposition (`VS-NG-01`..`VS-NG-07`), and deferred
  milestones.
- [`DESIGN.md`](DESIGN.md) — one-sitting narrative overview of the shipped
  5-layer `vs` design, key representation tradeoffs (`AllItems<R>` vs
  `Vec<Refined<T, R>>`, `VerifiedBTreeKey`, `Decimal` representation vs
  quotient), and end-to-end examples.
- [`PLAN-OPERATIONS.md`](PLAN-OPERATIONS.md) — `dag-chart` plan management,
  worktree conventions, parallel `scripts/verify` / `just mutants` operations,
  verified toolchain nuances, and adversarial review session records.

### Root Practitioner Docs

- [`../README.md`](../README.md) — repository overview, quick start, feature
  matrix, and architecture summary.
- [`../SKILL.md`](../SKILL.md) — complete practitioner and agent guide covering
  every shipped rule family, macro, anti-pattern, and testing checklist.

## Precedence

[`IDEA.md`](IDEA.md) is authoritative for goals, scope, non-goals, and
normative requirements. [`ARCHITECTURE.md`](ARCHITECTURE.md) is authoritative
for concrete architecture only where it preserves [`IDEA.md`](IDEA.md).
[`verification.md`](verification.md) tracks ground-truth shipped proofs and TCB
items; [`DESIGN.md`](DESIGN.md) is an explanatory narrative subordinate to the
normative specifications.
