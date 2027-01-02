# Agent Guidelines

## Core Principles
- [CONTRIBUTING.md](CONTRIBUTING.md) is the canonical workflow: branch lifecycle, merge gates and release/hotfix propagation. It applies to every contributor, with or without agent tooling. Keep `develop` and `main` persistent.
- Load `.agents/skills/tda-lib-orchestration/SKILL.md` first; its project policy takes precedence over the defaults of any other skill.
- Guidance in this repository states requirements, not the tool that meets them (ADR 0004). Meet them with the workflow, Lean and exposition skills or tools your own harness provides, and pass the same governing Issue and requirements to delegated workers and reviewers.

## Project Overview
- `tda-lib` is a continuing TDA formalization library with finite persistent homology results and certified F₂ computation, plus bounded Reeb and Mapper theory. See `docs/api.md` and `docs/math/references.md` for exact contracts and review limits. The existing `v0.0.1` and `v0.0.2` releases were infrastructure-only.
- The maintainers (the repository owner and those the owner has delegated, ADR 0002) own the roadmap, milestones and priorities in the private [tda-lib Project](https://github.com/orgs/uda-lab/projects/5), plus Issue authorization and mathematical decisions. Issues carry full specifications and execution contracts; read the governing Issue and its decisions.

## Commands
```sh
scripts/bootstrap.sh   # cached mathlib + git hooks; never cold-build mathlib
scripts/check.sh       # guarded build, live axiom audit, coverage and Comparator agreement
scripts/check.sh --incremental # local pre-PR gate; content-hash incremental audit, fail-closed to full; not merge evidence
scripts/check.sh --frontier # Frontier build, audit and coverage; first `lake exe cache get` (frontier/README.md)
scripts/check-comparator.sh # standalone Comparator run for the contract in comparator.json
scripts/lean.sh lake <args> # mandatory for direct Lean/Lake commands
scripts/lean.sh lean <args> # mandatory for direct Lean invocation
scripts/agent/session-brief.sh # reports Lake cache location and warm-build probe
scripts/preflight.sh   # read-only report of the host: toolchain, caches, GitHub access, installed tooling
scripts/github-setup.sh # broad labels/settings/ruleset bootstrap; not a targeted repair command
```

Lake's shared artifact cache defaults to the main checkout's sibling `.cache/<repo>/lake-artifacts`; warm a new worktree with `scripts/bootstrap.sh` then `scripts/check.sh`.

Shared runtime safeguards live in `scripts/agent/`. Honor the stop file and
exclusion for shared build/dependency paths. An unset `LEAN_NUM_THREADS` is left to Lean's
own default (all hardware threads); an explicit positive value is kept exactly. The CPU count
available to the process (affinity, capped by any cgroup CPU quota) is detected and reported
for visibility only. Set the variable explicitly in the host's untracked environment on a
CPU-quota-limited or memory-constrained host, and lower it after a measured OOM (`exit 137`).
This per-process setting is separate from concurrent build count. Every session uses the guarded
entry points above, whatever its harness. Launchers, command hooks and hosted-environment
setup for particular harnesses are optional adapters; see `docs/orchestration.md` § Harness adapters.

## Code Conventions
- No unmarked `sorry`/`admit` or custom axioms; Issue-authorized private staging holes on develop obey inherited guards and cannot enter pinned theorem closures or stable releases. In `ComparatorChallenge/` (docs/adr/0003-comparator-pilot-contract.md) every definition is complete, and `sorry` is allowed only as the proof of a theorem named in a Comparator contract's `theorem_names`; the gate checks this in both guard modes.
- In `ComparatorStatements/Challenge/` the only declarations are the theorems named in `comparator-statements.json`, each with `sorry` as its proof, and a change of `scripts/comparator/closure-record.tsv` needs the review a statement change needs; the gate checks both the form and the record.
- Never weaken or trivialize statements to close proofs; statement changes need independent source ↔ Lean review.
- Apply `.agents/skills/lean-review-routing/SKILL.md` § Semantic and API quality to current work and the pre-release consolidated review; use existing CI evidence for mechanical checks.
- Pin every public theorem in its area's append-only `scripts/print_axioms/<Area>.lean`; keep `TDA.lean` and each `TDA/<Area>.lean` aggregator imports-only. Add modules to their owning area aggregator.

## Architecture
- `TDA/` is the library; mathlib is pinned. Research mathlib and TauCeti before introducing duplicate foundations or dependency changes.
- Normal code/documentation work: Issue → topic branch from develop → PR to develop → independent review → applicable check → squash merge. Name the target scope/milestone; a release version may remain `undecided` until release cut. Release/hotfix propagation uses merge-commit PRs under CONTRIBUTING.md, including into develop. Main-first README fixes are incomplete until their intended content reaches develop without losing later work. Never delete either long-lived branch; distinguish content preservation from source ancestry.
- Hosted CI runs on every PR. Require the existing workflow's `check` to succeed for the evaluated PR head; its change detection determines whether a full build is needed. Merge authority follows ADR 0002; no direct pushes, routine develop refresh or new parent-approval checkpoint is introduced.
- Project Ready is not execution authorization. A maintainer applies `agent:ready` only after specification, required independent audits, dependencies and validation are verified; no routine human reapproval. `blocked`, `needs-decision`, `do-not-merge` remain hard stops.
- Mathematical sources and conventions belong in `docs/math/`; overall roadmap stays in the Project, execution contracts in Issues. Scratch, logs and review evidence stay out of tracked files.

## Execution defaults
- The repository prescribes no agent vendor, model, effort level, schedule or budget; whoever operates a session chooses them. Size a delegated job to the resources and review capacity actually available.
- Run tasks concurrently only when their files and shared APIs are disjoint. Builds writing shared paths remain mutually exclusive; independent builds depend on available resources. Ongoing work proceeds through quality-gated PR merge unless legitimately blocked.
- Public API documentation requires doc-gen4; Blueprint is optional. The first stable release need not complete every milestone; do not invent dates or a serial milestone order.

## Maintenance Notes
- Keep guidance compact and current; durable decisions belong in `docs/adr/`.
- State a rule by what must hold. Do not name a vendor, model, reviewer product, account or external repository in a rule; concrete tooling belongs in `docs/orchestration.md` § Harness adapters.
