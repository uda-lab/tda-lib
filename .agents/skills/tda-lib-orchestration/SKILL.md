---
name: tda-lib-orchestration
description: Project entry policy for continuing agent-assisted TDA library development, integration and stable releases.
---

# tda-lib orchestration

Load this skill first, then the repository's `loop-orchestration-scaffold` and
`lean-review-routing`. This project policy takes precedence over the defaults of every other
skill.

The requirements themselves are in [CONTRIBUTING.md](../../../CONTRIBUTING.md) and in the
skills of this repository. For running an Issue queue, delivering a PR, obtaining and
disposing of review, and Lean proof discipline, apply the skills or tools your harness
provides for those tasks. Which ones are installed is a property of the host
(`scripts/preflight.sh` reports it); a missing one removes no gate and no review. Where a
general-purpose skill and this repository disagree, this repository governs.

## Continuing library contract

Initialization is complete. Do not restart initialization, create a replacement charter,
require one final target, prescribe roadmap Issue granularity or change Issue templates.
The private [tda-lib Project](https://github.com/orgs/uda-lab/projects/5) holds the overall
roadmap, milestones, priorities and progress. Issues carry full mathematical specifications
and execution contracts. Both evolve under the maintainers: the repository owner and those the
owner has delegated (ADR 0002). The current library has bounded TDA results;
`docs/api.md` and `docs/math/references.md` state their contracts and review limits. The
existing `v0.0.1` and `v0.0.2` releases and the permanent smoke theorem are infrastructure only.

Project Ready does not authorize execution. A maintainer verifies the
specification, required independent audits, dependencies and validation before applying
`agent:ready` to the Issue. No routine human reapproval is required. Existing `blocked`,
`needs-decision` and `do-not-merge` gates remain.

The maintainers have full authority over roadmap and mathematical scope, statement changes,
dependency choices, queue authorization, merging and releases. Reservations that a
general-purpose skill assigns to a repository owner by default (mathematical gaps, target
changes, mathlib pins, architecture) are decided by the maintainers here, with evidence, and
recorded on the governing Issue. Existing review, fidelity and soundness gates remain.
Externally unavailable credentials or permissions remain technical blockers for the dependent
action; do not invent mathematical approval checkpoints.

## Integration and release overrides

Read [CONTRIBUTING.md](../../../CONTRIBUTING.md) for the canonical branch lifecycle.
Keep develop and main persistent; never use source-branch deletion on either. Ordinary
code/documentation Issue topics use develop as base and target, even when main is the
GitHub default, and merge by squash. Interpret inherited ordinary-loop references to
inputs on main as inputs on develop. Release/hotfix propagation uses merge commits,
including into develop; main stable corrections/promotions use merge commits as well.
Apply evaluated-head binding and existing review/validation gates to both methods.

State the next target scope/milestone in the governing Issue/Project. A release version
may be undecided before release cut, when the actual version and included scope are fixed.
Apply `lean-review-routing` § Semantic and API quality now and during CONTRIBUTING.md's
pre-release consolidated review/refactoring. Keep pilot results, concrete findings and
validation evidence on the normal PRs; the governing release Issue defines the remaining
exported-API scope and dependencies and links outstanding review/fix PRs. Use the existing gates.
The actual reviewed release head may include fixes after its develop base; preserve that
head as a main-merge parent and verify the reviewed tree before any authorized tag.
Propagate release/hotfix/main-first README corrections and verify intended content on
develop without losing later additions. An active release must track the eventual develop
destination. Tree equality is not ancestry, and ancestry does not prove content retention.
Do not impose ordinary-PR refreshes or a new parent-approval checkpoint. No direct pushes.

### CI and validation

Hosted CI is the validation authority for this repository (ADR 0002). Let the existing
workflow run on PRs and pushes to `develop` and `main`, and require its `check` to succeed for the evaluated
PR head before merge. Do not add CI-skip markers to suppress routine validation or use a
local result as a replacement for hosted success. Observe actual checks and branch rules;
never invent a status.

Develop-push evidence reuse (ADR 0002, 2026-12-12 addendum): a develop push may skip the
guard self-tests, textual guards and audit, while still running `lake build` and saving the
develop cache, only when its tree is the tree that the merged pull request's final-head
`check-work` full gate checked. Evidence is the gate job's checkout of the test merge, verified to
have the pushed commit's parent and the pull request head as parents and the pushed tree as
tree. Fall back to the full gate when the evidence is missing or older than 24 hours, the
gate step was skipped, the run failed, was cancelled or superseded by a newer run on that
head, the base moved, the head is a fork, the push is not a single-parent squash of exactly
one merged develop pull request, or anything is malformed or the evaluator errs.
`scripts/lib/develop-push-reuse.py` implements this. Its workflow mode is `enforce`, set
after five develop pushes' `shadow` decisions (nothing skipped) agreed with their full-gate
results. A reused push has no full-gate result of its own, so return to `shadow` if a later
pull request gate or an audit shows that a reused push would have failed. Do not extend the
reuse to other events or branches, widen token permissions, or use pull request build outputs.

Run applicable local checks and the mandatory pre-push gate.

The ordinary pre-push gate may use the opt-in remote executor defined in
`docs/orchestration.md`; the local gate remains the default, stable/release validation remains
local, and hosted `check` on the evaluated PR head remains authoritative for merge.

Before pushing implementation changes run `scripts/check.sh --incremental`. The pre-push
hook selects this gate for ordinary build-relevant changes. The incremental gate reruns
the textual guards and the Lake build. It reuses per-module audit data when the content
hashes match and checks pin coverage across all modules. A recorded Comparator pass
with matching inputs lets it skip the sandboxed run. The incremental gate falls back
to the full gate when it cannot determine which results are reusable.

Hosted CI's `check-work` job runs the full gate (`scripts/check.sh`) for build-relevant
PRs; the `check` job aggregates that result with Frontier. Require `check` success on the
evaluated head for every PR.
Record the hosted run URL and evaluated head in the PR, including `CHECK OK` and
the audit and coverage summaries when the full gate runs. Stable promotions and release
audits also run the full local gate (`scripts/check.sh --stable`).

For prose-only changes, use focused patch, link, consistency and whitespace checks plus the
existing textual guards; let workflow change detection select the hosted build steps. Do not
add redundant full builds or full doc generation.

Keep independent final-head review, resolved findings and threads, no hard-stop labels and
no unchecked PR tasks. Record evaluated head/base SHAs, exact commands and exit outcomes,
applicable audit/coverage results, the hosted run and review evidence in the PR. Rebase,
conflict resolution or source changes invalidate affected evidence; validate and review the
actual final head. Merge ordinary develop topics with
`gh pr merge <n> --squash --match-head-commit <evaluated head>`.

Hosted CI has no full API-docs job. API documentation is built with `scripts/build-docs.sh` at release snapshots,
at low frequency, in a proven local or self-hosted container, with the provenance
recorded under CONTRIBUTING.md § Preparing and completing a release. It is not a
mandatory release gate and not a develop merge gate. Keep `scripts/build-docs.sh`'s
revision invalidation and exact source-link binding; the lightweight Pages site and
the exposition-note lane (opt-in) are unchanged. Running CI authorizes no credential,
permission, protection, repository-setting, workflow-trigger, release or publication
change, and no hosting endpoint or permanent URL is chosen for the snapshot.

When you merge a PR into `develop`, check the governing Issue's acceptance criteria
against what merged (`Closes #N` on a `develop` PR closes nothing, because
the default branch is `main`). Record the PR and its squash commit on the Issue. Close
the Issue when its acceptance criteria are met; otherwise put the unfinished acceptance
items in the Issue body. This is part of the merge procedure, not a new CI gate or an
auto-close mechanism.

Source-fidelity completion applies to release-scoped results after a stable promotion. Require source fidelity for claimed results, exclude
staging holes from stable releases, audit the exact main revision, then tag and describe its
results and limitations. Do not manufacture a TDA release for the smoke theorem. Release
completion returns to the continuing queue, rather than terminating the program.

## Execution and repository defaults

Scheduling, agent vendor, model, effort level and spending are chosen by whoever operates a
session; this repository prescribes none of them and stores no host's hardware facts.
Preserve memory/headroom and stop guards, exclusion for shared mutable build/dependency paths,
one driver per lane, independent reviews, process ownership cleanup and notification rules.

Before taking new work, check competing work and dependencies. Concurrent tasks are
conditional on resources, independence and review capacity. Exclude writes to shared
build/dependency paths; coordinate independent builds for actual resource capacity.
Ongoing work proceeds through quality-gated PR merge unless legitimately blocked.

Public API documentation requires doc-gen4; Blueprint is optional. The first stable release
need not finish all Project milestones. Do not invent dates or impose a serial milestone order.

Research existing mathlib and TauCeti APIs before duplicating foundations; TauCeti becomes
an actual dependency only through a justified infrastructure Issue and reviewed pin.
Before adding a helper lemma, search `develop` for an equivalent statement, private ones in
other files included. At genuine cross-file reuse, prefer one reviewed common lemma in its
natural home when the import direction permits; a second use does not by itself promote a
helper to public API, and no broad refactor is implied. A public theorem in an internal
namespace is still pinned in its area's `scripts/print_axioms/<Area>.lean`.
Theory APIs may be noncomputable; executable verified algorithms have their own contracts.
Repository publication is a maintainer decision under the owner's standing authorization.
English is used for tracked artifacts.

Canonical skills live in `.agents/skills/`; compatibility links for harnesses that read another
directory point here. Use the shared guarded commands regardless of harness hook activation, as
documented in `docs/orchestration.md`.
