---
name: loop-orchestration-scaffold
description: Continuing Issue-driven library development with independent review, source fidelity, shared resource guards and stable releases across agent harnesses.
---

# Continuing formalization loop

Load `tda-lib-orchestration` first, then `lean-review-routing`, and apply the Issue-queue,
PR-delivery and Lean-discipline skills or tools your harness provides. Read their installed
instructions; do not assume any vendor-specific plugin exists. Scheduling and model choice
belong to whoever operates the session. Every harness follows the same procedure.
Initialization is complete and there is no single terminal theorem.

## Resume and select

Read the governing Issue and authorized decision comments, current PRs, review findings and
labels. GitHub is the authoritative roadmap, queue and evidence surface. Maintainers create,
revise and authorize work, including mathematical and dependency decisions. Do not prescribe
roadmap Issue granularity or replace existing Issue templates. Dispatch only ready work with
satisfied dependencies and no hard-stop labels. Keep one driver per lane; exclude concurrent writes to shared build/dependency paths and coordinate independent builds for resource capacity.

## Execute

Use an Issue branch from `develop`, preferably in `.agents/worktrees/`. Keep disposable
prompts, logs and local review evidence in `.agents/scratch/`, never in tracked documentation.
Read the mathematical source and research mathlib and TauCeti before duplicating foundations.
Make statement contracts explicit where required by the Issue; do not weaken a statement to
finish a proof. Report genuine specification changes on the Issue for the maintainers' ruling.

Use the mandatory shared commands documented in `docs/orchestration.md`: `scripts/lean.sh`
for direct Lean/Lake work, and for a delegated agent job the launcher that the harness's
adapter provides. Bootstrap, full checks and axiom audits retain their own shared protection.
Honor the stop file; stop dependent work when it exists. Resource limits are operational
protection, not a spending limit. Record a distinct job identity
(`LOOP_JOB_ID=tda-lib/issue-<n>/<role>`) on every delegated job and clean up only
process chains proved to belong to a finished job. Never kill by worktree path, name or broad
process matching. Live or untagged processes are reported, not reclaimed.

Delegate bounded jobs only through available harness facilities; give each job the governing
Issue, inputs, scope, acceptance conditions and reporting route. A reviewer is distinct from
the implementer and read-only. No vendor-specific fallback or plugin is required.

## Review and integrate

Run `scripts/check.sh`, fix, open the PR, then obtain PR review as specified by
`lean-review-routing` (a local adversarial review only under that skill's conditions). Give
reviewers the actual source/specification and evaluated head. Observe all relevant comments
and threads; fix or explicitly dispose of findings where they occur. Every push after review
needs a new review of the final head. No review ceiling
waives a blocker.
The driver merges its own gate-green reviewed PR, bound to the evaluated head; the
orchestrator merges only when the driver cannot (ADR 0002). Regular PRs target develop.
Keep validation evidence in the PR body; write to the Issue only at pickup and close, plus
the specification-change and missing-source reports this skill requires.
Remove merged Issue branches and unused worktrees after all owned jobs stop. Keep develop.
No unsolicited messages or notifications to external recipients.

## Source fidelity and releases

When the primary source is unavailable, record the missing source, available evidence and
`digest-based` comparison on the governing Issue. This may permit explicitly authorized
provisional work but never claims primary-source verification. Resolve outstanding source
comparisons before a release that requires them; distinguish verified results from provisional
or excluded results. Public theorem closures remain audited; stable releases exclude staging
holes. An independent source ↔ Lean review records the source, revision, comparison mode and
coverage. Follow project release promotion policy, audit the exact main revision and tag its
results and limitations. Return to the queue afterward.

## References

- `references/orchestrator-tick.md`: a resumable coordination prompt.
- `references/dispatch-prompt.md`: a bounded driver prompt.
- `references/exposition-kickoff.md`, `references/exposition-dispatch.md`,
  `references/note-issue.md`: optional exposition work when requested.
