# Contributing to tda-lib

This document is the workflow of the repository. It applies to every contributor, human or
agent, and assumes no particular agent tooling: where a step needs a tool, it states what the
step must achieve. Agent sessions additionally read [AGENTS.md](AGENTS.md).

## Getting started

Run `scripts/bootstrap.sh` once in a fresh checkout; it fetches the cached mathlib for the
pinned toolchain and installs the Git hooks. Run Lean and Lake only through `scripts/lean.sh`
(`scripts/lean.sh lake build`), which serializes builds that share files. `scripts/check.sh`
is the full integrity gate (build, axiom audit, coverage, Comparator); the pre-push hook runs
its incremental form. `scripts/preflight.sh` prints what the host has and changes nothing.

Work starts from an Issue that states its scope and acceptance criteria. Maintainers (the
repository owner and those the owner has delegated) authorize an Issue for execution with
the label `agent:ready`; do not apply it to your own Issue.

## Branches and scope

`develop` is the persistent integration branch. `main` is the stable branch. Keep both
after every PR and release; branch cleanup applies only to finished temporary branches.
Do not use a merge command's source-branch deletion option when its source is `develop`
or `main`. Repository auto-deletion of merged branches must remain disabled.

Every work Issue and PR identifies its target scope or milestone. The existing Project
and governing Issue hold that plan; a branch name does not choose it. A next-release
version may be `undecided` during development. Decide the actual version and included
scope when cutting `release/<version>`; do not infer a version from the last tag or
invent a milestone merely to name a branch.

| Branch role | Starts from | PR destinations | Merge method |
|---|---|---|---|
| Ordinary code or documentation topic | `develop` | `develop` | Squash |
| `release/<version>` | Selected `develop` revision | `main`, then `develop` for release fixes | Merge commit |
| `hotfix/<issue>-<slug>` | `main` or the affected stable revision | `main` and `develop`, or the active release as described below | Merge commit |

Code and documentation normally follow the same topic-branch route, including README
changes. Main-first fixes are bounded stable corrections with the propagation obligations
below. All integrations use PRs and the existing applicable validation and independent review
of the exact head to be merged. No direct or force pushes to the long-lived branches are allowed.

## Ordinary development

Create the Issue branch from `develop`, implement its agreed scope, and open a draft PR
to `develop` until it is ready. The PR body follows the template: the governing Issue, the
public declarations added or changed, the validation that was run and its outcome. Merge
with `gh pr merge <PR> --squash --match-head-commit <reviewed-head>` once the merge gates
below hold.
Unrelated changes on `develop` do not require a routine refresh of an otherwise mergeable,
reviewed head. Actual conflicts or source changes require resolution and renewed affected
validation and review. Existing merge authority continues to apply; this policy adds no
parent-approval checkpoint.

### Merge gates

A PR is merged only when all of the following hold for one evaluated head. Whoever merges
checks them; if one cannot be verified, the PR stays open with a comment naming it.

1. The PR is open, not a draft, and targets the branch its role requires.
2. The hosted workflow's `check` has succeeded on that head. A local result does not
   replace it.
3. An independent review of that head is recorded on the PR: a formal review, or a comment
   beginning `Reviewed-by: <reviewer-id>` that names the reviewed commit, by a reviewer who is
   not the implementer. A review of an earlier head does not cover later changes.
4. Every blocking finding has been fixed and verified, or disposed of with a reason on the
   PR, and no review thread is unresolved. A review having arrived does not by itself show
   that its findings were addressed.
5. The PR has none of the labels `blocked`, `do-not-merge`, `needs-decision`, and its body has
   no unchecked task box.
6. No decision that the governing Issue reserves is outstanding, and the merge is within
   the authority of whoever performs it ([ADR 0002](docs/adr/0002-autonomous-merge-authority.md)).
   Owner participation alone creates no reservation.
7. The merge command is bound to the evaluated head (`--match-head-commit`). A push after
   the evaluation requires a new evaluation of the affected gates.

How a review is requested depends on the contributor's tooling and is not prescribed here;
[lean-review-routing](.agents/skills/lean-review-routing/SKILL.md) states what the review must
cover and how findings are classified and disposed of.

### Closing the Issue

Whoever merges a PR into `develop` also closes out the governing Issue, because
`Closes #N` on a `develop` PR does not close it (the default branch is `main`):

- check the Issue's acceptance criteria against what merged;
- record the PR and its squash commit on the Issue;
- close the Issue when it is complete; otherwise put the unfinished acceptance items in
  the Issue body.

This adds no CI gate and no auto-close mechanism.

## Preparing and completing a release

During preparation, apply the semantic and API criteria in
[lean-review-routing](.agents/skills/lean-review-routing/SKILL.md#semantic-and-api-quality)
to the actual exported API planned for the release. Begin with a bounded representative
API pilot, then record the remaining areas and consumer paths in the governing release
Issue. Keep detailed pilot results, findings, dispositions and validation on the review/fix
PRs under lean-review-routing's evidence-placement rule. Inspect characteristic lemmas,
meaningful examples, concrete upstream reuse and hypothesis strength alongside mathematical
correctness and public exposition.

Group concrete findings as mathematical correctness, API usability or maintainability.
Apply safe targeted improvements through ordinary develop PRs without weakening statements;
preserve compatibility or document the migration. Reuse completed source-fidelity and
exhaustive audit evidence for the scope it covers. Verify fixes through the existing
applicable checks and independent final-head review. Record exact dependencies for changes
that overlap active packages and continue independent work. This consolidated review and
refactoring is part of the current release preparation; it adds no routine approval stage
or library-wide merge hold. The release Issue links outstanding review/fix PRs that affect
the selected scope before the release head is validated.

Alongside the API pass, check the seams that per-PR review does not see, across everything
merged since the last release:

- read the changelog's "Unreleased" section as a whole against the library at the release
  commit, with one question: does a sentence say that something is absent which exists
  there? Check each such claim against the code, not its wording, and include later entries
  that contradict it. `CHANGELOG.md` and `docs/api.md` do not state what is absent, so
  every negative sentence found is a candidate to delete;
- check that every declaration newly pinned in `scripts/print_axioms/` appears in
  `docs/api.md` and the changelog (the coverage pass prints `PIN DOC ADVISORY` candidates);
- run `scripts/check-released-signatures.sh` and decide, for each pinned declaration whose
  type changed since the last tag, whether the changelog names the change;
- match author names and numbered results in `TDA/` docstrings to `docs/math/references.md`;
- elaborate each new public statement in an untracked scratch module that imports only its
  area aggregator, so that scoped or file-local instances surface;
- check that each `*Examples` module exercises the headline theorem it is named for;
- list merged PRs whose final head has no independent review.

Read an area's mathematics in depth when its PRs lack an independent final-head review,
introduce foundational definitions, form a long theorem chain or map statements to a source.
Run a full mathematical review of everything since the last release before the first stable
release, or after a statement-level error is found on `develop`; #1115 holds its error-class
catalog and procedure.

1. Record the release scope, version and selected `develop` base in the governing Issue.
   Cut `release/<version>` at that base. Stabilization, release metadata and bounded fixes
   belong there; unrelated new work continues on `develop`.
2. Validate and review the actual release head, including every correction made after the
   cut. Merge its PR to `main` with
   `gh pr merge <PR> --merge --match-head-commit <reviewed-release-head>`.
3. Check that the main merge has the reviewed release head as a parent and that its tree
   equals the reviewed release tree before any authorized tag. The original develop base
   need not be an immediate parent: the release branch may contain additional fixes.
4. Propagate release fixes through a merge-commit PR to `develop`. Preserve later correct
   development changes and verify the fixes in the resulting content. If the reviewed
   release head is already in develop's ancestry and there are no unpropagated release or
   main fixes, no extra synchronization PR is needed. Tree equality alone is insufficient.
5. Record the propagation result on the release Issue/PR before closing that work. Remove
   the temporary release branch only after all destinations are accounted for. Keep `develop`.

### API documentation snapshot

There is no hosted API-docs job in CI (#1203). At a release snapshot, optionally build the
declaration pages with `scripts/build-docs.sh` (revision invalidation and source-link
binding unchanged) from a clean checkout of the tagged source, in a proven local or
self-hosted container. This is low-frequency and is not a mandatory release gate; the
release does not wait for it. A retained snapshot records, on the release Issue (#852):

- tag and source SHA;
- toolchain and dependency pins (`lean-toolchain`, `lake-manifest.json`, `docbuild`);
- output checksum and size of the compressed archive;
- storage location and retention;
- representative navigation, search and source-link checks.

No hosting endpoint or permanent URL is chosen; one is chosen only if needed, as a
separate decision. The lightweight Pages site is separate. See
[API snapshot maintenance](docbuild/README.md).

Release preparation does not itself authorize a main merge, tag or publication outside
the task's existing authority. Conflict resolution that changes reviewed content requires
validation and review of that changed content before the dependent release action.

## Stable hotfixes and main-first documentation fixes

A hotfix carries a bounded correction from stable main through reviewed merge-commit PRs.
Use `--merge --match-head-commit <reviewed-fixing-head>` for its main and propagation PRs.
When an active release exists, merge the hotfix into that release and track its eventual
merge into `develop`; merge it into develop sooner as well if development needs it.
An active-release merge alone does not complete the develop obligation.

This also applies to main-first README or other documentation corrections. The work is
not complete merely because its main PR merged: identify the fixing head and destination
PRs, propagate it, and confirm that the intended text is present on develop while retaining
later correct development additions. Do not replace develop's whole file with an older
version when it has valid additions. A temporary propagation branch may resolve conflicts,
but it must retain the intended source history and receive review of its final head.

Track any outstanding destination as real remaining work in the governing Issue/PR.
Cleanup must not discard a fixing branch before its required propagation is complete.
These obligations apply to stable corrections whether or not they lead to a new tag.

## Content and ancestry are separate checks

`git diff <a> <b> -- <paths>` checks content differences. Equal whole-tree hashes establish
equal snapshots. Neither test establishes that one commit was integrated into the other's
history. A copy or squash can reproduce content without preserving the source commit.

`git merge-base --is-ancestor <fixing-head> <destination-head>` checks history. For a release
merge into main, inspect its parents as well. An ancestor check alone does not show that
conflict resolution retained the fix, so also inspect the affected content or behavior.
Check the actual release/fixing head, not a guessed original develop base. Main's merge
commit need not itself be in develop's ancestry when the fixing branch reached both.

For propagation into an advanced develop branch, verify the intended changes and retention
of later work rather than require develop's entire tree to equal main or the release branch.
Record the reviewed source/destination heads and content/history results in the PR. Do not
claim that a historical content-only port established source ancestry.

## Validation, configuration and further guidance

The [project orchestration policy](.agents/skills/tda-lib-orchestration/SKILL.md) defines
the applicable local checks and normal hosted CI; the
[orchestration guide](docs/orchestration.md) describes execution safeguards and ownership.
Let the existing workflow handle PR and integration pushes. Require its `check` to succeed
for the evaluated PR head, respecting conditional build and documentation steps. Do not add
CI-skip markers to suppress routine validation. Settings updates and release actions require
their own authorization.

The required merge-method configuration is `squash` and `merge` on develop, and `merge`
on main. The former supports ordinary topic squashes and history-preserving propagation.
Keep PR, review, bypass, deletion, force-push and applicable status-check protections intact.
If the actual rules or credentials prevent an authorized propagation merge, report that
blocker; do not squash the propagation or relax other protections to get around it.
`scripts/github-setup.sh` is a broad bootstrap, not a targeted settings-repair command.
Read current settings and limit any authorized update to its exact approved fields.

This policy adapts Vincent Driessen's
[Git branching model](https://nvie.com/posts/a-successful-git-branching-model/): this
repository uses `main`, squash topic PRs and its existing review/resource rules. Its
versioned-release model does not imply automatic deployment or Actions execution.
