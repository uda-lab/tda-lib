# Orchestration guide

Load `.agents/skills/tda-lib-orchestration/SKILL.md` first in every continuing agent session.
This guide describes how agent sessions carry out the workflow of
[CONTRIBUTING.md](../CONTRIBUTING.md) in this repository, whatever harness runs them.
Initialization is complete; no single final target ends development.

## Authority and roles

The maintainers (the repository owner and those the owner has delegated, ADR 0002) own the
roadmap, mathematical scope and decisions, Issue creation and authorization, integration and
release selection. The roles orchestrator, driver, worker, independent reviewer and judge
describe what a session does, not which product runs it. Issue/PR evidence and independent
review remain mandatory; authority does not bypass integrity gates. Keep one driver per lane
and exclude concurrent writes to shared build/dependency paths. Scheduling, agent vendor,
model and spending are chosen by whoever operates a session and are not recorded here.

## Branches and releases

[CONTRIBUTING.md](../CONTRIBUTING.md) is the canonical lifecycle policy. `develop` and
stable `main` are persistent. Ordinary code/documentation topics start from and target
develop using squash PRs. Release branches start from a selected develop base; release
and hotfix propagation uses merge-commit PRs, including into develop. Explicitly name the
target scope/milestone; the next version may be `undecided` until release cut. The GitHub
default branch does not choose an integration target. Keep both long-lived branches.

A release identifies its develop base, actual reviewed release head and included results,
excludes staging holes, and satisfies the existing release checks/review. The release head
may contain corrections after its base. Its main merge must preserve that actual head as
a parent and match the reviewed release tree before any authorized tag. Content equality
and commit ancestry are separate checks; neither replaces the other. Infrastructure-only
releases make no mathematical-result claims.

Propagate every release/hotfix/main-first documentation correction to develop, directly
or through an active release, and verify both the intended fix and retention of later
development. An active-release destination remains tracked until develop receives it.
No extra synchronization PR is needed only when the relevant release head is already
integrated and no release/main fixes remain unpropagated, not merely when trees match.
The maintainers determine release cadence and versions from actual maturity, scope and API changes.
PR protection, applicable local validation and normal hosted CI remain in force. Require
the existing workflow's `check` to succeed for the evaluated PR head. No direct/force pushes,
long-lived branch deletion or new approval wait.

Each area owns `scripts/print_axioms/<Area>.lean` and the imports-only
`TDA/<Area>.lean` module list. `TDA.lean` imports those lists and `TDA.Basic`.
Append pins and imports in the area that owns a new module; do not edit another area's
list for an independent result. A textually mergeable PR can use its reviewed, validated
head without a gratuitous develop refresh. Actual source overlap or a failed
integrated build needs resolution and renewed validation of the changed head.

## Evidence and foundations

Read each Issue body and authorized decision comments before implementation and review.
The private [tda-lib Project](https://github.com/orgs/uda-lab/projects/5) holds the overall
roadmap, milestones, priorities and progress. Issues hold full mathematical specifications
and execution contracts: theorem statements, assumptions, sources, natural-language proofs,
Lean APIs, dependencies and validation conditions. Preserve the Issue templates and let the
maintainers choose granularity. Implementers may open follow-up Issues and bug reports.
Project Ready is a planning status, not execution authorization. A maintainer verifies specification, required independent audits, dependencies and validation
before applying `agent:ready` to the Issue. No routine human reapproval is required;
`blocked`, `needs-decision` and `do-not-merge` remain hard stops.
`docs/math/` holds durable source-grounded mathematics, not a second work queue.
Research mathlib and TauCeti coverage before choosing foundations; TauCeti is not currently
a dependency. Keep independent source fidelity review for statement changes.
Use [lean-review-routing](../.agents/skills/lean-review-routing/SKILL.md#semantic-and-api-quality)
for semantic and API quality in ordinary reviews. The consolidated review/refactoring in
CONTRIBUTING.md applies the same criteria to the selected release's exported APIs, starting
with a bounded pilot. Define remaining scope and dependencies on the release Issue and link
outstanding review/fix PRs there. Keep detailed pilot results, findings and validation on
those PRs and route targeted fixes through the normal gates.

## Intake and concurrency

Before taking new work, check competing work and dependencies. Tasks may run concurrently
only when directory or other boundaries clearly separate them, shared API changes and merge
conflicts are unlikely, and resources and review capacity permit; builds that share mutable
paths remain mutually exclusive. Independent builds still need sufficient resources. Ongoing
tasks continue through quality-gated PR merge unless legitimately blocked. This is an intake
guideline, not a repository-local scheduler.

## Documentation and milestone interpretation

Public API documentation requires doc-gen4. It is built at release snapshots with
`scripts/build-docs.sh` in a proven local or self-hosted container, not by a hosted CI
job; it is not a mandatory release gate. Provenance (tag and source SHA,
pins, checksum and size, storage and retention, navigation/search/source-link checks)
is recorded as in CONTRIBUTING.md. No hosting endpoint or permanent URL is chosen
unless needed. Whoever merges a PR into `develop` checks the governing Issue's
acceptance criteria, records the PR and squash commit on the Issue, and closes it when
complete or lists the unfinished acceptance items in its body; this is not
a CI gate. Blueprint is optional. The first stable release need not finish
all Project milestones. Do not invent dates or infer serial execution from milestone order;
the maintainers establish dependencies and release scope from actual mathematical decisions.

## Prerequisites

A checkout needs the pinned Lean toolchain, the cached mathlib that `scripts/bootstrap.sh`
fetches, and `git`. GitHub operations need a client that can read and write Issues and PRs.
`scripts/preflight.sh` reports what the host has. Nothing else is required to follow
[CONTRIBUTING.md](../CONTRIBUTING.md).

The repository vendors four skills under `.agents/skills/`: the project policy, the
continuing loop, review content and disposition, and Issue decomposition. General-purpose
skills for running an Issue queue, delivering a PR, obtaining review and Lean proof
discipline are tooling of the host, like an editor; an agent session applies the ones it has,
and a session that has none follows CONTRIBUTING.md and the vendored skills directly.
§ Harness adapters lists the tooling this repository ships for particular harnesses.

## Commands and gates

The pre-push hook binds each update to the current HEAD commit and requires a clean tracked
index/worktree plus no untracked build-relevant source. Before diffing, it rejects tracked
paths with a set or named Git `filter` attribute, and blocks if `filter.unset` or
`filter.unspecified` clean/process drivers make the attribute result ambiguous. Clean filters
can hide raw worktree changes. Annotated tags are peeled before comparison; tag updates,
updates to main, a main
checkout and explicit stable mode run the full stable gate. Tag deletions and deletion-only
pushes skip source validation. Manual hook
invocation validates HEAD against origin/develop, falling back to origin/main; an unavailable
base or failed path diff selects the full applicable gate. The hook and hosted CI share the
same NUL-safe path classifier.

The local pre-push coverage pass reports `PIN TYPE ADVISORY` for a newly pinned
public declaration whose elaborated type directly mentions a private constant. It
compares pin names across all area files at the integration merge base. Try restating
the declaration from its area import to assess the client impact. Scoped instances
can also require a client test. These diagnostics leave the gate status unchanged.

The same pass reports `PIN DOC ADVISORY` for new pins whose last name component does not
occur in `docs/api.md` or in the "Unreleased" section of `CHANGELOG.md`. It compares sets of
identifiers and interprets no prose, so it shows a candidate to inspect, not that
documentation is missing or wrong: the result may be covered under another name. It prints
only when the integration merge base is known (`scripts/check.sh` computes it when
`TDA_PIN_ADVISORY_BASE` is unset; an explicitly empty value skips it). No advisory fails a
gate. `scripts/check-released-signatures.sh [<tag>]` (manual, before a release, not part of
any gate; it builds the tag in a temporary worktree from the shared Lake cache) lists pinned
declarations whose elaborated type changed since the last tag, or that disappeared, and says
whether the changelog "Unreleased" section names them. It always exits 0 after a comparison.

The coverage pass also checks Comparator coverage in the same environment. Each headline
result listed between the lines `<!-- headline-results:begin -->` and
`<!-- headline-results:end -->` of `docs/api.md` (of `frontier/README.md` for `--frontier`) must
be a target of a Comparator contract that the same gate runs, or have an entry in
`scripts/comparator/exemptions.json` (`frontier/scripts/comparator/exemptions.json`) with a
`reason`, a `detail` and the tracking `issue`. The root contract is `comparator.json`, in the
shape `scripts/check-comparator.sh` accepts; Frontier has no Comparator run, so it has no
contract and covers nothing. The reasons are `definition-not-theorem`, `private-closure` and
`auto-universe`, which the gate checks; `no-runner`, allowed only for Frontier; and
`not-yet-authored`, the backlog. The gate checks the declaration kind of every exempted name
and recomputes `private-closure` and `auto-universe` on a closure walk that starts from the
constants of the theorem's type, as `Lake.Check.compareAt` does for a theorem target, and
expands each constant it reaches by `Lake.Check.runForUsedConsts`, following project constants
only. It fails with `COMPARATOR COVERAGE INPUT ERROR: <message>` for an input it cannot read
exactly or an empty list, `UNCOVERED: <name>` for a listed result with neither,
`STALE EXEMPTION: <name>` for an exemption whose name is absent, unlisted or already a target,
or whose reason does not hold, `NOT A THEOREM: <name>` for a target that is not a theorem and
`UNLISTED CONTRACT TARGET: <name>` for a target that is not listed; otherwise it prints
`COMPARATOR COVERAGE BACKLOG — <k> not-yet-authored` and, last,
`COMPARATOR COVERAGE OK — <n> headline: <c> covered, <e> exempt`, and the gate fails without
these two lines. `scripts/lib/comparator-coverage.py` reads the list, the exemptions and the
contract for the coverage step and renders them as Lean definitions in front of
`scripts/lib/comparator-coverage-body.lean`; its header states the input rules.
`scripts/check-comparator.sh` and Lake's Comparator read `comparator.json` again for their run,
so after that run the gate reads the coverage inputs once more and fails with
`COMPARATOR COVERAGE INPUT CHANGED DURING THE RUN` if they differ from what the coverage step
checked. The incremental gate reuses a recorded pass while the rendered inputs and the modules
declaring their names are unchanged. `scripts/test-comparator-coverage.py` (run by
`scripts/test-guards.sh`) tests the reader, the record key and the CI routing;
`scripts/test-comparator-coverage.sh` (on request; it needs the toolchain, not a library build)
runs the step on a fixture package and requires its exact output lines.

`scripts/check-pin-types.sh [<base-ref>]` (on request, not part of any gate) compares elaborated
types with the merge base (default: with `origin/develop`). An edit to `import` lines can change
which instance a statement elaborates to while its source and printed form stay the same. The
check compares, by name, the structural hash of the type of every pinned declaration and of every
declaration written in a `TDA` source file, private ones included.

- Strict: outside complete `import` rows, each changed existing file under `TDA/` or `TDA.lean`
  has the same code after comments are replaced by one space, code whitespace runs are collapsed
  to one space, trailing row blanks and empty rows are dropped. Character literal contents remain
  exact, and string literal contents are compared as written, except that a literal written
  `name!"…"` (the quote directly after `!`) is treated as interpolated and code inside its braces
  is normalized like other code. A blank-only change inside the braces of a `name!"…"` literal
  that does not interpolate is classified `strict`; a comment or blank change inside any other
  literal, including an interpolated one written with a blank after `!`, is classified `advisory`.
  A changed type or a missing declaration fails the check, and the message lists the constants
  that differ.
- Advisory: anything else under `TDA/` differs, or `lakefile.toml`, `lake-manifest.json` or
  `lean-toolchain` does. Differences are listed and the exit status is 0.

Run it before opening a PR that changes only imports, and record the result there. It builds both
trees; the base is built in a temporary worktree that links to this checkout's packages when both
pin the same dependencies. With both builds in the shared Lake cache it takes about one minute;
modules missing from the cache are compiled first. It stays outside the gates because most PRs
change `TDA/` code and would get only an advisory. After a change to the check or to the mathlib
pin, run `scripts/test-pin-types.sh`: it removes, in scratch copies, two imports whose removal
changes a type, and requires the strict comparison to fail.

`scripts/lean.sh lake env lean scripts/public_theorem_inventory.lean` (manual, outside every
gate) prints a TSV of all public declarations with theorem, pinned, `*Examples`, alias,
first-pass family and reference-count columns for the downstream-use audit.
Review on the final head is checked by whoever merges, under the merge gates of
CONTRIBUTING.md; no script checks it.

An opt-in remote executor can run the gate of ordinary gate-required pushes. The default
is local. Enable an adapter only in this clone's Git config with
`git config --local tda.remoteGate.adapter /absolute/path/to/trusted-adapter`; the resolved
executable must be outside every worktree and the common Git directory. The hook consults
this setting only for ordinary pushes that need a gate. Stable/tag/main updates, deletions
and prose-only pushes keep their existing paths. A configured adapter failure blocks the
push and never falls back to a local pass.

The adapter receives four argv values in order: request JSON, Git source bundle, result JSON
and gate log. It must supervise transport and invoke
`python3 -I -B <exact-checkout>/scripts/lib/remote-gate.py receive --checkout <dedicated-clean-checkout> --request <request> --bundle <bundle> --result <result> --log <log>`.
The receiver requires the requested exact commit in that already-prepared checkout and never
resets it. It verifies raw tracked bytes, index entries/modes/flags, branch identity, bundle
digest, gate-source identity and a fresh one-use request ID; it holds the canonical resource
locks through before/after checks and the canonical gate. The result binds the actual gate
exit and returned log digest. The request timeout defaults to two hours and is capped at two
hours; `TDA_REMOTE_GATE_TIMEOUT_SECONDS` is an external runtime override for bounded testing
or a measured executor limit. The receiver honors the stop file.

The adapter and executor are trusted transport and execution endpoints, not cryptographic
attestation. Keep their addresses, credentials and provisioning only in machine-local
configuration. The adapter must cancel or await its receiver when transport times out; the
receiver terminates only its own gate process group and never claims to clean detached
remote descendants. A remote pass is pre-push feedback, not merge evidence: hosted CI's full
`check` on the evaluated PR head remains authoritative. Protocol fixtures use stub gates and
do not count as Lean or sandbox validation.

`scripts/bootstrap.sh` prepares caches and hooks; `scripts/check.sh` is the full integrity
gate. `scripts/github-setup.sh` is the broad labels/settings/protection bootstrap; do not run
it wholesale for a targeted live setting correction. Read current settings and update only
the approved fields. Develop needs squash and merge methods for its two integration roles;
main uses merge commits. Preserve protections and the existing workflow triggers and
conditional steps. Ordinary PR and integration pushes run CI; do not suppress them with
CI-skip markers. Prose-only changes use focused local checks and the workflow's lightweight
path. Implementation changes run the incremental local gate. Its key computation hashes each
module's build artifacts once per guarded invocation. After a successful full fallback, the gate
reads the audit output once and refreshes the per-module records in one batch with atomic writes
for individual records. The full gate is authoritative in hosted CI on the evaluated PR head.
Optional documentation generation and the note lane retain their own conditions.
Review evidence and merge gates follow CONTRIBUTING.md; review content and disposition
follow `lean-review-routing`. All review findings are observed and resolved or disposed of.
No unsolicited notifications; authorized reports and the Issue/PR record are unaffected.

## Shared execution safeguards

Canonical skills are real directories in `.agents/skills/`. Use these entry points in every
harness:

```sh
scripts/lean.sh lake build
scripts/lean.sh lean <file.lean>
scripts/agent/session-brief.sh
```

A delegated agent job is started through a launcher that takes the same locks and carries a
job identity; § Harness adapters names the launcher this repository ships.

For jobs under the same execution account, the wrappers exclude concurrent writes to the same canonical checkout, Lake build or
dependency paths, including symlink targets. Each target has an exclusive lock and its ancestors have shared locks, so overlapping
directory trees conflict while independent descendants can proceed. Missing symlink targets
are included before creation. The wrappers acquire locks in a common order
and retain them across nested checks and documentation generation. Independent worktrees
with separate mutable dependencies do not share a host-wide build lock. The Lake wrapper
accepts this checkout and the TOML projects `docbuild/` and `frontier/`.
Resource discovery covers their build, configuration and dependency directories during root
operations too.
A symlink to this checkout or to one of these projects, including a nested project directory
that is itself a symlink, names the same workspace: the wrapper compares resolved directories
and locks the resolved targets.
Project and configuration redirection outside that set is rejected. Lake package overrides
(`--packages` and a workspace's `.lake/package-overrides.json`) are rejected too, because their
entries can point at dependency directories that no lock covers. Manifest `lakeDir`
and `packagesDir` select the discovered paths. Explicit Lean outputs (`-o`, `-i`, `-c`, `-b`
and snapshot output options) must stay within these protected resources; temporary fixture
outputs belong under the checkout's ignored scratch directory. Output-shaped arguments
remain conservatively checked with `--run` too. Do not change
dependency/symlink topology during a guarded operation; a detected change requires restarting
the outer gate. Before using the updated wrappers with a shared cache, let jobs using older
wrappers finish: the former `/tmp/lean-build.lock` does not coordinate with path locks.
Do not share writable artifacts through hardlinked copies; use separate copies or visible
symlinked directories whose actual paths the wrappers can lock.

Exclusion protects shared files; it is not a host resource scheduler. Coordinate independent
builds with the other owners according to CPU, memory/cgroup headroom and expected workloads.
A free lock or the headroom probe alone does not establish capacity for another build.
`LEAN_NUM_THREADS` configures each Lean process, separately from the number of concurrent
builds. An explicit positive value is preserved exactly; an unset or empty value is not passed on, so
Lean applies its own default (all hardware threads). The CPUs
detected as available to the process (affinity, capped by any cgroup CPU quota) are reported
for visibility only and never set the thread count. Lean's default does not read a cgroup CPU
quota, and each concurrent Lean worker maps a large span of oleans, so a CPU-quota-limited or
memory-constrained host sets the variable explicitly in its own untracked environment (the
cloud setup script and hosted CI already do), and lowers it after a measured OOM (`exit 137`);
no host value is recorded in this repository.
Cross-account jobs need external coordination; these locks are account-scoped.
`LEAN_GUARD_MIN_AVAIL_MIB` defaults to 1536 and remains configurable. Unavailable
platform metrics are reported as unknown, never as measured spare capacity.
`scripts/bootstrap.sh`, `scripts/check.sh` and axiom audits use the same guarded wrappers.
Every mode of `scripts/check.sh` first runs `scripts/check-mathlib-cache.sh`, which fails before
Lean compiles anything when a prebuilt mathlib artifact is missing or stale.
The stop file (`/tmp/codex-stop`, or the path in `CODEX_STOP_FILE`) blocks guarded Lean work
and new delegated job launches; remove it only when the stopping condition has been resolved. It does not terminate existing jobs automatically.

Command hooks that some harnesses can run before a shell command are optional adapters
(§ Harness adapters). Shared command wrappers remain mandatory independently of hook
activation; arbitrary commands and unsupported execution routes are not guaranteed to be
intercepted. Do not bypass wrappers with raw build commands. Use the same entry points in
linked worktrees.

Each delegated job has a distinct `LOOP_JOB_ID=tda-lib/issue-<n>/<role>`. After its workers
and reviewers finish, source `scripts/agent/codex-chains.sh` and invoke
`reap_codex_chains '<finished job id>'` without that job id in the cleanup caller's environment.
Reclaim only proven finished owned chains. Never terminate live or untagged processes, or
use a worktree path as proof of ownership. Remove unused worktrees and merged Issue branches
after owned jobs finish. Shared disposable paths are `.agents/scratch/` and
`.agents/worktrees/`.

The repository holds no scheduler and no operator configuration. Runtime scheduling and
available models are the responsibility of whoever operates the sessions.

Lake artifact caching and full artifact restoration default on in guarded entry points;
explicit environment values, including `false`, are preserved. The cache defaults to the
main checkout's sibling `.cache/<repo>/lake-artifacts`, outside its linked worktrees, and the
resource plan locks it as a shared writable path. To warm a new worktree, run
`scripts/bootstrap.sh` followed by `scripts/check.sh`. `scripts/agent/session-brief.sh`
reports the cache path and runs the guarded `lake build --no-build TDA` freshness probe.

## Harness adapters

Everything above holds for every harness. The files below adapt particular harnesses to it.
They are conveniences: a session that cannot use one still follows the same rules through
the shared entry points, and no rule in this repository depends on them.

| Adapter | Files | Purpose |
|---|---|---|
| Delegated-job launcher for the Codex CLI | `scripts/codex.sh`, `scripts/agent/codex-chains.sh` | Starts a child job under the shared locks with its `LOOP_JOB_ID`; `reap_codex_chains` reclaims the process chains of a finished job |
| Shell-command hooks | `.claude/settings.json`, `.claude/hooks/`, `.codex/hooks.json` | Route supported shell commands of Claude Code and Codex through the guards when the harness supports hooks and the project hooks are enabled and trusted |
| Skill discovery links | `.claude/skills/` | Symlinks to `.agents/skills/` for a harness that reads that directory |
| Hosted-session setup | `scripts/claude-cloud-setup.sh`, `scripts/claude-cloud-activate.sh`, [Claude Code cloud setup](claude-cloud-setup.md) | Prepares the toolchain, the mathlib cache and a pinned copy of general-purpose workflow skills in an Anthropic-hosted environment |

An adapter for another harness follows the same contract: take the locks of
`scripts/lib/resources.sh` through the shared wrappers, honor the stop file, carry a job
identity on every delegated job, and reclaim only process chains proved to belong to a
finished job.
