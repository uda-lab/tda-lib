---
name: lean-review-routing
description: Review order, required review evidence, observation and disposition of review feedback, contract-aware source ↔ Lean comparison and round ceiling for PRs in a Lean formalisation loop — conditional local adversarial review before the PR, review evidence on the PR, evidence placement, substantive-versus-not classification, the merge decision under the merge gates of CONTRIBUTING.md, judge records, five-round ceiling. Use by drivers before opening a PR and after every review round, and by orchestrators when observing PRs, merging or changing routes.
---

# lean-review-routing

Order: **gate → (conditional local review) → open the PR → PR review rounds → merge.**
Never run a local and an external review concurrently: the external one gets spent on defects
the local pass would have caught.

## Evidence placement

Evidence lives where GitHub already records it. The PR body carries one validation block
(evaluated head and base SHAs, exact commands, exit outcomes, axiom and coverage summary),
updated in place for each new head rather than appended as comments. Findings and their
dispositions live in the PR's review threads or one grouped PR comment. The governing Issue
receives one short pickup line, one closing pointer to the integration commit, and only the
reports this loop requires of the driver: a genuine specification change for the maintainers' ruling,
or a missing-source record under the source-fidelity policy. The governing release Issue
defines the review scope, consumer paths and dependencies under CONTRIBUTING.md and links
outstanding review/fix PRs that affect the selected scope. Detailed pilot results, findings,
dispositions and validation evidence stay on those PRs. Keep scratch source, probe narratives,
progress and chronology out of Issues. The commit SHA and the PR's Review events identify
the evidence; do not restate them in prose.

## Local review (conditional, before the PR)

Run one local read-only adversarial pass only when the governing Issue requires it, when the
PR adds or changes public statements against a frozen source interface, or when the diff is
large enough that the external round would be spent on mechanical defects. Otherwise skip
it: the PR review is the review. When run, its findings are fixed before the PR and its
report is not posted anywhere.

Frame it as **numbered, falsifiable risks**, never "review this" (a generic prompt returns
"no major issues" on diffs with real defects). Always include:

1. no statement was weakened, specialised or trivialised and no conclusion narrowed; the
   required public name and type, where the contract freezes them, are unchanged (compare
   against the contract text byte for byte); an omitted source hypothesis is classified per
   § Contract-aware comparison, not assumed harmless or fatal;
2. no proxy hypothesis replaced a source hypothesis (bounded for compact, separable for
   Polish, …);
3. the semantic and API risks in § Semantic and API quality, scoped to the changed surface;
4. any unresolved limitation in the gate evidence (including axiom audit and public theorem
   coverage); use successful mechanical results rather than independently repeating them;
5. no transient artefact, bookkeeping, chronology, `WORKER NOTE` or scratch leftover added
   to the tree;
6. the Issue's own traps, including mandatory fixtures as stated and proved consumers where
   the contract requires them.

Give every reviewer and judge the same governing specification as the implementer: the Issue
body and its authorised decision comments (quoted or linked), not a summary.

Put `git diff develop...HEAD` inside the prompt file (statements only, and say so, if the diff
exceeds the argument limit) and state what the gate already verified so the pass is not spent
re-running it. Read the result in the same turn.

Use either a fresh read-only reviewer session or subagent, or the long-lived teammate route
below, through whatever reviewer facility the harness provides. The reviewer must be distinct
from every implementer whose work it reviews, and a delegated review job carries its own job
identity (`docs/orchestration.md` § Shared execution safeguards).

### Long-lived read-only teammate

A long-lived independent reviewer may serve multiple drivers when local review is required
above. Reuse its session, but supply the complete specification and current evidence for each
unit; a previous verdict does not cover a new head. Keep the worktree unchanged during the
review. Use the existing agent messaging facility with this request and response shape:

```text
REVIEW REQUEST issue=<n> worktree=<path> head=<full-sha> base=<develop-sha> spec=<path> diff=<path> traps=<path> out=<private-report-path> round=<1|2>
REVIEW DONE issue=<n> head=<full-sha> out=<private-report-path> verdict=<pass|findings>
```

`spec` contains the full Issue body and authorised rulings; `diff` contains the diff from the
merge base of `base` and `head`; `traps` contains the numbered risks above and the Issue's own
traps. Include the existing gate results and their limitations in the request. Keep these
inputs and the report outside tracked source.

The reviewer checks `git rev-parse HEAD` against the requested head before reading the diff
and again before returning a verdict. It reads the supplied specification, diff and traps,
then the touched library or documentation and relevant consumers. If the head differs, reply
`STALE HEAD issue=<n> expected=<sha> actual=<sha>` and stop without a verdict; the driver must
send a request for the current head. Never edit source, run a build or repeat gates; report
unverified compile risks as advisory. The only output file is the requested private report.

Write the report with `Verdict`, `Reviewer` (identity and reviewed full head SHA),
`Compiled: no`, numbered substantive/advisory findings, and a risk table stating the evidence
and disposition for each requested risk. Reply `REVIEW DONE` only after saving that report.
Allow at most two local rounds per unit. The limit does not clear an unresolved blocking
finding; stop the dependent PR step and report the blocker if it remains. The private report
is never posted as PR review evidence. Continue through the PR review below, including
its final-head requirement and separate five-request ceiling.

## Semantic and API quality

Apply these criteria in the existing review route to the changed public surface and its
relevant consumers. They apply during current development and the pre-release consolidated
pass in CONTRIBUTING.md. Successful CI establishes the mechanical checks it actually ran;
reviewers spend their effort on the mathematical meaning and use of the API.

- **Faithfulness.** Read definitions, inherited hypotheses and structure fields against the
  intended mathematics. Detect conclusions assumed as premises or hidden in fields, circular
  prerequisites, inconsistent or vacuous hypotheses, and trivial stand-ins. Distinguish an
  honest interface assumption from a missing result presented as proved. For bundled data,
  ask whether unused freedoms allow objects with the same mathematical meaning to differ;
  check extensionality on the inputs the operations and laws actually use. Preserve genuinely
  meaningful choices, such as a selected refinement's index map.
- **Concrete reuse.** Search the pinned mathlib, this library and relevant TauCeti sources
  for the changed constructions and substantial proof steps. A duplication finding names
  the existing declaration, its source revision and how to use it (a short replacement proof
  when useful). Separate exact reuse from a bridge requiring different hypotheses, semantics
  or toolchain. A similarly named object is not evidence of duplication; unavailable search
  is not evidence of absence. Do not introduce a dependency or change a pin merely to satisfy
  a reuse suggestion. Within this library, check new helpers against existing ones, private
  copies in other files included, and name the common lemma to use or extract when the
  import direction permits.
- **Usable interface.** Try representative downstream uses through public lemmas, without
  unfolding implementation definitions. Supply the useful characteristic, introduction,
  elimination, membership, extensionality and operation lemmas for the object's intended
  use; do not require every lemma shape for every definition. Prefer stable simplification
  normal forms and existing combinators to repeated low-level proof plumbing. Keep reusable
  results public in their natural home and proof-specific helpers private.
- **Examples and hypotheses.** Exercise a nondegenerate witness or meaningful consumer as
  well as relevant empty, zero and boundary cases. Existing examples can supply this evidence;
  add a focused example when they cannot. Choose the naturally weakest sufficient hypotheses,
  showing the proposed signature and a checked specialisation when needed. Avoid both unused
  assumptions and speculative abstraction. Apply § Contract-aware comparison to frozen
  interfaces and source claims; a shorter hypothesis list alone proves no comparison.
- **Computability and exposition.** Review abstract theory, executable finite procedures
  and correctness bridges as separate contracts. Noncomputable abstract constructions are
  legitimate; require executability where the procedure promises it and verify the bridge
  to its mathematical specification. Do not turn this into a library-wide constructive
  rewrite. Public mathematical documentation explains objects, hypotheses, results and
  limitations in prerequisite order, without maintenance history or unsupported overclaims.
  `CHANGELOG.md` and `docs/api.md` state what exists, not what is absent: a negative
  sentence ("no …", "not provided") becomes false when a later PR adds the result, and no
  check at writing time can catch that. CONTRIBUTING.md's release reading checks them.
- **Reviewer aids (no expectation of completeness).** Attribution: an author name or numbered
  result in a `TDA/` docstring has a `docs/math/references.md` key not marked "not consulted"
  and the file occurs in a mapping section. Fixtures: which fixture fails if the theorem is
  wrong or a sign is flipped? Beware a fixture proved by `rfl`, an example file that never
  mentions its module's headline theorem, and fixtures only over `ZMod 2` for a statement
  over any commutative ring. Executable entry points: each public executable function is
  `Option`-valued or its docstring states its domain.

Record the specific declarations and consumers examined, evidence for each concrete finding,
and checks performed, failed or not run. A green review summary does not establish source
search or execution that failed. Use the existing PR validation block and review findings;
no separate scorecard, fixed search count, reviewer roster or routine probe is required.
Classify findings and dispose of them under the existing rules below. Preserve compatibility
or state the migration explicitly when a justified API change is made.

These criteria adapt the [TauCeti review rubrics](https://github.com/TauCetiProject/TauCetiReview/tree/76c58c3cffeefb1979e673d71e46c5359237e1dd/rubrics)
on correctness, reuse, API design and generality. Their repository-specific scoring, routing
and compatibility policies do not govern tda-lib.

## PR review

Every PR needs an independent review of its final head before merge
([CONTRIBUTING.md](../../../CONTRIBUTING.md#merge-gates)). The requirement is on the evidence,
not on the means of obtaining it:

- **Independent.** The reviewer is not the implementer: a person, a review service, or a
  read-only agent session distinct from every session that wrote the change. Independence is
  judged by the recorded reviewer identity, not by the account that posted the review.
- **On the PR.** A formal review, or a PR comment beginning `Reviewed-by: <reviewer-id>`,
  durably visible there. The output of a review service is evidence as it stands; do not
  re-post it under another heading.
- **Of the final head.** The review names the commit it covered, or GitHub records it, and
  that commit is the head to be merged.
- **Of the right content.** Its scope includes § Semantic and API quality for the changed
  surface; give the reviewer the relevant consumer paths and the existing gate evidence.

Obtain the review through the review procedure of the delivery-workflow skill or tool your
session has. That procedure, not this repository, knows which review services exist, which
account may request them and how long they take. A session without such a procedure asks a
maintainer or another contributor for review on the PR. This adds no review stage.

A request that has been sent is not evidence: wait for the result. Elapsed time alone is no
reason to conclude that a review will not arrive, and a tool missing on the host says nothing
about the PR. Change the means only on affirmative evidence that the requested review will
not be delivered (an explicit error or refusal recorded on the PR); then a read-only reviewer
distinct from the implementer reviews the PR head and posts the `Reviewed-by:` comment with
its findings and the head SHA it covered. Read reviews of every state and author; a review
service may deliver its result as a comment.

## Observation, disposition and merge

One policy for the driver and the orchestrator; The continuing loop, the orchestrator tick and the dispatch
prompt refer here.

```markdown
Observe current review bodies, comments and threads without filters that
hide relevant interventions. Apply the evidence, feedback-disposition and
existing-authority gates of CONTRIBUTING.md before merge. Handle
ordinary corrections autonomously; owner participation alone creates no
checkpoint. Pause only actions dependent on an actual blocking condition.
```

- A returned review proves acquisition, not disposition; a negative review is evidence that
  review happened, and its findings still need a disposition.
- Owner comments and correction pushes are ordinary input: integrate, validate and review them
  like any other change. An addressed ordinary change request proceeds under the existing
  merge authority without a new owner verdict.
- A reservation — stated in the governing Issue or explicit instruction, or a clear owner
  statement on the Issue or PR such as "review still underway" or "wait for my decision on X",
  no keyword required — holds until an authorised amendment removes or satisfies it. Owner
  activity alone is not a reservation. A correction push, a report, or a request for re-review does not satisfy it.
  Pause the dependent merge; continue other authorised work.
- Record dispositions where the feedback lives: a thread reply, a linked fix or one grouped PR
  comment. No separate ledger. Explain a non-action only when it affects acceptance.
- Do not require `reviewDecision == APPROVED` and do not treat an absent optional signal as a
  blocker. Use `gh pr merge <N> --squash --match-head-commit <evaluated head>` for ordinary
  develop topic PRs. Use `--merge` for release/hotfix propagation into develop and for
  stable main integrations, following CONTRIBUTING.md and ADR 0002. Refresh the observed
  head and latest interventions before merging.

## Classification after every round

A finding is **substantive** (blocking) if acting on it would change a Lean statement, the
validity of a proof step, the axiom footprint, the behaviour of a guard or CI, or the
correspondence between the Lean development and the source. Severity follows the established
mathematical defect or contract violation (§ Contract-aware comparison), not the mere absence
of a written hypothesis. An unusable or incompatible required API, unconstrained data that
breaks its equality contract, or a mathematical overclaim is classified by that defect;
cosmetic API preferences alone are non-substantive. Wording, naming, comment style,
preference and restatement of something already correct are not, however confidently argued.

- Substantive → fix, push, record the disposition, and re-request review of the new head
  as § PR review requires. No additional reviewer is dispatched for this.
- Non-substantive → no further round for it. The orchestrator files a hygiene Issue for anything
  worth keeping.
- Any push after review, substantive or not (including a wording fix, rebase or conflict
  resolution), invalidates the evidence for the changed head: re-request review of the final
  head before merge. Evidence on a stale head never covers later
  changes.

**Five rounds is the ceiling for new automatic review requests on one PR.** Same defect shape
three rounds running → change the structure, not the instance. The ceiling limits rounds; it
does not dispose of a blocking finding, pass a failing gate or satisfy a reserved decision, and
neither does a clean result from another reviewer. A blocking finding raised at the ceiling is
fixed and its changed content reviewed by another independent reviewer (a `Reviewed-by:`
comment); if blocking findings keep arriving, stop the merge and report a
Specification or Technical blocker with the evidence. Non-blocking remainder goes into one
follow-up Issue.

## Judge records

A judge review runs only when the governing Issue requires one for a PR; it is not a
routine round and is never added after the PR review as a parent approval step. Its verdict is an ordinary review record under the
reviewer-identity contract above (a `Reviewed-by:` comment on the PR) — no second
`Judged-by` format, no duplicate judge and review posts, no separate status ledger, and no
per-theorem table required for formatting. It states the reviewed
revision (commit SHA) and the comparison mode actually used: `source-based` (the primary source
was read) or `digest-based` (compared against something other than the primary source — the
`docs/math/` digest, a secondary source or the owner's brief — named in the record). These are
the only two modes; partial coverage is a qualifier stated with either. Its
body or links identify the target, the source or digest compared, and the verdict. The mode
describes the evidence; it does not waive a source comparison the Issue requires.
A `digest-based` verdict never closes a required primary-source comparison: that stays
tracked as outstanding work (the source-fidelity policy of `loop-orchestration-scaffold`).

## Statement-changing PRs

Any PR that adds or changes a public statement carries a short source ↔ Lean correspondence
section in its body, and its reviewer checks literal Lean vs source, hidden assumptions,
boundary cases and quantifier/domain mistakes. The PR review covers this by default;
the governing Issue may additionally require a judge (read-only, applying Lean proof
discipline and semantic-preservation review) for results whose source
comparison is contested or release-scoped, stated in the contract before dispatch. Every such review applies the next section.

## Contract-aware comparison

```markdown
Compare the complete statements, inherited assumptions and specialisation
map before classifying an omitted source hypothesis. A proved result that
entails the requested source result is not a mathematical weakening.
Do not infer strict generalisation or equivalence merely from a shorter
hypothesis list or an unused proof argument.

Check the deliverable contract separately. Preserve a required exact
public name and type, or the expressly requested source-form statement,
even when a stronger supporting theorem is available. When no exact
interface is required, do not manufacture a mandatory specialisation
corollary merely to reproduce unused hypotheses.
```

Two separate questions, answered in the review record:

- **Mathematics.** Which relationship is established: equivalent, the source result as a
  checked specialisation of the Lean result, or weaker? Distinguish removal of a genuinely
  redundant assumption from extension to additional cases; a proof not using an assumption is
  not evidence that it follows from the others. Claim strictness only where it is established.
  A changed assumed interface or structure field is checked for its actual consequences, not
  treated as a proved strengthening.
- **Contract.** What does the governing Issue require: a proof of the source result, the
  source-form statement, or a frozen public name and type? A stronger supporting theorem may
  coexist with the required public result. If the contract requires the source statement,
  supply its checked specialisation; if it also freezes the name and type, keep that entry
  point — an unrelated new alias does not satisfy it. Do not add unused hypotheses to every
  result, and do not silently replace a frozen interface.

Severity follows the established defect or violation. A legitimate strengthening within the
contract does not block; an exact-interface mismatch can block delivery even when the Lean
result implies the source. Never assign ADVISORY solely because a theorem is proved or a
written hypothesis is absent. State the relationship succinctly where readers or callers need
it (docstring, correspondence section).

## Source beats digest

Compare against the directly available authoritative source (fetch the arXiv/DOI text, under
the rights condition below) rather than defaulting to the digest; a reviewer's "the paper says
X" is checked against the paper before ruling. Digests have been wrong in exactly this shape
before. A citation or a digest
does not establish that the primary source was read: record the comparison mode actually used
(§ Judge records).

Rights condition for an agent reviewer: it opens, fetches or searches for the text of an article
or book only when `docs/math/references.md` records, for the exact manifestation to be opened
(version or edition), a rights profile whose evidence covers processing of that text by the
reviewer (**CC4** or **CC3**, under the conditions stated there). A profile recorded for another
manifestation of the same work does not carry over. In every other case — profile **AR** or
**U**, no profile recorded for that manifestation, no register entry — the reviewer does not
open the text, also not to find out its licence. The review is then `digest-based` (§ Judge
records): it compares against the Issue contract and the register entry where one exists, names
what it compared against, and states an absent entry; a required primary-source comparison
stays outstanding. A statement that rests on a text opened against this condition is not review
evidence.
