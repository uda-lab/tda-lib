# 0004 — Repository guidance is harness-neutral

## Context

The repository is developed by people and by agent sessions of more than one harness. Its
guidance (`AGENTS.md`, `CONTRIBUTING.md`, `docs/orchestration.md`, the skills under
`.agents/skills/`) is read by all of them. A rule that names the means of one setup — a
coordinating agent, a model, a reviewer product and its trigger comment, a script in an
external repository — is false for every other setup, and becomes false for its own setup
when that setup changes.

## Decision

Guidance states what must hold and who is responsible, in terms of roles and evidence:

- **Roles, not names.** Authority belongs to the maintainers: the repository owner and those
  the owner has delegated (ADR 0002). Sessions act as orchestrator, driver, worker,
  independent reviewer or judge. Guidance names no agent, account, vendor or model.
- **Evidence, not procedure.** A requirement is stated by the evidence that satisfies it and
  where that evidence is recorded: for review, an independent review of the final head on the
  PR. How a session obtains it belongs to the workflow skill or tool of its harness.
- **The workflow is complete without agent tooling.** `CONTRIBUTING.md` states the ordinary
  workflow and every merge gate. General-purpose skills are host tooling; a host that lacks
  them loses no gate and gains no exemption.
- **Adapters are separate and optional.** Launchers, command hooks, discovery links and
  hosted-environment setup for particular harnesses are listed in `docs/orchestration.md`
  § Harness adapters. A concrete external source or pinned revision appears only in the
  script that installs it and in that adapter's own document.
- **Operation is outside the repository.** Scheduling, model and effort choice, spending
  and notification channels are decided by whoever operates a session.

Earlier ADRs keep their wording as decision records; where they name a coordinating agent,
read the maintainer role.

## Consequences

A change of reviewer product, model line-up or agent harness requires no change to the rules.
A new harness is supported by adding an adapter under the contract of § Harness adapters.
Reviewers of guidance changes check new rules against this decision.
