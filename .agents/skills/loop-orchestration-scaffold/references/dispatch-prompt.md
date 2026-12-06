# Driver dispatch

Save the filled prompt in `.agents/scratch/dispatch-issue-<n>.md`. Resolve actual available
models at dispatch time in the session's own harness; this template names none.

```text
You are the driver for Issue {{issue_url}} in uda-lab/tda-lib.
Load .agents/skills/tda-lib-orchestration/SKILL.md and lean-review-routing.
Read the Issue body and authorized decision comments; this summary does not replace them.
Branch {{branch}} from develop at {{base_sha}}, worktree {{worktree}}.
Scope: {{allowed_files_and_changes}}.
Inputs and source anchors: {{inputs}}.
Acceptance conditions and known risks: {{acceptance_and_risks}}.
Report through {{authorized_report_channel}} and the governing Issue/PR.

Use the shared guarded Lean commands and the harness's job launcher; honor the stop switch
and resource limits. Delegated jobs carry LOOP_JOB_ID={{job_id}} and get the same specification and bounded scope.
No vendor-specific plugin is required. Never kill unowned or live process chains.
Continue authorized work to completion; report technical blockers with evidence and keep
unaffected work moving. Maintainers decide mathematical changes on the governing Issue.
Run the full gate before opening a PR to develop; run a local adversarial review only under
lean-review-routing's conditions. Obtain the independent PR review that lean-review-routing
requires, dispose of all findings on the PR, and obtain a new review of the final
head after any push. Keep validation evidence in one PR-body block; write
to the Issue only at pickup and close, plus any required specification-change or
missing-source report. Merge your own PR only with all gates satisfied and evaluated-head
binding; do not directly push develop or main. Once no owned worker/reviewer is running, reclaim only proven finished job chains,
remove the unused worktree and merged Issue branch, and report the final result.
```
