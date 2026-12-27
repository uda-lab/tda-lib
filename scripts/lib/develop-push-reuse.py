#!/usr/bin/env python3
"""Decide whether a develop push may reuse the merged PR's hosted full gate.

The rule and its fallback conditions are in `.agents/skills/tda-lib-orchestration/SKILL.md`
(CI and validation); the authorization is ADR 0002's 2026-12-12 addendum (#1498). This
helper implements them fail-closed: `decide` re-checks every fact, and anything missing,
malformed, ambiguous or unexpected yields `eligible=false`, which keeps the full gate.

Subcommands:

  evaluate        Collect the facts from the GitHub REST API and the local checkout,
                  decide, and write `eligible`, `skip` and `reason` to $GITHUB_OUTPUT.
                  Never exits non-zero; an internal error is an ineligible decision.
  decide FILE     Print the decision for a facts JSON file (offline; used by tests).

Evidence is read, never executed: the job log is scanned for the checkout of the pull
request's test merge, and the merge commit it names is then verified through the API
(parents and tree). No build artifact of the pull request run is used.
"""

import datetime
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import urllib.error
import urllib.parse
import urllib.request


WORKFLOW_PATH = ".github/workflows/ci.yml"
JOB_NAME = "check-work"
GATE_STEP = "Full gate (scripts/check.sh)"
DEVELOP_REF = "refs/heads/develop"
MAX_EVIDENCE_AGE = datetime.timedelta(hours=24)
MODES = ("shadow", "enforce")
CHECKOUT_LINE = re.compile(
    r"HEAD is now at ([0-9a-f]{7,40}) Merge ([0-9a-f]{40}) into ([0-9a-f]{40})\s*$"
)
# actions/checkout prints the full commit right after the detached-HEAD message.
LOG_PREFIX = re.compile(r"\A\S+ ")
FULL_SHA_COMMAND = "[command]/usr/bin/git log -1 --format=%H"
SHA = re.compile(r"\A[0-9a-f]{40}\Z")
ZERO_SHA = "0" * 40
LOG_SCAN_LIMIT = 8 * 1024 * 1024
TIMEOUT = 30


class Ineligible(Exception):
    """The facts do not establish that the full gate already checked this tree."""


def parse_time(value):
    if not isinstance(value, str):
        raise Ineligible("missing timestamp")
    try:
        parsed = datetime.datetime.fromisoformat(value.replace("Z", "+00:00"))
    except ValueError:
        raise Ineligible(f"invalid timestamp {value!r}") from None
    if parsed.tzinfo is None:
        raise Ineligible(f"timestamp without zone {value!r}")
    return parsed


def is_sha(value):
    return isinstance(value, str) and SHA.match(value) is not None


def is_id(value):
    return type(value) is int and value > 0


def log_text(line):
    """Strip the runner's timestamp column."""
    return LOG_PREFIX.sub("", line, count=1)


def parse_checkout_line(lines):
    """Return (full merge SHA, head, base) from the job's checkout, or None.

    The first `HEAD is now at` line must name a test merge `Merge <head> into <base>`, and
    the checkout's next `git log -1 --format=%H` output must be the full SHA it abbreviates.
    """
    lines = iter(lines)
    for line in lines:
        if "HEAD is now at " not in line:
            continue
        match = CHECKOUT_LINE.search(line)
        if not match:
            return None
        abbreviated, head, base = match.groups()
        following = [log_text(next_line) for _, next_line in zip(range(4), lines)]
        for index, text in enumerate(following[:-1]):
            if text == FULL_SHA_COMMAND:
                full = following[index + 1]
                if is_sha(full) and full.startswith(abbreviated):
                    return full, head, base
                return None
        return None
    return None


def select_pull(facts):
    sha = facts["sha"]
    merged = [
        pull for pull in facts.get("pulls") or []
        if pull.get("merge_commit_sha") == sha
        and pull.get("base_ref") == "develop"
        and pull.get("merged_at")
    ]
    if len(merged) != 1:
        raise Ineligible(f"{len(merged)} merged develop pull requests have this merge commit")
    pull = merged[0]
    if pull.get("head_repo") != facts["repository"]:
        raise Ineligible("pull request head is not in this repository")
    if not is_sha(pull.get("head_sha")):
        raise Ineligible("pull request head SHA missing")
    return pull


def newest_run(runs, head):
    """The newest ci.yml pull_request run on `head`, or None."""
    candidates = [
        run for run in runs or []
        if run.get("path") == WORKFLOW_PATH
        and run.get("event") == "pull_request"
        and run.get("head_sha") == head
    ]
    if not candidates:
        return None
    for run in candidates:
        if not is_id(run.get("id")):
            raise Ineligible("ci run without an id")
    return max(candidates, key=lambda item: (parse_time(item.get("created_at")), item["id"]))


def select_run(facts, head):
    run = newest_run(facts.get("runs"), head)
    if run is None:
        raise Ineligible("no ci pull_request run on the final head")
    if run.get("status") != "completed" or run.get("conclusion") != "success":
        raise Ineligible(
            f"newest ci run on the final head is {run.get('status')}/{run.get('conclusion')}"
        )
    if run.get("head_repository") != facts["repository"]:
        raise Ineligible("ci run head repository differs")
    if run.get("id") != facts.get("evidence_run_id"):
        raise Ineligible("collected evidence belongs to another run")
    return run


def select_gate_job(facts, run):
    jobs = [job for job in facts.get("jobs") or [] if job.get("name") == JOB_NAME]
    if len(jobs) != 1:
        raise Ineligible(f"{len(jobs)} '{JOB_NAME}' jobs in the evidence attempt")
    job = jobs[0]
    if not is_id(run.get("run_attempt")) or facts.get("jobs_attempt") != run["run_attempt"]:
        raise Ineligible("jobs are not from the run's latest attempt")
    if job.get("conclusion") != "success":
        raise Ineligible(f"'{JOB_NAME}' job conclusion is {job.get('conclusion')}")
    gates = [step for step in job.get("steps") or [] if step.get("name") == GATE_STEP]
    if len(gates) != 1 or gates[0].get("conclusion") != "success":
        state = gates[0].get("conclusion") if len(gates) == 1 else f"{len(gates)} steps"
        raise Ineligible(f"full gate step was not run successfully ({state})")
    if not is_id(job.get("id")) or job["id"] != facts.get("log_job_id"):
        raise Ineligible("checkout evidence belongs to another job")
    return job


def check(facts):
    """Raise Ineligible unless every condition holds; return the evidence run."""
    if facts.get("event") != "push" or facts.get("ref") != DEVELOP_REF:
        raise Ineligible("not a develop push")
    sha, before = facts.get("sha"), facts.get("before")
    if not is_sha(sha) or not is_sha(before) or before == ZERO_SHA:
        raise Ineligible("push without a previous develop revision")
    commit = facts.get("commit") or {}
    parents = commit.get("parents")
    if not isinstance(parents, list) or len(parents) != 1:
        raise Ineligible("pushed commit is not a single-parent squash commit")
    parent = parents[0]
    if parent != before:
        raise Ineligible("push contains more than one commit")
    tree = commit.get("tree")
    if not is_sha(tree):
        raise Ineligible("pushed tree unknown")

    pull = select_pull(facts)
    head = pull["head_sha"]
    run = select_run(facts, head)
    now = parse_time(facts.get("now"))
    finished = parse_time(run.get("updated_at"))
    if finished > now:
        raise Ineligible("evidence run finished after the evaluation time")
    if now - finished > MAX_EVIDENCE_AGE:
        raise Ineligible("evidence older than 24 hours")
    select_gate_job(facts, run)

    checkout = facts.get("checkout")
    if not checkout:
        raise Ineligible("checkout line of the test merge not found in the job log")
    if not isinstance(checkout, (list, tuple)) or len(checkout) != 3:
        raise Ineligible("malformed checkout evidence")
    logged_merge, logged_head, logged_base = checkout
    if not is_sha(logged_merge):
        raise Ineligible("full test merge SHA missing from the job log")
    if logged_head != head:
        raise Ineligible("job checked a different pull request head")
    if logged_base != parent:
        raise Ineligible("develop moved after the pull request's full gate")
    merge = facts.get("merge_commit") or {}
    if merge.get("sha") != logged_merge:
        raise Ineligible("test merge commit could not be resolved")
    if merge.get("parents") != [parent, head]:
        raise Ineligible("test merge commit has other parents")
    if merge.get("tree") != tree:
        raise Ineligible("checked tree differs from the pushed tree")
    return run


def decide(facts, mode):
    """Return the decision dictionary; mode only controls whether an eligible push skips."""
    try:
        run = check(facts)
    except Ineligible as reason:
        eligible, text, evidence = False, str(reason), ""
    except Exception as error:  # malformed facts are never evidence
        eligible, text, evidence = False, f"malformed evidence: {type(error).__name__}", ""
    else:
        eligible = True
        text = f"tree {facts['commit']['tree']} already passed the full gate in run {run['id']}"
        evidence = str(run["id"])
    return {
        "eligible": eligible,
        "skip": eligible and mode == "enforce",
        "mode": mode if mode in MODES else "invalid",
        "reason": text,
        "evidence_run": evidence,
    }


class StripAuthorizationOnHostChange(urllib.request.HTTPRedirectHandler):
    """Follow redirects, but never send the API token to another host (log blob storage)."""

    def redirect_request(self, req, fp, code, msg, headers, newurl):
        new = super().redirect_request(req, fp, code, msg, headers, newurl)
        old, target = urllib.parse.urlsplit(req.full_url), urllib.parse.urlsplit(newurl)
        if new is not None and (target.scheme != "https" or target.netloc != old.netloc):
            for name in list(new.headers):
                if name.lower() == "authorization":
                    del new.headers[name]
            new.unredirected_hdrs.pop("Authorization", None)
        return new


class Api:
    def __init__(self, base, repository, token):
        self.base = base.rstrip("/")
        self.repository = repository
        self.token = token
        self.opener = urllib.request.build_opener(StripAuthorizationOnHostChange)

    def request(self, path, query=None):
        url = f"{self.base}/repos/{self.repository}/{path}"
        if query:
            url += "?" + urllib.parse.urlencode(query)
        request = urllib.request.Request(url, headers={
            "Accept": "application/vnd.github+json",
            "X-GitHub-Api-Version": "2022-11-28",
            "User-Agent": "tda-lib-develop-push-reuse",
        })
        if self.token:
            request.add_header("Authorization", f"Bearer {self.token}")
        return self.opener.open(request, timeout=TIMEOUT)

    def json(self, path, query=None):
        with self.request(path, query) as response:
            return json.load(response)

    def log_lines(self, job_id):
        with self.request(f"actions/jobs/{job_id}/logs") as response:
            read = 0
            for raw in response:
                read += len(raw)
                if read > LOG_SCAN_LIMIT:
                    return
                yield raw.decode("utf-8", "replace").rstrip("\r\n")


def git(*args):
    return subprocess.run(["git", *args], capture_output=True, text=True, check=True).stdout.strip()


def collect(environ, api):
    """Gather the facts `check` needs; stop early when a later fact cannot matter."""
    sha = environ.get("GITHUB_SHA", "")
    facts = {
        "event": environ.get("GITHUB_EVENT_NAME"),
        "ref": environ.get("GITHUB_REF"),
        "repository": environ.get("GITHUB_REPOSITORY"),
        "sha": sha,
        "before": environ.get("BEFORE", ""),
        "now": datetime.datetime.now(datetime.timezone.utc).isoformat(),
    }
    if facts["event"] != "push" or facts["ref"] != DEVELOP_REF or not is_sha(sha):
        return facts
    parents = git("rev-list", "--parents", "-n", "1", sha).split()[1:]
    facts["commit"] = {"parents": parents, "tree": git("rev-parse", f"{sha}^{{tree}}")}
    pulls = api.json(f"commits/{sha}/pulls", {"per_page": 100})
    facts["pulls"] = [{
        "number": pull.get("number"),
        "merge_commit_sha": pull.get("merge_commit_sha"),
        "merged_at": pull.get("merged_at"),
        "base_ref": (pull.get("base") or {}).get("ref"),
        "head_sha": (pull.get("head") or {}).get("sha"),
        "head_repo": ((pull.get("head") or {}).get("repo") or {}).get("full_name"),
    } for pull in pulls]
    try:
        pull = select_pull(facts)
    except Ineligible:
        return facts
    runs = api.json("actions/runs", {
        "head_sha": pull["head_sha"], "event": "pull_request", "per_page": 100,
    }).get("workflow_runs") or []
    facts["runs"] = [{
        "id": run.get("id"),
        "path": run.get("path"),
        "event": run.get("event"),
        "head_sha": run.get("head_sha"),
        "head_repository": (run.get("head_repository") or {}).get("full_name"),
        "status": run.get("status"),
        "conclusion": run.get("conclusion"),
        "created_at": run.get("created_at"),
        "updated_at": run.get("updated_at"),
        "run_attempt": run.get("run_attempt"),
    } for run in runs]
    try:
        run = newest_run(facts["runs"], pull["head_sha"])
    except Ineligible:
        return facts
    if run is None:
        return facts
    facts["evidence_run_id"] = run["id"]
    attempt = run["run_attempt"]
    jobs = api.json(f"actions/runs/{run['id']}/attempts/{attempt}/jobs", {"per_page": 100})
    facts["jobs_attempt"] = attempt
    facts["jobs"] = [{
        "id": job.get("id"),
        "name": job.get("name"),
        "conclusion": job.get("conclusion"),
        "steps": [{"name": step.get("name"), "conclusion": step.get("conclusion")}
                  for step in job.get("steps") or []],
    } for job in jobs.get("jobs") or []]
    named = [job for job in facts["jobs"] if job["name"] == JOB_NAME]
    if len(named) != 1:
        return facts
    facts["log_job_id"] = named[0]["id"]
    checkout = parse_checkout_line(api.log_lines(named[0]["id"]))
    facts["checkout"] = list(checkout) if checkout else None
    if checkout:
        merge = api.json(f"git/commits/{checkout[0]}")
        facts["merge_commit"] = {
            "sha": merge.get("sha"),
            "tree": (merge.get("tree") or {}).get("sha"),
            "parents": [parent.get("sha") for parent in merge.get("parents") or []],
        }
    return facts


def write_outputs(decision, environ):
    lines = [
        f"eligible={'true' if decision['eligible'] else 'false'}",
        f"skip={'true' if decision['skip'] else 'false'}",
        f"evidence-run={decision['evidence_run']}",
        "reason=" + decision["reason"].replace("\n", " "),
    ]
    print(
        f"develop-push-reuse: mode={decision['mode']} eligible={str(decision['eligible']).lower()} "
        f"skip={str(decision['skip']).lower()} evidence-run={decision['evidence_run'] or '-'} "
        f"reason={decision['reason']}",
        flush=True,
    )
    summary = environ.get("GITHUB_STEP_SUMMARY")
    if summary:
        try:
            with open(summary, "a", encoding="utf-8") as handle:
                handle.write(
                    "### Develop push evidence reuse\n\n"
                    f"- mode: `{decision['mode']}`\n"
                    f"- eligible: `{str(decision['eligible']).lower()}`\n"
                    f"- skip: `{str(decision['skip']).lower()}`\n"
                    f"- reason: {decision['reason']}\n"
                )
        except OSError as error:
            print(f"develop-push-reuse: step summary not written: {error}", file=sys.stderr)
    # Outputs last: a failure before this point leaves `skip` unset, i.e. the full gate.
    output = environ.get("GITHUB_OUTPUT")
    if output:
        with open(output, "a", encoding="utf-8") as handle:
            handle.write("\n".join(lines) + "\n")


def evaluate(environ):
    mode = environ.get("TDA_REUSE_MODE", "")
    try:
        api = Api(
            environ.get("GITHUB_API_URL", "https://api.github.com"),
            environ.get("GITHUB_REPOSITORY", ""),
            environ.get("GITHUB_TOKEN", ""),
        )
        facts = collect(environ, api)
        decision = decide(facts, mode)
    except Exception as error:  # fail closed: any collection error keeps the full gate
        decision = {
            "eligible": False, "skip": False, "mode": mode if mode in MODES else "invalid",
            "reason": f"evaluator error: {type(error).__name__}: {error}", "evidence_run": "",
        }
    write_outputs(decision, environ)
    return 0


def main(argv):
    if len(argv) == 2 and argv[1] == "evaluate":
        return evaluate(os.environ)
    if len(argv) == 4 and argv[1] == "decide":
        facts = json.loads(Path(argv[2]).read_text(encoding="utf-8"))
        print(json.dumps(decide(facts, argv[3]), sort_keys=True))
        return 0
    print("usage: develop-push-reuse.py evaluate | decide FACTS.json MODE", file=sys.stderr)
    return 64


if __name__ == "__main__":
    sys.exit(main(sys.argv))
