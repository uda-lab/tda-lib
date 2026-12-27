#!/usr/bin/env python3
"""Offline tests for the develop-push evidence reuse decision (#1498) and its workflow wiring.

No network and no Lean: decisions run on recorded fact bundles shaped like the facts that
`scripts/lib/develop-push-reuse.py evaluate` collects, and the Git fixtures build real
commits in a temporary repository.
"""

import copy
import datetime
import importlib.util
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile
import unittest
from unittest import mock
import urllib.request


SOURCE = Path(__file__).resolve().parents[2]
HELPER = SOURCE / "scripts/lib/develop-push-reuse.py"
WORKFLOW = SOURCE / ".github/workflows/ci.yml"

spec = importlib.util.spec_from_file_location("develop_push_reuse", HELPER)
reuse = importlib.util.module_from_spec(spec)
spec.loader.exec_module(reuse)

REPO = "uda-lab/tda-lib"
# Shapes follow the recorded #1495 merge: develop 849e9d8 -> squash 3c26f97, PR head e5f38b4,
# full-gate run 48808344343 whose checkout line names test merge 89720b3 (tree ea20f2e).
PARENT = "849e9d836ddc4cf0a7515bea42c3e30d210d7093"
SQUASH = "3c26f97a8f759c171b85f38c5c6dadd09c8fd515"
HEAD = "e5f38b4f004a4f6fa0697cc6d44ffcf61a45b7a4"
MERGE = "89720b36c859f4bddf7c4b86ed4802ef1af2c011"
TREE = "ea20f2ead81ac86a8c2c91af96dfa9eac087ca78"
OTHER = "1" * 40
RUN = 48808344343
JOB = 150064773618


def base_facts():
    return {
        "event": "push",
        "ref": "refs/heads/develop",
        "repository": REPO,
        "sha": SQUASH,
        "before": PARENT,
        "now": "2026-12-11T15:15:13+00:00",
        "commit": {"parents": [PARENT], "tree": TREE},
        "pulls": [
            {"number": 1495, "merge_commit_sha": SQUASH, "merged_at": "2026-12-11T15:15:08Z",
             "base_ref": "develop", "head_sha": HEAD, "head_repo": REPO},
            {"number": 1497, "merge_commit_sha": "2" * 40, "merged_at": None,
             "base_ref": "develop", "head_sha": "3" * 40, "head_repo": REPO},
        ],
        "runs": [
            {"id": RUN, "path": ".github/workflows/ci.yml", "event": "pull_request",
             "head_sha": HEAD, "head_repository": REPO, "status": "completed",
             "conclusion": "success", "created_at": "2026-12-11T14:59:16Z",
             "updated_at": "2026-12-11T15:12:49Z", "run_attempt": 1},
            {"id": RUN - 312354, "path": ".github/workflows/ci.yml", "event": "pull_request",
             "head_sha": HEAD, "head_repository": REPO, "status": "completed",
             "conclusion": "skipped", "created_at": "2026-12-11T14:57:32Z",
             "updated_at": "2026-12-11T14:57:34Z", "run_attempt": 1},
            {"id": RUN - 312379, "path": ".github/workflows/pages.yml", "event": "pull_request",
             "head_sha": HEAD, "head_repository": REPO, "status": "completed",
             "conclusion": "success", "created_at": "2026-12-11T15:01:00Z",
             "updated_at": "2026-12-11T15:02:00Z", "run_attempt": 1},
        ],
        "evidence_run_id": RUN,
        "jobs_attempt": 1,
        "jobs": [{"id": JOB, "name": "check-work", "conclusion": "success", "steps": [
            {"name": "Run actions/checkout@v4", "conclusion": "success"},
            {"name": "Full gate (scripts/check.sh)", "conclusion": "success"},
            {"name": "Save TDA build cache", "conclusion": "skipped"},
        ]}],
        "log_job_id": JOB,
        "checkout": [MERGE, HEAD, PARENT],
        "merge_commit": {"sha": MERGE, "tree": TREE, "parents": [PARENT, HEAD]},
    }


def evidence_run(facts):
    return next(run for run in facts["runs"] if run["id"] == RUN)


class DecisionTests(unittest.TestCase):
    def assertIneligible(self, facts, fragment):
        for mode in ("shadow", "enforce"):
            decision = reuse.decide(facts, mode)
            self.assertFalse(decision["eligible"], decision)
            self.assertFalse(decision["skip"], decision)
            self.assertIn(fragment, decision["reason"])

    def test_recorded_same_tree_merge_is_eligible(self):
        facts = base_facts()
        shadow = reuse.decide(facts, "shadow")
        self.assertTrue(shadow["eligible"])
        self.assertFalse(shadow["skip"])
        self.assertEqual(shadow["evidence_run"], str(RUN))
        enforce = reuse.decide(facts, "enforce")
        self.assertTrue(enforce["eligible"])
        self.assertTrue(enforce["skip"])

    def test_unknown_mode_never_skips(self):
        for mode in ("", "Enforce", "on", "true"):
            decision = reuse.decide(base_facts(), mode)
            self.assertTrue(decision["eligible"])
            self.assertFalse(decision["skip"])
            self.assertEqual(decision["mode"], "invalid")

    def test_non_develop_push_and_other_events(self):
        for key, value in (("event", "pull_request"), ("event", "workflow_dispatch"),
                           ("ref", "refs/heads/main"), ("ref", "refs/heads/release/v0.6.0")):
            facts = base_facts()
            facts[key] = value
            self.assertIneligible(facts, "not a develop push")

    def test_push_shape(self):
        facts = base_facts()
        facts["before"] = "0" * 40
        self.assertIneligible(facts, "without a previous develop revision")
        facts = base_facts()
        facts["commit"]["parents"] = [PARENT, HEAD]
        self.assertIneligible(facts, "single-parent squash")
        facts = base_facts()
        facts["before"] = OTHER
        self.assertIneligible(facts, "more than one commit")
        facts = base_facts()
        del facts["commit"]
        self.assertIneligible(facts, "single-parent squash")

    def test_pull_request_linkage(self):
        facts = base_facts()
        facts["pulls"] = facts["pulls"][1:]
        self.assertIneligible(facts, "0 merged develop pull requests")
        facts = base_facts()
        facts["pulls"].append(dict(facts["pulls"][0], number=9999))
        self.assertIneligible(facts, "2 merged develop pull requests")
        facts = base_facts()
        facts["pulls"][0]["base_ref"] = "main"
        self.assertIneligible(facts, "0 merged develop pull requests")
        facts = base_facts()
        facts["pulls"][0]["head_repo"] = "someone/tda-lib"
        self.assertIneligible(facts, "not in this repository")
        facts = base_facts()
        facts["pulls"][0]["head_repo"] = None
        self.assertIneligible(facts, "not in this repository")

    def test_run_selection(self):
        facts = base_facts()
        facts["runs"] = [run for run in facts["runs"] if run["id"] != RUN]
        self.assertIneligible(facts, "skipped")
        facts = base_facts()
        evidence_run(facts)["path"] = ".github/workflows/other.yml"
        self.assertIneligible(facts, "skipped")
        for status, conclusion in (("completed", "failure"), ("completed", "cancelled"),
                                   ("in_progress", None), ("completed", "skipped")):
            facts = base_facts()
            evidence_run(facts).update(status=status, conclusion=conclusion)
            self.assertIneligible(facts, "newest ci run on the final head")
        facts = base_facts()
        evidence_run(facts)["head_repository"] = "someone/tda-lib"
        self.assertIneligible(facts, "head repository differs")
        facts = base_facts()
        for run in facts["runs"]:
            run["event"] = "push"
        self.assertIneligible(facts, "no ci pull_request run")

    def test_superseded_by_a_newer_run(self):
        facts = base_facts()
        newer = dict(evidence_run(facts), id=RUN + 5, created_at="2026-12-11T15:13:00Z",
                     updated_at="2026-12-11T15:13:05Z", status="completed", conclusion="cancelled")
        facts["runs"].append(newer)
        self.assertIneligible(facts, "completed/cancelled")
        facts = base_facts()
        newer = dict(evidence_run(facts), id=RUN + 5, created_at="2026-12-11T15:13:00Z",
                     updated_at="2026-12-11T15:14:00Z")
        facts["runs"].append(newer)
        self.assertIneligible(facts, "another run")

    def test_evidence_age(self):
        facts = base_facts()
        facts["now"] = "2026-12-12T15:12:49+00:00"
        self.assertTrue(reuse.decide(facts, "enforce")["eligible"])
        facts["now"] = "2026-12-12T15:12:50+00:00"
        self.assertIneligible(facts, "older than 24 hours")
        facts = base_facts()
        facts["now"] = "2026-12-11T15:00:00+00:00"
        self.assertIneligible(facts, "after the evaluation time")
        facts = base_facts()
        evidence_run(facts)["updated_at"] = "not a time"
        self.assertIneligible(facts, "invalid timestamp")

    def test_gate_job_and_attempt(self):
        facts = base_facts()
        facts["jobs"][0]["steps"][1]["conclusion"] = "skipped"
        self.assertIneligible(facts, "full gate step was not run successfully (skipped)")
        facts = base_facts()
        facts["jobs"][0]["steps"].pop(1)
        self.assertIneligible(facts, "0 steps")
        facts = base_facts()
        facts["jobs"][0]["steps"].append({"name": "Full gate (scripts/check.sh)", "conclusion": "success"})
        self.assertIneligible(facts, "2 steps")
        facts = base_facts()
        facts["jobs"][0]["conclusion"] = "failure"
        self.assertIneligible(facts, "job conclusion is failure")
        facts = base_facts()
        facts["jobs"] = []
        self.assertIneligible(facts, "0 'check-work' jobs")
        facts = base_facts()
        facts["jobs"].append(dict(facts["jobs"][0], id=JOB + 1))
        self.assertIneligible(facts, "2 'check-work' jobs")
        facts = base_facts()
        evidence_run(facts)["run_attempt"] = 2
        self.assertIneligible(facts, "latest attempt")
        facts = base_facts()
        facts["log_job_id"] = JOB + 1
        self.assertIneligible(facts, "another job")

    def test_checkout_and_merge_commit(self):
        facts = base_facts()
        facts["checkout"] = None
        self.assertIneligible(facts, "checkout line")
        facts = base_facts()
        facts["checkout"][1] = OTHER
        self.assertIneligible(facts, "different pull request head")
        facts = base_facts()
        facts["checkout"][2] = OTHER
        self.assertIneligible(facts, "develop moved")
        facts = base_facts()
        facts["checkout"][0] = "89720b3"
        self.assertIneligible(facts, "full test merge SHA missing")
        for malformed in ([MERGE, HEAD], "x", 7):
            facts = base_facts()
            facts["checkout"] = malformed
            self.assertIneligible(facts, "malformed checkout")
        facts = base_facts()
        facts["merge_commit"] = None
        self.assertIneligible(facts, "could not be resolved")
        facts = base_facts()
        facts["merge_commit"]["sha"] = OTHER
        self.assertIneligible(facts, "could not be resolved")
        facts = base_facts()
        facts["merge_commit"]["parents"] = [HEAD, PARENT]
        self.assertIneligible(facts, "other parents")
        facts = base_facts()
        facts["merge_commit"]["tree"] = OTHER
        self.assertIneligible(facts, "checked tree differs")

    def test_recorded_changed_base_case(self):
        # #1467: the PR's last full gate checked a merge into 3917b60, but develop had moved
        # to 1dd45e9 (#1466) before the squash, so its tree differs.
        facts = base_facts()
        facts["checkout"][2] = "3917b60460" + "0" * 30
        facts["commit"]["tree"] = OTHER
        self.assertIneligible(facts, "develop moved")

    def test_missing_ids_and_attempts_are_not_equal(self):
        facts = base_facts()
        evidence_run(facts)["id"] = None
        facts["evidence_run_id"] = None
        self.assertIneligible(facts, "without an id")
        facts = base_facts()
        evidence_run(facts)["run_attempt"] = None
        facts["jobs_attempt"] = None
        self.assertIneligible(facts, "latest attempt")
        facts = base_facts()
        facts["jobs"][0]["id"] = None
        facts["log_job_id"] = None
        self.assertIneligible(facts, "another job")
        facts = base_facts()
        facts["jobs"][0]["id"] = True
        facts["log_job_id"] = True
        self.assertIneligible(facts, "another job")

    def test_malformed_facts_fail_closed(self):
        for mutate in (
            lambda facts: facts.update(runs="x"),
            lambda facts: facts.update(commit=[]),
            lambda facts: facts.update(pulls=[None]),
            lambda facts: facts["jobs"][0].update(steps=[None]),
        ):
            facts = base_facts()
            mutate(facts)
            decision = reuse.decide(facts, "enforce")
            self.assertFalse(decision["eligible"])
            self.assertFalse(decision["skip"])

    def test_decide_cli_matches_module(self):
        with tempfile.TemporaryDirectory(prefix="reuse-decide-") as tmp:
            path = Path(tmp) / "facts.json"
            path.write_text(json.dumps(base_facts()), encoding="utf-8")
            result = subprocess.run(["python3", "-I", "-B", str(HELPER), "decide", str(path), "enforce"],
                                    capture_output=True, text=True, check=False)
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertEqual(json.loads(result.stdout), reuse.decide(base_facts(), "enforce"))


def checkout_lines(abbreviated="89720b3", full=MERGE, head=HEAD, base=PARENT):
    """The checkout step's lines as recorded in run 48808344343 (job log of #1495)."""
    return [
        "2026-12-11T14:59:25.2485615Z You are in 'detached HEAD' state.",
        f"2026-12-11T14:59:25.2508218Z HEAD is now at {abbreviated} Merge {head} into {base}",
        "2026-12-11T14:59:25.2509845Z ##[endgroup]",
        "2026-12-11T14:59:25.2545461Z [command]/usr/bin/git log -1 --format=%H",
        f"2026-12-11T14:59:25.2567398Z {full}",
    ]


class CheckoutLineTests(unittest.TestCase):
    def test_recorded_checkout(self):
        lines = checkout_lines()
        self.assertEqual(reuse.parse_checkout_line(lines), (MERGE, HEAD, PARENT))
        self.assertEqual(reuse.parse_checkout_line(iter(lines)), (MERGE, HEAD, PARENT))

    def test_first_checkout_line_only(self):
        lines = checkout_lines() + checkout_lines("abcdef0", OTHER, OTHER, OTHER)
        self.assertEqual(reuse.parse_checkout_line(lines), (MERGE, HEAD, PARENT))
        lines = checkout_lines(full=OTHER) + checkout_lines()
        self.assertIsNone(reuse.parse_checkout_line(lines))

    def test_full_sha_must_follow_and_match(self):
        self.assertIsNone(reuse.parse_checkout_line(checkout_lines()[:-1]))
        self.assertIsNone(reuse.parse_checkout_line(checkout_lines(full=OTHER)))
        self.assertIsNone(reuse.parse_checkout_line(checkout_lines(full="89720b3")))
        lines = checkout_lines()
        lines[3:3] = ["2026-12-11T14:59:25Z a", "2026-12-11T14:59:25Z b", "2026-12-11T14:59:25Z c"]
        self.assertIsNone(reuse.parse_checkout_line(lines))

    def test_non_merge_first_line_is_not_evidence(self):
        lines = ["2026-12-11T14:59:25Z HEAD is now at 89720b3 Some commit subject"] + checkout_lines()
        self.assertIsNone(reuse.parse_checkout_line(lines))
        self.assertIsNone(reuse.parse_checkout_line([]))
        lines = checkout_lines()
        lines[1] += " trailing"
        self.assertIsNone(reuse.parse_checkout_line(lines))


class RedirectTests(unittest.TestCase):
    def follow(self, old, new):
        handler = reuse.StripAuthorizationOnHostChange()
        request = urllib.request.Request(old, headers={"Authorization": "Bearer secret"})
        return handler.redirect_request(request, None, 302, "Found", {}, new)

    def test_token_not_sent_to_log_storage(self):
        redirected = self.follow("https://api.github.com/repos/a/b/actions/jobs/1/logs",
                                 "https://results-receiver.example.net/log?sig=x")
        self.assertIsNone(redirected.get_header("Authorization"))

    def test_token_not_sent_over_plain_http(self):
        redirected = self.follow("https://api.github.com/repos/a/b/commits/abc",
                                 "http://api.github.com/repos/a/b/commits/abc")
        self.assertIsNone(redirected.get_header("Authorization"))

    def test_token_kept_on_same_host(self):
        redirected = self.follow("https://api.github.com/repos/a/b/commits/abc",
                                 "https://api.github.com/repositories/1/commits/abc")
        self.assertEqual(redirected.get_header("Authorization"), "Bearer secret")


def fixture_env():
    env = {key: value for key, value in os.environ.items()
           if key not in ("GIT_DIR", "GIT_WORK_TREE", "GIT_INDEX_FILE")}
    env.update(GIT_CONFIG_GLOBAL=os.devnull, GIT_CONFIG_NOSYSTEM="1",
               GIT_AUTHOR_NAME="t", GIT_AUTHOR_EMAIL="t@example.invalid",
               GIT_COMMITTER_NAME="t", GIT_COMMITTER_EMAIL="t@example.invalid")
    return env


class StubApi:
    """Serves the recorded #1495 evidence in the API's own shapes."""

    def __init__(self, log=None):
        self.log = checkout_lines() if log is None else log
        self.paths = []

    def json(self, path, query=None):
        self.paths.append(path)
        if path == f"commits/{SQUASH}/pulls":
            return [{"number": 1495, "merge_commit_sha": SQUASH, "merged_at": "2026-12-11T15:15:08Z",
                     "base": {"ref": "develop"},
                     "head": {"sha": HEAD, "repo": {"full_name": REPO}}}]
        if path == "actions/runs":
            self.assertQuery(query, {"head_sha": HEAD, "event": "pull_request"})
            facts = base_facts()
            return {"workflow_runs": [dict(run, head_repository={"full_name": run["head_repository"]})
                                      for run in facts["runs"]]}
        if path == f"actions/runs/{RUN}/attempts/1/jobs":
            return {"jobs": base_facts()["jobs"]}
        if path == f"git/commits/{MERGE}":
            return {"sha": MERGE, "tree": {"sha": TREE},
                    "parents": [{"sha": PARENT}, {"sha": HEAD}]}
        raise AssertionError(f"unexpected API path {path}")

    @staticmethod
    def assertQuery(query, expected):
        for key, value in expected.items():
            if query.get(key) != value:
                raise AssertionError(f"query {query} lacks {key}={value}")

    def log_lines(self, job_id):
        self.paths.append(f"actions/jobs/{job_id}/logs")
        return iter(self.log)


class CollectTests(unittest.TestCase):
    ENV = {"GITHUB_EVENT_NAME": "push", "GITHUB_REF": "refs/heads/develop",
           "GITHUB_REPOSITORY": REPO, "GITHUB_SHA": SQUASH, "BEFORE": PARENT}

    def collect(self, api):
        def git(*args):
            if args[:1] == ("rev-list",):
                return f"{SQUASH} {PARENT}"
            return TREE
        with mock.patch.object(reuse, "git", git):
            facts = reuse.collect(dict(self.ENV), api)
        facts["now"] = base_facts()["now"]
        return facts

    def test_collected_recorded_evidence_is_eligible(self):
        api = StubApi()
        decision = reuse.decide(self.collect(api), "enforce")
        self.assertTrue(decision["eligible"], decision["reason"])
        self.assertTrue(decision["skip"])
        self.assertEqual(decision["evidence_run"], str(RUN))
        self.assertIn(f"git/commits/{MERGE}", api.paths)

    def test_collected_log_without_full_sha_is_ineligible(self):
        api = StubApi(log=checkout_lines()[:2])
        decision = reuse.decide(self.collect(api), "enforce")
        self.assertFalse(decision["eligible"])
        self.assertNotIn(f"git/commits/{MERGE}", api.paths)


class EvaluateTests(unittest.TestCase):
    def run_evaluate(self, root, extra):
        env = fixture_env()
        env.update({
            "GITHUB_OUTPUT": str(root / "output"),
            "GITHUB_STEP_SUMMARY": str(root / "summary"),
            "GITHUB_REPOSITORY": REPO,
            "GITHUB_TOKEN": "",
            "TDA_REUSE_MODE": "enforce",
        })
        env.update(extra)
        result = subprocess.run(["python3", "-I", "-B", str(HELPER), "evaluate"], cwd=root, env=env,
                                capture_output=True, text=True, check=False, timeout=120)
        self.assertEqual(result.returncode, 0, result.stderr)
        return result, dict(line.split("=", 1) for line in
                            (root / "output").read_text(encoding="utf-8").splitlines())

    def test_unreachable_api_fails_closed(self):
        with tempfile.TemporaryDirectory(prefix="reuse-eval-") as tmp:
            root = Path(tmp)
            subprocess.run(["git", "init", "-q", "-b", "develop", "r"], cwd=root, env=fixture_env(), check=True)
            repo = root / "r"
            (repo / "a").write_text("a\n")
            subprocess.run(["git", "add", "a"], cwd=repo, env=fixture_env(), check=True)
            subprocess.run(["git", "commit", "-qm", "a"], cwd=repo, env=fixture_env(), check=True)
            first = subprocess.run(["git", "rev-parse", "HEAD"], cwd=repo, env=fixture_env(),
                                   capture_output=True, text=True, check=True).stdout.strip()
            (repo / "a").write_text("b\n")
            subprocess.run(["git", "commit", "-qam", "b"], cwd=repo, env=fixture_env(), check=True)
            second = subprocess.run(["git", "rev-parse", "HEAD"], cwd=repo, env=fixture_env(),
                                    capture_output=True, text=True, check=True).stdout.strip()
            result, outputs = self.run_evaluate(repo, {
                "GITHUB_EVENT_NAME": "push", "GITHUB_REF": "refs/heads/develop",
                "GITHUB_SHA": second, "BEFORE": first,
                "GITHUB_API_URL": "http://127.0.0.1:9",
            })
            self.assertEqual(outputs["eligible"], "false")
            self.assertEqual(outputs["skip"], "false")
            self.assertIn("evaluator error", outputs["reason"])
            self.assertIn("skip=false", result.stdout)
            self.assertIn("Develop push evidence reuse", (repo / "summary").read_text())

    def test_pull_request_event_needs_no_network(self):
        with tempfile.TemporaryDirectory(prefix="reuse-eval-") as tmp:
            root = Path(tmp)
            _, outputs = self.run_evaluate(root, {
                "GITHUB_EVENT_NAME": "pull_request", "GITHUB_REF": "refs/pull/1/merge",
                "GITHUB_SHA": SQUASH, "GITHUB_API_URL": "http://127.0.0.1:9",
            })
            self.assertEqual(outputs, {"eligible": "false", "skip": "false",
                                       "evidence-run": "", "reason": "not a develop push"})


class GitTreeFixtureTests(unittest.TestCase):
    """The tree equality the decision relies on, with real commits."""

    def git(self, repo, *args):
        return subprocess.run(["git", *args], cwd=repo, env=fixture_env(), capture_output=True,
                              text=True, check=True).stdout.strip()

    def test_same_base_squash_equals_test_merge_and_changed_base_differs(self):
        with tempfile.TemporaryDirectory(prefix="reuse-git-") as tmp:
            repo = Path(tmp)
            self.git(repo, "init", "-q", "-b", "develop")
            (repo / "a").write_text("a\n")
            (repo / "b").write_text("b\n")
            self.git(repo, "add", "a", "b")
            self.git(repo, "commit", "-qm", "base")
            base = self.git(repo, "rev-parse", "HEAD")
            self.git(repo, "switch", "-qc", "topic")
            (repo / "a").write_text("a2\n")
            self.git(repo, "commit", "-qam", "topic")
            head = self.git(repo, "rev-parse", "HEAD")

            # The PR job's test merge: head merged into the base it saw.
            self.git(repo, "checkout", "-q", "--detach", base)
            self.git(repo, "merge", "-q", "--no-ff", "-m", f"Merge {head} into {base}", head)
            merge_tree = self.git(repo, "rev-parse", "HEAD^{tree}")
            self.assertEqual(self.git(repo, "rev-list", "--parents", "-n", "1", "HEAD").split()[1:],
                             [base, head])

            # Squash onto the same base.
            self.git(repo, "switch", "-q", "develop")
            self.git(repo, "merge", "-q", "--squash", head)
            self.git(repo, "commit", "-qm", "squash")
            self.assertEqual(self.git(repo, "rev-parse", "HEAD^{tree}"), merge_tree)

            # Squash after develop moved: a different tree, even with disjoint files.
            self.git(repo, "reset", "-q", "--hard", base)
            (repo / "b").write_text("b2\n")
            self.git(repo, "commit", "-qam", "other")
            self.git(repo, "merge", "-q", "--squash", head)
            self.git(repo, "commit", "-qm", "squash after move")
            self.assertNotEqual(self.git(repo, "rev-parse", "HEAD^{tree}"), merge_tree)


def step_block(workflow, name):
    marker = f"      - name: {name}\n"
    start = workflow.index(marker)
    end = workflow.find("\n      - name:", start + len(marker))
    return workflow[start:] if end < 0 else workflow[start:end]


def job_block(workflow, name):
    jobs_start = workflow.index("jobs:\n")
    marker = f"  {name}:\n"
    start = workflow.index(marker, jobs_start)
    end = re.search(r"(?m)^  [A-Za-z0-9_-]+:\n", workflow[start + len(marker):])
    return workflow[start:] if end is None else workflow[start:start + len(marker) + end.start()]


def run_body(step):
    lines = step.splitlines()
    for index, line in enumerate(lines):
        if line == "        run: |":
            body = []
            for candidate in lines[index + 1:]:
                if not candidate.startswith("          "):
                    break
                body.append(candidate[10:])
            return "\n".join(body) + "\n"
    raise ValueError("workflow step has no block run body")


def python_calls_are_isolated(workflow):
    interpreter = re.compile(r"(?<![\w.-])python(?:\d+(?:\.\d+)*)?(?![\w./-])")
    found = False
    for line in workflow.splitlines():
        if line.lstrip().startswith("#"):
            continue
        for call in interpreter.finditer(line):
            found = True
            if call[0] != "python3" or not re.match(r"\s+-I\s+-B(?=\s|$)", line[call.end():]):
                return False
    return found


class WorkflowWiringTests(unittest.TestCase):
    SKIPPABLE = (
        "Transient-artefact guard",
        "Merge-conflict marker guard",
        "No unmarked sorry/admit",
        "No custom axiom/opaque/unsafe",
        "Root aggregator imports-only",
        "Guard self-tests (lexer, Lean-build hook, codex-chain cleanup)",
    )

    def setUp(self):
        self.workflow = WORKFLOW.read_text(encoding="utf-8")
        self.reuse = step_block(self.workflow, "Develop push evidence reuse")

    def test_evaluator_step(self):
        self.assertEqual(self.workflow.count("scripts/lib/develop-push-reuse.py"), 1)
        self.assertLess(self.workflow.index("      - name: Detect build-relevant changes\n"),
                        self.workflow.index("      - name: Develop push evidence reuse\n"))
        self.assertLess(self.workflow.index("      - name: Develop push evidence reuse\n"),
                        self.workflow.index("      - name: Transient-artefact guard\n"))
        self.assertIn("id: reuse", self.reuse)
        self.assertIn("if: github.event_name == 'push' && github.ref == 'refs/heads/develop'", self.reuse)
        self.assertIn("continue-on-error: true", self.reuse)
        self.assertIn("run: python3 -I -B scripts/lib/develop-push-reuse.py evaluate", self.reuse)
        self.assertIn("GITHUB_TOKEN: ${{ github.token }}", self.reuse)
        self.assertIn("BEFORE: ${{ github.event.before }}", self.reuse)
        mode = re.search(r"TDA_REUSE_MODE: (\w+)", self.reuse)
        self.assertIsNotNone(mode)
        self.assertIn(mode.group(1), reuse.MODES)

    def test_no_permission_change(self):
        self.assertNotRegex(self.workflow, r"(?m)^\s*permissions:")

    def test_skip_wiring(self):
        skip = "steps.reuse.outputs.skip != 'true'"
        for name in self.SKIPPABLE:
            self.assertIn(skip, step_block(self.workflow, name), name)
        gate = step_block(self.workflow, "Full gate (scripts/check.sh)")
        self.assertIn("if: steps.changes.outputs.build == 'true' && " + skip, gate)
        self.assertIn("bash scripts/check.sh", gate)
        build = step_block(self.workflow, "Build only (full gate reused from the merged PR)")
        self.assertIn("if: steps.changes.outputs.build == 'true' && steps.reuse.outputs.skip == 'true'", build)
        self.assertIn("bash scripts/lean.sh lake build", build)
        self.assertLess(self.workflow.index("      - name: Full gate (scripts/check.sh)\n"),
                        self.workflow.index("      - name: Build only (full gate reused from the merged PR)\n"))
        self.assertLess(self.workflow.index("      - name: Build only (full gate reused from the merged PR)\n"),
                        self.workflow.index("      - name: Save TDA build cache\n"))
        save = step_block(self.workflow, "Save TDA build cache")
        self.assertNotIn("steps.reuse", save)
        for name in ("Bootstrap with resource guard", "Restore TDA build cache",
                     "TDA build cache compatibility", "Build with mathlib cache"):
            self.assertNotIn("steps.reuse", step_block(self.workflow, name), name)

    def test_gate_step_name_is_the_evidence_name(self):
        self.assertIn(f"      - name: {reuse.GATE_STEP}\n", self.workflow)
        self.assertIn(f"  {reuse.JOB_NAME}:\n", self.workflow)
        self.assertIn(f"    name: {reuse.JOB_NAME}\n", self.workflow)

    def test_check_rejects_failed_frontier_and_preserves_legitimate_skip(self):
        check = job_block(self.workflow, "check")
        self.assertIn("needs: [check-work, frontier-changes, frontier]", check)
        expected_if = (
            "if: ${{ always() && "
            "(github.event_name != 'pull_request' || !github.event.pull_request.draft) }}"
        )
        self.assertIn(expected_if, check)
        result_step = step_block(check, "Require check and Frontier results")
        for binding in (
            "CHECK_WORK_RESULT: ${{ needs.check-work.result }}",
            "FRONTIER_CHANGES_RESULT: ${{ needs.frontier-changes.result }}",
            "FRONTIER_BUILD: ${{ needs.frontier-changes.outputs.build }}",
            "FRONTIER_RESULT: ${{ needs.frontier.result }}",
        ):
            self.assertIn(binding, result_step)

        script = run_body(result_step)
        for check_work in ("success", "failure", "cancelled", "skipped", "timed_out"):
            for changes in ("success", "failure", "cancelled", "skipped", "timed_out"):
                for build in ("true", "false", ""):
                    for frontier in ("success", "failure", "cancelled", "timed_out", "skipped"):
                        expected = int(not (
                            check_work == "success"
                            and changes == "success"
                            and (frontier == "success" or (frontier == "skipped" and build == "false"))
                        ))
                        with self.subTest(
                            check_work=check_work, changes=changes, build=build, frontier=frontier
                        ):
                            env = os.environ.copy()
                            env.update({
                                "CHECK_WORK_RESULT": check_work,
                                "FRONTIER_CHANGES_RESULT": changes,
                                "FRONTIER_BUILD": build,
                                "FRONTIER_RESULT": frontier,
                            })
                            result = subprocess.run(
                                ["bash", "-euo", "pipefail", "-c", script],
                                env=env, text=True, capture_output=True,
                            )
                            self.assertEqual(expected, result.returncode, result.stderr or result.stdout)

    def test_workflow_python_calls_require_isolated_no_bytecode_mode(self):
        self.assertTrue(python_calls_are_isolated(self.workflow))
        original = "python3 -I -B scripts/lib/develop-push-reuse.py evaluate"
        self.assertIn(original, self.workflow)
        for line in (
            original.replace("-I ", ""),
            original.replace("-B ", ""),
            original.replace("python3", "python"),
            original + "; python3 -I scripts/lib/tda-cache.py key",
        ):
            with self.subTest(line=line):
                self.assertFalse(python_calls_are_isolated(self.workflow.replace(original, line)))

    def test_guard_suite_runs_these_tests(self):
        guards = (SOURCE / "scripts/test-guards.sh").read_text(encoding="utf-8")
        self.assertIn("fenv python3 -I -B scripts/agent/test-develop-push-reuse.py", guards)


if __name__ == "__main__":
    unittest.main()
