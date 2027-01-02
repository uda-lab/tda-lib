#!/usr/bin/env python3
"""Self-test of the Comparator coverage inputs, without a toolchain (run by scripts/test-guards.sh):
the reader scripts/lib/comparator-coverage.py, the record key of scripts/lib/incremental-cache.py
and the routing of the inputs in scripts/lib/build-change-classifier.py. Each case runs the
scripts as the gate does, on a fixture checkout with one seeded change, and compares the whole
result. scripts/test-comparator-coverage.sh tests the Lean step."""

import json
import os
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
EXTRACT = ROOT / "scripts/lib/comparator-coverage.py"
CACHE = ROOT / "scripts/lib/incremental-cache.py"
CLASSIFIER = ROOT / "scripts/lib/build-change-classifier.py"
BEGIN = "<!-- headline-results:begin -->"
END = "<!-- headline-results:end -->"
DOC = "docs/api.md"
EX = "scripts/comparator/exemptions.json"
NAMES = ["TDA.Fixture.covered", "TDA.Fixture.pending", "TDA.Fixture.hidden"]
EXEMPTIONS = [
    {"name": "TDA.Fixture.hidden", "reason": "private-closure", "detail": "d", "issue": 1},
]
STATEMENT_TARGET = "TDA.Fixture.pending"
STATEMENT_ALIAS = "ComparatorStatement.TDA.Fixture.pending"
EXTRA_TARGET = "TDA.Fixture.extra"
CONTRACT = {
    "challenge_module": "ComparatorChallenge.Reference",
    "solution_module": "TDA.Library",
    "definition_names": [],
    "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
    "theorem_names": ["TDA.Fixture.covered"],
}
STATEMENT_CONTRACT = {
    "challenge_module": "ComparatorStatements.Challenge",
    "solution_module": "ComparatorStatements.Solution",
    "definition_names": [],
    "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
    "theorem_names": [STATEMENT_ALIAS],
}
FRONTIER_NAMES = ["TDA.Frontier.hard", "TDA.Frontier.pending"]
FRONTIER_EX = "frontier/scripts/comparator/exemptions.json"
FRONTIER_EXEMPTIONS = [
    {"name": "TDA.Frontier.pending", "reason": "not-yet-authored", "detail": "d", "issue": 1}]
FRONTIER_STATEMENT_TARGET = "TDA.Frontier.hard"
FRONTIER_STATEMENT_ALIAS = "ComparatorStatement.TDA.Frontier.hard"
FRONTIER_STATEMENT_CONTRACT = dict(
    STATEMENT_CONTRACT, challenge_module="FrontierComparatorStatements.Challenge",
    solution_module="FrontierComparatorStatements.Solution",
    theorem_names=[FRONTIER_STATEMENT_ALIAS])
REASONS = ("private-closure, auto-universe, definition-not-theorem, no-runner, "
           "not-yet-authored")

failures = 0
cases = 0


def check(name: str, got, want) -> None:
    global failures, cases
    cases += 1
    if got != want:
        failures += 1
        print(f"FAIL [{name}]:\n  want {want!r}\n  got  {got!r}")


def listing(names, before="# Fixture\n\n## Headline results\n\n", after="\n## Next\n") -> str:
    return before + BEGIN + "\n" + "".join(f"- `{n}`\n" for n in names) + END + "\n" + after


def make_repo(repo: Path) -> None:
    files = {
        DOC: listing(NAMES),
        EX: json.dumps(EXEMPTIONS),
        "comparator.json": json.dumps(CONTRACT),
        "comparator-statements.json": json.dumps(STATEMENT_CONTRACT),
        "scripts/print_axioms/Fixture.lean":
            "import TDA\n" + "".join(
                f"#print axioms {n}\n" for n in [*NAMES, EXTRA_TARGET]),
        "scripts/lib/incremental-cache.py": CACHE.read_text(encoding="utf-8"),
        "ComparatorStatements/Challenge.lean":
            "import ComparatorStatements.Challenge.Fixture\n",
        "ComparatorStatements/Challenge/Fixture.lean":
            "import TDA.Fixture\n",
        "frontier/README.md": listing(FRONTIER_NAMES),
        FRONTIER_EX: json.dumps(FRONTIER_EXEMPTIONS),
        "frontier/comparator-statements.json": json.dumps(FRONTIER_STATEMENT_CONTRACT),
        "frontier/scripts/print_axioms/Fixture.lean":
            "import TDAFrontier\n" + "".join(f"#print axioms {n}\n" for n in FRONTIER_NAMES),
    }
    for rel, text in files.items():
        (repo / rel).parent.mkdir(parents=True, exist_ok=True)
        (repo / rel).write_text(text, encoding="utf-8")


def clean_env() -> dict:
    env = dict(os.environ)
    env.pop("TDA_COVERAGE_LIBRARY", None)
    env.pop("TDA_COMPARATOR_COVERAGE_SCOPE", None)
    return env


def run(*args, env=None):
    return subprocess.run([sys.executable, "-I", "-B", str(EXTRACT), *map(str, args)],
                          capture_output=True, text=True, env=env or clean_env())


def step(repo: Path, package: str, out: Path, extra=(), env=None) -> dict:
    res = run("step", "--package", package, "--repo", repo, "--out-lean",
              out / f"{package}.lean", "--out-json", out / f"{package}.json", *extra, env=env)
    if res.returncode != 0:
        raise SystemExit(f"extractor failed: {res.stderr}")
    return json.loads((out / f"{package}.json").read_text(encoding="utf-8"))


def errors_after(repo: Path, out: Path, rel: str, data, package: str = "root") -> list:
    """The input errors once `rel` holds `data` (text or bytes); the file is restored after."""
    path = repo / rel
    saved = path.read_bytes() if path.exists() else None
    path.write_bytes(data if isinstance(data, bytes) else data.encode("utf-8"))
    try:
        return step(repo, package, out)["input_errors"]
    finally:
        if saved is None:
            path.unlink()
        else:
            path.write_bytes(saved)


def main() -> int:
    with tempfile.TemporaryDirectory() as tmp_name:
        tmp = Path(tmp_name)
        repo, out = tmp / "repo", tmp / "out"
        out.mkdir()
        make_repo(repo)
        root = step(repo, "root", out)
        frontier = step(repo, "frontier", out)
        check("root_fixture", (root["input_errors"], root["headlines"], root["exemptions"],
                               root["targets"], root["statement_targets"]),
              ([], NAMES, [["TDA.Fixture.hidden", "private-closure"]],
               ["TDA.Fixture.covered"], [[STATEMENT_ALIAS, STATEMENT_TARGET]]))
        check("frontier_fixture", (frontier["input_errors"], frontier["headlines"],
                                   frontier["exemptions"], frontier["targets"],
                                   frontier["statement_targets"]),
              ([], FRONTIER_NAMES, [["TDA.Frontier.pending", "not-yet-authored"]], [],
               [[FRONTIER_STATEMENT_ALIAS, FRONTIER_STATEMENT_TARGET]]))

        # The files read are chosen by --package alone.
        hostile = clean_env() | {"TDA_COVERAGE_LIBRARY": "TDA",
                                 "TDA_COMPARATOR_COVERAGE_SCOPE": "partial"}
        step(repo, "root", tmp, env=hostile)
        check("environment_ignored", (tmp / "root.lean").read_bytes(),
              (out / "root.lean").read_bytes())

        # The headline block.
        def doc_errors(text):
            return errors_after(repo, out, DOC, text)

        rows = [f"- `{n}`" for n in NAMES]
        body = "\n".join(rows)
        for label, line in [
            ("tab_after_dash", f"-\t`{NAMES[0]}`"),
            ("nbsp_after_dash", f"-\u00a0`{NAMES[0]}`"),
            ("star_bullet", f"* `{NAMES[0]}`"),
            ("indented_bullet", f"  - `{NAMES[0]}`"),
            ("trailing_text", f"- `{NAMES[0]}` — headline"),
            ("heading_line", "## Headline results"),
            ("prose_line", "The gate reads this list."),
            ("guillemet_component", "- `TDA.«a.b»`"),
            ("package_only", "- `TDA`"),
            ("foreign_prefix", "- `Mathlib.foo`"),
            ("empty_component", "- `TDA..foo`"),
        ]:
            check(label, doc_errors(f"{BEGIN}\n{line}\n{body}\n{END}\n"),
                  [f"{DOC}: malformed headline entry: {line!r}"])
        check("duplicate_entry", doc_errors(f"{BEGIN}\n{rows[0]}\n{rows[0]}\n{END}\n"),
              [f"{DOC}: headline {NAMES[0]} is listed twice"])
        check("zero_rows", doc_errors(f"# F\n{BEGIN}\n\n{END}\n"),
              [f"{DOC}: the headline list is empty"])
        check("missing_begin", doc_errors(f"{body}\n{END}\n"),
              [f"{DOC}: the marker {BEGIN} occurs 0 times, not once"])
        check("missing_end", doc_errors(f"{BEGIN}\n{body}\n"),
              [f"{DOC}: the marker {END} occurs 0 times, not once"])
        check("repeated_begin", doc_errors(f"{BEGIN}\n{body}\n{END}\n{BEGIN}\n"),
              [f"{DOC}: the marker {BEGIN} occurs 2 times, not once"])
        check("marker_inside_line", doc_errors(f"{BEGIN}\n{body}\n{END}\nsee {BEGIN}\n"),
              [f"{DOC}: the marker {BEGIN} occurs 2 times, not once"])
        check("marker_not_own_line", doc_errors(f"x {BEGIN}\n{body}\n{END}\n"),
              [f"{DOC}: the marker {BEGIN} is not a line of its own"])
        check("reversed_markers", doc_errors(f"{END}\n{body}\n{BEGIN}\n"),
              [f"{DOC}: the marker {END} comes before {BEGIN}"])
        check("byte_order_mark", doc_errors("\ufeff" + listing(NAMES)),
              [f"{DOC}: contains a byte order mark"])
        check("crlf", doc_errors(listing(NAMES).replace("\n", "\r\n")),
              [f"{DOC}: contains a carriage return"])
        check("not_utf8", doc_errors(b"\xff" + listing(NAMES).encode()),
              [f"{DOC}: not UTF-8"])
        fenced = "```\n" + listing(NAMES) + "```\n"
        check("block_inside_fence", step_names(repo, out, DOC, fenced), NAMES)

        # Exemptions.
        def ex_errors(entries=None, text=None, package="root", rel=EX):
            return errors_after(repo, out, rel, text if text is not None else
                                json.dumps(entries, ensure_ascii=False), package)

        e0 = EXEMPTIONS[0]
        keys_error = (f"{EX}: an entry must have exactly the keys detail, issue, name, "
                      "reason: ")
        extra = dict(e0, note="x")
        check("exemption_extra_key", ex_errors([extra]),
              [keys_error + json.dumps(extra, ensure_ascii=False)])
        missing = {k: v for k, v in e0.items() if k != "issue"}
        check("exemption_missing_key", ex_errors([missing]),
              [keys_error + json.dumps(missing, ensure_ascii=False)])
        check("exemption_repeated_key",
              ex_errors(text='[{"name": "TDA.a.b", "name": "TDA.a.c", '
                             '"reason": "not-yet-authored", "detail": "d", "issue": 1}]'),
              [f"{EX}: an object repeats a key"])
        for reason in ("other", "no-digest", "closure-too-large"):
            check(f"exemption_reason_{reason}", ex_errors([dict(e0, reason=reason)]),
                  [f"{EX}: {e0['name']}: reason \"{reason}\" is not one of {REASONS}"])
        check("no_runner_in_root", ex_errors([dict(e0, reason="no-runner")]),
              [f"{EX}: {e0['name']}: reason no-runner is only for a package that has no "
               "Comparator run"])
        # The Frontier package now has a Comparator run, so `no-runner` is no reason there either.
        f0 = FRONTIER_EXEMPTIONS[0]
        check("no_runner_in_frontier",
              ex_errors([dict(f0, reason="no-runner")], package="frontier", rel=FRONTIER_EX),
              [f"{FRONTIER_EX}: {f0['name']}: reason no-runner is only for a package that has "
               "no Comparator run"])
        check("exemption_blank_detail", ex_errors([dict(e0, detail=" ")]),
              [f"{EX}: {e0['name']}: detail must be a non-empty string"])
        for label, issue in [("issue_zero", 0), ("issue_string", "1"), ("issue_bool", True),
                             ("issue_float", 1.0)]:
            check(label, ex_errors([dict(e0, issue=issue)]),
                  [f"{EX}: {e0['name']}: issue must be a positive integer"])
        check("exemption_twice", ex_errors([e0, e0]), [f"{EX}: {e0['name']} is exempted twice"])
        check("exemption_guillemet", ex_errors([dict(e0, name="TDA.«a.b»")]),
              [f"{EX}: malformed name \"TDA.«a.b»\""])
        check("exemption_object", ex_errors(text="{}"), [f"{EX}: not a JSON array"])
        check("exemption_nan", ex_errors(text="[NaN]"), [f"{EX}: NaN is not JSON"])
        check("exemption_deeply_nested", ex_errors(text="[" * 100000 + "]" * 100000),
              [f"{EX}: cannot be read: RecursionError"])
        surrogate = ('[{"name": "TDA.Fixture.pending", "reason": "\\ud800", "detail": "d", '
                     '"issue": 1}]')
        check("lone_surrogate", ex_errors(text=surrogate),
              [f"{EX}: a string is not valid Unicode: \"\\ud800\""])
        lean = (out / "root.lean").read_text(encoding="utf-8")
        check("lone_surrogate_rendered", '\\\\ud800' in lean, True)
        (repo / EX).rename(tmp / "saved.json")
        missing_file = step(repo, "root", out)["input_errors"]
        (tmp / "saved.json").rename(repo / EX)
        check("exemption_file_missing", missing_file,
              [f"{EX}: cannot read: No such file or directory"])

        # The root contract: exactly what scripts/check-comparator.sh accepts.
        shape = ("comparator.json: the keys must be exactly challenge_module, definition_names, "
                 "permitted_axioms, solution_module, theorem_names")

        def contract_errors(value):
            return errors_after(repo, out, "comparator.json", json.dumps(value))

        check("contract_empty_object", contract_errors({}), [shape])
        check("contract_extra_key", contract_errors(dict(CONTRACT, extra=1)), [shape])
        check("contract_definition_hole",
              contract_errors(dict(CONTRACT, definition_names=["TDA.x.y"])),
              ["comparator.json: definition_names must be []"])
        check("contract_axioms", contract_errors(dict(CONTRACT, permitted_axioms=["propext"])),
              ['comparator.json: permitted_axioms must be ["propext", "Classical.choice", '
               '"Quot.sound"]'])
        check("contract_no_targets", contract_errors(dict(CONTRACT, theorem_names=[])),
              ["comparator.json: theorem_names must be a non-empty array of strings"])
        target = CONTRACT["theorem_names"][0]
        check("contract_repeated_target",
              contract_errors(dict(CONTRACT, theorem_names=[target, target])),
              ["comparator.json: theorem_names repeats a name"])
        check("contract_unpinned_target",
              contract_errors(dict(CONTRACT, theorem_names=[target, "TDA.Not.pinned"])),
              ["comparator.json: target TDA.Not.pinned is not pinned in scripts/print_axioms/"])
        two = dict(CONTRACT, theorem_names=[target, EXTRA_TARGET])
        (repo / "comparator.json").write_text(json.dumps(two), encoding="utf-8")
        snap = step(repo, "root", out)
        (repo / "comparator.json").write_text(json.dumps(CONTRACT), encoding="utf-8")
        check("contract_second_pinned_target", (snap["input_errors"], snap["targets"]),
              ([], [target, EXTRA_TARGET]))

        # Statement-only contract aliases must name pinned production results and cannot
        # overlap the independent-reference contract.
        statement_shape = (
            "comparator-statements.json: the keys must be exactly challenge_module, "
            "definition_names, permitted_axioms, solution_module, theorem_names")

        def statement_contract_errors(value):
            return errors_after(repo, out, "comparator-statements.json", json.dumps(value))

        check("statement_contract_empty_object", statement_contract_errors([]),
              [statement_shape])
        check("statement_contract_extra_key",
              statement_contract_errors(dict(STATEMENT_CONTRACT, extra=1)), [statement_shape])
        check("statement_contract_challenge_module",
              statement_contract_errors(dict(STATEMENT_CONTRACT, challenge_module="TDA.Library")),
              ["comparator-statements.json: challenge_module must be "
               "\"ComparatorStatements.Challenge\""])
        check("statement_contract_definition_hole",
              statement_contract_errors(dict(STATEMENT_CONTRACT,
                                             definition_names=["TDA.Fixture.hidden"])),
              ["comparator-statements.json: definition_names must be []"])
        check("statement_contract_axioms",
              statement_contract_errors(dict(STATEMENT_CONTRACT, permitted_axioms=["propext"])),
              ['comparator-statements.json: permitted_axioms must be '
               '["propext", "Classical.choice", "Quot.sound"]'])
        check("statement_contract_no_targets",
              statement_contract_errors(dict(STATEMENT_CONTRACT, theorem_names=[])),
              ["comparator-statements.json: theorem_names must be a non-empty array of strings"])
        check("statement_contract_repeated_target",
              statement_contract_errors(dict(STATEMENT_CONTRACT,
                                             theorem_names=[STATEMENT_ALIAS, STATEMENT_ALIAS])),
              ["comparator-statements.json: theorem_names repeats a name"])
        check("statement_contract_alias_prefix",
              statement_contract_errors(dict(STATEMENT_CONTRACT,
                                             theorem_names=[STATEMENT_TARGET])),
              [f"comparator-statements.json: target {STATEMENT_TARGET} must start with "
               "ComparatorStatement."])
        check("statement_contract_unpinned_target",
              statement_contract_errors(dict(STATEMENT_CONTRACT,
                                             theorem_names=["ComparatorStatement.TDA.Fixture.missing"])),
              ["comparator-statements.json: production target TDA.Fixture.missing is not pinned"])
        (repo / "comparator.json").write_text(
            json.dumps(dict(CONTRACT, theorem_names=[target, STATEMENT_TARGET])), encoding="utf-8")
        overlap = step(repo, "root", out)["input_errors"]
        (repo / "comparator.json").write_text(json.dumps(CONTRACT), encoding="utf-8")
        check("statement_contract_overlap", overlap,
              [f"{STATEMENT_TARGET} is targeted in both Comparator forms"])

        # Frontier: only a statement-only contract, so a reference contract file is an input
        # error; the statement-only contract names the Frontier library and Frontier pins.
        check("frontier_contract",
              errors_after(repo, out, "frontier/comparator.json", json.dumps(CONTRACT),
                           "frontier"),
              ["frontier/comparator.json: this package has only a statement-only Comparator "
               "contract"])

        def frontier_statement_errors(value):
            return errors_after(repo, out, "frontier/comparator-statements.json",
                                json.dumps(value), "frontier")

        check("frontier_statement_root_library",
              frontier_statement_errors(STATEMENT_CONTRACT),
              ["frontier/comparator-statements.json: challenge_module must be "
               "\"FrontierComparatorStatements.Challenge\""])
        check("frontier_statement_root_pin",
              frontier_statement_errors(dict(FRONTIER_STATEMENT_CONTRACT,
                                             theorem_names=[STATEMENT_ALIAS])),
              [f"frontier/comparator-statements.json: production target {STATEMENT_TARGET} "
               "is not pinned"])
        (repo / "frontier/comparator-statements.json").rename(tmp / "frontier-statements.json")
        missing_frontier_contract = step(repo, "frontier", out)["input_errors"]
        (tmp / "frontier-statements.json").rename(repo / "frontier/comparator-statements.json")
        check("frontier_statement_contract_missing", missing_frontier_contract,
              ["frontier/comparator-statements.json: cannot read: No such file or directory"])

        # The rendered Lean strings.
        errors_after(repo, out, DOC, f'{BEGIN}\n- `TDA.a"b\\c`\n{END}\n')
        rendered = [line for line in (out / "root.lean").read_text(encoding="utf-8").splitlines()
                    if line.startswith("def inputErrors")]
        check("render_escapes", rendered, [
            'def inputErrors : Array String := #["docs/api.md: malformed headline entry: '
            '\'- `TDA.a\\"b\\\\\\\\c`\'"]'])

        # `same`: the inputs read again after the Comparator run.
        step(repo, "root", out)
        partial = tmp / "partial"
        partial.mkdir()
        step(repo, "root", partial, extra=("--partial",))

        def same(snapshot: Path):
            res = run("same", "--package", "root", "--repo", repo, "--snapshot", snapshot)
            return res.returncode, res.stdout.strip()

        check("same_unchanged", same(out / "root.json"), (0, ""))
        check("same_partial_snapshot", same(partial / "root.json"), (0, ""))
        changed = "COMPARATOR COVERAGE INPUT CHANGED DURING THE RUN"
        for label, rel, text in [
            ("same_list_changed", DOC, listing(NAMES[:2])),
            ("same_contract_changed", "comparator.json",
             json.dumps(dict(CONTRACT, theorem_names=[target, EXTRA_TARGET]))),
            ("same_statement_contract_changed", "comparator-statements.json",
             json.dumps(dict(STATEMENT_CONTRACT,
                             theorem_names=["ComparatorStatement.TDA.Fixture.hidden"]))),
            ("same_exemption_changed", EX, json.dumps([])),
        ]:
            saved = (repo / rel).read_bytes()
            (repo / rel).write_text(text, encoding="utf-8")
            check(label, same(out / "root.json"), (1, changed))
            (repo / rel).write_bytes(saved)
        (tmp / "bad.json").write_text("{", encoding="utf-8")
        check("same_unreadable_snapshot", same(tmp / "bad.json"),
              (1, f"COMPARATOR COVERAGE SNAPSHOT UNREADABLE: {tmp / 'bad.json'}"))
        saved = (repo / EX).read_bytes()
        (repo / EX).write_text("[NaN]", encoding="utf-8")
        check("same_input_invalid", same(out / "root.json"),
              (1, f"COMPARATOR COVERAGE INPUT ERROR: {EX}: NaN is not JSON"))
        (repo / EX).unlink()
        (repo / EX).mkdir()
        res_code, res_out = same(out / "root.json")
        (repo / EX).rmdir()
        (repo / EX).write_bytes(saved)
        check("same_input_unreadable",
              (res_code, res_out.startswith(f"COMPARATOR COVERAGE INPUT ERROR: {EX}: "),
               changed in res_out), (1, True, False))
        step(repo, "frontier", out)
        frontier_readme = (repo / "frontier/README.md").read_bytes()
        (repo / "frontier/README.md").write_text(listing(FRONTIER_NAMES + ["TDA.Frontier.dm"]))
        res = run("same", "--package", "frontier", "--repo", repo, "--snapshot",
                  out / "frontier.json")
        (repo / "frontier/README.md").write_bytes(frontier_readme)
        check("same_frontier_list_changed", (res.returncode, res.stdout.strip()), (1, changed))

        # The wrapper takes `--snapshot-out` only as an absolute path, so the file it writes is
        # the file it verifies, under `--frontier` too; the usage error comes before any build.
        res = subprocess.run(["bash", str(ROOT / "scripts/check-axiom-coverage.sh"), "--frontier",
                              "--snapshot-out", "snapshot.json"],
                             capture_output=True, text=True, env=clean_env(), cwd=tmp)
        check("snapshot_out_relative_rejected",
              (res.returncode, "needs an absolute path" in res.stderr), (64, True))

        # `verify-ok`: the step's output must end with its backlog and OK lines.
        def verify(text: str) -> int:
            (tmp / "out.log").write_text(text, encoding="utf-8")
            return run("verify-ok", tmp / "out.log", "--snapshot", out / "root.json").returncode

        backlog = "COMPARATOR COVERAGE BACKLOG \u2014 0 not-yet-authored\n"
        ok = ("COMPARATOR COVERAGE OK \u2014 3 headline: 1 reference, "
              "1 statement-only, 1 exempt\n")
        check("verify_ok", verify("COVERAGE OK\n" + backlog + ok), 0)
        check("verify_no_output", verify(""), 1)
        check("verify_truncated", verify("COVERAGE OK\n" + backlog), 1)
        check("verify_no_backlog", verify(ok), 1)
        check("verify_not_last", verify(backlog + ok + "more\n"), 1)
        check("verify_zero", verify(backlog
                                    + "COMPARATOR COVERAGE OK \u2014 0 headline: 0 reference, "
                                    "0 statement-only, 0 exempt\n"), 1)
        check("verify_sum", verify(backlog + ok.replace("1 exempt", "0 exempt")), 1)
        check("verify_backlog_too_large", verify(backlog.replace("0 not", "2 not") + ok), 1)
        check("verify_count_not_snapshot",
              verify(backlog + "COMPARATOR COVERAGE OK \u2014 1 headline: 1 reference, "
                     "0 statement-only, 0 exempt\n"), 1)
        check("verify_trailing_blank_lines", verify(backlog + ok + "\n\n"), 1)
        check("verify_no_snapshot", run("verify-ok", tmp / "out.log", "--snapshot",
                                        tmp / "missing.json").returncode, 1)

        # The record key: formed from the snapshot Lean ran on, never from the live files.
        keys = tmp / "keys.tsv"
        modules = tmp / "modules.json"
        located = {"TDA.M0": NAMES[:2], "TDA.M1": NAMES[2:]}
        modules.write_text(json.dumps({"modules": {m: {"public": n, "declared": n, "clean": n}
                                                   for m, n in located.items()}}))
        keys.write_text("".join(f"TDA.M{i}\t{'%064x' % i}\n" for i in range(2)))

        def key(snapshot: Path, *sources: str):
            res = subprocess.run([sys.executable, "-I", "-B",
                                  str(repo / "scripts/lib/incremental-cache.py"),
                                  "coverage-key", str(keys),
                                  str(snapshot), *(sources or (f"modules:{modules}",))],
                                 capture_output=True, text=True)
            return res.returncode, res.stdout.strip()

        status, before = key(out / "root.json")
        check("key_formed", (status, len(before)), (0, 64))
        check("key_ignores_partial", key(partial / "root.json"), (0, before))
        (repo / DOC).write_text(listing(NAMES[:2]), encoding="utf-8")
        check("key_after_live_edit", key(out / "root.json"), (0, before))
        saved_statement_contract = (repo / "comparator-statements.json").read_bytes()
        (repo / "comparator-statements.json").write_text(
            json.dumps(dict(STATEMENT_CONTRACT,
                            theorem_names=["ComparatorStatement.TDA.Fixture.hidden"])),
            encoding="utf-8")
        check("key_follows_statement_contract", key(out / "root.json")[1] != before, True)
        (repo / "comparator-statements.json").write_bytes(saved_statement_contract)
        statement_source = repo / "ComparatorStatements/Challenge/Fixture.lean"
        saved_statement_source = statement_source.read_bytes()
        statement_source.write_bytes(saved_statement_source + b"\n-- changed\n")
        check("key_follows_statement_source", key(out / "root.json")[1] != before, True)
        statement_source.write_bytes(saved_statement_source)
        changed_dir = tmp / "changed"
        changed_dir.mkdir()
        step(repo, "root", changed_dir)
        (repo / DOC).write_text(listing(NAMES), encoding="utf-8")
        check("key_follows_inputs", key(changed_dir / "root.json")[1] != before, True)
        keys.write_text("".join(f"TDA.M{i}\t{'%064x' % (i + 1)}\n" for i in range(2)))
        check("key_follows_modules", key(out / "root.json")[1] != before, True)
        errors_after(repo, out, DOC, "no markers\n")
        check("key_refuses_input_errors", key(out / "root.json")[0], 1)
        empty = dict(json.loads((partial / "root.json").read_text()), headlines=[])
        (tmp / "empty.json").write_text(json.dumps(empty))
        check("key_refuses_empty", key(tmp / "empty.json")[0], 1)
        step(repo, "root", out)
        lone = tmp / "lone.json"
        lone.write_text(json.dumps({"modules": {"TDA.M0": {"public": [], "declared": [],
                                                           "clean": located["TDA.M0"]}}}))
        check("key_unlocated", key(out / "root.json", f"modules:{lone}")[0], 3)

        # Routing of the inputs to the hosted jobs.
        def routed(*args, paths):
            res = subprocess.run([sys.executable, "-I", "-B", str(CLASSIFIER), *args],
                                 input=b"".join(p.encode() + b"\0" for p in paths),
                                 capture_output=True)
            return res.returncode

        for path in ("docs/api.md", "comparator.json", "comparator-statements.json", EX,
                     "scripts/comparator/closure-record.tsv",
                     "scripts/check-comparator-closure.sh",
                     "scripts/lib/comparator-coverage.py"):
            check(f"root_routes {path}", routed(paths=[path]), 0)
        for path in ("frontier/README.md", "frontier/comparator.json",
                     "frontier/comparator-statements.json",
                     "frontier/scripts/comparator/exemptions.json",
                     "frontier/scripts/comparator/closure-record.tsv",
                     "scripts/check-comparator.sh", "scripts/check-comparator-closure.sh",
                     "scripts/lib/comparator-closure-record.py",
                     "scripts/lib/comparator-coverage.py"):
            check(f"frontier_routes {path}", routed("--frontier", paths=[path]), 0)
        for path in ("comparator-statements.json", "scripts/comparator/closure-record.tsv"):
            check(f"frontier_skips_root_statement_only {path}",
                  routed("--frontier", paths=[path]), 1)

    if failures:
        print(f"Comparator coverage input self-test FAILED: {failures} of {cases} case(s)")
        return 1
    print(f"Comparator coverage input self-test OK ({cases} cases)")
    return 0


def step_names(repo: Path, out: Path, rel: str, text: str) -> list:
    path = repo / rel
    saved = path.read_bytes()
    path.write_text(text, encoding="utf-8")
    try:
        snap = step(repo, "root", out)
        return snap["headlines"] if not snap["input_errors"] else snap["input_errors"]
    finally:
        path.write_bytes(saved)


if __name__ == "__main__":
    raise SystemExit(main())
