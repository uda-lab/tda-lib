#!/usr/bin/env python3
"""Self-test of the Comparator coverage inputs, without a toolchain (run by scripts/test-guards.sh):
the reader scripts/lib/comparator-coverage.py, the record key of scripts/lib/incremental-cache.py
and the routing of the inputs in scripts/lib/build-change-classifier.py. Each case runs the
scripts as the gate does, on a copy of this checkout's inputs with one seeded change, and
compares the whole result. scripts/test-comparator-coverage.sh tests the Lean step."""

import json
import os
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
EXTRACT = ROOT / "scripts/lib/comparator-coverage.py"
CACHE = ROOT / "scripts/lib/incremental-cache.py"
CLASSIFIER = ROOT / "scripts/lib/build-change-classifier.py"
INPUTS = ("docs/api.md", "scripts/comparator/exemptions.json", "comparator.json",
          "frontier/README.md", "frontier/scripts/comparator/exemptions.json")
TARGET = "TDA.Probability.measure_missedCover_le_card_mul"
HEADING = "## Headline results"

failures = 0
cases = 0


def check(name: str, got, want) -> None:
    global failures, cases
    cases += 1
    if got != want:
        failures += 1
        print(f"FAIL [{name}]:\n  want {want!r}\n  got  {got!r}")


def copy_repo(dest: Path) -> None:
    for rel in INPUTS:
        (dest / rel).parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(ROOT / rel, dest / rel)
    shutil.copytree(ROOT / "scripts/print_axioms", dest / "scripts/print_axioms")


def env_without_inputs() -> dict:
    env = dict(os.environ)
    env.pop("TDA_COVERAGE_LIBRARY", None)
    env.pop("TDA_COMPARATOR_COVERAGE_SCOPE", None)
    return env


def step(repo: Path, package: str, out: Path, extra=(), env=None) -> dict:
    subprocess.run(
        [sys.executable, "-I", str(EXTRACT), "step", "--package", package, "--repo", str(repo),
         "--out-lean", str(out / f"{package}.lean"), "--out-json", str(out / f"{package}.json"),
         *extra],
        check=True, env=env or env_without_inputs())
    return json.loads((out / f"{package}.json").read_text(encoding="utf-8"))


def errors_after(repo: Path, out: Path, rel: str, text: str, package: str = "root") -> list:
    """The input errors once `rel` holds `text`; the file is restored afterwards."""
    path = repo / rel
    saved = path.read_bytes()
    path.write_text(text, encoding="utf-8")
    try:
        return step(repo, package, out)["input_errors"]
    finally:
        path.write_bytes(saved)


def with_section(doc: str, lines: list[str]) -> str:
    """`doc` with the body of its headline section replaced by `lines`."""
    head, rest = doc.split(HEADING + "\n", 1)
    tail = rest[rest.index("\n#") + 1:] if "\n#" in rest else ""
    return head + HEADING + "\n\n" + "".join(line + "\n" for line in lines) + "\n" + tail


def main() -> int:
    with tempfile.TemporaryDirectory() as tmp_name:
        tmp = Path(tmp_name)
        repo, out = tmp / "repo", tmp / "out"
        out.mkdir()
        copy_repo(repo)
        root = step(repo, "root", out)
        frontier = step(repo, "frontier", out)

        # The checked-in inputs.
        check("root_inputs", (root["input_errors"], len(root["headlines"]),
                              len(root["exemptions"]), root["targets"]),
              ([], 39, 38, [TARGET]))
        check("frontier_no_runner", (frontier["input_errors"], len(frontier["headlines"]),
                                     len(frontier["exemptions"]), frontier["targets"],
                                     sorted({r for _, r in frontier["exemptions"]})),
              ([], 5, 5, [], ["no-runner"]))

        # The files read are chosen by --package alone.
        hostile = env_without_inputs() | {"TDA_COVERAGE_LIBRARY": "TDA",
                                          "TDA_COMPARATOR_COVERAGE_SCOPE": "partial"}
        step(repo, "root", tmp, env=hostile)
        check("environment_ignored", (tmp / "root.lean").read_bytes(),
              (out / "root.lean").read_bytes())

        api = (repo / "docs/api.md").read_text(encoding="utf-8")
        names = root["headlines"]
        first = f"- `{names[0]}`"
        doc = "docs/api.md"

        def section(lines, text=None):
            return errors_after(repo, out, doc, with_section(text or api, lines))

        def entry_error(line):
            return [f"{doc}: malformed headline entry: {line!r}"]

        for label, line in [
            ("tab_after_dash", f"-\t`{names[0]}`"),
            ("nbsp_after_dash", f"-\u00a0`{names[0]}`"),
            ("star_bullet", f"* `{names[0]}`"),
            ("indented_bullet", f"  - `{names[0]}`"),
            ("trailing_text", f"- `{names[0]}` — headline"),
            ("trailing_space", f"- `{names[0]}` "),
            ("prose_line", "The gate reads this list."),
            ("guillemet_component", "- `TDA.«a.b»`"),
            ("package_only", "- `TDA`"),
            ("foreign_prefix", "- `Mathlib.foo`"),
            ("empty_component", "- `TDA..foo`"),
            ("unqualified", "- `foo`"),
        ]:
            check(label, section([line] + [f"- `{n}`" for n in names[1:]]), entry_error(line))
        check("valid_section", section([first] + [f"- `{n}`" for n in names[1:]]), [])
        check("duplicate_entry", section([first, first]),
              [f"{doc}: headline {names[0]} is listed twice"])
        check("empty_list", section([]), [f"{doc}: the headline list is empty"])
        nbsp_heading = api.replace(HEADING, "##\u00a0Headline results")
        check("nbsp_heading", errors_after(repo, out, doc, nbsp_heading),
              [f"{doc}: the heading must read exactly '{HEADING}': "
               f"{'##' + chr(0xa0) + 'Headline results'!r}"])
        for label, shadow in [("second_heading", HEADING),
                              ("shadow_heading", "### Headline Results"),
                              ("spaced_heading", "##  Headline  results")]:
            check(label, errors_after(repo, out, doc, f"{shadow}\n\n{first}\n\n{api}"),
                  [f"{doc}: more than one heading '{HEADING}'"])
        check("no_heading", errors_after(repo, out, doc, api.replace(HEADING, "## Results")),
              [f"{doc}: no line '{HEADING}'"])

        # Exemptions.
        ex_rel = "scripts/comparator/exemptions.json"
        exemptions = json.loads((repo / ex_rel).read_text(encoding="utf-8"))
        e0 = exemptions[0]

        def ex_errors(entries=None, text=None):
            return errors_after(repo, out, ex_rel, text if text is not None else
                                json.dumps(entries, ensure_ascii=False))

        keys_error = (f"{ex_rel}: an entry must have exactly the keys detail, issue, name, "
                      "reason: ")
        extra = dict(e0, note="x")
        check("exemption_extra_key", ex_errors([extra] + exemptions[1:]),
              [keys_error + json.dumps(extra, ensure_ascii=False)])
        missing = {k: v for k, v in e0.items() if k != "issue"}
        check("exemption_missing_key", ex_errors([missing] + exemptions[1:]),
              [keys_error + json.dumps(missing, ensure_ascii=False)])
        check("exemption_repeated_key",
              ex_errors(text='[{"name": "TDA.a.b", "name": "TDA.a.c", "reason": "no-digest", '
                             '"detail": "d", "issue": 1}]'),
              [f"{ex_rel}: an object repeats a key"])
        check("exemption_unknown_reason", ex_errors([dict(e0, reason="other")] + exemptions[1:]),
              [f"{ex_rel}: {e0['name']}: reason \"other\" is not one of private-closure, "
               "auto-universe, definition-not-theorem, no-digest, closure-too-large, no-runner, "
               "not-yet-authored"])
        check("exemption_blank_detail", ex_errors([dict(e0, detail=" ")] + exemptions[1:]),
              [f"{ex_rel}: {e0['name']}: detail must be a non-empty string"])
        for label, issue in [("issue_zero", 0), ("issue_string", "1931"), ("issue_bool", True),
                             ("issue_float", 1931.0)]:
            check(label, ex_errors([dict(e0, issue=issue)] + exemptions[1:]),
                  [f"{ex_rel}: {e0['name']}: issue must be a positive integer"])
        check("exemption_twice", ex_errors(exemptions + [e0]),
              [f"{ex_rel}: {e0['name']} is exempted twice"])
        check("exemption_guillemet", ex_errors([dict(e0, name="TDA.«a.b»")] + exemptions[1:]),
              [f"{ex_rel}: malformed name \"TDA.«a.b»\""])
        check("exemption_object", ex_errors(text="{}"), [f"{ex_rel}: not a JSON array"])
        check("exemption_nan", ex_errors(text="[NaN]"), [f"{ex_rel}: NaN is not JSON"])
        (repo / ex_rel).rename(tmp / "saved.json")
        missing_file = step(repo, "root", out)["input_errors"]
        (tmp / "saved.json").rename(repo / ex_rel)
        check("exemption_file_missing",
              [e.split(": cannot read")[0] for e in missing_file], [ex_rel])

        # The root contract: exactly what scripts/check-comparator.sh accepts.
        contract = json.loads((repo / "comparator.json").read_text(encoding="utf-8"))
        shape = ("comparator.json: the keys must be exactly challenge_module, definition_names, "
                 "permitted_axioms, solution_module, theorem_names")

        def contract_errors(value):
            return errors_after(repo, out, "comparator.json", json.dumps(value))

        check("contract_empty_object", contract_errors({}), [shape])
        check("contract_extra_key", contract_errors(dict(contract, extra=1)), [shape])
        check("contract_definition_hole",
              contract_errors(dict(contract, definition_names=["TDA.x.y"])),
              ['comparator.json: definition_names must be []'])
        check("contract_axioms",
              contract_errors(dict(contract, permitted_axioms=["propext"])),
              ['comparator.json: permitted_axioms must be ["propext", "Classical.choice", '
               '"Quot.sound"]'])
        check("contract_no_targets", contract_errors(dict(contract, theorem_names=[])),
              ["comparator.json: theorem_names must be a non-empty array of strings"])
        check("contract_repeated_target",
              contract_errors(dict(contract, theorem_names=[TARGET, TARGET])),
              ["comparator.json: theorem_names repeats a name"])
        check("contract_unpinned_target",
              contract_errors(dict(contract, theorem_names=[TARGET, "TDA.Not.pinned"])),
              ["comparator.json: target TDA.Not.pinned is not pinned in scripts/print_axioms/"])
        second = root["headlines"][0]
        check("contract_second_pinned_target",
              step_targets(repo, out, dict(contract, theorem_names=[TARGET, second])),
              ([], [TARGET, second]))

        # Frontier: no Comparator run, so a contract file is an input error.
        (repo / "frontier/comparator.json").write_text(json.dumps(contract), encoding="utf-8")
        check("frontier_contract", step(repo, "frontier", out)["input_errors"],
              ["frontier/comparator.json: this package has no Comparator run, so it has no "
               "contract"])
        (repo / "frontier/comparator.json").unlink()

        # The rendered Lean strings.
        errors_after(repo, out, doc, with_section(api, ['- `TDA.a"b\\c`']))
        rendered = [line for line in (out / "root.lean").read_text(encoding="utf-8").splitlines()
                    if line.startswith("def inputErrors")]
        check("render_escapes", rendered, [
            'def inputErrors : Array String := #["docs/api.md: malformed headline entry: '
            '\'- `TDA.a\\"b\\\\\\\\c`\'"]'])

        # The record key: formed from the snapshot Lean ran on, never from the live files.
        keys = tmp / "keys.tsv"
        modules = tmp / "modules.json"
        located = {}
        for i, name in enumerate(names + [n for n, _ in root["exemptions"]] + root["targets"]):
            located.setdefault(f"TDA.M{i % 3}", []).append(name)
        modules.write_text(json.dumps({"modules": {m: {"public": n, "declared": n, "clean": n}
                                                   for m, n in located.items()}}))
        keys.write_text("".join(f"TDA.M{i}\t{'%064x' % i}\n" for i in range(3)))

        def key(snapshot: Path, *sources: str):
            res = subprocess.run([sys.executable, "-I", str(CACHE), "coverage-key", str(keys),
                                  str(snapshot), *(sources or (f"modules:{modules}",))],
                                 capture_output=True, text=True)
            return res.returncode, res.stdout.strip()

        step(repo, "root", out)
        status, before = key(out / "root.json")
        check("key_formed", (status, len(before)), (0, 64))
        partial = tmp / "partial"
        partial.mkdir()
        step(repo, "root", partial, extra=("--partial",))
        check("key_ignores_partial", key(partial / "root.json"), (0, before))
        edited = api.replace(first + "\n", "")
        (repo / doc).write_text(edited, encoding="utf-8")
        check("key_after_live_edit", key(out / "root.json"), (0, before))
        changed = tmp / "changed"
        changed.mkdir()
        step(repo, "root", changed)
        (repo / doc).write_text(api, encoding="utf-8")
        check("key_follows_inputs", key(changed / "root.json")[1] != before, True)
        keys.write_text("".join(f"TDA.M{i}\t{'%064x' % (i + 1)}\n" for i in range(3)))
        check("key_follows_modules", key(out / "root.json")[1] != before, True)
        errors_after(repo, out, doc, api.replace(HEADING, "## Results"))
        check("key_refuses_input_errors", key(out / "root.json")[0], 1)
        step(repo, "root", out)
        lone = tmp / "lone.json"
        lone.write_text(json.dumps({"modules": {"TDA.M0": {"public": [], "declared": [],
                                                           "clean": located["TDA.M0"]}}}))
        check("key_unlocated", key(out / "root.json", f"modules:{lone}")[0], 3)

        # Routing of the inputs to the hosted jobs.
        def routed(*args, paths):
            res = subprocess.run([sys.executable, "-I", str(CLASSIFIER), *args],
                                 input=b"".join(p.encode() + b"\0" for p in paths),
                                 capture_output=True)
            return res.returncode

        for path in ("docs/api.md", "comparator.json", "scripts/comparator/exemptions.json",
                     "scripts/lib/comparator-coverage.py"):
            check(f"root_routes {path}", routed(paths=[path]), 0)
        for path in ("frontier/README.md", "frontier/comparator.json",
                     "frontier/scripts/comparator/exemptions.json",
                     "scripts/lib/comparator-coverage.py"):
            check(f"frontier_routes {path}", routed("--frontier", paths=[path]), 0)

    if failures:
        print(f"Comparator coverage input self-test FAILED: {failures} of {cases} case(s)")
        return 1
    print(f"Comparator coverage input self-test OK ({cases} cases)")
    return 0


def step_targets(repo: Path, out: Path, contract) -> tuple:
    path = repo / "comparator.json"
    saved = path.read_bytes()
    path.write_text(json.dumps(contract), encoding="utf-8")
    try:
        snap = step(repo, "root", out)
        return snap["input_errors"], snap["targets"]
    finally:
        path.write_bytes(saved)


if __name__ == "__main__":
    raise SystemExit(main())
