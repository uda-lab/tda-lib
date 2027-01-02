#!/usr/bin/env python3
"""Render and compare the declaration closure for statement-only Comparator targets."""

from __future__ import annotations

import argparse
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path


ROOT = Path(__file__).resolve().parents[2]
RECORD = "scripts/comparator/closure-record.tsv"
BODY = ROOT / "scripts/lib/comparator-closure-record-body.lean"
PRETTY_BODY = ROOT / "scripts/lib/comparator-closure-pretty-body.lean"
ALIAS_PREFIX = "ComparatorStatement."
FIXED = {
    "challenge_module": "ComparatorStatements.Challenge",
    "solution_module": "ComparatorStatements.Solution",
    "definition_names": [],
    "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
}
DECL_PREFIX = "COMPARATOR_CLOSURE_DECL\t"
UNRESOLVED_PREFIX = "COMPARATOR_CLOSURE_UNRESOLVED\t"
SUMMARY_PREFIX = "COMPARATOR_CLOSURE_SUMMARY\t"
NAME = re.compile(r"TDA(?:\.[A-Za-z_][A-Za-z0-9_'!?]*)+")


class ClosureError(Exception):
    pass


def fail(message: str, status: int = 1) -> int:
    print(message, file=sys.stderr)
    return status


def read_targets(repo: Path) -> list[str]:
    path = repo / "comparator-statements.json"
    try:
        contract = json.loads(path.read_text(encoding="utf-8"))
    except (OSError, UnicodeError, json.JSONDecodeError) as error:
        raise ClosureError(f"cannot read comparator-statements.json: {error}") from None
    if not isinstance(contract, dict) or set(contract) != set(FIXED) | {"theorem_names"}:
        raise ClosureError("comparator-statements.json has the wrong key set")
    for key, expected in FIXED.items():
        if contract[key] != expected:
            raise ClosureError(f"comparator-statements.json: {key} must be {expected!r}")
    names = contract["theorem_names"]
    if not isinstance(names, list) or not names or any(not isinstance(name, str) for name in names):
        raise ClosureError("comparator-statements.json: theorem_names must be a non-empty string array")
    if len(names) != len(set(names)):
        raise ClosureError("comparator-statements.json: theorem_names repeats a target")
    targets = []
    for alias in names:
        if not alias.startswith(ALIAS_PREFIX):
            raise ClosureError(f"statement-only target does not start with {ALIAS_PREFIX}: {alias}")
        production = alias[len(ALIAS_PREFIX):]
        if not NAME.fullmatch(production):
            raise ClosureError(f"malformed production name in statement-only target: {alias}")
        targets.append(production)
    return targets


def render(repo: Path, partial: bool) -> str:
    targets = read_targets(repo)
    imports = ["import Lean", "import ComparatorStatements.Challenge"] if partial else [
        "import Lean", "import TDA", "import ComparatorStatements.Challenge"
    ]
    coverage_walk = (repo / "scripts/lib/comparator-coverage-body.lean").read_text(encoding="utf-8")
    marker = "\nopen ComparatorCoverage ComparatorCoverage.Snapshot in\n"
    if coverage_walk.count(marker) != 1:
        raise ClosureError("coverage body no longer has one separable coverage walk")
    reusable_walk = coverage_walk.split(marker, 1)[0]
    lines = [*imports, "def comparatorClosureTargets : Array Lean.Name := #["]
    lines.extend(f"  `{name}," for name in targets)
    lines.extend(("]", reusable_walk, BODY.read_text(encoding="utf-8")))
    return "\n".join(lines)


def parse_output(path: Path) -> tuple[dict[str, tuple[str, ...]], dict[str, str], tuple[int, int]]:
    try:
        output = path.read_text(encoding="utf-8")
    except (OSError, UnicodeError) as error:
        raise ClosureError(f"cannot read Lean closure output: {error}") from None
    rows: dict[str, tuple[str, ...]] = {}
    reach: dict[str, str] = {}
    unresolved = {}
    summary = None
    for line in output.splitlines():
        if line.startswith(DECL_PREFIX):
            fields = tuple(line[len(DECL_PREFIX):].split("\t"))
            if len(fields) != 6:
                raise ClosureError(f"malformed Lean closure declaration row: {line}")
            name, kind, universes, type_hash, value_hash, targets = fields
            if name in rows:
                raise ClosureError(f"duplicate Lean closure declaration row: {name}")
            rows[name] = (kind, universes, type_hash, value_hash)
            reach[name] = ",".join(sorted(filter(None, targets.split(","))))
        elif line.startswith(UNRESOLVED_PREFIX):
            name = line[len(UNRESOLVED_PREFIX):]
            unresolved[name] = name
        elif line.startswith(SUMMARY_PREFIX):
            fields = line[len(SUMMARY_PREFIX):].split("\t")
            if len(fields) != 2 or summary is not None:
                raise ClosureError(f"malformed Lean closure summary: {line}")
            try:
                summary = (int(fields[0]), int(fields[1]))
            except ValueError:
                raise ClosureError(f"malformed Lean closure summary: {line}") from None
    if unresolved:
        raise PartialClosure(unresolved)
    if summary is None or summary[1] != len(rows):
        raise ClosureError("Lean closure output has no consistent summary")
    return rows, reach, summary


class PartialClosure(ClosureError):
    def __init__(self, unresolved: dict[str, str]):
        super().__init__("partial closure scope has unresolved declarations")
        self.unresolved = unresolved


def load_record(path: Path) -> dict[str, tuple[str, ...]]:
    try:
        lines = path.read_text(encoding="utf-8").splitlines()
    except (OSError, UnicodeError) as error:
        raise ClosureError(f"cannot read {RECORD}: {error}") from None
    return parse_record(lines, path)


def parse_record(lines: list[str], path: Path) -> dict[str, tuple[str, ...]]:
    records: dict[str, tuple[str, ...]] = {}
    previous = ""
    for line in lines:
        fields = tuple(line.split("\t"))
        if len(fields) != 5 or not fields[0]:
            raise ClosureError(f"malformed {RECORD} row: {line!r}")
        name = fields[0]
        if name in records or (previous and name <= previous):
            raise ClosureError(f"{RECORD} is not uniquely sorted by declaration name at {name}")
        previous = name
        records[name] = fields[1:]
    if not records:
        raise ClosureError(f"{RECORD} has no declarations")
    return records


def pretty_script(names: list[str]) -> str:
    def name_expression(name: str) -> str:
        expression = "Lean.Name.anonymous"
        components = name.split(".")
        if not components or any(not component for component in components):
            raise ClosureError(f"cannot encode declaration name for Lean: {name!r}")
        for component in components:
            if component.isdecimal():
                expression = f"Lean.Name.num ({expression}) {int(component)}"
            else:
                literal = json.dumps(component, ensure_ascii=False)
                expression = f"Lean.Name.str ({expression}) {literal}"
        return expression

    lines = [
        "import Lean",
        "import TDA",
        "import ComparatorStatements.Challenge",
        "def comparatorClosurePrettyNames : Array Lean.Name := #[",
    ]
    lines.extend(f"  {name_expression(name)}," for name in names)
    lines.extend(("]", PRETTY_BODY.read_text(encoding="utf-8")))
    return "\n".join(lines)


def pretty_dump(repo: Path, names: list[str], *, build: bool = True) -> dict[str, tuple[str, str]]:
    scratch = repo / ".agents/scratch"
    scratch.mkdir(parents=True, exist_ok=True)
    script = scratch / f"closure-pretty-{os.getpid()}.lean"
    output = scratch / f"closure-pretty-{os.getpid()}.tsv"
    try:
        if build:
            build_result = subprocess.run(
                [str(repo / "scripts/lean.sh"), "lake", "build", "TDA",
                 "ComparatorStatements.Challenge"],
                cwd=repo, capture_output=True, text=True, check=False,
            )
            if build_result.returncode != 0:
                raise ClosureError(
                    f"could not build production and statement challenge modules in {repo}: "
                    f"{build_result.stderr[-2000:]} {build_result.stdout[-2000:]}"
                )
        script.write_text(pretty_script(names), encoding="utf-8")
        env = os.environ.copy()
        env["TDA_CLOSURE_PRETTY_OUT"] = str(output)
        result = subprocess.run(
            [str(repo / "scripts/lean.sh"), "lake", "env", "lean", str(script)],
            cwd=repo, env=env, capture_output=True, text=True, check=False,
        )
        if result.returncode != 0:
            raise ClosureError(
                f"could not print closure declarations in {repo}: "
                f"{result.stderr[-2000:]} {result.stdout[-2000:]}"
            )
        parsed: dict[str, tuple[str, str]] = {}
        for line in output.read_text(encoding="utf-8").splitlines():
            fields = line.split("\t")
            if len(fields) != 3:
                raise ClosureError(f"malformed pretty-printed closure row: {line!r}")
            name, type_text, value_text = fields
            parsed[name] = (unescape(type_text), unescape(value_text))
        if set(parsed) != set(names):
            raise ClosureError("pretty-printed closure output omitted or duplicated declarations")
        return parsed
    finally:
        script.unlink(missing_ok=True)
        output.unlink(missing_ok=True)


def prepare_base_worktree(repo: Path, base_tree: Path) -> None:
    """Give a temporary base worktree isolated, locally available package checkouts."""
    source_packages = repo / ".lake/packages"
    if not source_packages.is_dir():
        raise ClosureError(
            f"cannot prepare base worktree: package sources are missing at {source_packages}"
        )
    manifest_path = base_tree / "lake-manifest.json"
    try:
        manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
    except (OSError, UnicodeError, json.JSONDecodeError) as error:
        raise ClosureError(f"cannot read base Lake manifest {manifest_path}: {error}") from None
    packages = manifest.get("packages") if isinstance(manifest, dict) else None
    if not isinstance(packages, list):
        raise ClosureError(f"base Lake manifest has no package list: {manifest_path}")
    lake_dir = base_tree / ".lake"
    try:
        packages_dir = lake_dir / "packages"
        packages_dir.mkdir(parents=True)
    except OSError as error:
        raise ClosureError(f"cannot create isolated base package directory: {error}") from None
    for package in packages:
        if not isinstance(package, dict) or package.get("type") != "git":
            raise ClosureError(
                "cannot prepare base worktree: only locked git packages are supported"
            )
        name = package.get("name")
        revision = package.get("rev")
        if not isinstance(name, str) or not name or not isinstance(revision, str):
            raise ClosureError(f"base Lake manifest has a malformed package entry: {package!r}")
        source = source_packages / name
        destination = packages_dir / name
        if not source.is_dir():
            raise ClosureError(
                f"cannot prepare base worktree: package source is missing locally: {name}"
            )
        available = subprocess.run(
            ["git", "-C", str(source), "cat-file", "-e", f"{revision}^{{commit}}"],
            capture_output=True, text=True, check=False,
        )
        if available.returncode != 0:
            raise ClosureError(
                f"cannot prepare base worktree: package {name} revision {revision} is not "
                "available locally; refusing to fetch an external repository"
            )
        clone = subprocess.run(
            ["git", "clone", "--shared", "--no-checkout", "--", str(source), str(destination)],
            capture_output=True, text=True, check=False,
        )
        if clone.returncode != 0:
            raise ClosureError(
                f"cannot create isolated local checkout for base package {name}: "
                f"{clone.stderr.strip()}"
            )
        checkout = subprocess.run(
            ["git", "-C", str(destination), "checkout", "--quiet", "--detach", revision],
            capture_output=True, text=True, check=False,
        )
        if checkout.returncode != 0:
            raise ClosureError(
                f"cannot check out locally available base package {name} revision {revision}: "
                f"{checkout.stderr.strip()}"
            )


def unescape(text: str) -> str:
    out: list[str] = []
    index = 0
    while index < len(text):
        if text[index] != "\\":
            out.append(text[index])
            index += 1
            continue
        if index + 1 >= len(text):
            raise ClosureError("trailing escape in pretty-printed closure row")
        code = text[index + 1]
        out.append({"\\": "\\", "t": "\t", "n": "\n"}.get(code, "\\" + code))
        index += 2
    return "".join(out)


def record_text(rows: dict[str, tuple[str, ...]]) -> str:
    return "".join("\t".join((name, *rows[name][:])) + "\n" for name in sorted(rows))


def command_render(args: argparse.Namespace) -> int:
    try:
        text = render(Path(args.repo), args.partial)
        Path(args.out).write_text(text, encoding="utf-8")
    except (ClosureError, OSError) as error:
        return fail(f"ERROR: {error}")
    return 0


def command_check(args: argparse.Namespace) -> int:
    repo = Path(args.repo)
    try:
        rows, reach, summary = parse_output(Path(args.output))
        old = load_record(repo / RECORD)
    except PartialClosure as error:
        if args.partial:
            for name in sorted(error.unresolved):
                print(f"COMPARATOR CLOSURE UNRESOLVED: {name}")
            return 3
        return fail(f"ERROR: {error}")
    except ClosureError as error:
        return fail(f"ERROR: {error}")

    changed: list[str] = []
    added: list[str] = []
    stale: list[str] = []
    for name in sorted(old.keys() & rows.keys()):
        before = old[name]
        after = rows[name]
        if before == after:
            continue
        kind = after[0]
        detail: list[str] = []
        if before[2] != after[2]:
            detail.append(f"type hash {before[2]} → {after[2]}")
        if before[3] != after[3]:
            detail.append(f"value hash {before[3]} → {after[3]}")
        if before[0] != after[0]:
            detail.append(f"kind {before[0]} → {after[0]}")
        if before[1] != after[1]:
            detail.append(f"universe parameters {before[1]} → {after[1]}")
        changed.append(
            f"COMPARATOR CLOSURE CHANGED: {name} ({kind}): {'; '.join(detail)}; "
            f"reached by: {reach.get(name) or '(no target)'}"
        )
    for name in sorted(rows.keys() - old.keys()):
        added.append(
            f"COMPARATOR CLOSURE NEW: {name} ({rows[name][0]}): reached by: "
            f"{reach.get(name) or '(no target)'}"
        )
    for name in sorted(old.keys() - rows.keys()):
        stale.append(
            f"COMPARATOR CLOSURE STALE: {name} ({old[name][0]}): no longer reached by a target"
        )
    for line in (*changed, *added, *stale):
        print(line)
    if changed or added or stale:
        print(
            "COMPARATOR CLOSURE CHANGED — run scripts/check-comparator-closure.sh update "
            "and have each changed declaration reviewed."
        )
        return 1
    print(f"COMPARATOR CLOSURE OK — {summary[0]} targets, {summary[1]} declarations")
    return 0


def command_update(args: argparse.Namespace) -> int:
    repo = Path(args.repo)
    try:
        rows, _reach, summary = parse_output(Path(args.output))
        text = record_text(rows)
        path = repo / RECORD
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text, encoding="utf-8", newline="\n")
    except PartialClosure as error:
        return fail(f"ERROR: cannot update from a partial closure: {', '.join(sorted(error.unresolved))}")
    except (ClosureError, OSError) as error:
        return fail(f"ERROR: {error}")
    print(f"COMPARATOR CLOSURE UPDATED — {summary[0]} targets, {summary[1]} declarations")
    return 0


def command_diff(args: argparse.Namespace) -> int:
    repo = Path(args.repo)
    (repo / ".agents/scratch").mkdir(parents=True, exist_ok=True)
    try:
        rows, _reach, _summary = parse_output(Path(args.output))
        commit = subprocess.run(
            ["git", "rev-parse", "--verify", f"{args.base}^{{commit}}"],
            cwd=repo, capture_output=True, text=True, check=True,
        ).stdout.strip()
        old_text = subprocess.run(
            ["git", "show", f"{commit}:{RECORD}"],
            cwd=repo, capture_output=True, text=True, check=False,
        )
        if old_text.returncode != 0:
            raise ClosureError(
                f"base {commit} does not contain {RECORD}; diff requires a recorded base"
            )
        old = parse_record(old_text.stdout.splitlines(), Path(f"{commit}:{RECORD}"))
    except (subprocess.CalledProcessError, OSError, UnicodeError, ClosureError) as error:
        return fail(f"ERROR: cannot compare closure record with {args.base}: {error}")

    changed_names = [
        name for name in sorted(old.keys() & rows.keys()) if old[name] != rows[name]
    ]
    base_pretty: dict[str, tuple[str, str]] = {}
    current_pretty: dict[str, tuple[str, str]] = {}
    if changed_names:
        parent = Path(tempfile.mkdtemp(prefix="comparator-closure-diff-", dir=repo / ".agents/scratch"))
        base_tree = parent / "base"
        try:
            add = subprocess.run(
                ["git", "worktree", "add", "--detach", str(base_tree), commit],
                cwd=repo, capture_output=True, text=True, check=False,
            )
            if add.returncode != 0:
                raise ClosureError(f"could not create temporary base worktree: {add.stderr.strip()}")
            prepare_base_worktree(repo, base_tree)
            base_pretty = pretty_dump(base_tree, changed_names)
            current_pretty = pretty_dump(repo, changed_names, build=False)
        except (ClosureError, OSError) as error:
            return fail(f"ERROR: could not compare printed closure declarations with {args.base}: {error}")
        finally:
            if base_tree.exists():
                subprocess.run(
                    ["git", "worktree", "remove", "--force", str(base_tree)],
                    cwd=repo, capture_output=True, text=True, check=False,
                )
            shutil.rmtree(parent, ignore_errors=True)

    for name in sorted(old.keys() | rows.keys()):
        before = old.get(name)
        after = rows.get(name)
        if before == after:
            continue
        if before is None:
            print(f"COMPARATOR CLOSURE DIFF: {name}: new declaration in current closure")
        elif after is None:
            print(f"COMPARATOR CLOSURE DIFF: {name}: declaration is no longer in current closure")
        else:
            print(f"COMPARATOR CLOSURE DIFF: {name} ({after[0]})")
            before_type, before_value = base_pretty[name]
            after_type, after_value = current_pretty[name]
            type_status = "different" if before_type != after_type else "same"
            value_status = "different" if before_value != after_value else "same"
            print(f"  pretty-printed type: {type_status}")
            if type_status == "different":
                print(f"    was: {before_type}")
                print(f"    now: {after_type}")
            print(f"  pretty-printed value: {value_status}")
            if value_status == "different":
                print(f"    was: {before_value}")
                print(f"    now: {after_value}")
    return 0


def main(argv: list[str]) -> int:
    parser = argparse.ArgumentParser()
    subparsers = parser.add_subparsers(dest="command", required=True)
    render_parser = subparsers.add_parser("render")
    render_parser.add_argument("--repo", default=str(ROOT))
    render_parser.add_argument("--out", required=True)
    render_parser.add_argument("--partial", action="store_true")
    render_parser.set_defaults(run=command_render)
    for command in ("check", "update", "diff"):
        child = subparsers.add_parser(command)
        child.add_argument("--repo", default=str(ROOT))
        child.add_argument("--output", required=True)
        child.add_argument("--partial", action="store_true")
        if command == "diff":
            child.add_argument("--base", required=True)
        child.set_defaults(run={"check": command_check, "update": command_update,
                                "diff": command_diff}[command])
    args = parser.parse_args(argv)
    return args.run(args)


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))
