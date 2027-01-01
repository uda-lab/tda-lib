#!/usr/bin/env python3
"""The reader of the Comparator coverage inputs.

`scripts/lib/comparator-coverage-body.lean` checks that every headline result is a target of a
Comparator contract that the same gate runs, or carries an exemption whose reason holds. It
reads no file: this script reads the inputs of one package, chosen by an explicit argument,
and renders them as Lean definitions that are placed in front of that body.

    comparator-coverage.py step --package root|frontier [--repo DIR] [--partial]
                                --out-lean FILE [--out-json FILE]
    comparator-coverage.py same --package root|frontier [--repo DIR] --snapshot FILE
    comparator-coverage.py verify-ok FILE --snapshot FILE

Inputs, relative to the repository root DIR (default: this checkout), in the order headline
list, exemptions, contracts:

  root      docs/api.md, scripts/comparator/exemptions.json,
            comparator.json and comparator-statements.json
  frontier  frontier/README.md, frontier/scripts/comparator/exemptions.json,
            frontier/comparator-statements.json

The headline list is the lines between the marker lines BEGIN and END of the list document.
Each marker occurs exactly once in the file, as a whole line, BEGIN first. Every line between
them is empty or exactly ``- `<name>` `` with nothing before, between or after; there is at
least one; no name repeats. A name is `TDA` followed by one or more components of identifier
characters (no `«»` quoting). A document with a byte order mark or a carriage return is an
input error. Whether the block renders is not checked: the gate checks exactly the names in it.

The exemption file is a JSON array of objects with exactly the keys `name`, `reason` (one of
REASONS), `detail` (non-empty) and `issue` (a positive integer), one per name. `no-runner` is
a reason only in a package that has no Comparator run; every package has one. `not-yet-authored`
is the backlog.

The root contract is valid only if `scripts/check-comparator.sh` would accept its shape: the
same five keys, the same fixed modules and axiom list, no definition holes, and non-empty,
duplicate-free theorem names that are all pinned in `scripts/print_axioms/*.lean`. Its theorem
names are the targets. A statement-only contract has the same keys, the package's own fixed
modules, and theorem names `ComparatorStatement.<name>` whose `<name>` is pinned in the package's
`scripts/print_axioms/*.lean`. The Frontier package has only a statement-only contract, so a
`frontier/comparator.json` is an input error.

Every problem is reported in the rendered `inputErrors`; the Lean step prints each as
`COMPARATOR COVERAGE INPUT ERROR: <message>` and fails. `--out-json` writes the same data as
canonical JSON; `scripts/lib/incremental-cache.py coverage-key` keys a recorded pass on it.
`same` reads the inputs again; it fails with the input-error lines when they can no longer be
read or validated, with `COMPARATOR COVERAGE SNAPSHOT UNREADABLE` when the saved snapshot cannot
be read, and with `COMPARATOR COVERAGE INPUT CHANGED DURING THE RUN` when they differ from it.
`verify-ok` fails unless the last two lines of a step's output
are its backlog line and an OK line whose n is the snapshot's number of marked names (at least
one) and equals c + e. Any failure to read or validate an input, a deeply nested JSON document
included, is an input error.
"""

import argparse
import json
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]

REASONS = (
    "private-closure", "auto-universe", "definition-not-theorem", "no-runner", "not-yet-authored",
)
BEGIN = "<!-- headline-results:begin -->"
END = "<!-- headline-results:end -->"
PACKAGES = {
    "root": {
        "list": "docs/api.md",
        "exemptions": "scripts/comparator/exemptions.json",
        "contract": "comparator.json",
        "statement_contract": "comparator-statements.json",
        "statement_library": "ComparatorStatements",
        "pins": "scripts/print_axioms",
        "module_prefix": "TDA",
    },
    "frontier": {
        "list": "frontier/README.md",
        "exemptions": "frontier/scripts/comparator/exemptions.json",
        "no_contract": "frontier/comparator.json",
        "statement_contract": "frontier/comparator-statements.json",
        "statement_library": "FrontierComparatorStatements",
        "pins": "frontier/scripts/print_axioms",
        "module_prefix": "TDAFrontier",
    },
}
# The fields scripts/check-comparator.sh requires of comparator.json, apart from theorem_names.
CONTRACT_KEYS = ["challenge_module", "definition_names", "permitted_axioms", "solution_module",
                 "theorem_names"]
CONTRACT_FIXED = {
    "challenge_module": "ComparatorChallenge.Reference",
    "solution_module": "TDA.Library",
    "definition_names": [],
    "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
}


def statement_contract_fixed(library: str) -> dict:
    """The fields scripts/check-comparator.sh requires of a statement-only contract."""
    return {
        "challenge_module": f"{library}.Challenge",
        "solution_module": f"{library}.Solution",
        "definition_names": [],
        "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
    }


STATEMENT_PREFIX = "ComparatorStatement."
# The pin extraction of scripts/check-comparator.sh (its `sed -nE` over the pin files, where
# [[:space:]] is the C-locale whitespace class).
SPACE = rb"[ \t\n\v\f\r]"
PIN_LINE = re.compile(
    rb"^" + SPACE + rb"*#print" + SPACE + rb"+axioms" + SPACE + rb"+([^ \t\n\v\f\r]+)")

SUBSCRIPTS = set("₀₁₂₃₄₅₆₇₈₉ₐₑₒₓₔₕₖₗₘₙₚₛₜᵢᵣᵤᵥⱼᵦᵧᵨᵩᵪ")


class InputError(Exception):
    pass


def is_ident_start(c: str) -> bool:
    return c == "_" or (c.isalpha() and c not in "λΠΣ")


def is_ident_rest(c: str) -> bool:
    return is_ident_start(c) or c.isdigit() or c in "'!?" or c in SUBSCRIPTS


def valid_name(name: str) -> bool:
    """`TDA` and at least one more component, each a plain Lean identifier."""
    parts = name.split(".")
    if len(parts) < 2 or parts[0] != "TDA":
        return False
    return all(p and is_ident_start(p[0]) and all(is_ident_rest(c) for c in p[1:])
               for p in parts[1:])


def clean(text: str) -> str:
    """`text` with anything UTF-8 cannot hold (a lone surrogate) written as an escape."""
    return text.encode("utf-8", "backslashreplace").decode("utf-8")


def parse_headlines(doc: str, data: bytes) -> list[str]:
    try:
        text = data.decode("utf-8")
    except UnicodeDecodeError:
        raise InputError(f"{doc}: not UTF-8") from None
    if "\ufeff" in text:
        raise InputError(f"{doc}: contains a byte order mark")
    if "\r" in text:
        raise InputError(f"{doc}: contains a carriage return")
    for marker in (BEGIN, END):
        count = text.count(marker)
        if count != 1:
            raise InputError(f"{doc}: the marker {marker} occurs {count} times, not once")
    lines = text.split("\n")
    for marker in (BEGIN, END):
        if marker not in lines:
            raise InputError(f"{doc}: the marker {marker} is not a line of its own")
    begin, end = lines.index(BEGIN), lines.index(END)
    if end < begin:
        raise InputError(f"{doc}: the marker {END} comes before {BEGIN}")
    names: list[str] = []
    for line in lines[begin + 1:end]:
        if line == "":
            continue
        match = re.fullmatch(r"- `([^`]*)`", line)
        if match is None or not valid_name(match.group(1)):
            raise InputError(f"{doc}: malformed headline entry: {line!r}")
        name = match.group(1)
        if name in names:
            raise InputError(f"{doc}: headline {name} is listed twice")
        names.append(name)
    if not names:
        raise InputError(f"{doc}: the headline list is empty")
    return names


def strict_json(path: str, data: bytes):
    def no_duplicates(pairs):
        keys = [k for k, _ in pairs]
        if len(keys) != len(set(keys)):
            raise InputError(f"{path}: an object repeats a key")
        return dict(pairs)

    def reject_constant(value):
        raise InputError(f"{path}: {value} is not JSON")

    def strings(node):
        if isinstance(node, str):
            yield node
        elif isinstance(node, dict):
            for key, value in node.items():
                yield key
                yield from strings(value)
        elif isinstance(node, list):
            for value in node:
                yield from strings(value)

    try:
        value = json.loads(data.decode("utf-8"), object_pairs_hook=no_duplicates,
                           parse_constant=reject_constant)
    except UnicodeDecodeError:
        raise InputError(f"{path}: not UTF-8") from None
    except ValueError as error:
        raise InputError(f"{path}: {error}") from None
    for text in strings(value):
        try:
            text.encode("utf-8")
        except UnicodeEncodeError:
            raise InputError(f"{path}: a string is not valid Unicode: "
                             f"{json.dumps(text)}") from None
    return value


def parse_exemptions(path: str, data: bytes, no_runner: bool) -> list[tuple[str, str]]:
    entries = strict_json(path, data)
    if not isinstance(entries, list):
        raise InputError(f"{path}: not a JSON array")
    out: list[tuple[str, str]] = []
    for entry in entries:
        if not isinstance(entry, dict) or sorted(entry) != ["detail", "issue", "name", "reason"]:
            raise InputError(
                f"{path}: an entry must have exactly the keys detail, issue, name, reason: "
                f"{json.dumps(entry, ensure_ascii=False)}")
        name, reason, detail, issue = (entry[k] for k in ("name", "reason", "detail", "issue"))
        if not isinstance(name, str) or not valid_name(name):
            raise InputError(f"{path}: malformed name {json.dumps(name, ensure_ascii=False)}")
        if reason not in REASONS:
            raise InputError(f"{path}: {name}: reason {json.dumps(reason, ensure_ascii=False)} "
                             f"is not one of {', '.join(REASONS)}")
        if reason == "no-runner" and not no_runner:
            raise InputError(f"{path}: {name}: reason no-runner is only for a package that has "
                             "no Comparator run")
        if not isinstance(detail, str) or not detail.strip():
            raise InputError(f"{path}: {name}: detail must be a non-empty string")
        if type(issue) is not int or issue <= 0:
            raise InputError(f"{path}: {name}: issue must be a positive integer")
        if any(name == n for n, _ in out):
            raise InputError(f"{path}: {name} is exempted twice")
        out.append((name, reason))
    return out


def pinned_names(pins_dir: Path) -> set[bytes]:
    files = sorted(p for p in pins_dir.glob("*.lean") if p.is_file())
    if not files:
        raise InputError(f"no pin files in {pins_dir}")
    pins: set[bytes] = set()
    for path in files:
        for line in path.read_bytes().split(b"\n"):
            match = PIN_LINE.match(line)
            if match:
                pins.add(match.group(1))
    return pins


def parse_contract(path: str, data: bytes, pins: set[bytes]) -> list[str]:
    """The theorem names of a contract that scripts/check-comparator.sh accepts."""
    contract = strict_json(path, data)
    if not isinstance(contract, dict) or sorted(contract) != CONTRACT_KEYS:
        raise InputError(f"{path}: the keys must be exactly {', '.join(CONTRACT_KEYS)}")
    for key, value in CONTRACT_FIXED.items():
        if contract[key] != value:
            raise InputError(f"{path}: {key} must be {json.dumps(value)}")
    names = contract["theorem_names"]
    if not isinstance(names, list) or not names or not all(isinstance(n, str) for n in names):
        raise InputError(f"{path}: theorem_names must be a non-empty array of strings")
    if len(set(names)) != len(names):
        raise InputError(f"{path}: theorem_names repeats a name")
    for name in names:
        if name.encode("utf-8") not in pins:
            raise InputError(f"{path}: target {name} is not pinned in scripts/print_axioms/")
        if not valid_name(name):
            raise InputError(f"{path}: malformed target name {name}")
    return names


def parse_statement_contract(path: str, data: bytes, pins: set[bytes],
                             library: str) -> list[tuple[str, str]]:
    """Return (alias, production-name) pairs accepted by the statement-only contract."""
    contract = strict_json(path, data)
    if not isinstance(contract, dict) or sorted(contract) != CONTRACT_KEYS:
        raise InputError(f"{path}: the keys must be exactly {', '.join(CONTRACT_KEYS)}")
    for key, value in statement_contract_fixed(library).items():
        if contract[key] != value:
            raise InputError(f"{path}: {key} must be {json.dumps(value)}")
    aliases = contract["theorem_names"]
    if not isinstance(aliases, list) or not aliases or not all(isinstance(n, str) for n in aliases):
        raise InputError(f"{path}: theorem_names must be a non-empty array of strings")
    if len(set(aliases)) != len(aliases):
        raise InputError(f"{path}: theorem_names repeats a name")
    pairs: list[tuple[str, str]] = []
    for alias in aliases:
        if not alias.startswith(STATEMENT_PREFIX):
            raise InputError(f"{path}: target {alias} must start with {STATEMENT_PREFIX}")
        production = alias[len(STATEMENT_PREFIX):]
        if not valid_name(production):
            raise InputError(f"{path}: malformed production name in target {alias}")
        if production.encode("utf-8") not in pins:
            raise InputError(f"{path}: production target {production} is not pinned")
        pairs.append((alias, production))
    return pairs


def read(repo: Path, rel: str) -> bytes:
    try:
        return (repo / rel).read_bytes()
    except OSError as error:
        raise InputError(f"{rel}: cannot read: {error.strerror or error}") from None


def snapshot(package: str, repo: Path, partial: bool) -> dict:
    spec = PACKAGES[package]
    errors: list[str] = []
    headlines: list[str] = []
    exemptions: list[tuple[str, str]] = []
    targets: list[str] = []
    statement_targets: list[tuple[str, str]] = []
    def failed(rel: str, error: Exception) -> None:
        """Any failure to read or validate an input is an input error; only MemoryError, which
        the callers do not catch, stops the run."""
        if isinstance(error, MemoryError):
            raise error
        text = str(error) if isinstance(error, InputError) else \
            f"{rel}: cannot be read: {type(error).__name__}"
        errors.append(clean(text))

    try:
        headlines = parse_headlines(spec["list"], read(repo, spec["list"]))
    except Exception as error:
        failed(spec["list"], error)
    try:
        exemptions = parse_exemptions(spec["exemptions"], read(repo, spec["exemptions"]),
                                      spec.get("no_runner", False))
    except Exception as error:
        failed(spec["exemptions"], error)
    try:
        if "contract" in spec:
            targets = parse_contract(spec["contract"], read(repo, spec["contract"]),
                                     pinned_names(repo / spec["pins"]))
        elif (repo / spec["no_contract"]).exists() or (repo / spec["no_contract"]).is_symlink():
            raise InputError(f"{spec['no_contract']}: this package has only a statement-only "
                             "Comparator contract")
    except Exception as error:
        failed(spec.get("contract", spec.get("no_contract")), error)
    try:
        statement_targets = parse_statement_contract(
            spec["statement_contract"], read(repo, spec["statement_contract"]),
            pinned_names(repo / spec["pins"]), spec["statement_library"],
        )
        production_names = [production for _, production in statement_targets]
        if len(set(production_names)) != len(production_names):
            raise InputError(f"{spec['statement_contract']}: a production result is targeted twice")
        overlap = set(targets) & set(production_names)
        if overlap:
            name = sorted(overlap)[0]
            raise InputError(f"{name} is targeted in both Comparator forms")
    except Exception as error:
        failed(spec["statement_contract"], error)
    return {
        "package": package,
        "list": spec["list"],
        "module_prefix": spec["module_prefix"],
        "partial": partial,
        "input_errors": errors,
        "headlines": headlines,
        "exemptions": [list(x) for x in exemptions],
        "targets": targets,
        "statement_targets": [list(x) for x in statement_targets],
    }


def lean_string(s: str) -> str:
    out = []
    for c in s:
        if c == "\\":
            out.append("\\\\")
        elif c == '"':
            out.append('\\"')
        elif c == "\n":
            out.append("\\n")
        elif ord(c) < 0x20 or c == "\x7f":
            out.append(f"\\x{ord(c):02x}")
        else:
            out.append(c)
    return '"' + "".join(out) + '"'


def lean_array(items: list[str]) -> str:
    return "#[" + ", ".join(items) + "]"


def render(snap: dict) -> str:
    exemptions = [f"({lean_string(n)}, {lean_string(r)})" for n, r in snap["exemptions"]]
    statement_targets = [f"({lean_string(alias)}, {lean_string(production)})"
                         for alias, production in snap["statement_targets"]]
    return "\n".join([
        "/- The Comparator coverage inputs, rendered by scripts/lib/comparator-coverage.py. -/",
        "namespace ComparatorCoverage.Snapshot",
        f"def listDoc : String := {lean_string(snap['list'])}",
        f"def modulePrefix : String := {lean_string(snap['module_prefix'])}",
        f"def partialScope : Bool := {'true' if snap['partial'] else 'false'}",
        "def inputErrors : Array String := "
        + lean_array([lean_string(e) for e in snap["input_errors"]]),
        "def headlines : Array String := "
        + lean_array([lean_string(n) for n in snap["headlines"]]),
        "def exemptions : Array (String × String) := " + lean_array(exemptions),
        "def targets : Array String := " + lean_array([lean_string(n) for n in snap["targets"]]),
        "def statementTargets : Array (String × String) := " + lean_array(statement_targets),
        "end ComparatorCoverage.Snapshot",
        "",
    ])


def canonical(snap: dict) -> str:
    """The snapshot as compared and keyed: without `partial`, which only names the environment."""
    return json.dumps({k: v for k, v in snap.items() if k != "partial"}, ensure_ascii=False,
                      sort_keys=True, separators=(",", ":"))


OK_LINE = re.compile(
    r"COMPARATOR COVERAGE OK \u2014 ([0-9]+) headline: ([0-9]+) reference, "
    r"([0-9]+) statement-only, ([0-9]+) exempt"
)
BACKLOG_LINE = re.compile(r"COMPARATOR COVERAGE BACKLOG \u2014 ([0-9]+) not-yet-authored")


def verify_ok(log: Path, snapshot_path: Path) -> str:
    """An error message unless the last two lines of `log` are the backlog line and the OK line
    of the coverage step, with n the number of marked names of the snapshot (at least one),
    n = c + e and the backlog at most e."""
    try:
        marked = len(json.loads(snapshot_path.read_text(encoding="utf-8"))["headlines"])
    except (OSError, UnicodeError, ValueError, KeyError, TypeError):
        return f"cannot read the coverage snapshot {snapshot_path}"
    lines = log.read_bytes().decode("utf-8", "replace").split("\n")
    if lines and lines[-1] == "":
        lines.pop()
    ok = OK_LINE.fullmatch(lines[-1]) if lines else None
    backlog = BACKLOG_LINE.fullmatch(lines[-2]) if len(lines) > 1 else None
    if ok is None or backlog is None:
        last = lines[-1] if lines else "(no output)"
        return f"the Comparator coverage step did not end with its OK line (last line: {last})"
    n, reference, statement_only, exempt = (int(x) for x in ok.groups())
    if n < 1 or n != marked or n != reference + statement_only + exempt \
            or int(backlog.group(1)) > exempt:
        return f"inconsistent Comparator coverage counts: {lines[-2]} / {lines[-1]}"
    return ""


def main(argv: list[str]) -> int:
    parser = argparse.ArgumentParser(prog="comparator-coverage.py")
    sub = parser.add_subparsers(dest="command", required=True)
    step = sub.add_parser("step")
    step.add_argument("--package", required=True, choices=sorted(PACKAGES))
    step.add_argument("--repo", default=str(ROOT))
    step.add_argument("--partial", action="store_true")
    step.add_argument("--out-lean", required=True)
    step.add_argument("--out-json")
    same = sub.add_parser("same")
    same.add_argument("--package", required=True, choices=sorted(PACKAGES))
    same.add_argument("--repo", default=str(ROOT))
    same.add_argument("--snapshot", required=True)
    verify = sub.add_parser("verify-ok")
    verify.add_argument("log")
    verify.add_argument("--snapshot", required=True)
    args = parser.parse_args(argv)
    if args.command == "verify-ok":
        message = verify_ok(Path(args.log), Path(args.snapshot))
        if message:
            print(f"ERROR: {message}", file=sys.stderr)
            return 1
        return 0
    if args.command == "same":
        snap = snapshot(args.package, Path(args.repo), False)
        if snap["input_errors"]:
            for error in snap["input_errors"]:
                print(f"COMPARATOR COVERAGE INPUT ERROR: {error}")
            return 1
        try:
            before = json.loads(Path(args.snapshot).read_text(encoding="utf-8"))
        except (OSError, UnicodeError, ValueError):
            before = None
        if not isinstance(before, dict):
            print(f"COMPARATOR COVERAGE SNAPSHOT UNREADABLE: {args.snapshot}")
            return 1
        if canonical(before) != canonical(snap):
            print("COMPARATOR COVERAGE INPUT CHANGED DURING THE RUN")
            return 1
        return 0
    snap = snapshot(args.package, Path(args.repo), args.partial)
    body = (ROOT / "scripts/lib/comparator-coverage-body.lean").read_text(encoding="utf-8")
    Path(args.out_lean).write_text(render(snap) + "\n" + body, encoding="utf-8")
    if args.out_json:
        Path(args.out_json).write_text(
            json.dumps(snap, ensure_ascii=False, sort_keys=True) + "\n", encoding="utf-8")
    return 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))
