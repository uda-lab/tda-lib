#!/usr/bin/env python3
"""The only reader of the Comparator coverage inputs.

`scripts/lib/comparator-coverage-body.lean` checks that every headline result is a target of a
Comparator contract that the same gate runs, or carries an exemption whose reason holds. It
reads no file: this script reads the inputs of one package, chosen by an explicit argument,
and renders them as Lean definitions that are placed in front of that body.

    comparator-coverage.py step --package root|frontier [--repo DIR] [--partial]
                                --out-lean FILE [--out-json FILE]

Inputs, relative to the repository root DIR (default: this checkout):

  package   headline list          exemptions                                   contract
  root      docs/api.md            scripts/comparator/exemptions.json           comparator.json
  frontier  frontier/README.md     frontier/scripts/comparator/exemptions.json  (none)

The headline list is the section of the list document that starts at the one line
`## Headline results` and ends before the next line that starts with `#`. Every line in it is
empty or exactly ``- `<name>` `` with nothing before, between or after. A second line that
reads as the same heading once whitespace and case are ignored, a line of any other form, an
empty list or a repeated name is an input error. A name is `TDA` followed by one or more
components of identifier characters (no `«»` quoting).

The exemption file is a JSON array of objects with exactly the keys `name`, `reason` (one of
REASONS), `detail` (non-empty) and `issue` (a positive integer), one per name.

The root contract is valid only if `scripts/check-comparator.sh` would accept its shape: the
same five keys, the same fixed modules and axiom list, no definition holes, and non-empty,
duplicate-free theorem names that are all pinned in `scripts/print_axioms/*.lean`. Its theorem
names are the targets. The Frontier package has no Comparator run, so a `frontier/comparator.json`
is an input error and nothing is covered there.

Every problem is reported in the rendered `inputErrors`; the Lean step prints each as
`COMPARATOR COVERAGE INPUT ERROR: <message>` and fails. `--out-json` writes the same data as
canonical JSON for `scripts/check-incremental.sh`, which keys a recorded pass on the bytes of the
rendered step (see `scripts/lib/incremental-cache.py coverage-key`).
"""

import argparse
import json
import re
import sys
import unicodedata
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]

REASONS = (
    "private-closure", "auto-universe", "definition-not-theorem", "no-digest",
    "closure-too-large", "no-runner", "not-yet-authored",
)
HEADING = "## Headline results"
PACKAGES = {
    "root": {
        "list": "docs/api.md",
        "exemptions": "scripts/comparator/exemptions.json",
        "contract": "comparator.json",
        "pins": "scripts/print_axioms",
        "module_prefix": "TDA",
    },
    "frontier": {
        "list": "frontier/README.md",
        "exemptions": "frontier/scripts/comparator/exemptions.json",
        "no_contract": "frontier/comparator.json",
        "module_prefix": "TDAFrontier",
    },
}
# The fields scripts/check-comparator.sh requires of comparator.json, apart from theorem_names.
CONTRACT_KEYS = ["challenge_module", "definition_names", "permitted_axioms", "solution_module",
                 "theorem_names"]
CONTRACT_FIXED = {
    "challenge_module": "ComparatorChallenge.Reference",
    "solution_module": "TDA.Probability.SamplingCoverage",
    "definition_names": [],
    "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
}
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


def heading_key(line: str) -> str:
    """A line as a reader sees a heading: without `#`s, whitespace and case."""
    text = unicodedata.normalize("NFKC", line).lstrip()
    if not text.startswith("#"):
        return ""
    return "".join(text.lstrip("#").split()).casefold()


def parse_headlines(doc: str, data: bytes) -> list[str]:
    try:
        text = data.decode("utf-8")
    except UnicodeDecodeError:
        raise InputError(f"{doc}: not UTF-8") from None
    lines = text.split("\n")
    wanted = heading_key(HEADING)
    heads = [i for i, line in enumerate(lines) if heading_key(line) == wanted]
    if not heads:
        raise InputError(f"{doc}: no line '{HEADING}'")
    if len(heads) > 1:
        raise InputError(f"{doc}: more than one heading '{HEADING}'")
    if lines[heads[0]] != HEADING:
        raise InputError(f"{doc}: the heading must read exactly '{HEADING}': {lines[heads[0]]!r}")
    names: list[str] = []
    for line in lines[heads[0] + 1:]:
        if line.startswith("#"):
            break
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

    try:
        return json.loads(data.decode("utf-8"), object_pairs_hook=no_duplicates,
                          parse_constant=reject_constant)
    except UnicodeDecodeError:
        raise InputError(f"{path}: not UTF-8") from None
    except ValueError as error:
        raise InputError(f"{path}: {error}") from None


def parse_exemptions(path: str, data: bytes) -> list[tuple[str, str]]:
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
    try:
        headlines = parse_headlines(spec["list"], read(repo, spec["list"]))
    except InputError as error:
        errors.append(str(error))
    try:
        exemptions = parse_exemptions(spec["exemptions"], read(repo, spec["exemptions"]))
    except InputError as error:
        errors.append(str(error))
    try:
        if "contract" in spec:
            targets = parse_contract(spec["contract"], read(repo, spec["contract"]),
                                     pinned_names(repo / spec["pins"]))
        elif (repo / spec["no_contract"]).exists() or (repo / spec["no_contract"]).is_symlink():
            raise InputError(f"{spec['no_contract']}: this package has no Comparator run, so it "
                             "has no contract")
    except InputError as error:
        errors.append(str(error))
    return {
        "package": package,
        "list": spec["list"],
        "module_prefix": spec["module_prefix"],
        "partial": partial,
        "input_errors": errors,
        "headlines": headlines,
        "exemptions": [list(x) for x in exemptions],
        "targets": targets,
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
        "end ComparatorCoverage.Snapshot",
        "",
    ])


def main(argv: list[str]) -> int:
    parser = argparse.ArgumentParser(prog="comparator-coverage.py")
    sub = parser.add_subparsers(dest="command", required=True)
    step = sub.add_parser("step")
    step.add_argument("--package", required=True, choices=sorted(PACKAGES))
    step.add_argument("--repo", default=str(ROOT))
    step.add_argument("--partial", action="store_true")
    step.add_argument("--out-lean", required=True)
    step.add_argument("--out-json")
    args = parser.parse_args(argv)
    snap = snapshot(args.package, Path(args.repo), args.partial)
    body = (ROOT / "scripts/lib/comparator-coverage-body.lean").read_text(encoding="utf-8")
    Path(args.out_lean).write_text(render(snap) + "\n" + body, encoding="utf-8")
    if args.out_json:
        Path(args.out_json).write_text(
            json.dumps(snap, ensure_ascii=False, sort_keys=True) + "\n", encoding="utf-8")
    return 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))
