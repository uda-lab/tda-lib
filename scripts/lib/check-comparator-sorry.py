#!/usr/bin/env python3
"""Allow only whole-proof sorry holes on Comparator theorem targets."""

from __future__ import annotations

import json
import re
import subprocess
import sys
from dataclasses import dataclass, field
from pathlib import Path


COMMANDS = {
    "abbrev", "attribute", "axiom", "builtin_initialize", "class", "def", "end",
    "example", "export", "import", "include", "inductive", "initialize", "instance", "lemma",
    "macro", "mutual", "namespace", "notation", "opaque", "open", "section", "set_option",
    "structure", "syntax", "theorem", "universe", "variable",
}
DECLARATIONS = {"theorem", "lemma", "def", "abbrev", "instance", "structure",
                "class", "inductive", "opaque", "axiom", "example"}
MODIFIERS = {"local", "meta", "noncomputable", "nonrec", "partial", "private", "protected",
             "scoped", "unsafe"}
TOKEN = re.compile(r":=|[A-Za-z_][A-Za-z0-9_'.!?]*|[^\s]", re.UNICODE)
FORBIDDEN = re.compile(r"(?<![\w'])sorryAx(?![\w'])|(?<![\w'])admit(?![\w'])", re.UNICODE)
SORRY = re.compile(r"(?<![\w'])sorry(?![\w'])", re.UNICODE)
# Lean 4.37's isIdRest: ASCII alphanumerics, punctuation, letter-like characters and subscripts.
IDENT_CHAR = (
    r"A-Za-z0-9_!?'\u00c0-\u00d6\u00d8-\u00f6\u00f8-\u017f"
    r"\u0391-\u039f\u03a1-\u03a2\u03a4-\u03a9\u03b1-\u03ba\u03bc-\u03fb"
    r"\u1f00-\u1ffe\u2100-\u214f\U0001d49c-\U0001d59f"
    r"\u1d62-\u1d6a\u2080-\u2089\u2090-\u209c\u2c7c"
)
COMMAND_RE = re.compile(rf"\s*(?P<kind>[A-Za-z_#][A-Za-z0-9_#]*)(?![{IDENT_CHAR}#])")
VISIBILITY_WORD = re.compile(
    rf"(?<![{IDENT_CHAR}])(?:private|protected)(?![{IDENT_CHAR}])"
)
# A hash starts a command token even when attached to the preceding word.
CODE_WORD = re.compile(
    rf"#[A-Za-z_][A-Za-z0-9_]*(?![{IDENT_CHAR}])"
    rf"|(?<![{IDENT_CHAR}#.])[A-Za-z_][A-Za-z0-9_]*(?![{IDENT_CHAR}]|\.[{IDENT_CHAR}«])"
)
WORD_START = re.compile(r"\s*(?:[^\W\d]|«)")
UNSUPPORTED = {"public", "simproc"}


@dataclass
class Declaration:
    kind: str
    name: str | None
    start_line: int
    lines: list[str] = field(default_factory=list)
    end_line: int | None = None


def fail(message: str, status: int = 1) -> int:
    print(message, file=sys.stderr)
    return status


def skip_leading_attributes(code: str) -> str | None:
    rest = code.lstrip()
    while rest.startswith("@["):
        depth = 1
        index = 2
        while index < len(rest) and depth:
            if rest[index] == "[":
                depth += 1
            elif rest[index] == "]":
                depth -= 1
            index += 1
        if depth:
            return None
        rest = rest[index:].lstrip()
    return rest


def read_modifier_prefix(code: str) -> tuple[int, list[re.Match[str]]] | None:
    after_attributes = skip_leading_attributes(code)
    if after_attributes is None:
        return None
    end = len(code) - len(after_attributes)
    modifiers: list[re.Match[str]] = []
    while True:
        match = COMMAND_RE.match(code, end)
        if not match or match.group("kind") not in MODIFIERS:
            return end, modifiers
        modifiers.append(match)
        end = match.end()


def command_start(code: str) -> tuple[re.Match[str], str, list[re.Match[str]]] | None:
    prefix = read_modifier_prefix(code)
    if prefix is None:
        return None
    end, modifiers = prefix
    match = COMMAND_RE.match(code, end)
    if not match or (match.group("kind") not in COMMANDS
                     and not match.group("kind").startswith("#")):
        return None
    return match, code[match.end():].strip(), modifiers


def is_attribute_instance_modifier(code: str, token_start: int) -> bool:
    """Recognize the `instance` modifier in Lean's `attribute [instance]` command."""
    command = command_start(code)
    if not command or command[0].group("kind") != "attribute":
        return False
    rest_start = command[0].end()
    match = re.match(r"\s*\[\s*instance(?=\s|\])", code[rest_start:])
    if not match:
        return False
    instance_start = rest_start + match.start() + match.group(0).find("instance")
    return token_start == instance_start


def modifier_prefix_only(code: str) -> bool:
    """Return whether the accumulated code contains only an attribute/modifier prefix."""
    prefix = read_modifier_prefix(code)
    if prefix is None:
        # An incomplete attribute may continue on the next source line.
        return True
    end, _ = prefix
    return end > len(code) - len(code.lstrip()) and not code[end:].strip()


def first_keyword_after_attributes(code: str) -> str | None:
    rest = skip_leading_attributes(code)
    if rest is None:
        return None
    match = COMMAND_RE.match(rest)
    return match.group("kind") if match else None


def without_modifier_keywords(code: str, modifiers: list[re.Match[str]]) -> str:
    """Blank the parsed keyword spans, preserving attributes and source row boundaries."""
    parts: list[str] = []
    end = 0
    for modifier in modifiers:
        start, stop = modifier.span("kind")
        parts.extend((code[end:start], " " * (stop - start)))
        end = stop
    parts.append(code[end:])
    return "".join(parts)


def simple_name(rest: str) -> str | None:
    match = re.match(r"([^\s:(\[]+)", rest)
    if not match:
        return None
    name = match.group(1)
    return name.removeprefix("_root_.")


def declaration_name(rest: str) -> str | None:
    match = re.match(r"([^\s:(\[]+)", rest)
    if not match:
        return None
    name = match.group(1)
    # Lean permits a declaration to name its universe parameters explicitly as
    # `theorem target.{u, v} ...`.  They are part of the command text, not the
    # declaration's name; this also handles spaces inside the universe list.
    return name.split(".{", 1)[0]


def instance_name_rest(rest: str) -> tuple[str | None, bool]:
    """Return the name-bearing tail and whether an instance is anonymous."""
    tail = rest.lstrip()
    if tail.startswith("("):
        priority = re.match(r"\(\s*priority\s*:=", tail)
        if priority:
            depth = 0
            closing = None
            for index, char in enumerate(tail):
                if char == "(":
                    depth += 1
                elif char == ")":
                    depth -= 1
                    if depth == 0:
                        closing = index
                        break
            if closing is None:
                return None, False
            tail = tail[closing + 1 :].lstrip()
            if not tail:
                return None, False
        else:
            return None, True
    if tail.startswith((":", "(", "[", "{", "⦃")):
        return None, True
    return tail, False


def priority_group_prefix_kind(code: str) -> bool | None:
    tokens = iter(TOKEN.finditer(code))
    opening = next(tokens, None)
    if not opening or opening.group() != "(":
        return False
    name = next(tokens, None)
    if not name:
        return None
    if name.group() != "priority":
        return False
    assignment = next(tokens, None)
    if not assignment:
        return None
    return assignment.group() == ":="


def parenthesis_closing_index(code: str) -> int | None:
    depth = 0
    for index, char in enumerate(code):
        if char == "(":
            depth += 1
        elif char == ")":
            depth -= 1
            if depth == 0:
                return index
    return None


def joined_code_rows(code_rows: list[tuple[int, str]], start: int) -> str:
    return " ".join(code for _, code in code_rows[start:] if code.strip())


def instance_row_has_only_priority(rest: str) -> bool:
    tail = rest.strip()
    if not tail:
        return True
    if priority_group_prefix_kind(tail) is not True:
        return False
    closing = parenthesis_closing_index(tail)
    return closing is not None and not tail[closing + 1 :].strip()


def instance_row_opens_split_priority(
    rest: str, code_rows: list[tuple[int, str]], row_index: int
) -> bool:
    tail = rest.lstrip()
    if not tail.startswith("("):
        return False
    stream = " ".join([tail, joined_code_rows(code_rows, row_index + 1)])
    prefix_kind = priority_group_prefix_kind(stream)
    return prefix_kind is not False and parenthesis_closing_index(tail) is None


def next_code_row_starts_instance_type(
    code_rows: list[tuple[int, str]], row_index: int
) -> bool:
    for next_index, (_, code) in enumerate(code_rows[row_index + 1 :], row_index + 1):
        if code.strip():
            first = code.lstrip()
            if first.startswith(":="):
                return False
            if first.startswith("("):
                return priority_group_prefix_kind(joined_code_rows(code_rows, next_index)) is False
            return first.startswith((":", "[", "{", "⦃"))
    return False


def read_code(root: Path, path: Path, scanner: Path) -> list[tuple[int, str]]:
    proc = subprocess.run(
        ["awk", "-v", "mode=comparator-code", "-f", str(scanner), str(path)],
        cwd=root,
        check=False,
        capture_output=True,
        text=True,
    )
    if proc.returncode:
        raise RuntimeError(proc.stderr.strip() or f"scanner failed on {path}")
    rows: list[tuple[int, str]] = []
    for output in proc.stdout.splitlines():
        prefix, sep, code = output.partition(":")
        line_text, sep2, body = code.partition(":")
        if not sep or not sep2 or prefix != str(path):
            raise RuntimeError(f"malformed scanner output for {path}: {output}")
        rows.append((int(line_text), body))
    return rows


def current_namespace(scopes: list[tuple[str, str | None]]) -> str:
    return ".".join(
        name for scope_kind, name in scopes if scope_kind == "namespace" and name
    )


def full_decl_name(namespace: str, raw: str) -> str:
    if raw.startswith("_root_."):
        return raw.removeprefix("_root_.")
    return f"{namespace}.{raw}" if namespace else raw


def check_file(path: Path, root: Path, scanner: Path,
               targets: set[str], seen_names: set[str],
               only_target_theorems: bool = False,
               statement_library: str = "ComparatorStatements.Challenge",
               ) -> tuple[list[str], set[str], set[str]]:
    errors: list[str] = []
    code_rows = read_code(root, path, scanner)
    scopes: list[tuple[str, str | None]] = []
    active: Declaration | None = None
    declarations: list[Declaration] = []
    pending_prefix: list[tuple[int, str]] = []
    rows_without_modifiers: dict[int, str] = {}
    command_columns: dict[int, int] = {}
    file_seen_names: set[str] = set()
    whole_sorry_targets: set[str] = set()

    for row_index, (line_no, code) in enumerate(code_rows):
        if not code.strip():
            if active:
                active.lines.append(code)
            continue

        row = (line_no, code)
        command_rows = [*pending_prefix, row]
        # Keep row boundaries so a modifier parsed on one row cannot mask text on another.
        command_code = "\n".join(text for _, text in command_rows)
        start = command_start(command_code)
        if pending_prefix:
            if not start:
                if modifier_prefix_only(command_code):
                    pending_prefix.append(row)
                    continue
                errors.append(
                    f"{path}:{pending_prefix[0][0]}: Comparator modifier/attribute prefix "
                    "could not be attached to a declaration"
                )
                pending_prefix = []
                command_rows = [row]
                command_code = code
                start = command_start(code)

        if start:
            remaining_rows = without_modifier_keywords(command_code, start[2]).split("\n")
            rows_without_modifiers.update(
                (source_line, remaining)
                for (source_line, _), remaining in zip(command_rows, remaining_rows, strict=True)
            )
        elif (first_keyword_after_attributes(code) in MODIFIERS - {"private", "protected"}
              and not modifier_prefix_only(code)):
            errors.append(
                f"{path}:{line_no}: Comparator modifier/attribute prefix "
                "could not be attached to a declaration"
            )

        if start and pending_prefix:
            if start[0].group("kind") not in DECLARATIONS:
                errors.append(
                    f"{path}:{pending_prefix[0][0]}: Comparator modifier/attribute prefix "
                    "could not be attached to a declaration"
                )
            pending_prefix = []

        if start:
            command, rest, modifier_matches = start
            kind = command.group("kind")
            if only_target_theorems and kind not in {
                "import", "namespace", "end", "universe", "variable", "open", "theorem"
            }:
                errors.append(
                    f"{path}:{line_no}: command {kind} is forbidden in {statement_library}"
                )
            command_columns[line_no] = command.start("kind") - (len(command_code) - len(code))
            modifiers = {match.group("kind") for match in modifier_matches}
            if active:
                active.end_line = line_no - 1
                declarations.append(active)
                active = None
            if kind == "namespace":
                raw = simple_name(rest)
                if raw:
                    # Reject escaped namespace names because the scanner hides their spelling.
                    if "«" in raw:
                        errors.append(f"{path}:{line_no}: namespace name must be unescaped")
                    components = raw.split(".")
                    if any(not component for component in components):
                        errors.append(
                            f"{path}:{line_no}: malformed namespace components in ComparatorChallenge"
                        )
                    else:
                        scopes.extend(("namespace", component) for component in components)
                else:
                    errors.append(f"{path}:{line_no}: malformed namespace in ComparatorChallenge")
                continue
            if kind == "section":
                section_name = simple_name(rest)
                if rest and not section_name:
                    errors.append(
                        f"{path}:{line_no}: malformed section in ComparatorChallenge"
                    )
                else:
                    scopes.append(("section", section_name))
                continue
            if kind == "end":
                end_name = simple_name(rest)
                if end_name:
                    end_components = end_name.split(".")
                    if any(not component for component in end_components):
                        errors.append(
                            f"{path}:{line_no}: malformed end components in ComparatorChallenge"
                        )
                        continue
                    count = len(end_components)
                    innermost_names = [name for _, name in reversed(scopes[-count:])]
                    if count > len(scopes) or innermost_names != list(reversed(end_components)):
                        expected = ", ".join(
                            "<anonymous>" if name is None else name
                            for _, name in reversed(scopes[-count:])
                        )
                        errors.append(
                            f"{path}:{line_no}: end {end_name} does not match the "
                            f"innermost scope components ({expected or 'none'})"
                        )
                        continue
                    del scopes[-count:]
                elif not scopes:
                    errors.append(f"{path}:{line_no}: unmatched bare end in ComparatorChallenge")
                elif scopes[-1][1] is not None:
                    scope_kind, scope_name = scopes[-1]
                    errors.append(
                        f"{path}:{line_no}: bare end cannot close named {scope_kind} {scope_name}"
                    )
                else:
                    scopes.pop()
                continue
            if kind in DECLARATIONS:
                raw_name = declaration_name(rest)
                full_name = None
                if kind == "instance":
                    instance_row = rest.split("\n", 1)[0]
                    # Form 0 accepts an instance with nothing after an optional closed priority
                    # group only when the next code row begins with :, (, [, { or ⦃; split
                    # priority groups and undecidable readings reject.
                    if instance_row_has_only_priority(instance_row):
                        raw_name = None
                        anonymous_instance = next_code_row_starts_instance_type(
                            code_rows, row_index
                        )
                    elif instance_row_opens_split_priority(
                        instance_row, code_rows, row_index
                    ):
                        raw_name = None
                        anonymous_instance = False
                    else:
                        instance_rest, anonymous_instance = instance_name_rest(instance_row)
                        raw_name = declaration_name(instance_rest) if instance_rest else None
                else:
                    anonymous_instance = False
                if kind != "example" and not anonymous_instance:
                    if not raw_name or "«" in raw_name:
                        errors.append(
                            f"{path}:{line_no}: declaration requires an unescaped name on its row"
                        )
                    else:
                        attributed_name = full_decl_name(current_namespace(scopes), raw_name)
                        is_private = "private" in modifiers
                        # Every named declaration checks its file's names; non-private names also
                        # check the global non-private set.
                        if (attributed_name in file_seen_names
                                or (not is_private and attributed_name in seen_names)):
                            errors.append(
                                f"{path}:{line_no}: duplicate declaration {attributed_name}"
                            )
                        file_seen_names.add(attributed_name)
                        if not is_private:
                            seen_names.add(attributed_name)
                if (raw_name and kind in {"theorem", "lemma"}
                        and not modifiers.intersection({"private", "local", "protected"})):
                    full_name = full_decl_name(current_namespace(scopes), raw_name)
                active = Declaration(kind, full_name, line_no, [code])
                continue
            # Other Lean commands terminate a previous declaration context.
            continue
        if modifier_prefix_only(code):
            if active:
                active.end_line = line_no - 1
                declarations.append(active)
                active = None
            pending_prefix.append(row)
            continue
        # A word-headed row without a recognized command or prefix must be
        # indented past the active declaration's first row to count as its continuation.
        indent = len(code) - len(code.lstrip())
        if WORD_START.match(code) and (
            not active or indent <= len(active.lines[0]) - len(active.lines[0].lstrip())
        ):
            errors.append(f"{path}:{line_no}: unrecognized Comparator command")
        if active:
            active.lines.append(code)

    if pending_prefix:
        errors.append(
            f"{path}:{pending_prefix[0][0]}: Comparator modifier/attribute prefix "
            "could not be attached to a declaration"
        )

    if active:
        active.end_line = code_rows[-1][0]
        declarations.append(active)

    # A namespace still open at EOF rejects. Sections may remain open at EOF.
    if any(kind == "namespace" for kind, _ in scopes):
        errors.append(f"{path}: unclosed namespace at end of Comparator file")

    for line_no, code in code_rows:
        # A command keyword after the first command on its row rejects.
        # Scope commands must be first after any modifiers the base reader accepts there.
        # The unsupported command words public and simproc reject wherever they occur in code.
        # A module header and any standalone stop code token reject.
        for word in CODE_WORD.finditer(code):
            token = word[0]
            if token in UNSUPPORTED:
                errors.append(f"{path}:{line_no}: unsupported Comparator command word {token}")
            elif token in {"module", "stop"}:
                # `module` is forbidden as a file-header command, but it is also a
                # valid exported declaration name (for example SupportInterval.module).
                # Permit only the identifier occupying that declaration-name position.
                is_module_declaration_name = False
                command = command_start(code)
                if (token == "module" and command
                        and command[0].group("kind") in DECLARATIONS
                        and declaration_name(command[1]) == "module"):
                    suffix = code[command[0].end():]
                    name_column = command[0].end() + len(suffix) - len(suffix.lstrip())
                    is_module_declaration_name = word.start() == name_column
                if not is_module_declaration_name:
                    errors.append(f"{path}:{line_no}: {token} is forbidden in ComparatorChallenge")
            elif (token in COMMANDS or token.startswith("#")) and (
                word.start() != command_columns.get(line_no)
            ):
                if token == "instance" and is_attribute_instance_modifier(code, word.start()):
                    continue
                errors.append(f"{path}:{line_no}: unexpected command keyword {token}")
        if VISIBILITY_WORD.search(rows_without_modifiers.get(line_no, code)):
            errors.append(
                f"{path}:{line_no}: Comparator modifier/attribute prefix "
                "could not be attached to a declaration"
            )
        if FORBIDDEN.search(code):
            errors.append(f"{path}:{line_no}: admit and sorryAx are never allowed in ComparatorChallenge")
        for match in SORRY.finditer(code):
            owner = next((decl for decl in declarations
                          if decl.end_line is not None
                          and decl.start_line <= line_no <= decl.end_line), None)
            if not owner or owner.kind not in {"theorem", "lemma"} or owner.name not in targets:
                errors.append(f"{path}:{line_no}: sorry is not the whole proof of a contract target theorem")
                continue
            declaration_code = "\n".join(owner.lines)
            # A target with a where block cannot use a field hole as its entire proof.
            if any(word[0] == "where" for word in CODE_WORD.finditer(declaration_code)):
                errors.append(f"{path}:{line_no}: sorry in a target with where is forbidden")
            tokens = TOKEN.findall(declaration_code)
            try:
                assign_at = len(tokens) - 1 - tokens[::-1].index(":=")
            except ValueError:
                errors.append(f"{path}:{line_no}: target declaration has no proof assignment")
                continue
            body = tokens[assign_at + 1 :]
            if tokens.count("sorry") != 1 or body not in (["sorry"], ["by", "sorry"]):
                errors.append(f"{path}:{line_no}: sorry must be the target theorem's entire proof")
                continue
            before_body = tokens[: assign_at + 1]
            if SORRY.search(" ".join(before_body)):
                errors.append(f"{path}:{line_no}: sorry in the target theorem statement is forbidden")
                continue
            if owner.name is not None:
                whole_sorry_targets.add(owner.name)

    theorem_names = {decl.name for decl in declarations
                     if decl.kind in {"theorem", "lemma"} and decl.name}
    if only_target_theorems:
        for declaration in declarations:
            if declaration.kind != "theorem" or declaration.name not in targets:
                errors.append(
                    f"{path}:{declaration.start_line}: only target theorems may be declared "
                    f"in {statement_library}"
                )
    return errors, theorem_names, whole_sorry_targets


def audit_challenge(errors: list[str], root: Path, scanner: Path, config_path: Path,
                    challenge: Path, root_module: Path, expected_module: str, label: str,
                    only_target_theorems: bool = False,
                    statement_library: str = "ComparatorStatements.Challenge") -> None:
    if not config_path.is_file() or not challenge.is_dir() or not root_module.is_file():
        raise ValueError(f"{label} sorry guard inputs are missing")
    try:
        config = json.loads(config_path.read_text(encoding="utf-8"))
    except (OSError, json.JSONDecodeError) as exc:
        raise ValueError(f"cannot read {label} contract for sorry guard: {exc}") from None
    if not isinstance(config, dict) or config.get("challenge_module") != expected_module:
        raise ValueError(f"{label} sorry guard requires challenge module {expected_module}")
    theorem_names = config.get("theorem_names")
    if (not isinstance(theorem_names, list) or not theorem_names
            or any(not isinstance(name, str) or not name for name in theorem_names)
            or len(set(theorem_names)) != len(theorem_names)):
        raise ValueError(f"{label} theorem_names are malformed for sorry guard")
    targets = set(theorem_names)
    files = [root_module] + sorted(challenge.rglob("*.lean"))
    declared_targets: set[str] = set()
    whole_sorry_targets: set[str] = set()
    seen_names: set[str] = set()
    for path in files:
        if path.is_file():
            file_errors, file_targets, file_sorry_targets = check_file(
                path.relative_to(root), root, scanner, targets, seen_names,
                only_target_theorems=only_target_theorems,
                statement_library=statement_library,
            )
            errors.extend(file_errors)
            declared_targets.update(file_targets)
            whole_sorry_targets.update(file_sorry_targets)
    for target in sorted(targets - declared_targets):
        errors.append(
            f"{label} contract target {target} is not declared as a public theorem "
            f"in {expected_module}"
        )
    if only_target_theorems:
        for target in sorted(targets - whole_sorry_targets):
            errors.append(
                f"{label} target {target} must use sorry as its whole proof"
            )


def audit_solution(errors: list[str], root: Path, scanner: Path, solution_root: Path,
                   solution_dir: Path, library: str) -> None:
    if not solution_root.is_file() or not solution_dir.is_dir():
        raise ValueError(f"{library} solution inputs are missing")
    for path in [solution_root] + sorted(solution_dir.rglob("*.lean")):
        if not path.is_file():
            continue
        for line_no, code in read_code(root, path, scanner):
            if FORBIDDEN.search(code) or SORRY.search(code):
                errors.append(
                    f"{path.relative_to(root)}:{line_no}: sorry/admit/sorryAx "
                    f"is forbidden in {library}.Solution"
                )


def report(errors: list[str], ok: str) -> int:
    if errors:
        print("\n".join(errors), file=sys.stderr)
        print("ERROR: disallowed Comparator sorry/admit/sorryAx declaration.", file=sys.stderr)
        return 1
    print(ok)
    return 0


def main_frontier(root_argument: str, with_solution: bool = True) -> int:
    """The Frontier package's statement-only library; the shared root scan checks only its
    challenge subtree, and the Frontier Comparator wrapper both subtrees."""
    root = Path(root_argument).resolve()
    scanner = Path(__file__).resolve().parents[1] / "lean-code-scan.awk"
    library = "FrontierComparatorStatements"
    base = root / "frontier" / library
    config = root / "frontier/comparator-statements.json"
    if not config.exists() and not (base / "Challenge").exists():
        print(f"OK: no {library} library in this checkout.")
        return 0
    if not scanner.is_file():
        return fail("ERROR: Comparator sorry guard inputs are missing.", 2)
    errors: list[str] = []
    try:
        audit_challenge(errors, root, scanner, config,
                        base / "Challenge", base / "Challenge.lean", f"{library}.Challenge",
                        library, only_target_theorems=True,
                        statement_library=f"{library}.Challenge")
        if with_solution:
            audit_solution(errors, root, scanner, base / "Solution.lean", base / "Solution",
                           library)
    except (OSError, RuntimeError, ValueError) as exc:
        return fail(f"ERROR: Comparator sorry guard failed closed: {exc}", 2)
    return report(errors, f"OK: {library} sorry guard passed.")


def main(argv: list[str]) -> int:
    # `--frontier <repository-root>` and `--frontier-challenge <repository-root>` (two arguments)
    # select the Frontier library, or its challenge subtree alone; every argument list accepted
    # before they existed, including a single path with either name, keeps its meaning.
    if len(argv) == 2 and argv[0] == "--frontier":
        return main_frontier(argv[1])
    if len(argv) == 2 and argv[0] == "--frontier-challenge":
        return main_frontier(argv[1], with_solution=False)
    if len(argv) > 1:
        return fail("usage: check-comparator-sorry.py [repository-root]", 64)
    root = Path(argv[0]).resolve() if argv else Path.cwd().resolve()
    scanner = Path(__file__).resolve().parents[1] / "lean-code-scan.awk"
    comparator_config = root / "comparator.json"
    comparator_challenge = root / "ComparatorChallenge"
    statement_config = root / "comparator-statements.json"
    statement_challenge = root / "ComparatorStatements/Challenge"
    if not comparator_config.exists() and not comparator_challenge.exists() \
            and not statement_config.exists() and not statement_challenge.exists():
        print("OK: no ComparatorChallenge library in this checkout.")
        return 0
    if not scanner.is_file():
        return fail("ERROR: Comparator sorry guard inputs are missing.", 2)
    errors: list[str] = []
    try:
        if comparator_config.exists() or comparator_challenge.exists():
            audit_challenge(errors, root, scanner, comparator_config, comparator_challenge,
                            root / "ComparatorChallenge.lean",
                            "ComparatorChallenge.Reference", "ComparatorChallenge")
        if statement_config.exists() or statement_challenge.exists():
            audit_challenge(errors, root, scanner, statement_config, statement_challenge,
                            root / "ComparatorStatements/Challenge.lean",
                            "ComparatorStatements.Challenge", "ComparatorStatements",
                            only_target_theorems=True)
            audit_solution(errors, root, scanner, root / "ComparatorStatements/Solution.lean",
                           root / "ComparatorStatements/Solution", "ComparatorStatements")
    except (OSError, RuntimeError, ValueError) as exc:
        return fail(f"ERROR: Comparator sorry guard failed closed: {exc}", 2)
    return report(errors, "OK: ComparatorChallenge and ComparatorStatements sorry guards passed.")


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))
