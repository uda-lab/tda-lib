#!/usr/bin/env python3
"""Render and compare the declaration closure for statement-only Comparator targets."""

from __future__ import annotations

import argparse
import json
import os
import re
import shutil
import stat
import subprocess
import sys
import tempfile
import tomllib
from pathlib import Path


ROOT = Path(__file__).resolve().parents[2]
BODY = ROOT / "scripts/lib/comparator-closure-record-body.lean"
ROOT_MODULE_BRANCH = "  | some moduleName => (`TDA).isPrefixOf moduleName"
ROOT_TEXT_BRANCH = '    text == "TDA" || text.startsWith "TDA." || text.startsWith "_private.TDA."'
PRETTY_BODY = ROOT / "scripts/lib/comparator-closure-pretty-body.lean"
ALIAS_PREFIX = "ComparatorStatement."
PACKAGE_NAME = re.compile(r"([A-Za-z_][A-Za-z0-9_]*)|«([A-Za-z0-9_-]+)»")


class Package:
    """The files and modules of one package's statement-only contract; paths are relative to
    the repository root, and `project` is the Lake project directory Lean runs in."""

    def __init__(self, project: str, library: str, production: str,
                 project_modules: tuple[str, ...]):
        prefix = f"{project}/" if project else ""
        self.project = project
        self.contract = f"{prefix}comparator-statements.json"
        self.record = f"{prefix}scripts/comparator/closure-record.tsv"
        self.challenge = f"{library}.Challenge"
        self.production = production
        # Declarations of modules below these names are project declarations; the pinned
        # dependencies (mathlib, cslib and the toolchain) are not expanded and not recorded.
        self.project_modules = project_modules
        self.fixed = {
            "challenge_module": f"{library}.Challenge",
            "solution_module": f"{library}.Solution",
            "definition_names": [],
            "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
        }


PACKAGES = {
    "root": Package("", "ComparatorStatements", "TDA", ("TDA",)),
    "frontier": Package("frontier", "FrontierComparatorStatements", "TDAFrontier",
                        ("TDA", "TDAFrontier")),
}
DECL_PREFIX = "COMPARATOR_CLOSURE_DECL\t"
UNRESOLVED_PREFIX = "COMPARATOR_CLOSURE_UNRESOLVED\t"
SUMMARY_PREFIX = "COMPARATOR_CLOSURE_SUMMARY\t"
NAME = re.compile(r"TDA(?:\.[A-Za-z_][A-Za-z0-9_'!?]*)+")
# Lake's exit status for `lake build --no-build` when some job would have to run a build
# (`noBuildCode` in the toolchain's Lake/Build/Run.lean).
NO_BUILD_EXIT = 3
# A job line of Lake's build monitor, e.g. `✖ [12/40] Building Mathlib.Order.Basic (1.2s)`.
MONITOR_JOB = re.compile(r"^✖ \[\d+/\d+\]( \(Optional\))? [A-Z][a-z]+ (.+?)(?: \([0-9.]+m?s\))?$")
MODULE_NAME = re.compile(r"[A-Za-z_][A-Za-z0-9_'!?]*(?:\.[A-Za-z_][A-Za-z0-9_'!?]*)*")
ANSI_ESCAPE = re.compile(r"\x1b\[[0-9;]*[A-Za-z]")


class ClosureError(Exception):
    pass


def fail(message: str, status: int = 1) -> int:
    print(message, file=sys.stderr)
    return status


def read_targets(repo: Path, package: Package) -> list[str]:
    name = package.contract
    path = repo / name
    try:
        contract = json.loads(path.read_text(encoding="utf-8"))
    except (OSError, UnicodeError, json.JSONDecodeError) as error:
        raise ClosureError(f"cannot read {name}: {error}") from None
    if not isinstance(contract, dict) or set(contract) != set(package.fixed) | {"theorem_names"}:
        raise ClosureError(f"{name} has the wrong key set")
    for key, expected in package.fixed.items():
        if contract[key] != expected:
            raise ClosureError(f"{name}: {key} must be {expected!r}")
    names = contract["theorem_names"]
    if not isinstance(names, list) or not names or any(not isinstance(name, str) for name in names):
        raise ClosureError(f"{name}: theorem_names must be a non-empty string array")
    if len(names) != len(set(names)):
        raise ClosureError(f"{name}: theorem_names repeats a target")
    targets = []
    for alias in names:
        if not alias.startswith(ALIAS_PREFIX):
            raise ClosureError(f"statement-only target does not start with {ALIAS_PREFIX}: {alias}")
        production = alias[len(ALIAS_PREFIX):]
        if not NAME.fullmatch(production):
            raise ClosureError(f"malformed production name in statement-only target: {alias}")
        targets.append(production)
    return targets


def render(repo: Path, package: Package, partial: bool) -> str:
    targets = read_targets(repo, package)
    imports = ["import Lean", f"import {package.challenge}"] if partial else [
        "import Lean", f"import {package.production}", f"import {package.challenge}"
    ]
    coverage_walk = (repo / "scripts/lib/comparator-coverage-body.lean").read_text(encoding="utf-8")
    marker = "\nopen ComparatorCoverage ComparatorCoverage.Snapshot in\n"
    if coverage_walk.count(marker) != 1:
        raise ClosureError("coverage body no longer has one separable coverage walk")
    reusable_walk = coverage_walk.split(marker, 1)[0]
    body = BODY.read_text(encoding="utf-8")
    extra_modules = [name for name in package.project_modules if name != "TDA"]
    if extra_modules:
        # The body's project-name predicate selects TDA; extend both of its branches in place,
        # naming the other libraries by string literals so that no new identifier is introduced.
        for literal, extension in (
            (ROOT_MODULE_BRANCH, "".join(f' || (Name.mkSimple "{name}").isPrefixOf moduleName'
                                         for name in extra_modules)),
            (ROOT_TEXT_BRANCH, "".join(f' || text.startsWith "_private.{name}."'
                                       for name in extra_modules)),
        ):
            if body.count(literal) != 1:
                raise ClosureError("closure body no longer has one TDA project-name predicate")
            body = body.replace(literal, literal + extension)
    lines = [*imports, "def comparatorClosureTargets : Array Lean.Name := #["]
    lines.extend(f"  `{name}," for name in targets)
    lines.extend(("]", reusable_walk, body))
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


def load_record(path: Path, record: str) -> dict[str, tuple[str, ...]]:
    try:
        lines = path.read_text(encoding="utf-8").splitlines()
    except (OSError, UnicodeError) as error:
        raise ClosureError(f"cannot read {record}: {error}") from None
    return parse_record(lines, record)


def parse_record(lines: list[str], record: str) -> dict[str, tuple[str, ...]]:
    records: dict[str, tuple[str, ...]] = {}
    previous = ""
    for line in lines:
        fields = tuple(line.split("\t"))
        if len(fields) != 5 or not fields[0]:
            raise ClosureError(f"malformed {record} row: {line!r}")
        name = fields[0]
        if name in records or (previous and name <= previous):
            raise ClosureError(f"{record} is not uniquely sorted by declaration name at {name}")
        previous = name
        records[name] = fields[1:]
    if not records:
        raise ClosureError(f"{record} has no declarations")
    return records


def pretty_script(package: Package, names: list[str]) -> str:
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
        f"import {package.production}",
        f"import {package.challenge}",
        "def comparatorClosurePrettyNames : Array Lean.Name := #[",
    ]
    lines.extend(f"  {name_expression(name)}," for name in names)
    lines.extend(("]", PRETTY_BODY.read_text(encoding="utf-8")))
    return "\n".join(lines)


def build_targets(package: Package) -> list[str]:
    return [package.production, package.challenge]


def pretty_dump(repo: Path, package: Package, names: list[str], *,
                build: bool = True) -> dict[str, tuple[str, str]]:
    scratch = repo / ".agents/scratch"
    scratch.mkdir(parents=True, exist_ok=True)
    script = scratch / f"closure-pretty-{os.getpid()}.lean"
    output = scratch / f"closure-pretty-{os.getpid()}.tsv"
    project = repo / package.project
    try:
        if build:
            build_result = subprocess.run(
                [str(repo / "scripts/lean.sh"), "lake", "build", *build_targets(package)],
                cwd=project, capture_output=True, text=True, check=False,
            )
            if build_result.returncode != 0:
                raise ClosureError(
                    f"could not build production and statement challenge modules in {repo}: "
                    f"{build_result.stderr[-2000:]} {build_result.stdout[-2000:]}"
                )
        script.write_text(pretty_script(package, names), encoding="utf-8")
        env = os.environ.copy()
        env["TDA_CLOSURE_PRETTY_OUT"] = str(output)
        result = subprocess.run(
            [str(repo / "scripts/lean.sh"), "lake", "env", "lean", str(script)],
            cwd=project, env=env, capture_output=True, text=True, check=False,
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


def package_directory(name: str) -> str:
    """The directory below `.lake/packages` that Lake uses for a manifest package, for the two
    name forms supported here: an identifier of ASCII letters, digits and `_` that does not start
    with a digit, kept as it is, and one run of ASCII letters, digits, `_` and `-` in `«»`, kept
    without the brackets (`«cslib-frontier»` is in `cslib-frontier`). Any other name is refused."""
    match = PACKAGE_NAME.fullmatch(name)
    if not match:
        raise ClosureError(f"base Lake manifest has an unsupported package name: {name!r}")
    return match.group(1) or match.group(2)


def within(path: Path, directory: Path) -> bool:
    return path == directory or directory in path.parents


def declared_module_roots(base_tree: Path, package: Package) -> list[tuple[str, Path]]:
    """Read module roots and source directories from the base project's in-tree Lake libraries."""
    base_root = base_tree.resolve()
    project = (base_root / package.project).resolve()
    if not within(project, base_root):
        raise ClosureError("base Lake project is outside the base worktree")
    manifest_path = project / "lake-manifest.json"
    try:
        manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
    except (OSError, UnicodeError, json.JSONDecodeError) as error:
        raise ClosureError(f"cannot read base Lake manifest {manifest_path}: {error}") from None
    entries = manifest.get("packages") if isinstance(manifest, dict) else None
    if not isinstance(entries, list):
        raise ClosureError(f"base Lake manifest has no package list: {manifest_path}")

    configs: list[tuple[Path, str]] = [(project, "lakefile.toml")]
    for entry in entries:
        if not isinstance(entry, dict):
            raise ClosureError(f"base Lake manifest has a malformed package entry: {entry!r}")
        kind = entry.get("type")
        name = entry.get("name")
        if not isinstance(name, str) or not name or "\x00" in name:
            raise ClosureError(f"base Lake manifest has a malformed package entry: {entry!r}")
        if kind == "git":
            revision = entry.get("rev")
            if not isinstance(revision, str) or not revision or "\x00" in revision:
                raise ClosureError(f"base Lake manifest has a malformed package entry: {entry!r}")
            continue
        if kind != "path":
            raise ClosureError(f"base Lake manifest has an unsupported package entry: {entry!r}")
        directory, config_file = entry.get("dir"), entry.get("configFile")
        if (not isinstance(directory, str) or "\x00" in directory
                or not isinstance(config_file, str) or not config_file or "\x00" in config_file):
            raise ClosureError(f"base Lake manifest has a malformed path package: {entry!r}")
        package_dir = project / directory
        try:
            resolved_package_dir = package_dir.resolve()
        except (OSError, RuntimeError) as error:
            raise ClosureError(
                f"base Lake path package {name} has an invalid directory: {error}"
            ) from None
        if not within(resolved_package_dir, base_root):
            raise ClosureError(
                f"base Lake path package {name} resolves outside the base worktree: {directory!r}"
            )
        try:
            config_path = (package_dir / config_file).resolve()
        except (OSError, RuntimeError) as error:
            raise ClosureError(
                f"base Lake path package {name} has an invalid lakefile path: {error}"
            ) from None
        if not within(config_path, resolved_package_dir):
            raise ClosureError(
                f"base Lake path package {name} has a lakefile outside its directory: "
                f"{config_file!r}"
            )
        configs.append((package_dir, config_file))

    roots: list[tuple[str, Path]] = []
    for package_dir, config_file in configs:
        try:
            config_path = (package_dir / config_file).resolve()
        except (OSError, RuntimeError) as error:
            raise ClosureError(f"cannot resolve base Lake config path: {error}") from None
        if config_path.suffix != ".toml":
            raise ClosureError(f"base Lake config is not TOML: {config_path}")
        try:
            config = tomllib.loads(config_path.read_text(encoding="utf-8"))
        except (OSError, UnicodeError, tomllib.TOMLDecodeError) as error:
            raise ClosureError(f"cannot read base Lake TOML config {config_path}: {error}") from None
        libraries = config.get("lean_lib", []) if isinstance(config, dict) else None
        if not isinstance(libraries, list):
            raise ClosureError(f"base Lake config has malformed lean_lib entries: {config_path}")
        for library in libraries:
            if not isinstance(library, dict):
                raise ClosureError(f"base Lake config has a malformed lean_lib: {library!r}")
            if "globs" in library:
                raise ClosureError(
                    f"cannot attribute base modules from a Lake library with globs: {config_path}"
                )
            name = library.get("name")
            if not isinstance(name, str) or not MODULE_NAME.fullmatch(name):
                raise ClosureError(f"base Lake config has a malformed lean_lib: {library!r}")
            module_roots = library.get("roots", [name])
            source_dir = library.get("srcDir", ".")
            if (not isinstance(module_roots, list)
                    or any(not isinstance(root, str) or not MODULE_NAME.fullmatch(root)
                           for root in module_roots)
                    or not isinstance(source_dir, str) or "\x00" in source_dir):
                raise ClosureError(f"base Lake config has a malformed lean_lib: {library!r}")
            try:
                source_path = package_dir / source_dir
                resolved_source_path = source_path.resolve()
            except (OSError, RuntimeError) as error:
                raise ClosureError(
                    f"base Lake library has an invalid source directory: {error}"
                ) from None
            if not within(resolved_source_path, base_root):
                raise ClosureError(
                    f"base Lake library source directory is outside the base worktree: "
                    f"{resolved_source_path}"
                )
            roots.extend((root, source_path) for root in module_roots)
    return roots


def is_regular_base_source(source: Path, base_root: Path) -> bool:
    lexical_source = source if source.is_absolute() else base_root / source
    try:
        lexical_parts = lexical_source.relative_to(base_root).parts
        resolved_parts = lexical_source.resolve().relative_to(base_root).parts
    except ValueError:
        return False
    except (OSError, RuntimeError) as error:
        raise ClosureError(f"cannot resolve base Lake module source {source}: {error}") from None
    if any(part in {".lake", ".git"} for part in (*lexical_parts, *resolved_parts)):
        return False

    directory = base_root
    for part in lexical_parts[:-1]:
        directory /= part
        try:
            if stat.S_ISLNK(directory.lstat().st_mode):
                return False
        except FileNotFoundError:
            return False
        except OSError as error:
            raise ClosureError(
                f"cannot inspect base Lake module source directory {directory}: {error}"
            ) from None
    try:
        return stat.S_ISREG(lexical_source.lstat().st_mode)
    except FileNotFoundError:
        return False
    except OSError as error:
        raise ClosureError(f"cannot inspect base Lake module source {source}: {error}") from None


def is_declared_module(module: str, roots: list[tuple[str, Path]], base_tree: Path) -> bool:
    if not MODULE_NAME.fullmatch(module):
        return False
    module_path = Path(*module.split(".")).with_suffix(".lean")
    base_root = base_tree.resolve()
    for root, source_dir in roots:
        if module != root and not module.startswith(root + "."):
            continue
        source = source_dir / module_path
        if is_regular_base_source(source, base_root):
            return True
    return False


def require_prebuilt_dependencies(base_tree: Path, package: Package) -> None:
    """Fail unless every listed job is positively declared by an in-tree Lake library.

    A job is declared when its module name belongs to a `[[lean_lib]]` root (the library name
    when `roots` is absent) and a regular, non-symlink source exists at its exact `srcDir` path.
    The source and its directory components must be in the base worktree outside `.lake/` and
    `.git/`. Only the base project's TOML lakefile and in-tree TOML lakefiles of path packages
    declare modules. Any configuration this check cannot interpret blocks the base build;
    dependency checkouts do not take part in the attribution decision.
    """
    project = base_tree / package.project
    targets = build_targets(package)
    try:
        probe = subprocess.run(
            [str(base_tree / "scripts/lean.sh"), "lake", "build", "--no-build", *targets],
            cwd=project, capture_output=True, check=False,
        )
    except OSError as error:
        raise ClosureError(
            f"could not run lake build --no-build in the base worktree: {error}"
        ) from None
    if probe.returncode == 0:
        return
    output = ANSI_ESCAPE.sub("", (probe.stdout + b"\n" + probe.stderr).decode("utf-8", "replace"))
    jobs: list[str] = []
    listing = False
    for line in output.splitlines():
        match = MONITOR_JOB.match(line)
        if match and not match.group(1):
            jobs.append(match.group(2))
        elif not match and line.startswith("✖"):
            jobs.append(line)  # an unrecognised job line can never be attributed
        if line == "Some required targets logged failures:":
            listing = True
        elif listing and line.startswith("- "):
            jobs.append(line[2:].strip())
        else:
            listing = False
    if probe.returncode != NO_BUILD_EXIT or not jobs:
        raise ClosureError(
            f"lake build --no-build {' '.join(targets)} in the base worktree exited with "
            f"{probe.returncode}, not with {NO_BUILD_EXIT} and a list of jobs to build; the base "
            f"tree is not built: {output[-3000:]}"
        )
    module_roots = declared_module_roots(base_tree, package)
    blocking = []
    for job in dict.fromkeys(jobs):
        if not is_declared_module(job, module_roots, base_tree):
            blocking.append(f"{job} (not a declared module of the base worktree)")
    if blocking:
        directory = f"{package.project}/" if package.project else "the checkout root"
        launcher = "../scripts/lean.sh" if package.project == "frontier" else "scripts/lean.sh"
        raise ClosureError(
            "the base build lists jobs that are not declared modules of the base worktree; "
            "refusing to build it: " + "; ".join(blocking[:10])
            + (f"; and {len(blocking) - 10} more" if len(blocking) > 10 else "")
            + ". The base worktree restores dependency artifacts only from the Lake artifact "
            "cache (LAKE_CACHE_DIR). To store them there, run in a checkout of the base commit "
            "whose dependency builds are present (after scripts/bootstrap.sh), from "
            f"{directory} and with the same LAKE_CACHE_DIR: {launcher} lake build "
            f"--no-build {' '.join(targets)}. It lists that checkout's own unbuilt modules and "
            "exits 3 if any are listed, or 0 when all required artifacts are present; dependency "
            "artifacts it finds are stored all the same. Then retry."
        )


def prepare_base_worktree(repo: Path, base_tree: Path, package: Package) -> None:
    """Give a temporary base worktree isolated, locally available package checkouts for the
    package's Lake project. Only the Frontier project may have a path dependency, which must lie
    inside the base worktree."""
    project_tree = base_tree / package.project
    source_packages = repo / package.project / ".lake/packages"
    if not source_packages.is_dir():
        raise ClosureError(
            f"cannot prepare base worktree: package sources are missing at {source_packages}"
        )
    manifest_path = project_tree / "lake-manifest.json"
    try:
        manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
    except (OSError, UnicodeError, json.JSONDecodeError) as error:
        raise ClosureError(f"cannot read base Lake manifest {manifest_path}: {error}") from None
    packages = manifest.get("packages") if isinstance(manifest, dict) else None
    if not isinstance(packages, list):
        raise ClosureError(f"base Lake manifest has no package list: {manifest_path}")
    lake_dir = project_tree / ".lake"
    try:
        packages_dir = lake_dir / "packages"
        packages_dir.mkdir(parents=True)
    except OSError as error:
        raise ClosureError(f"cannot create isolated base package directory: {error}") from None
    for entry in packages:
        if package.project and isinstance(entry, dict) and entry.get("type") == "path":
            directory = entry.get("dir")
            if not isinstance(directory, str) or "\x00" in directory:
                raise ClosureError(
                    f"base Lake manifest has a malformed path package: {entry!r}"
                )
            base_root = base_tree.resolve()
            try:
                path_package = (project_tree / directory).resolve()
            except (OSError, RuntimeError) as error:
                raise ClosureError(
                    f"base Lake manifest has an invalid path package: {error}"
                ) from None
            if not within(path_package, base_root):
                raise ClosureError(
                    f"base Lake manifest has a path package outside the base worktree: {entry!r}"
                )
            continue
        if not isinstance(entry, dict) or entry.get("type") != "git":
            raise ClosureError(
                "cannot prepare base worktree: only locked git packages are supported"
            )
        name = entry.get("name")
        revision = entry.get("rev")
        if (not isinstance(name, str) or not name or not isinstance(revision, str)
                or "\x00" in revision):
            raise ClosureError(f"base Lake manifest has a malformed package entry: {entry!r}")
        source = source_packages / package_directory(name)
        destination = packages_dir / package_directory(name)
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
        text = render(Path(args.repo), PACKAGES[args.package], args.partial)
        Path(args.out).write_text(text, encoding="utf-8")
    except (ClosureError, OSError) as error:
        return fail(f"ERROR: {error}")
    return 0


def check_frontier_output(repo: Path, package: Package, summary: tuple[int, int]) -> None:
    """The Frontier walk reports one target per contract theorem."""
    expected = len(read_targets(repo, package))
    if summary[0] != expected:
        raise ClosureError(f"the Lean closure walk reports {summary[0]} targets, but "
                           f"{package.contract} names {expected}")


def command_check(args: argparse.Namespace) -> int:
    repo = Path(args.repo)
    package = PACKAGES[args.package]
    try:
        rows, reach, summary = parse_output(Path(args.output))
        if args.package == "frontier":
            check_frontier_output(repo, package, summary)
            if not (repo / package.record).exists():
                raise ClosureError(
                    f"{package.record} is missing; run scripts/check-comparator-closure.sh "
                    "--frontier update, have every declaration it lists reviewed, and commit it")
        old = load_record(repo / package.record, package.record)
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
        option = "" if args.package == "root" else f"--{args.package} "
        print(
            "COMPARATOR CLOSURE CHANGED — run scripts/check-comparator-closure.sh "
            f"{option}update "
            "and have each changed declaration reviewed."
        )
        return 1
    print(f"COMPARATOR CLOSURE OK — {summary[0]} targets, {summary[1]} declarations")
    return 0


def command_update(args: argparse.Namespace) -> int:
    repo = Path(args.repo)
    package = PACKAGES[args.package]
    try:
        rows, _reach, summary = parse_output(Path(args.output))
        if args.package == "frontier":
            check_frontier_output(repo, package, summary)
        text = record_text(rows)
        path = repo / package.record
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text, encoding="utf-8", newline="\n")
    except PartialClosure as error:
        unresolved = ", ".join(sorted(error.unresolved))
        return fail(f"ERROR: cannot update from a partial closure: {unresolved}")
    except (ClosureError, OSError) as error:
        return fail(f"ERROR: {error}")
    print(f"COMPARATOR CLOSURE UPDATED — {summary[0]} targets, {summary[1]} declarations")
    return 0


def remove_base_worktree(repo: Path, parent: Path, base_tree: Path) -> list[str]:
    """Remove the temporary base worktree and its parent directory; return what failed."""
    problems = []
    try:
        listed = subprocess.run(["git", "worktree", "list", "--porcelain", "-z"],
                                cwd=repo, capture_output=True, check=False)
        registered = any(
            Path(os.fsdecode(entry[len(b"worktree "):])).resolve() == base_tree.resolve()
            for entry in listed.stdout.split(b"\0") if entry.startswith(b"worktree ")
        )
        if listed.returncode != 0 or registered or base_tree.exists():
            removal = subprocess.run(["git", "worktree", "remove", "--force", str(base_tree)],
                                     cwd=repo, capture_output=True, check=False)
            if removal.returncode != 0 and (registered or listed.returncode != 0):
                problems.append(
                    f"could not remove the temporary base worktree {base_tree}: "
                    f"{removal.stderr.decode('utf-8', 'replace').strip()}"
                )
    except OSError as error:
        problems.append(f"could not remove the temporary base worktree {base_tree}: {error}")
    try:
        shutil.rmtree(parent)
    except FileNotFoundError:
        pass
    except OSError as error:
        problems.append(f"could not remove the temporary directory {parent}: {error}")
    return problems


def command_diff(args: argparse.Namespace) -> int:
    repo = Path(args.repo)
    package = PACKAGES[args.package]
    scratch = repo / ".agents/scratch"
    try:
        scratch.mkdir(parents=True, exist_ok=True)
    except OSError as error:
        return fail(f"ERROR: cannot create comparator closure scratch directory {scratch}: {error}")
    try:
        rows, _reach, _summary = parse_output(Path(args.output))
        commit = subprocess.run(
            ["git", "rev-parse", "--verify", f"{args.base}^{{commit}}"],
            cwd=repo, capture_output=True, text=True, check=True,
        ).stdout.strip()
        old_text = subprocess.run(
            ["git", "show", f"{commit}:{package.record}"],
            cwd=repo, capture_output=True, text=True, check=False,
        )
        if old_text.returncode != 0:
            raise ClosureError(
                f"base {commit} does not contain {package.record}; diff requires a recorded base"
            )
        old = parse_record(old_text.stdout.splitlines(), f"{commit}:{package.record}")
    except (subprocess.CalledProcessError, OSError, UnicodeError, ClosureError) as error:
        return fail(f"ERROR: cannot compare closure record with {args.base}: {error}")

    changed_names = [
        name for name in sorted(old.keys() & rows.keys()) if old[name] != rows[name]
    ]
    base_pretty: dict[str, tuple[str, str]] = {}
    current_pretty: dict[str, tuple[str, str]] = {}
    if changed_names:
        try:
            parent = Path(tempfile.mkdtemp(prefix="comparator-closure-diff-", dir=scratch))
        except OSError as error:
            return fail(f"ERROR: could not create temporary base worktree directory: {error}")
        base_tree = parent / "base"
        status = 0
        try:
            add = subprocess.run(
                ["git", "worktree", "add", "--detach", str(base_tree), commit],
                cwd=repo, capture_output=True, text=True, check=False,
            )
            if add.returncode != 0:
                raise ClosureError(
                    f"could not create temporary base worktree: {add.stderr.strip()}"
                )
            prepare_base_worktree(repo, base_tree, package)
            require_prebuilt_dependencies(base_tree, package)
            base_pretty = pretty_dump(base_tree, package, changed_names)
            current_pretty = pretty_dump(repo, package, changed_names, build=False)
        except (ClosureError, OSError, UnicodeError) as error:
            status = fail(
                f"ERROR: could not compare printed closure declarations with {args.base}: {error}"
            )
        finally:
            for problem in remove_base_worktree(repo, parent, base_tree):
                status = fail(f"ERROR: {problem}")
        if status != 0:
            return status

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
    render_parser.add_argument("--lake-package", dest="package", choices=sorted(PACKAGES),
                               default="root")
    render_parser.add_argument("--repo", default=str(ROOT))
    render_parser.add_argument("--out", required=True)
    render_parser.add_argument("--partial", action="store_true")
    render_parser.set_defaults(run=command_render)
    for command in ("check", "update", "diff"):
        child = subparsers.add_parser(command)
        child.add_argument("--lake-package", dest="package", choices=sorted(PACKAGES),
                           default="root")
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
