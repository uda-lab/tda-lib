#!/usr/bin/env python3
"""Classify NUL-delimited changed paths using the hosted CI build rules.

Exit 0 means at least one build-relevant path was found, exit 1 means none, and
exit 2 means the input could not be classified. Paths are bytes so whitespace,
newlines, and non-UTF-8 names are never split or normalized.
"""

import sys


IGNORED_GENERATED_PREFIXES = (
    b".lake/",
    b"docbuild/.lake/",
    b"frontier/.lake/",
    b"build/",
    b"docs/note/build/",
    b".agents/scratch/",
    b".agents/worktrees/",
    b".claude/scratch/",
    b".claude/worktrees/",
)

# These are the source directories of every root-package Lean library/executable and the
# Frontier package's Lean libraries/executables. Keep in sync with Lake roots;
# scripts/test-pre-push.sh checks this list against both configurations.
PROJECT_SOURCE_DIRS = (
    b"TDA/",
    b"Bench/",
    b"ComparatorChallenge/",
    b"ComparatorStatements/Challenge/",
    b"ComparatorStatements/Solution/",
    b"frontier/TDAFrontier/",
)
PROJECT_SOURCE_ROOTS = (
    b"TDA.lean",
    b"Bench/ErosionFixture.lean",
    b"ComparatorChallenge.lean",
    b"ComparatorStatements/Challenge.lean",
    b"ComparatorStatements/Solution.lean",
    b"frontier/TDAFrontier.lean",
)
# The Frontier statement-only library is checked by the Frontier job only.
FRONTIER_STATEMENT_DIRS = (
    b"frontier/FrontierComparatorStatements/Challenge/",
    b"frontier/FrontierComparatorStatements/Solution/",
)
FRONTIER_STATEMENT_ROOTS = (
    b"frontier/FrontierComparatorStatements/Challenge.lean",
    b"frontier/FrontierComparatorStatements/Solution.lean",
)
FRONTIER_SOURCE_DIRS = (b"frontier/TDAFrontier/", *FRONTIER_STATEMENT_DIRS)


def is_build_relevant(path: bytes) -> bool:
    if path.endswith(b".lean"):
        return True
    if path.startswith(PROJECT_SOURCE_DIRS):
        return True
    if path.startswith(b"lakefile"):
        return True
    # docs/api.md holds the headline list of the Comparator coverage step.
    if path in (b"lean-toolchain", b"lake-manifest.json", b"comparator.json",
                b"comparator-statements.json", b"docs/api.md"):
        return True
    if path in (b"frontier/lean-toolchain", b"frontier/lakefile.toml",
                b"frontier/lake-manifest.json"):
        return True
    return path.startswith(b"scripts/") or path.startswith(b".github/workflows/")


# The scripts and fixed Lean inputs used by the hosted `frontier` job, starting at
# `scripts/check.sh --frontier` and following its guard, audit and helper calls.
FRONTIER_GATE_SCRIPTS = (
    b"scripts/check.sh", b"scripts/check-no-sorry.sh", b"scripts/check-no-custom-axiom.sh",
    b"scripts/check-no-include-str.sh",
    b"scripts/check-transient-artifacts.sh", b"scripts/check-conflict-markers.sh",
    b"scripts/check-no-bare-mathlib-import.sh", b"scripts/check-root-aggregator.sh",
    b"scripts/check-mathlib-cache.sh",
    b"scripts/check-comparator.sh", b"scripts/check-comparator-closure.sh",
    b"scripts/check_axiom_coverage.lean",
    b"scripts/lean-code-scan.awk", b"scripts/check-axioms.sh", b"scripts/check-axiom-coverage.sh",
    b"scripts/lean.sh", b"scripts/lib/build-lock.sh", b"scripts/lib/build-resources.py",
    b"scripts/lib/lake-artifact-cache.sh", b"scripts/lib/resources.sh",
    b"scripts/lib/all-declarations-sorry-audit.lean",
    b"scripts/lib/build-change-classifier.py",
    b"scripts/lib/comparator-coverage.py",
    b"scripts/lib/comparator-coverage-body.lean",
    b"scripts/lib/comparator-closure-record.py",
    b"scripts/lib/comparator-closure-record-body.lean",
    b"scripts/lib/check-comparator-sorry.py",
    b"scripts/lib/frontier-visibility.sh",
    b"scripts/lib/write-sorry-markers.sh",
)


def is_frontier_relevant(path: bytes) -> bool:
    if path.endswith(b".lean"):
        return True
    if path.startswith(FRONTIER_SOURCE_DIRS):
        return True
    return path in FRONTIER_GATE_SCRIPTS or path in (
        b"lean-toolchain", b"lakefile.toml", b"lakefile.lean", b"lake-manifest.json",
        b"frontier/lean-toolchain", b"frontier/lakefile.toml", b"frontier/lake-manifest.json",
        b"scripts/lib/build-change-classifier.py", b".github/workflows/ci.yml",
        b"comparator.json",
        # Inputs of the Comparator coverage, agreement and closure steps.
        b"frontier/README.md", b"frontier/comparator.json",
        b"frontier/comparator-statements.json",
        b"frontier/scripts/comparator/exemptions.json",
        b"frontier/scripts/comparator/closure-record.tsv",
    )


def write_nul_records(records: tuple[bytes, ...]) -> None:
    stream = b"\0".join(records) + b"\0"
    sys.stdout.buffer.write(str(len(records)).encode() + b"\0" + stream)


def main() -> int:
    mode = sys.argv[1:]
    if mode == ["--source-dirs"]:
        write_nul_records(PROJECT_SOURCE_DIRS)
        return 0
    if mode == ["--source-roots"]:
        write_nul_records(PROJECT_SOURCE_ROOTS)
        return 0
    if mode == ["--frontier-source-dirs"]:
        write_nul_records(FRONTIER_STATEMENT_DIRS)
        return 0
    if mode == ["--frontier-source-roots"]:
        write_nul_records(FRONTIER_STATEMENT_ROOTS)
        return 0
    if mode not in ([], ["--untracked"], ["--frontier"]):
        print(
            "usage: build-change-classifier.py [--untracked|--frontier|--source-dirs|"
            "--source-roots|--frontier-source-dirs|--frontier-source-roots]",
            file=sys.stderr,
        )
        return 2
    raw = sys.stdin.buffer.read()
    if raw and not raw.endswith(b"\0"):
        print("build-change-classifier: input is not NUL terminated", file=sys.stderr)
        return 2
    paths = raw.split(b"\0")[:-1] if raw else []
    if any(not path for path in paths):
        print("build-change-classifier: empty path in input", file=sys.stderr)
        return 2
    if mode == ["--untracked"]:
        paths = [
            path
            for path in paths
            if not path.startswith(IGNORED_GENERATED_PREFIXES)
        ]

    relevant = is_frontier_relevant if mode == ["--frontier"] else is_build_relevant
    matches = [path for path in paths if relevant(path)]
    for path in matches:
        print("  " + repr(path))
    return 0 if matches else 1


if __name__ == "__main__":
    raise SystemExit(main())
