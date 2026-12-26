#!/usr/bin/env python3
"""Classify NUL-delimited changed paths using the hosted CI build rules.

Exit 0 means at least one build-relevant path was found, exit 1 means none, and
exit 2 means the input could not be classified. Paths are bytes so whitespace,
newlines, and non-UTF-8 names are never split or normalized.
"""

import sys
import os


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


def is_build_relevant(path: bytes) -> bool:
    if path.endswith(b".lean"):
        return True
    if path.startswith(b"lakefile"):
        return True
    if path in (b"lean-toolchain", b"lake-manifest.json", b"comparator.json"):
        return True
    if path in (b"frontier/lean-toolchain", b"frontier/lakefile.toml",
                b"frontier/lake-manifest.json"):
        return True
    return path.startswith(b"scripts/") or path.startswith(b".github/workflows/")


def frontier_lean_symlink_targets(root: bytes) -> set[bytes]:
    """Tracked symlink paths and targets that can supply a Frontier Lean source or pin."""
    targets: set[bytes] = set()
    sep = os.fsencode(os.sep)
    root = os.path.realpath(os.path.abspath(root))

    def relative_to_root(path: bytes) -> bytes | None:
        try:
            relative = os.path.relpath(path, root)
        except ValueError:
            return None
        if relative == b".." or relative.startswith(b".." + sep):
            return None
        return relative

    def add_link_chain(path: bytes) -> None:
        pending = os.path.abspath(path).split(sep)
        resolved: list[bytes] = []
        seen: set[tuple[bytes, tuple[bytes, ...]]] = set()
        expansions = 0
        while pending:
            component = pending.pop(0)
            if component in (b"", b"."):
                continue
            if component == b"..":
                if resolved:
                    resolved.pop()
                else:
                    return
                continue
            resolved.append(component)
            candidate = os.path.join(sep, *resolved)
            if not os.path.islink(candidate):
                continue

            relative = relative_to_root(candidate)
            if relative is not None:
                targets.add(relative)
            state = (candidate, tuple(pending))
            if state in seen:
                return
            seen.add(state)
            expansions += 1
            if expansions > 40:
                return
            raw_target = os.readlink(candidate)
            resolved.pop()
            if os.path.isabs(raw_target):
                resolved = []
            pending = raw_target.split(sep) + pending

        final_path = os.path.join(sep, *resolved)
        relative = relative_to_root(final_path)
        if relative is not None:
            targets.add(relative)

    trees = (
        os.path.join(root, b"frontier", b"TDAFrontier"),
        os.path.join(root, b"frontier", b"scripts", b"print_axioms"),
    )
    links = [os.path.join(root, b"frontier", b"TDAFrontier.lean")]
    for tree in trees:
        for directory, _, files in os.walk(tree, followlinks=False):
            for name in files:
                if not name.endswith(b".lean"):
                    continue
                links.append(os.path.join(directory, name))
    for link in links:
        if os.path.islink(link):
            add_link_chain(link)
    return targets


def is_frontier_relevant(path: bytes, symlink_targets: set[bytes] | None = None) -> bool:
    if path.endswith(b".lean"):
        return True
    if symlink_targets is not None and path in symlink_targets:
        return True
    return path in (
        b"lean-toolchain", b"lakefile.toml", b"lakefile.lean", b"lake-manifest.json",
        b"frontier/lean-toolchain", b"frontier/lakefile.toml", b"frontier/lake-manifest.json",
        b"scripts/lean.sh", b"scripts/lib/build-lock.sh", b"scripts/lib/build-resources.py",
        b"scripts/lib/lake-artifact-cache.sh", b"scripts/lib/resources.sh",
        b"scripts/lib/build-change-classifier.py", b".github/workflows/ci.yml",
    )


def main() -> int:
    mode = sys.argv[1:]
    if mode not in ([], ["--untracked"], ["--frontier"]):
        print("usage: build-change-classifier.py [--untracked|--frontier]", file=sys.stderr)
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

    if mode == ["--frontier"]:
        root = os.fsencode(os.path.abspath(os.path.join(os.path.dirname(__file__), "..", "..")))
        symlink_targets = frontier_lean_symlink_targets(root)
        relevant = lambda path: is_frontier_relevant(path, symlink_targets)
    else:
        relevant = is_build_relevant
    matches = [path for path in paths if relevant(path)]
    for path in matches:
        print("  " + repr(path))
    return 0 if matches else 1


if __name__ == "__main__":
    raise SystemExit(main())
