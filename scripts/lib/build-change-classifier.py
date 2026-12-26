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

    def add_link_chain(path: bytes) -> None:
        current_path = os.path.normpath(path)
        seen: set[bytes] = set()
        while current_path not in seen:
            seen.add(current_path)
            try:
                relative = os.path.relpath(current_path, root)
            except ValueError:
                return
            if relative == b".." or relative.startswith(b".." + sep):
                return
            targets.add(os.path.normpath(relative))
            components = relative.split(sep)
            component_path = root
            for index, component in enumerate(components):
                component_path = os.path.join(component_path, component)
                if not os.path.islink(component_path):
                    continue
                targets.add(os.path.normpath(os.path.relpath(component_path, root)))
                raw_target = os.readlink(component_path)
                next_path = raw_target if os.path.isabs(raw_target) else os.path.join(
                    os.path.dirname(component_path), raw_target
                )
                if index + 1 < len(components):
                    next_path = os.path.join(next_path, *components[index + 1 :])
                current_path = os.path.normpath(next_path)
                break
            else:
                return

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
