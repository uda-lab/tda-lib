#!/usr/bin/env python3
"""Incremental-cache fixtures, plus an opt-in comparison on a real full audit sidecar."""

import argparse
import contextlib
import io
import json
import os
from pathlib import Path
import runpy
import shutil
import subprocess
import sys
import tempfile
import time
import unittest
from unittest.mock import Mock, patch


ROOT = Path(__file__).resolve().parents[1]
CACHE = Path("scripts/lib/incremental-cache.py")
GATE = Path("scripts/check-incremental.sh")
SOLUTION = "TDA.Library"


def run_helper(root, *args, **kwargs):
    return subprocess.run([sys.executable, "-I", "-B", str(root / CACHE), *args], cwd=root,
                          text=True, check=True, capture_output=True, **kwargs).stdout


def compare_refreshes(sidecar, keys, directory):
    # The per-module jq and write-record loop is the reference for keys and record bytes.
    legacy_loop = r'''
while IFS=$'\t' read -r module key; do
  [ -n "$module" ] || continue
  record="$(jq -c --arg m "$module" \
    '.modules[$m] // {"public":[],"declared":[],"clean":[]}
     | {schema: 1, kind: "audit", module: $m,
        public: .public, declared: .declared, clean: .clean}' \
    "$2")"
  printf '%s' "$record" | "$3" -I -B "$1" write-record "$key" audit
done
'''
    legacy = directory / "legacy"
    batch = directory / "batch"
    start = time.monotonic()
    subprocess.run(["bash", "-euo", "pipefail", "-c", legacy_loop, "legacy-refresh",
                    str(ROOT / CACHE), str(sidecar), sys.executable],
                   input=keys, text=True, check=True,
                   env={**os.environ, "TDA_AUDIT_RECORDS": str(legacy)})
    legacy_seconds = time.monotonic() - start
    start = time.monotonic()
    run_helper(ROOT, "refresh-audit-records", str(sidecar), input=keys,
               env={**os.environ, "TDA_AUDIT_RECORDS": str(batch)})
    batch_seconds = time.monotonic() - start

    pairs = [line.split("\t") for line in keys.splitlines()]
    names = {f"{key}.json" for _, key in pairs}
    if not names or len(names) != len(pairs):
        raise AssertionError("expected one unique record key per module")
    if {p.name for p in legacy.iterdir()} != names or {p.name for p in batch.iterdir()} != names:
        raise AssertionError("record filenames differ from the input keys")
    for name in sorted(names):
        if (legacy / name).read_bytes() != (batch / name).read_bytes():
            raise AssertionError(f"record bytes differ for {name}")
    print(f"{len(names)} byte-identical audit records. Legacy: {legacy_seconds:.3f}s. "
          f"Batch: {batch_seconds:.3f}s.")


class IncrementalCacheTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        temporary = tempfile.TemporaryDirectory()
        cls.addClassCleanup(temporary.cleanup)
        cls.root = Path(temporary.name)
        for path in (CACHE, GATE, Path("scripts/lean-code-scan.awk")):
            (cls.root / path).parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(ROOT / path, cls.root / path)
        cls.cache = runpy.run_path(str(cls.root / CACHE))
        for path in (*cls.cache["AUDIT_TOOL_SOURCES"], "lean-toolchain", "lake-manifest.json",
                     "comparator.json", "lakefile.toml", "scripts/check-comparator.sh",
                     "ComparatorChallenge.lean"):
            target = cls.root / path
            if not target.exists():
                target.symlink_to(ROOT / path)

        # Use the real Probability imports behind a fixture TDA.Library aggregator, with
        # synthetic build artifacts and no Lean run.
        (cls.root / "TDA.lean").write_text("import TDA.Library\n", encoding="utf-8")
        cls.marker_file = cls.root / "sorry-markers.tsv"
        cls.marker_file.write_text("", encoding="ascii")
        (cls.root / "TDA/Probability").mkdir(parents=True)
        (cls.root / "TDA/Probability.lean").symlink_to(ROOT / "TDA/Probability.lean")
        for path in sorted((ROOT / "TDA/Probability").glob("*.lean")):
            (cls.root / "TDA/Probability" / path.name).symlink_to(path)
        root_imports = ["import TDA.Library"]
        root_imports.extend(
            f"import {cls.cache['module_name_of_path'](path.relative_to(ROOT).as_posix())}"
            for path in sorted((ROOT / "TDA/Probability").glob("*.lean"))
        )
        (cls.root / "TDA.lean").write_text("\n".join(root_imports) + "\n", encoding="utf-8")
        (cls.root / "TDA/Library.lean").write_text("import TDA.Probability\n", encoding="utf-8")
        for module in cls.cache["discover_tda_modules"]():
            artifact = cls.cache["olean_path_for_module"](module)
            artifact.parent.mkdir(parents=True, exist_ok=True)
            artifact.write_text(module, encoding="utf-8")
        cls.keys = run_helper(cls.root, "keys", str(cls.marker_file))
        cls.key_for = dict(line.split("\t") for line in cls.keys.splitlines())
        cls.sidecar = cls.root / "audit.json"
        cls.sidecar.write_text(json.dumps({"modules": {
            SOLUTION: {"public": ["déclaration"], "declared": ["déclaration"], "clean": []},
        }}), encoding="utf-8")

        # The existing dry-run hook stops after cache eligibility. Stub Git and Lake so
        # these cases exercise that decision without involving the worktree or build lock.
        (cls.root / "scripts/lean.sh").write_text('#!/bin/sh\n[ "$*" = "lake build" ]\n')
        git = cls.root / "git"
        git.write_text('#!/bin/sh\ncase "$1" in\n  merge-base) echo fixture-base;;\n'
                       '  diff) exit 0;;\n  *) exit 2;;\nesac\n')
        for executable in (git, cls.root / "scripts/lean.sh"):
            executable.chmod(0o755)

    def setUp(self):
        temporary = tempfile.TemporaryDirectory(dir=self.root)
        self.addCleanup(temporary.cleanup)
        self.store = Path(temporary.name) / "store"
        self.env = {**os.environ, "TDA_AUDIT_RECORDS": str(self.store),
                    "PATH": f"{self.root}{os.pathsep}{os.environ['PATH']}",
                    "TDA_INCREMENTAL_DRY_RUN": "2", "TDA_INCREMENTAL_SELF_TEST": "1",
                    "TDA_INCREMENTAL_INTEGRATION_REF": "HEAD"}

    def refresh(self):
        run_helper(self.root, "refresh-audit-records", str(self.sidecar),
                   input=self.keys, env=self.env)

    def decision(self):
        result = subprocess.run(["bash", str(self.root / GATE)], cwd=self.root, env=self.env,
                                text=True, check=True, capture_output=True)
        self.assertIn("DRY RUN 2: fallback_reason=", result.stdout)
        return result.stdout

    def record(self, module):
        return self.store / f"{self.key_for[module]}.json"

    def test_legacy_record_bytes(self):
        compare_refreshes(self.sidecar, self.keys, self.store.parent)

    def test_missing_store_falls_back(self):
        self.assertIn("fallback_reason=the incremental-audit record store does not exist yet",
                      self.decision())

    def test_missing_record_is_reaudited(self):
        self.refresh()
        self.record(SOLUTION).unlink()
        self.assertIn(f"fallback_reason=(none); need_audit={SOLUTION};", self.decision())

    def test_corrupt_record_falls_back(self):
        self.refresh()
        self.record(SOLUTION).write_text('{"schema":', encoding="utf-8")
        self.assertIn(f"fallback_reason=corrupt or invalid incremental-audit record for module "
                      f"{SOLUTION};", self.decision())

    def test_batch_rejects_invalid_record_and_keeps_other_records(self):
        sidecar = self.store.parent / "invalid-record.json"
        sidecar.write_text(json.dumps({"modules": {"TDA": {"public": ["uncovered"]}}}))
        with self.assertRaises(subprocess.CalledProcessError) as error:
            run_helper(self.root, "refresh-audit-records", str(sidecar),
                       input=self.keys, env=self.env)
        self.assertIn("could not refresh the incremental-audit record for TDA:",
                      error.exception.stderr)
        self.assertFalse(self.record("TDA").exists())
        self.assertTrue(self.record(SOLUTION).is_file())

    def test_digest_change_is_reaudited(self):
        self.refresh()
        artifact = self.cache["olean_path_for_module"](SOLUTION)
        original = artifact.read_bytes()
        self.addCleanup(artifact.write_bytes, original)
        artifact.write_bytes(original.lower())
        self.assertIn(f"fallback_reason=(none); need_audit=TDA {SOLUTION};", self.decision())

    def test_unverifiable_digest_falls_back(self):
        self.refresh()
        base = self.cache["olean_path_for_module"](SOLUTION)
        split = base.with_suffix(".olean.private")
        split.touch()
        self.addCleanup(split.unlink)
        self.assertIn("fallback_reason=module key computation failed", self.decision())

    def test_split_artifacts_are_hashed_once(self):
        base = self.cache["olean_path_for_module"](SOLUTION)
        split = base.with_suffix(".olean.private")
        split.write_bytes(b"private data")
        self.addCleanup(split.unlink)
        cmd_keys = self.cache["cmd_keys"]
        read_spy = Mock(wraps=self.cache["read_nonempty"])
        with patch.dict(cmd_keys.__globals__, {"read_nonempty": read_spy}), \
             contextlib.redirect_stdout(io.StringIO()) as output:
            self.assertEqual(cmd_keys([str(self.marker_file)]), 0)
        reads = [call.args[0] for call in read_spy.call_args_list if ".olean" in call.args[0].name]
        bases = [self.cache["olean_path_for_module"](module) for module in self.key_for]
        self.assertCountEqual(reads, [*bases, split])
        new_keys = dict(line.split("\t") for line in output.getvalue().splitlines())
        self.assertNotEqual(new_keys[SOLUTION], self.key_for[SOLUTION])

    def test_interrupted_batch_reuses_only_published_records(self):
        keys = "".join(f"{module}\t{self.key_for[module]}\n" for module in ("TDA", SOLUTION))
        refresh = self.cache["cmd_refresh_audit_records"]
        replace = os.replace

        def interrupt_second_rename(source, destination):
            if destination == self.record(SOLUTION):
                raise KeyboardInterrupt
            replace(source, destination)

        with patch.dict(os.environ, self.env), patch.object(sys, "stdin", io.StringIO(keys)), \
             patch.object(os, "replace", side_effect=interrupt_second_rename):
            with self.assertRaises(KeyboardInterrupt):
                refresh([str(self.sidecar)])
        self.assertTrue(self.record("TDA").is_file())
        self.assertFalse(self.record(SOLUTION).exists())
        self.assertEqual(len(list(self.store.glob(".tmp-*.json"))), 1)
        out = self.decision()
        missing = " ".join(module for module in self.key_for if module != "TDA")
        self.assertIn(f"fallback_reason=(none); need_audit={missing}; reused=1;", out)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--compare-full-audit", type=Path, metavar="AUDIT_JSON")
    args = parser.parse_args()
    if args.compare_full_audit:
        keys = run_helper(ROOT, "keys")
        with tempfile.TemporaryDirectory() as directory:
            compare_refreshes(args.compare_full_audit.resolve(), keys, Path(directory))
    else:
        unittest.main(argv=[sys.argv[0]], verbosity=2)
