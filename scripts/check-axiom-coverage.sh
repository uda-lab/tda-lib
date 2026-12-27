#!/usr/bin/env bash
# Thin wrapper around scripts/check_axiom_coverage.lean, the axiom-pinning coverage guard:
# every public theorem declared inside a TDA module must have a `#print axioms` line
# in scripts/print_axioms/*.lean; private theorem roots outside their dependency closures
# are audited against the same axiom allowlist. The pins are the append-only inputs used by
# scripts/check-axioms.sh. scripts/check.sh runs this immediately after that audit, under
# the same resource locks as the rest of the gate.
#
# Requires a completed `lake build` (scripts/check.sh orders this correctly). The pass/fail
# decision and the `MISSING: <name>` diagnostics are produced entirely by the Lean file
# itself (via `throwError`, which gives `lake env lean` a nonzero exit code); this wrapper
# only runs it and propagates that exit code.
#
# `--frontier` runs the same file for the TDAFrontier library from frontier/ (see the
# file's header comment), against frontier/scripts/print_axioms/*.lean.
#
# The Comparator coverage step is appended to the file and runs in the same environment:
# scripts/lib/comparator-coverage.py reads the inputs of the package this wrapper checks (root,
# or Frontier with `--frontier`) and writes them in front of
# scripts/lib/comparator-coverage-body.lean.
set -euo pipefail

if [ "$#" -gt 1 ] || { [ "$#" -eq 1 ] && [ "$1" != --frontier ]; }; then
  echo "usage: scripts/check-axiom-coverage.sh [--frontier]" >&2; exit 64
fi
ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$ROOT"
export PATH="$HOME/.elan/bin:$PATH"

unset TDA_COVERAGE_LIBRARY
mkdir -p "$ROOT/.agents/scratch"
work_dir="$(mktemp -d "$ROOT/.agents/scratch/coverage.XXXXXX")"
trap 'rm -rf "$work_dir"' EXIT
SCRIPT="$work_dir/check_axiom_coverage.lean"
if [ "${1:-}" = --frontier ]; then
  sed 's/^import TDA$/import TDAFrontier/' scripts/check_axiom_coverage.lean > "$SCRIPT"
  if ! grep -qx 'import TDAFrontier' "$SCRIPT"; then
    echo "ERROR: no line 'import TDA' in scripts/check_axiom_coverage.lean to rewrite." >&2
    exit 1
  fi
else
  cp scripts/check_axiom_coverage.lean "$SCRIPT"
fi
# The root step also leaves its inputs, as Lean sees them, in
# .agents/scratch/comparator-coverage-snapshot.json for scripts/check-incremental.sh.
if [ "${1:-}" = --frontier ]; then
  snapshot="$work_dir/comparator-coverage-snapshot.json"
  python3 -I scripts/lib/comparator-coverage.py step --package frontier --repo "$ROOT" \
    --out-lean "$work_dir/comparator-coverage.lean" --out-json "$snapshot"
else
  snapshot="$ROOT/.agents/scratch/comparator-coverage-snapshot.json"
  rm -f "$snapshot"
  python3 -I scripts/lib/comparator-coverage.py step --package root --repo "$ROOT" \
    --out-lean "$work_dir/comparator-coverage.lean" --out-json "$snapshot"
fi
cat "$work_dir/comparator-coverage.lean" >> "$SCRIPT"
if [ "${1:-}" = --frontier ]; then
  export TDA_COVERAGE_LIBRARY=TDAFrontier
  # The pin advisories compare against the TDA pin list of a merge base.
  unset TDA_PIN_ADVISORY_BASE
  cd "$ROOT/frontier"
fi

if ! command -v lake >/dev/null 2>&1; then
  echo "ERROR: 'lake' not found (install elan; see scripts/bootstrap.sh)." >&2
  exit 1
fi

echo "==> lake env lean $SCRIPT"
"$ROOT/scripts/lean.sh" lake env lean "$SCRIPT"
