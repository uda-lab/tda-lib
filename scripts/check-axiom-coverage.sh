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
# propagates that exit code.
#
# `--frontier` runs the same file for the TDAFrontier library from frontier/ (see the
# file's header comment), against frontier/scripts/print_axioms/*.lean.
#
# Each package's statement-only challenge library (ComparatorStatements.Challenge, or
# FrontierComparatorStatements.Challenge with `--frontier`) is built and imported as well, so the
# coverage step can compare each ComparatorStatement alias with its production theorem.
#
# The Comparator coverage step is appended to the file and runs in the same environment:
# scripts/lib/comparator-coverage.py reads the inputs of the package this wrapper checks (root,
# or Frontier with `--frontier`) and writes them in front of
# scripts/lib/comparator-coverage-body.lean. The run fails unless the output ends with the
# step's backlog and OK lines. `--snapshot-out FILE` also writes the inputs Lean saw to FILE, an
# absolute path to a private file of the caller, which compares them with the files again before
# it reports success (the root gate after its Comparator run).
set -euo pipefail

usage() {
  echo "usage: scripts/check-axiom-coverage.sh [--frontier] [--snapshot-out ABSOLUTE-FILE]" >&2
  exit 64
}
package=root
snapshot_out=""
while [ "$#" -gt 0 ]; do
  case "$1" in
    --frontier) package=frontier; shift ;;
    --snapshot-out)
      [ "$#" -ge 2 ] && [ -n "$2" ] || usage
      case "$2" in
        /*) snapshot_out="$2"; shift 2 ;;
        *) echo "ERROR: --snapshot-out needs an absolute path: $2" >&2; usage ;;
      esac ;;
    *) usage ;;
  esac
done
ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$ROOT"
export PATH="$HOME/.elan/bin:$PATH"

unset TDA_COVERAGE_LIBRARY
unset TDA_SORRY_AUDIT_SCOPE_FILE TDA_SORRY_AUDIT_COMPARATOR_TARGETS_FILE \
  TDA_SORRY_AUDIT_EXPECTED_MODULES_FILE
mkdir -p "$ROOT/.agents/scratch"
work_dir="$(mktemp -d "$ROOT/.agents/scratch/coverage.XXXXXX")"
trap 'rm -rf "$work_dir"' EXIT
SCRIPT="$work_dir/check_axiom_coverage.lean"
if [ "$package" = frontier ]; then
  awk '{ if ($0 == "import TDA") print "import TDAFrontier\nimport FrontierComparatorStatements.Challenge"; else print }' \
    scripts/check_axiom_coverage.lean > "$SCRIPT"
  if [ "$(grep -cx 'import TDAFrontier' "$SCRIPT")" -ne 1 ] || \
     [ "$(grep -cx 'import FrontierComparatorStatements.Challenge' "$SCRIPT")" -ne 1 ]; then
    echo "ERROR: no line 'import TDA' in scripts/check_axiom_coverage.lean to rewrite." >&2
    exit 1
  fi
  (cd "$ROOT/frontier" && "$ROOT/scripts/lean.sh" lake build FrontierComparatorStatements.Challenge)
else
  awk '{ print; if ($0 == "import TDA") print "import ComparatorStatements.Challenge" }' \
    scripts/check_axiom_coverage.lean > "$SCRIPT"
  if [ "$(grep -c '^import ComparatorStatements.Challenge$' "$SCRIPT")" -ne 1 ]; then
    echo "ERROR: could not add the statement-only challenge environment to the root coverage step." >&2
    exit 1
  fi
  "$ROOT/scripts/lean.sh" lake build ComparatorStatements.Challenge
fi
library=TDA
source_root="$ROOT"
if [ "$package" = frontier ]; then
  library=TDAFrontier
  source_root="$ROOT/frontier"
fi
markers_file="$work_dir/sorry-markers.tsv"
bash "$ROOT/scripts/lib/write-sorry-markers.sh" "$source_root" "$library" "$markers_file"
export TDA_SORRY_AUDIT_LIBRARY="$library"
export TDA_SORRY_AUDIT_MARKERS_FILE="$markers_file"
snapshot="${snapshot_out:-$work_dir/comparator-coverage-snapshot.json}"
python3 -I -B scripts/lib/comparator-coverage.py step --package "$package" --repo "$ROOT" \
  --out-lean "$work_dir/comparator-coverage.lean" --out-json "$snapshot"
cat "$ROOT/scripts/lib/all-declarations-sorry-audit.lean" >> "$SCRIPT"
cat "$work_dir/comparator-coverage.lean" >> "$SCRIPT"
if [ "$package" = frontier ]; then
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
"$ROOT/scripts/lean.sh" lake env lean "$SCRIPT" | tee "$work_dir/lean.out"
python3 -I -B "$ROOT/scripts/lib/comparator-coverage.py" verify-ok "$work_dir/lean.out" \
  --snapshot "$snapshot"
