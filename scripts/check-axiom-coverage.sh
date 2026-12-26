#!/usr/bin/env bash
# Thin wrapper around scripts/check_axiom_coverage.lean, the axiom-pinning coverage guard:
# every public theorem declared inside a configured library module must have a `#print axioms`
# line in its package's scripts/print_axioms/*.lean; private theorem roots outside their dependency closures
# are audited against the same axiom allowlist. The pins are the append-only inputs used by
# scripts/check-axioms.sh. scripts/check.sh runs this immediately after that audit, under
# the same resource locks as the rest of the gate.
#
# Requires a completed `lake build` (scripts/check.sh orders this correctly). The pass/fail
# decision and the `MISSING: <name>` diagnostics are produced entirely by the Lean file
# itself (via `throwError`, which gives `lake env lean` a nonzero exit code); this wrapper
# only runs it and propagates that exit code.
set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
if [ "$#" -gt 1 ] || { [ "$#" -eq 1 ] && [ "$1" != "--frontier" ]; }; then
  echo "usage: scripts/check-axiom-coverage.sh [--frontier]" >&2
  exit 64
fi
PROJECT_ROOT="$ROOT"
IMPORT_ROOT="TDA"
SOURCE_DIR="TDA"
PIN_GIT_DIR="scripts/print_axioms"
STRICT_PUBLIC=false
AUDIT_OUTPUT="$ROOT/.agents/scratch/full-gate-module-audit.json"
if [ "${1:-}" = "--frontier" ]; then
  PROJECT_ROOT="$ROOT/frontier"
  IMPORT_ROOT="TDAFrontier"
  SOURCE_DIR="TDAFrontier"
  PIN_GIT_DIR="frontier/scripts/print_axioms"
  STRICT_PUBLIC=true
  AUDIT_OUTPUT="$ROOT/.agents/scratch/frontier-full-gate-module-audit.json"
fi
cd "$PROJECT_ROOT"
export PATH="$HOME/.elan/bin:$PATH"

if ! command -v lake >/dev/null 2>&1; then
  echo "ERROR: 'lake' not found (install elan; see scripts/bootstrap.sh)." >&2
  exit 1
fi

mkdir -p "$ROOT/.agents/scratch"
combined_dir="$(mktemp -d "$ROOT/.agents/scratch/axiom-coverage.XXXXXX")"
trap 'rm -rf "$combined_dir"' EXIT
combined_file="$combined_dir/check_axiom_coverage.lean"
{
  printf 'import %s\n' "$IMPORT_ROOT"
  cat "$ROOT/scripts/check_axiom_coverage.lean"
} > "$combined_file"

export TDA_COVERAGE_NAMESPACE="$IMPORT_ROOT"
export TDA_COVERAGE_SOURCE_DIR="$SOURCE_DIR"
export TDA_COVERAGE_PIN_DIR="scripts/print_axioms"
export TDA_COVERAGE_PIN_GIT_DIR="$PIN_GIT_DIR"
export TDA_COVERAGE_STRICT_PUBLIC="$STRICT_PUBLIC"
export TDA_COVERAGE_DOCS_ROOT="$ROOT"
export TDA_COVERAGE_AUDIT_OUTPUT="$AUDIT_OUTPUT"

echo "==> lake env lean $combined_file"
"$ROOT/scripts/lean.sh" lake env lean "$combined_file"
