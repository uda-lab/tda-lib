#!/usr/bin/env bash
# Canonical local/CI integrity gate, in this order:
#   textual guards (sorry/admit, custom axioms, include_str, transient artefacts,
#   merge-conflict markers, no bare `import Mathlib`, imports-only root/area aggregator) →
#   mathlib cache preflight → lake build →
#   live axiom audit → axiom-coverage guard (every public theorem is pinned in
#   scripts/print_axioms/*.lean; uncovered private theorem roots obey the same allowlist; every
#   headline result of docs/api.md is a Comparator contract target or validly exempt) →
#   agreement of the reference and statement-only Comparator contracts → the statement closure
#   record check (docs/adr/0003-comparator-pilot-contract.md).
# `--frontier` checks the frontier/ package instead: first that Lake's Comparator sandbox shows
# the repository root frontier/ needs, then the same textual guards, its imports-only
# aggregators, a mathlib cache preflight, its lake build, then the live axiom audit and the
# coverage guard over frontier/scripts/print_axioms/*.lean and the headline results of
# frontier/README.md, agreement of the Frontier statement-only Comparator contract and its
# closure record check.
# The whole gate holds canonical build/dependency path locks across its nested wrappers.
# Independent workspaces may proceed when resources permit; shared mutable paths exclude.
set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$ROOT"
export PATH="$HOME/.elan/bin:$PATH"

# scripts/check-comparator.sh honours TDA_COMPARATOR_SKIP_SANDBOXED_RUN for the root package
# whoever calls it (never with --frontier); it
# is Issue #951's incremental gate's own opt-in hit-path signal, set inline only on that
# gate's own hit-path call site. An ambiently leaked value here — the plain/--stable full
# gate this script runs below — would silently skip the sandboxed Comparator run this gate
# is supposed to be authoritative for, print "CHECK OK" regardless, and (via the incremental
# gate's own full-mode record refresh) write a Comparator PASS record every other worktree's
# incremental gate would then also trust.
unset TDA_COMPARATOR_SKIP_SANDBOXED_RUN

step() { echo "==> $*"; }

# With --frontier, Lake's Comparator sandbox must show the repository root that frontier/ needs;
# this runs before every other guard and any lock, scratch, cache or build work.
if [ "$#" -eq 1 ] && [ "$1" = --frontier ]; then
  step "Comparator sandbox shows the TDA package (Frontier)"
  bash "$ROOT/scripts/lib/frontier-visibility.sh"
fi

. "$ROOT/scripts/lib/build-lock.sh"

if [ "$#" -gt 1 ] || { [ "$#" -eq 1 ] && [ "$1" != "--stable" ] && [ "$1" != "--incremental" ] && [ "$1" != "--frontier" ]; }; then
  echo "usage: scripts/check.sh [--stable|--incremental|--frontier]" >&2; exit 64
fi
incremental=0
if [ "${1:-}" = --incremental ]; then incremental=1; fi
frontier=0
if [ "${1:-}" = --frontier ]; then frontier=1; fi
stable=0
if [ "${1:-}" = --stable ] || [ "${TDA_STABLE_RELEASE:-0}" = 1 ] || [ "$(git branch --show-current)" = main ]; then stable=1; fi
if [ "$incremental" = 1 ] && [ "$stable" = 1 ]; then
  echo "ERROR: --incremental and --stable (including TDA_STABLE_RELEASE=1 or the main branch) are mutually exclusive." >&2
  exit 64
fi
step "sorry/admit and custom axiom policy"
if [ "$stable" = 1 ]; then
  bash scripts/check-no-sorry.sh --stable
  bash scripts/check-no-custom-axiom.sh --stable
else
  bash scripts/check-no-sorry.sh
  bash scripts/check-no-custom-axiom.sh
fi
step "no compile-time include_str reads in project Lean sources"
bash scripts/check-no-include-str.sh
step "no transient artefacts tracked"; bash scripts/check-transient-artifacts.sh
step "no merge-conflict markers tracked"; bash scripts/check-conflict-markers.sh
step "no bare 'import Mathlib'"; bash scripts/check-no-bare-mathlib-import.sh
if [ "$frontier" = 1 ]; then
  step "no compile-time include_str reads in the Frontier statement library"
  bash scripts/check-no-include-str.sh --frontier
  step "Frontier root/area aggregators imports-only"
  bash scripts/check-root-aggregator.sh --frontier
else
  step "root/area aggregators imports-only"; bash scripts/check-root-aggregator.sh
fi

# From here only lake runs. Inside a linked git worktree the caller's GIT_DIR & co. would make
# lake's git subprocesses inside .lake/packages/* resolve THIS repository instead of their own;
# clear them now (not earlier: the transient guard above needs the caller's git object access).
# shellcheck disable=SC2046
unset $(git rev-parse --local-env-vars)

# The coverage step's inputs go to a private file and are read again before the final line (on
# the root path after the Comparator run, so the contract Comparator ran is the one coverage read).
mkdir -p "$ROOT/.agents/scratch"
coverage_dir="$(mktemp -d "$ROOT/.agents/scratch/check-coverage.XXXXXX")"
trap 'rm -rf "$coverage_dir"' EXIT

if [ "$frontier" = 1 ]; then
  step "Frontier mathlib cache completeness"; bash "$ROOT/scripts/check-mathlib-cache.sh" --frontier
  step "lake build (Frontier)"
  (cd "$ROOT/frontier" && "$ROOT/scripts/lean.sh" lake build)
  step "live axiom audit (Frontier)"; bash "$ROOT/scripts/check-axioms.sh" --frontier
  step "axiom coverage (Frontier)"
  bash "$ROOT/scripts/check-axiom-coverage.sh" --frontier \
    --snapshot-out "$coverage_dir/snapshot.json"
  step "Comparator agreement (Frontier)"; bash "$ROOT/scripts/check-comparator.sh" --frontier
  step "Comparator statement closure record (Frontier)"
  bash "$ROOT/scripts/check-comparator-closure.sh" --frontier check
  step "Comparator coverage inputs unchanged (Frontier)"
  python3 -I -B "$ROOT/scripts/lib/comparator-coverage.py" same --package frontier --repo "$ROOT" \
    --snapshot "$coverage_dir/snapshot.json"
  echo "CHECK OK (frontier)"
  exit 0
fi

step "mathlib cache completeness"; bash "$ROOT/scripts/check-mathlib-cache.sh"

if [ "$incremental" = 1 ]; then
  # From here on, scripts/check-incremental.sh (Issue #951) is the local pre-PR gate: it
  # re-runs `lake build` and selectively re-audits axioms/coverage/Comparator, falling back
  # to the unchanged full gate below whenever eligibility cannot be established. Its own exit
  # code is this script's exit code; its final line never reads `CHECK OK`. It runs with the
  # same cleared git env-vars as the rest of this gate, for the same reason.
  bash "$ROOT/scripts/check-incremental.sh"
  exit $?
fi

step "lake build";                     "$ROOT/scripts/lean.sh" lake build
step "live axiom audit";               bash scripts/check-axioms.sh
# Advisory pin diagnostics (PIN TYPE/DOC ADVISORY) compare against the integration merge base;
# never fatal. An explicit TDA_PIN_ADVISORY_BASE (also empty, as the pre-push hook may pass) wins.
if [ -z "${TDA_PIN_ADVISORY_BASE+x}" ]; then
  integration=origin/develop
  git rev-parse --verify --quiet "$integration" >/dev/null || integration=origin/main
  TDA_PIN_ADVISORY_BASE="$(git merge-base HEAD "$integration" 2>/dev/null || true)"
  export TDA_PIN_ADVISORY_BASE
fi
step "axiom coverage"
bash scripts/check-axiom-coverage.sh --snapshot-out "$coverage_dir/snapshot.json"
step "Comparator agreement";          bash scripts/check-comparator.sh
step "Comparator statement closure record"; bash scripts/check-comparator-closure.sh check
step "Comparator coverage inputs unchanged"
python3 -I -B scripts/lib/comparator-coverage.py same --package root --repo "$ROOT" \
  --snapshot "$coverage_dir/snapshot.json"
echo "CHECK OK"
