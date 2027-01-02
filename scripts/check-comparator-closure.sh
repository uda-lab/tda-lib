#!/usr/bin/env bash
# Recompute the statement-only Comparator closure record. The record contains project
# declarations reached from each production theorem's type; theorem proof values are omitted.
# `--frontier` does the same for the Frontier package (frontier/comparator-statements.json and
# frontier/scripts/comparator/closure-record.tsv), run from frontier/; its project declarations
# are those of TDA and TDAFrontier modules.
set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$ROOT"
export PATH="$HOME/.elan/bin:$PATH"
# A calling hook's repository-local git variables must not redirect the git calls made here.
# shellcheck disable=SC2046
unset $(git rev-parse --local-env-vars)

package=root
if [ "${1:-}" = --frontier ]; then package=frontier; shift; fi
usage() {
  if [ "$package" = frontier ]; then
    echo "usage: scripts/check-comparator-closure.sh --frontier [check | update | diff <base>]" >&2
  else
    echo "usage: scripts/check-comparator-closure.sh [check [--partial] | update | diff <base>]" >&2
  fi
  exit 64
}
mode="${1:-check}"
if [ "$#" -gt 0 ]; then shift; fi
partial=0
base=""
case "$mode" in
  check)
    if [ "$#" -eq 1 ] && [ "$1" = --partial ]; then partial=1
    elif [ "$#" -ne 0 ]; then usage
    fi ;;
  update) [ "$#" -eq 0 ] || usage ;;
  diff) [ "$#" -eq 1 ] || usage; base="$1" ;;
  *) usage ;;
esac
if [ "$partial" = 1 ] && { [ "$mode" != check ] || [ "$package" = frontier ]; }; then usage; fi
build_targets=(TDA ComparatorStatements.Challenge)
if [ "$package" = frontier ]; then
  build_targets=(TDAFrontier FrontierComparatorStatements.Challenge)
fi
# A Frontier diff needs a base with a Frontier record; check that before the current-side build.
if [ "$mode" = diff ] && [ "$package" = frontier ] && ! git -C "$ROOT" cat-file -e \
    --end-of-options "$base^{commit}:frontier/scripts/comparator/closure-record.tsv" 2>/dev/null; then
  echo "ERROR: cannot compare closure record with $base: it is not a commit that contains" \
    "frontier/scripts/comparator/closure-record.tsv; diff requires a recorded base" >&2
  exit 1
fi

mkdir -p "$ROOT/.agents/scratch"
work="$(mktemp -d "$ROOT/.agents/scratch/comparator-closure.XXXXXX")"
trap 'rm -rf -- "$work"' EXIT
# Lake runs from the package directory: the checkout root, or frontier/ with `--frontier`.
if [ "$package" = frontier ]; then cd "$ROOT/frontier"; fi
if ! "$ROOT/scripts/lean.sh" lake build "${build_targets[@]}" \
    >"$work/build.out" 2>"$work/build.err"; then
  cat "$work/build.err" >&2
  tail -n 40 "$work/build.out" >&2
  echo "ERROR: could not build the production and statement challenge modules." >&2
  exit 1
fi
cat "$work/build.err" >&2
render_args=(render --lake-package "$package" --repo "$ROOT" --out "$work/closure.lean")
if [ "$partial" = 1 ]; then render_args+=(--partial); fi
python3 -I -B "$ROOT/scripts/lib/comparator-closure-record.py" "${render_args[@]}"

start="$(date +%s.%N)"
if ! "$ROOT/scripts/lean.sh" lake env lean "$work/closure.lean" >"$work/lean.out" 2>"$work/lean.err"; then
  cat "$work/lean.err" >&2
  tail -n 40 "$work/lean.out" >&2
  echo "ERROR: Comparator closure walk failed." >&2
  exit 1
fi
cat "$work/lean.err" >&2
end="$(date +%s.%N)"
awk -v start="$start" -v end="$end" \
  'BEGIN { printf "COMPARATOR CLOSURE TIMING — %.3f s\n", end - start }'

case "$mode" in
  check)
    args=(check --lake-package "$package" --repo "$ROOT" --output "$work/lean.out")
    if [ "$partial" = 1 ]; then args+=(--partial); fi
    python3 -I -B "$ROOT/scripts/lib/comparator-closure-record.py" "${args[@]}" ;;
  update)
    python3 -I -B "$ROOT/scripts/lib/comparator-closure-record.py" \
      update --lake-package "$package" --repo "$ROOT" --output "$work/lean.out" ;;
  diff)
    python3 -I -B "$ROOT/scripts/lib/comparator-closure-record.py" \
      diff --lake-package "$package" --repo "$ROOT" --base "$base" --output "$work/lean.out" ;;
esac
