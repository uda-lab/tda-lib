#!/usr/bin/env bash
# Recompute the statement-only Comparator closure record. The record contains project
# declarations reached from each production theorem's type; theorem proof values are omitted.
set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$ROOT"
export PATH="$HOME/.elan/bin:$PATH"

usage() {
  echo "usage: scripts/check-comparator-closure.sh [check [--partial] | update | diff <base>]" >&2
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
if [ "$partial" = 1 ] && [ "$mode" != check ]; then usage; fi

mkdir -p "$ROOT/.agents/scratch"
work="$(mktemp -d "$ROOT/.agents/scratch/comparator-closure.XXXXXX")"
trap 'rm -rf -- "$work"' EXIT
if ! "$ROOT/scripts/lean.sh" lake build TDA ComparatorStatements.Challenge \
    >"$work/build.out" 2>"$work/build.err"; then
  cat "$work/build.err" >&2
  tail -n 40 "$work/build.out" >&2
  echo "ERROR: could not build the production and statement challenge modules." >&2
  exit 1
fi
cat "$work/build.err" >&2
render_args=(render --repo "$ROOT" --out "$work/closure.lean")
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
if [[ -n "${TDA_COMPARATOR_CLOSURE_OUTPUT_FILE:-}" ]]; then
  cp "$work/lean.out" "$TDA_COMPARATOR_CLOSURE_OUTPUT_FILE"
fi

case "$mode" in
  check)
    args=(check --repo "$ROOT" --output "$work/lean.out")
    if [ "$partial" = 1 ]; then args+=(--partial); fi
    python3 -I -B "$ROOT/scripts/lib/comparator-closure-record.py" "${args[@]}" ;;
  update)
    python3 -I -B "$ROOT/scripts/lib/comparator-closure-record.py" \
      update --repo "$ROOT" --output "$work/lean.out" ;;
  diff)
    python3 -I -B "$ROOT/scripts/lib/comparator-closure-record.py" \
      diff --repo "$ROOT" --base "$base" --output "$work/lean.out" ;;
esac
