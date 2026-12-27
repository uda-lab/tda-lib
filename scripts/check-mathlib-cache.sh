#!/usr/bin/env bash
# Fail before any Lean compilation when a prebuilt mathlib artifact is missing or stale.
# `lake exe cache get` can succeed with missing artifacts; an ordinary `lake build` would then
# compile mathlib. `--no-build` checks the whole import closure of `Mathlib` and builds nothing.
# `--frontier` checks the frontier/ workspace, which has its own package checkouts.
set -euo pipefail
ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
case "$#:${1:-}" in
  0:) project="$ROOT"; name=TDA ;;
  1:--frontier) project="$ROOT/frontier"; name=Frontier ;;
  *) echo 'usage: scripts/check-mathlib-cache.sh [--frontier]' >&2; exit 64 ;;
esac
cd "$project"
if ! "$ROOT/scripts/lean.sh" lake build --no-build +Mathlib; then
  echo "ERROR: mathlib cache is incomplete; $name build requires prebuilt mathlib." >&2
  echo "       Run '$ROOT/scripts/lean.sh lake exe cache get' in $project, then retry." >&2
  exit 1
fi
