#!/usr/bin/env bash
# Seeded self-test of scripts/check-pin-types.sh (#1791), run on request: it needs a built
# checkout. PR #1789 kept the elaborated types of four modules with one import each. Removing that
# import must make the strict comparison fail; the module compared with itself must pass.
#
# Two of the four imports change no type with mathlib v4.37.0, so their removal cannot be seeded
# here: `Mathlib.Order.ConditionallyCompletePartialOrder.Defs` in `CechWeightedKernelExamples` and
# `TDA.Sheaf.BandDirectImageApplications` in `RealConstructibleDerivedExamples`. The type changes
# their removal made with mathlib v4.35.0 are fixtures of scripts/test-guards.sh.
#
# Each case elaborates one copy of a module under its own module name, with the signature dump of
# scripts/dump_pin_signatures.lean appended, so nothing is built and no tracked file changes.
set -euo pipefail
ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$ROOT"
export PATH="$HOME/.elan/bin:$PATH" TDA_SIGNATURE_SCOPE=source
mkdir -p .agents/scratch
tmp="$(mktemp -d "$ROOT/.agents/scratch/test-pin-types.XXXXXX")"
trap 'rm -rf -- "$tmp"' EXIT

# dump_module <root> <module path> <out>: elaborate <root>/<module path> and list its signatures.
dump_module() {
  TDA_SIGNATURE_OUT="$3" "$ROOT/scripts/lean.sh" lake env lean -R "$1" "$1/$2" > "$3.log" 2>&1 \
    || { echo "FAIL [$2]: elaboration failed"; cat "$3.log"; return 1; }
}
# seeded <module path> <repair import> <declaration whose type it keeps>
seeded() {
  local path="$1" import="$2" name="$3" id out got=0 root
  id="$(basename "$path" .lean)"
  grep -qx "import $import" "$path" || { echo "FAIL [$id]: $path does not import $import"; return 1; }
  for root in base seeded; do
    mkdir -p "$tmp/$id/$root/$(dirname "$path")"
    { cat "$path"; sed '/^import TDA$/d' scripts/dump_pin_signatures.lean; } > "$tmp/$id/$root/$path"
  done
  sed "/^import $import\$/d" "$tmp/$id/base/$path" > "$tmp/$id/seeded/$path"
  dump_module "$tmp/$id/base" "$path" "$tmp/$id/base.tsv" || return 1
  dump_module "$tmp/$id/seeded" "$path" "$tmp/$id/seeded.tsv" || return 1
  bash scripts/check-pin-types.sh --compare strict "$tmp/$id/base.tsv" "$tmp/$id/base.tsv" > /dev/null \
    || { echo "FAIL [$id]: unchanged module rejected"; return 1; }
  out="$(bash scripts/check-pin-types.sh --compare strict "$tmp/$id/base.tsv" "$tmp/$id/seeded.tsv")" || got=$?
  if [ "$got" -ne 1 ] || ! grep -Eq "^PIN TYPE ERROR: [^ ]*$name: type changed\$" <<<"$out"; then
    echo "FAIL [$id]: want exit 1 naming $name, got $got: $out"; return 1
  fi
  echo "PASS [$id]: removing 'import $import' is rejected"
  sed 's/^/    /' <<<"$out"
}
fail=0
seeded TDA/Mapper/GraphPLConstructibleExamples.lean \
  Mathlib.Topology.NoetherianSpace c4_quotientIsoOfIso_eq || fail=1
seeded TDA/Persistence/FiniteRankProjectiveHomQuotientDimensionExamples.lean \
  Mathlib.Combinatorics.Quiver.ReflQuiver rationalHookMap || fail=1
if [ "$fail" -ne 0 ]; then exit 1; fi
echo "pin type self-test OK (2 seeded removals)"
