#!/usr/bin/env bash
# Fail on undeclared trust-extending declarations in Lean sources:
#     axiom   constant   opaque   unsafe
#
# These widen the trusted base or hide content behind an irreducible term. They
# are permitted only when the declaration line carries a marker citing the Issue
# in which the owner authorised them:
#     axiom foo : ...  -- ALLOW_AXIOM: #<n> <reason>
# Even then, scripts/check-axioms.sh rejects any pinned theorem whose closure
# contains a project axiom; the marker only silences this textual guard.
#
# Matching checks trust-extending keywords at declaration starts, including after a
# same-line command separator or `in` command, including the `public` modifier, after the
# shared lexer removes comments and string literals. Qualified uses such as
# `PreconnectedSpace.constant` do not trip it.
#
# FAIL-CLOSED: one `awk` over all files with no error suppression under
# `set -euo pipefail`; a scanner failure aborts non-zero.
set -euo pipefail

frontier=0
stable=0
for arg in "$@"; do
  case "$arg" in
    --frontier) [ "$frontier" = 0 ] || { echo "duplicate --frontier" >&2; exit 64; }; frontier=1 ;;
    --stable) [ "$stable" = 0 ] || { echo "duplicate --stable" >&2; exit 64; }; stable=1 ;;
    *) echo "usage: scripts/check-no-custom-axiom.sh [--stable] [--frontier]" >&2; exit 64 ;;
  esac
done
if [ "$frontier" = 1 ] && [ "$stable" = 1 ]; then
  mode=frontier_stable_axiom
elif [ "$frontier" = 1 ]; then
  mode=frontier_axiom
elif [ "$stable" = 1 ]; then
  mode=stable_axiom
else
  mode=axiom
fi

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$ROOT"

list="$(mktemp)"
trap 'rm -f "$list"' EXIT
source_root=.
if [ "$frontier" = 1 ]; then source_root=frontier; fi
find "$source_root" \( -name '.git' -o -name '.lake' -o -path './.agents/worktrees' -o -path './.agents/scratch' -o -path './.claude/worktrees' -o -path './.claude/scratch' \) -prune \
     -o \( -name '*.lean' \( -type f -o -type l \) \) -print0 > "$list"

if [ ! -s "$list" ]; then
  echo "OK: no Lean sources to scan."
  exit 0
fi

# The lexer splits multibyte characters byte-wise; BSD/macOS awk aborts on the fragments in a UTF-8 locale, so run it in C.
violations="$(LC_ALL=C xargs -0 awk -v mode="$mode" -f scripts/lean-code-scan.awk < "$list")"

if [ -n "$violations" ]; then
  printf '%s\n' "$violations"
  echo "ERROR: undeclared axiom/constant/opaque/unsafe found above." >&2
  echo "Add '-- ALLOW_AXIOM: #<issue> <reason>' on the same line; this needs an owner-authorised Issue, and scripts/check-axioms.sh still rejects it if it reaches a pinned theorem." >&2
  exit 1
fi
echo "OK: no undeclared axiom/constant/opaque/unsafe in Lean sources."
