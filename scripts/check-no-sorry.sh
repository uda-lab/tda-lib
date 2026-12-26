#!/usr/bin/env bash
# Fail if an unmarked `sorry`, `admit`, or a direct `sorryAx` reference appears
# in *code* in Lean sources.
#
# A staging hole (`sorry`, `admit`, or a direct `sorryAx` reference) is permitted
# only when its OWN line carries a marker citing the Issue that explicitly
# authorises the work to land incomplete:
#     theorem foo : P := by sorry  -- ALLOW_SORRY: #<n> <reason>
#
# Per-line markers with an Issue number are deliberate: every incomplete proof is
# justified in place and traceable, so `sorry` cannot accumulate silently. A marked
# `sorry` still fails scripts/check-axioms.sh if it reaches a pinned theorem.
#
# Only a `sorry` token in actual code counts. Comments and string literals are
# stripped by the shared lexer scripts/lean-code-scan.awk before matching, so the
# word may appear freely in docstrings and strings; the ALLOW_SORRY marker, which
# lives in the trailing line comment, is still honoured on real code lines.
#
# FAIL-CLOSED by design: one `awk` over all files with NO error suppression under
# `set -euo pipefail`, so a scanner or portability failure aborts non-zero.
set -euo pipefail

frontier=0
stable=0
for arg in "$@"; do
  case "$arg" in
    --frontier) [ "$frontier" = 0 ] || { echo "duplicate --frontier" >&2; exit 64; }; frontier=1 ;;
    --stable) [ "$stable" = 0 ] || { echo "duplicate --stable" >&2; exit 64; }; stable=1 ;;
    *) echo "usage: scripts/check-no-sorry.sh [--stable] [--frontier]" >&2; exit 64 ;;
  esac
done
if [ "$frontier" = 1 ] && [ "$stable" = 1 ]; then
  mode=frontier_stable_sorry
elif [ "$frontier" = 1 ]; then
  mode=frontier_sorry
elif [ "$stable" = 1 ]; then
  mode=stable
else
  mode=sorry
fi

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$ROOT"

# Enumerate Lean sources fail-closed: `find` writes to a temp file and its exit
# status is checked BEFORE the list is consumed (a bare process substitution would
# swallow traversal errors and let a partial scan report OK). `.git`/`.lake` are
# pruned by basename at any depth; agent worktrees under .agents/worktrees/ (or legacy .claude/worktrees/) are
# scanned by their own CI; .agents/scratch/ is the designated (gitignored) home of
# proof experiments and is never a source.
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

# NUL-safe xargs batching keeps the scan under ARG_MAX regardless of tree size; a
# failing awk in any batch makes the substitution non-zero under `pipefail`.
# The lexer splits multibyte characters byte-wise; BSD/macOS awk aborts on the fragments in a UTF-8 locale, so run it in C.
violations="$(LC_ALL=C xargs -0 awk -v mode="$mode" -f scripts/lean-code-scan.awk < "$list")"

if [ -n "$violations" ]; then
  printf '%s\n' "$violations" >&2
  echo "ERROR ($mode): disallowed 'sorry'/'admit'/'sorryAx' found above." >&2
  if [ "$mode" = stable ] || [ "$mode" = frontier_stable_sorry ]; then
    echo "Stable releases require every staging hole to be discharged." >&2
    exit 1
  fi
  echo "Add '-- ALLOW_SORRY: #<issue> <reason>' on the same line (only for work an Issue explicitly authorises to land incomplete), or finish the proof." >&2
  exit 1
fi
echo "OK ($mode): no disallowed 'sorry'/'admit' in Lean sources."
