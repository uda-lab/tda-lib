#!/usr/bin/env bash
# Fail if a disallowed `sorry`/`admit`/`sorryAx` appears in Lean source. In the Comparator
# challenge library only, a contract target theorem may have `sorry` as its entire proof.
#
# Outside the Comparator challenge subtrees, a `sorry` is permitted only when its OWN line carries a marker citing the Issue
# that explicitly authorises the work to land incomplete:
#     theorem foo : P := by sorry  -- ALLOW_SORRY: #<n> <reason>
#
# Per-line markers with an Issue number are deliberate: every incomplete proof is
# justified in place and traceable, so `sorry` cannot accumulate silently. A marked
# `sorry` still fails scripts/check-axioms.sh if it reaches a pinned theorem.
#
# Only a token in actual code counts. Comments and string literals are
# stripped by the shared lexer scripts/lean-code-scan.awk before matching, so the
# word may appear freely in docstrings and strings; the ALLOW_SORRY marker, which
# lives in the trailing line comment, is still honoured on real code lines.
#
# FAIL-CLOSED by design: one `awk` over all files with NO error suppression under
# `set -euo pipefail`, so a scanner or portability failure aborts non-zero.
set -euo pipefail

if [ "$#" -gt 1 ] || { [ "$#" -eq 1 ] && [ "$1" != "--stable" ]; }; then
  echo "usage: scripts/check-no-sorry.sh [--stable]" >&2
  exit 64
fi
mode=sorry
if [ "${1:-}" = "--stable" ]; then mode=stable; fi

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
find . \( -name '.git' -o -name '.lake' -o -path './ComparatorChallenge' -o -path './ComparatorStatements/Challenge' -o -path './frontier/FrontierComparatorStatements/Challenge' -o -path './.agents/worktrees' -o -path './.agents/scratch' -o -path './.claude/worktrees' -o -path './.claude/scratch' \) -prune \
     -o -type f -name '*.lean' -print0 > "$list"

if [ ! -s "$list" ]; then
  # The pruned challenge subtrees may be the only Lean sources; their guards still run when
  # their inputs exist.
  if [ -e comparator.json ] || [ -e ComparatorChallenge ] \
      || [ -e comparator-statements.json ] || [ -e ComparatorStatements/Challenge ]; then
    python3 -I -B scripts/lib/check-comparator-sorry.py
  fi
  if [ -e frontier/comparator-statements.json ] || [ -e frontier/FrontierComparatorStatements/Challenge ]; then
    python3 -I -B scripts/lib/check-comparator-sorry.py --frontier-challenge "$ROOT" > /dev/null
  fi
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
  if [ "$mode" = stable ]; then
    echo "Stable releases require every staging hole to be discharged." >&2
    exit 1
  fi
  echo "Add '-- ALLOW_SORRY: #<issue> <reason>' on the same line (only for work an Issue explicitly authorises to land incomplete), or finish the proof." >&2
  exit 1
fi
python3 -I -B scripts/lib/check-comparator-sorry.py
python3 -I -B scripts/lib/check-comparator-sorry.py --frontier-challenge "$ROOT" > /dev/null
echo "OK ($mode): no disallowed 'sorry'/'admit'/'sorryAx' in Lean sources."
