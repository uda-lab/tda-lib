#!/usr/bin/env bash
# Compares elaborated declaration types with the integration merge base (#1791). An edit to
# `import` lines can change which instance a statement elaborates to while its source and its
# printed form stay the same; the build, the axiom audit and the coverage check do not notice.
#
#   scripts/check-pin-types.sh [<base-ref>]   compare this built checkout with <base-ref>
#                                             (default: merge base with origin/develop or main)
#   scripts/check-pin-types.sh --mode [<base-ref>]        print strict, advisory or unchanged
#   scripts/check-pin-types.sh --compare strict|advisory BASE.tsv HEAD.tsv   compare two dumps
#
# Compared, by name, on the structural hash of the type: every pinned declaration and every
# declaration written in a TDA source file, private ones included (`rationalHookMap` of #1789 is
# private, so the pins alone would miss it). New declarations are not reported.
#
# Mode:
#   unchanged  neither TDA/, TDA.lean nor a dependency input differs from the base; no comparison
#   strict     only `import` lines and comments of existing TDA files differ: any declaration
#              whose type changed, or that is missing, fails the check (exit 1)
#   advisory   anything else, including a changed toolchain, manifest or lakefile: differences
#              are listed and the exit status is 0
#
# Cost: this runs on request, not in scripts/check.sh or CI. The base is built in a temporary
# worktree, so its modules come from the shared Lake artifact cache where a previous build stored
# them and are compiled otherwise. See docs/orchestration.md for measured times.
# TDA_SIG_BASE_DUMP=<file> reuses an existing dump of the base.
set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$ROOT"
export PATH="$HOME/.elan/bin:$PATH"
. "$ROOT/scripts/lib/pin-signatures.sh"
usage() { sed -n 's/^#   \(scripts\/check-pin-types.sh.*\)/usage: \1/p' "$0" >&2; exit 64; }

# compare_types <strict|advisory> <base.tsv> <head.tsv>
compare_types() {
  LC_ALL=C awk -F'\t' -v mode="$1" '
    # Prints the constants of list a that list b does not have.
    function only(a, b,   i, n, words, other, out) {
      n = split(b, words, " "); for (i = 1; i <= n; i++) other[words[i]] = 1
      n = split(a, words, " ")
      for (i = 1; i <= n; i++) if (!(words[i] in other)) out = out " " words[i]
      return out == "" ? " (none)" : out
    }
    FNR == 1 { file++ }
    NF < 2 { next }                                  # not a dump line
    file == 1 { hash[$1] = $2; type[$1] = $3; base++; next }
    { head++; seen[$1] = 1 }
    ($1 in hash) && hash[$1] != $2 {
      differ++
      label = $2 == "-" ? "no longer resolves" : "type changed"
      printf "PIN TYPE %s: %s: %s\n", (mode == "strict" ? "ERROR" : "CHANGE"), $1, label
      if (type[$1] == $3) print "  same constants, combined differently"
      else printf "  only in the base type:%s\n  only in the new type:%s\n", only(type[$1], $3), only($3, type[$1])
    }
    END {
      if (!base || !head) { print "ERROR: empty signature dump."; exit 2 }
      for (n in hash) if (!(n in seen)) {
        differ++
        printf "PIN TYPE %s: %s: missing (removed or renamed)\n", (mode == "strict" ? "ERROR" : "CHANGE"), n
      }
      printf "PIN TYPES (%s): %d of %d base declaration(s) differ.\n", mode, differ, base
      exit (mode == "strict" && differ) ? 1 : 0
    }' "$2" "$3"
}

# non_import_code_of <file>: exact source rows with comments and complete header import rows
# removed. Whitespace and string contents are retained so any non-import edit selects advisory.
non_import_code_of() {
  LC_ALL=C awk -v mode=pin-body -f "$ROOT/scripts/lean-code-scan.awk" "$1" |
    LC_ALL=C awk '
      function is_import_row(source,   rest, i, n, start, close_at, open_size, close_size) {
        rest = source
        open_size = length("«"); close_size = length("»")
        sub(/^[[:space:]]*/, "", rest)
        if (rest ~ /^(public|private)[[:space:]]+/) sub(/^(public|private)[[:space:]]+/, "", rest)
        if (rest ~ /^meta[[:space:]]+/) sub(/^meta[[:space:]]+/, "", rest)
        if (!sub(/^import[[:space:]]+/, "", rest)) return 0
        if (rest ~ /^all[[:space:]]+/) sub(/^all[[:space:]]+/, "", rest)
        n = length(rest); i = 1
        while (i <= n && substr(rest, i, 1) ~ /[[:space:]]/) i++
        if (i > n) return 0
        while (i <= n) {
          if (substr(rest, i, open_size) == "«") {
            close_at = index(substr(rest, i + open_size), "»")
            if (!close_at) return 0
            i += open_size + close_at + close_size - 1
          } else {
            start = i
            while (i <= n && substr(rest, i, 1) !~ /[[:space:].]/) i++
            if (i == start) return 0
          }
          while (i <= n && substr(rest, i, 1) ~ /[[:space:]]/) i++
          if (i > n) return 1
          if (substr(rest, i, 1) != ".") return 0
          i++
        }
        return 0
      }
      BEGIN { header = 1 }
      header && /^[[:space:]]*$/ { print; next }
      header && /^[[:space:]]*(module|prelude)([[:space:]]|$)/ { print; next }
      header && is_import_row($0) { next }
      { header = 0; print }'
}

# change_mode <base commit>: compares the base with the working tree, uncommitted edits included.
change_mode() (
  # The caller captures stdout in a command substitution, which clears errexit.
  set -e
  local base="$1" tmp status path mode=unchanged
  git diff --quiet "$base" -- lean-toolchain lake-manifest.json lakefile.toml lakefile.lean \
    || { echo advisory; return; }
  if [ -n "$(git ls-files --others --exclude-standard -- TDA TDA.lean)" ]; then echo advisory; return; fi
  tmp="$(mktemp -d)"
  trap 'rm -rf -- "$tmp"' EXIT
  git diff --no-renames --no-ext-diff --name-status -z "$base" -- TDA TDA.lean > "$tmp/changes"
  while IFS= read -r -d '' status && IFS= read -r -d '' path; do
    mode=strict
    if [ "$status" != M ] || [ "${path%.lean}" = "$path" ]; then mode=advisory; break; fi
    git show "$base:$path" > "$tmp/base.lean"
    non_import_code_of "$tmp/base.lean" > "$tmp/base.non-import.code"
    non_import_code_of "$path" > "$tmp/head.non-import.code"
    cmp -s "$tmp/base.non-import.code" "$tmp/head.non-import.code" || { mode=advisory; break; }
  done < "$tmp/changes"
  echo "$mode"
)

if [ "${1:-}" = --compare ]; then
  [ "$#" -eq 4 ] || usage
  case "$2" in strict|advisory) ;; *) usage ;; esac
  compare_types "$2" "$3" "$4"
  exit
fi
mode_only=0
if [ "${1:-}" = --mode ]; then mode_only=1; shift; fi
[ "$#" -le 1 ] || usage
case "${1:-}" in -*) usage ;; esac

if [ -n "${1:-}" ]; then
  base="$(git rev-parse --verify --quiet "$1^{commit}")" || { echo "ERROR: unknown ref $1." >&2; exit 64; }
else
  integration=origin/develop
  git rev-parse --verify --quiet "$integration" >/dev/null || integration=origin/main
  base="$(git merge-base HEAD "$integration")" || { echo "ERROR: no merge base with $integration; pass a ref." >&2; exit 64; }
fi
mode="$(change_mode "$base")"
if [ "$mode_only" = 1 ]; then echo "$mode"; exit 0; fi
echo "==> comparison with $base: $mode"
if [ "$mode" = unchanged ]; then echo "PIN TYPES OK — nothing to compare."; exit 0; fi

export TDA_SIGNATURE_SCOPE=source
mkdir -p "$ROOT/.agents/scratch"
tmp="$(mktemp -d "$ROOT/.agents/scratch/pin-types.XXXXXX")"
wt=""
cleanup() {
  if [ -n "$wt" ]; then git worktree remove --force "$wt" >/dev/null 2>&1 || true; fi
  rm -rf -- "$tmp"
}
trap cleanup EXIT
echo "==> build and dump of the current checkout"
"$ROOT/scripts/lean.sh" lake build
signatures_of_checkout "$tmp/head.tsv"
if [ -n "${TDA_SIG_BASE_DUMP:-}" ]; then
  cp "$TDA_SIG_BASE_DUMP" "$tmp/base.tsv"
else
  echo "==> build and dump of the base (temporary worktree)"
  wt="$tmp/base"
  signatures_of_commit "$base" "$wt" "$tmp/base.tsv"
fi
compare_types "$mode" "$tmp/base.tsv" "$tmp/head.tsv"
