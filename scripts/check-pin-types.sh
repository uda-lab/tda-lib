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
# Mode: strict exactly when the comment-free code outside import rows has the same row normal
# form in every changed existing file: collapse blank runs, trim row ends, and drop empty rows.
# Character literal contents remain exact, and string literal contents are compared as written,
# except that a literal written `name!"…"` (the quote directly after `!`) is treated as
# interpolated and code inside its braces is normalized like other code. A blank-only change
# inside the braces of a `name!"…"` literal that does not interpolate is classified `strict`; a
# comment or blank change inside any other literal, including an interpolated one written with a
# blank after `!`, is classified `advisory`.
#   unchanged  neither TDA/, TDA.lean nor a dependency input differs from the base; no comparison
#   strict     any declaration whose type changed, or that is missing, fails the check (exit 1)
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

# non_import_code_of <file>: normalized source rows with comments and complete header import
# rows removed. Whitespace in code is normalized, while string and character contents are kept.
non_import_code_of() {
  LC_ALL=C awk -v mode=pin-body -f "$ROOT/scripts/lean-code-scan.awk" "$1" |
    LC_ALL=C awk '
      function char_literal_end(source, at,   prev, c, j) {
        prev = at > 1 ? substr(source, at - 1, 1) : ""
        if (prev ~ /[A-Za-z0-9_.!?]/ || prev == q) return at
        c = substr(source, at + 1, 1)
        if (c == "\\") {
          j = at + 3
          while (j <= length(source) && substr(source, j, 1) != q) j++
          return substr(source, j, 1) == q ? j : at
        }
        if (c == "" || c == q) return at
        j = at + 2
        if (c in seqlen) j = at + 1 + seqlen[c]
        return substr(source, j, 1) == q ? j : at
      }
      function hash_marks(count,   marks) {
        marks = ""
        while (count-- > 0) marks = marks "#"
        return marks
      }
      function raw_quote(source, at,   j, prev) {
        prev = at > 1 ? substr(source, at - 1, 1) : ""
        if (prev ~ /[A-Za-z0-9_.!?]/) return at
        j = at + 1
        while (substr(source, j, 1) == "#") j++
        return substr(source, j, 1) == "\"" ? j : at
      }
      function normalize_row(source,   i, n, c, j, close_at, prefix, pending, out,
                             literal_row, hashes, end_at) {
        n = length(source); i = 1; pending = 0; out = ""
        literal_row = (depth > 0 && literal[depth] && hole[depth] == 0)
        while (i <= n) {
          c = substr(source, i, 1)
          if (depth > 0 && hole[depth] == 0) {
            literal_row = 1
            if (raw[depth]) {
              hashes = raw_hashes[depth]
              if (c == "\"" && substr(source, i + 1, hashes) == hash_marks(hashes)) {
                out = out substr(source, i, hashes + 1)
                i += hashes + 1; depth--; continue
              }
              out = out c; i++; continue
            }
            if (c == "\\") {
              out = out substr(source, i, 2); i += 2; continue
            }
            if (c == "\"") { out = out c; depth--; i++; continue }
            if (interp[depth] && c == "{") { out = out c; hole[depth] = 1; i++; continue }
            out = out c; i++; continue
          }
          if (substr(source, i, 1) == "«") {
            close_at = index(substr(source, i + 1), "»")
            end_at = close_at ? i + close_at : n
            if (pending && out != "") out = out " "
            pending = 0; out = out substr(source, i, end_at - i + 1); i = end_at + 1
            continue
          }
          if (c == "r" && (j = raw_quote(source, i)) > i) {
            if (pending && out != "") out = out " "
            pending = 0; hashes = j - i - 1
            out = out substr(source, i, hashes + 2)
            raw[++depth] = 1; raw_hashes[depth] = hashes
            interp[depth] = 0; hole[depth] = 0; literal[depth] = 1
            i = j + 1; continue
          }
          if (c == "\"") {
            if (pending && out != "") out = out " "
            pending = 0; prefix = substr(source, 1, i - 1)
            out = out c; depth++; raw[depth] = 0; raw_hashes[depth] = 0
            interp[depth] = prefix ~ /[A-Za-z0-9_]!$/
            hole[depth] = 0; literal[depth] = 1; i++; continue
          }
          if (c == q && (j = char_literal_end(source, i)) > i) {
            if (pending && out != "") out = out " "
            pending = 0; out = out substr(source, i, j - i + 1); i = j + 1; continue
          }
          if (depth > 0 && hole[depth] > 0) {
            if (c == "{") hole[depth]++
            else if (c == "}") {
              hole[depth]--
              if (pending && out != "") out = out " "
              pending = 0; out = out c; i++
              continue
            }
          }
          if (c ~ /[[:space:]]/) { pending = 1; i++; continue }
          if (pending && out != "") out = out " "
          pending = 0; out = out c; i++
        }
        keep_row = out != "" || literal_row || (depth > 0 && literal[depth] && hole[depth] == 0)
        return out
      }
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
      BEGIN {
        header = 1; q = sprintf("%c", 39)
        for (b = 192; b < 224; b++) seqlen[sprintf("%c", b)] = 2
        for (b = 224; b < 240; b++) seqlen[sprintf("%c", b)] = 3
        for (b = 240; b < 248; b++) seqlen[sprintf("%c", b)] = 4
      }
      {
        row = normalize_row($0)
        if (!keep_row) next
        if (header && /^[[:space:]]*(module|prelude)([[:space:]]|$)/) { print row; next }
        if (header && is_import_row(row)) next
        header = 0; print row
      }'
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
