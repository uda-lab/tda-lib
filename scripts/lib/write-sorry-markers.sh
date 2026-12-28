#!/usr/bin/env bash
set -euo pipefail

if [ "$#" -ne 3 ]; then
  echo "usage: write-sorry-markers.sh SOURCE_ROOT LIBRARY OUTPUT" >&2
  exit 64
fi
source_root="$1"
library="$2"
output="$3"
ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)"

[ -d "$source_root" ] || { echo "ERROR: sorry-marker source root is missing: $source_root" >&2; exit 1; }
[ -d "$source_root/$library" ] || { echo "ERROR: sorry-marker library directory is missing: $source_root/$library" >&2; exit 1; }

mkdir -p "$(dirname "$output")"
sources_file="$(mktemp)"
markers_file="$(mktemp "$(dirname "$output")/.sorry-markers.XXXXXX")"
stable_hits_file="$(mktemp)"
unmarked_hits_file="$(mktemp)"
stable_sorted_file="$(mktemp)"
unmarked_sorted_file="$(mktemp)"
hit_sources_file="$(mktemp)"
candidate_sources_file="$(mktemp)"
authorized_hits_file="$(mktemp)"
trap 'rm -f "$sources_file" "$markers_file" "$stable_hits_file" "$unmarked_hits_file" "$stable_sorted_file" "$unmarked_sorted_file" "$hit_sources_file" "$candidate_sources_file" "$authorized_hits_file"' EXIT

if [ -f "$source_root/$library.lean" ]; then
  printf '%s\0' "$source_root/$library.lean" > "$sources_file"
fi
find "$source_root/$library" -type f -name '*.lean' -print0 >> "$sources_file"

sources=()
while IFS= read -r -d '' source; do
  case "$source" in
    "$source_root/$library.lean") relative="$library.lean" ;;
    "$source_root/$library/"*) relative="${source#"$source_root"/}" ;;
    *) echo "ERROR: source escaped $library sources: $source" >&2; exit 1 ;;
  esac
  module_stem="${relative%.lean}"
  [[ "$module_stem" != *.* ]] || {
    echo "ERROR: Lean source paths containing dots before the .lean extension cannot be mapped unambiguously to module names: $source" >&2
    exit 1
  }
  sources+=("$source")
done < "$sources_file"
[ "${#sources[@]}" -gt 0 ] || { echo "ERROR: no Lean sources found for $library in $source_root" >&2; exit 1; }

# Every valid marker contains this exact text in a trailing line comment. Limit the unchanged
# lexer to files that could contain one; it still decides whether each occurrence is a code
# hit and whether the marker is in the permitted comment position.
if grep -F -l -- 'ALLOW_SORRY:' "${sources[@]}" > "$candidate_sources_file"; then
  :
else
  grep_status=$?
  if [ "$grep_status" -ne 1 ]; then
    echo "ERROR: could not enumerate ALLOW_SORRY marker candidates in $library sources" >&2
    exit 1
  fi
fi
candidate_sources=()
while IFS= read -r source; do candidate_sources+=("$source"); done < "$candidate_sources_file"

if [ "${#candidate_sources[@]}" -gt 0 ]; then
  if ! LC_ALL=C awk -v mode=stable -f "$ROOT/scripts/lean-code-scan.awk" "${candidate_sources[@]}" > "$stable_hits_file"; then
    echo "ERROR: could not scan ALLOW_SORRY markers in $library sources" >&2
    exit 1
  fi
fi
LC_ALL=C sort -u "$stable_hits_file" > "$stable_sorted_file"

# Only files with a lexical sorry/admit/sorryAx hit need the second mode. This keeps the
# common clean-library path to one tree scan without reimplementing the lexer's marker rule.
while IFS= read -r hit; do
  [ -n "$hit" ] || continue
  if [[ "$hit" =~ ^(.+\.lean):([0-9]+): ]]; then
    printf '%s\n' "${BASH_REMATCH[1]}" >> "$hit_sources_file"
  else
    echo "ERROR: malformed stable scanner output for $library: $hit" >&2
    exit 1
  fi
done < "$stable_sorted_file"
if [ -s "$hit_sources_file" ]; then
  LC_ALL=C sort -u "$hit_sources_file" > "$unmarked_sorted_file"
  hit_sources=()
  while IFS= read -r source; do hit_sources+=("$source"); done < "$unmarked_sorted_file"
  if ! LC_ALL=C awk -v mode=sorry -f "$ROOT/scripts/lean-code-scan.awk" "${hit_sources[@]}" > "$unmarked_hits_file"; then
    echo "ERROR: could not validate ALLOW_SORRY markers in $library sources" >&2
    exit 1
  fi
fi
LC_ALL=C sort -u "$unmarked_hits_file" > "$unmarked_sorted_file"
if ! LC_ALL=C comm -23 "$stable_sorted_file" "$unmarked_sorted_file" > "$authorized_hits_file"; then
  echo "ERROR: could not compare ALLOW_SORRY marker scanner output for $library" >&2
  exit 1
fi

while IFS= read -r hit; do
  [ -n "$hit" ] || continue
  if [[ "$hit" =~ ^(.+\.lean):([0-9]+): ]]; then
    source="${BASH_REMATCH[1]}"
    line="${BASH_REMATCH[2]}"
  else
    echo "ERROR: malformed stable scanner output for $library: $hit" >&2
    exit 1
  fi
  [[ "$line" =~ ^[1-9][0-9]*$ ]] || {
    echo "ERROR: malformed line number in stable scanner output for $library: $hit" >&2
    exit 1
  }
  case "$source" in
    "$source_root/$library.lean") relative="$library.lean" ;;
    "$source_root/$library/"*) relative="${source#"$source_root"/}" ;;
    *) echo "ERROR: stable scanner output escaped $library sources: $hit" >&2; exit 1 ;;
  esac
  module="${relative%.lean}"
  module="${module//\//.}"
  printf '%s\t%s\n' "$module" "$line" >> "$markers_file"
done < "$authorized_hits_file"

LC_ALL=C sort -u "$markers_file" > "$output"
