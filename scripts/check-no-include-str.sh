#!/usr/bin/env bash
# Fail if project Lean source code contains `include_str`, which reads a file at elaboration
# time and can make a module depend on non-Lean files that change detection would otherwise miss.
# Comments and string literals are ignored by the shared Lean lexer.
# The lexer does not recognise every interpolation form; this guard inherits those accepted limits
# (see Issue #1954).
# Residual limitation: other elaboration-time file reads (`IO` in `run_cmd`, `#eval`, or custom
# elaborators) are not detected.
set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$ROOT"

tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
dirs="$tmp/source-dirs"
list="$tmp/sources"
scan_list="$tmp/scan-sources"
scan_dir="$tmp/scan"

if ! python3 -I -B "$ROOT/scripts/lib/build-change-classifier.py" --source-dirs > "$dirs"; then
  echo "ERROR: cannot read project Lean source directories." >&2
  exit 1
fi
if [ ! -s "$dirs" ]; then
  echo "ERROR: project Lean source directory list is empty." >&2
  exit 1
fi
last_byte="$(tail -c 1 "$dirs" | od -An -tu1 | tr -d '[:space:]')"
if [ "$last_byte" != 0 ]; then
  echo "ERROR: project Lean source directory list is not NUL terminated." >&2
  exit 1
fi

while IFS= read -r -d '' source_dir; do
  if [ ! -d "$source_dir" ]; then
    echo "ERROR: project Lean source directory '$source_dir' is missing." >&2
    exit 1
  fi
  source_root="${source_dir%/}.lean"
  if [ ! -f "$source_root" ]; then
    echo "ERROR: project Lean root module '$source_root' is missing." >&2
    exit 1
  fi
  printf '%s\0' "$source_root" >> "$list"
  if ! find "$source_dir" \( -name .git -o -name .lake \) -prune \
      -o -type f -name '*.lean' -print0 >> "$list"; then
    echo "ERROR: cannot enumerate Lean sources under '$source_dir'." >&2
    exit 1
  fi
done < "$dirs"

if [ ! -s "$list" ]; then
  echo "OK: no project Lean sources to scan."
  exit 0
fi

mkdir -p "$scan_dir"
scan_index=0
while IFS= read -r -d '' source_file; do
  scan_file="$scan_dir/$scan_index.lean"
  if ! LC_ALL=C sed \
      -e 's/sorryAx/TDA_MASKED_SORRYAX/g' \
      -e 's/sorry/TDA_MASKED_SORRY/g' \
      -e 's/admit/TDA_MASKED_ADMIT/g' \
      -e 's/«include_str»/sorry/g' \
      -e 's/include_str/sorry/g' "$source_file" > "$scan_file"; then
    echo "ERROR: cannot prepare Lean source '$source_file' for the shared lexer." >&2
    exit 1
  fi
  printf '%s\0' "$scan_file" >> "$scan_list"
  scan_index=$((scan_index + 1))
done < "$list"

if ! violations="$(LC_ALL=C xargs -0 awk -v mode=sorry -f scripts/lean-code-scan.awk < "$scan_list")"; then
  echo "ERROR: cannot scan project Lean sources with the shared lexer." >&2
  exit 1
fi
if [ -n "$violations" ]; then
  echo "ERROR: include_str is not allowed in project Lean source code." >&2
  exit 1
fi
echo "OK: no include_str in project Lean source code."
