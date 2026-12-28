#!/usr/bin/env bash
# Fail if project Lean source code contains `include_str`, which reads a file at elaboration
# time and can make a module depend on non-Lean files that change detection would otherwise miss.
# Comments and string literals are ignored by the shared Lean lexer.
# Residual limitation: other elaboration-time file reads (`IO` in `run_cmd`, `#eval`, or custom
# elaborators) are not detected.
set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$ROOT"

tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
dirs="$tmp/source-dirs"
list="$tmp/sources"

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

violations="$(LC_ALL=C xargs -0 awk -v mode=include-str -f scripts/lean-code-scan.awk < "$list")"
if [ -n "$violations" ]; then
  printf '%s\n' "$violations" >&2
  echo "ERROR: include_str is not allowed in project Lean source code." >&2
  exit 1
fi
echo "OK: no include_str in project Lean source code."
