#!/usr/bin/env bash
# Fail if project Lean source code contains `include_str`, which reads a file at elaboration
# time and can make a module depend on non-Lean files that change detection would otherwise miss.
# The lexer ignores source comments and checks balanced-brace regions inside ordinary string
# literals.
# The lexer does not recognise every interpolation form; this guard inherits those accepted limits
# (see Issue #1954).
# Escaped names spelled `«include_str»` may also be rejected; this is fail-closed.
# `--frontier` scans the Frontier statement-only library instead of the project sources.
# Residual limitation: other elaboration-time file reads (`IO` in `run_cmd`, `#eval`, or custom
# elaborators) are not detected.
set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$ROOT"
inventory=--source
if [ "${1:-}" = --frontier ]; then inventory=--frontier-source; fi

tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
dirs="$tmp/source-dirs"
roots="$tmp/source-roots"
list="$tmp/sources"
scan_list="$tmp/scan-sources"
scan_dir="$tmp/scan"

read_source_records() {
  local mode="$1" label="$2" records="$3" stream last_byte expected_count count record seen_record
  stream="$tmp/$label-stream"
  if ! python3 -I -B "$ROOT/scripts/lib/build-change-classifier.py" "$mode" > "$stream"; then
    echo "ERROR: cannot read project Lean $label." >&2
    return 1
  fi
  last_byte="$(tail -c 1 "$stream" | od -An -tu1 | tr -d '[:space:]')"
  if [ "$last_byte" != 0 ]; then
    echo "ERROR: project Lean $label is not NUL terminated." >&2
    return 1
  fi
  exec 3< "$stream"
  if ! IFS= read -r -d '' expected_count <&3 || \
      [[ ! "$expected_count" =~ ^[0-9]{1,6}$ ]] || \
      [[ ! "$expected_count" =~ [1-9] ]]; then
    echo "ERROR: project Lean $label count is missing or invalid." >&2
    exec 3<&-
    return 1
  fi
  expected_count=$((10#$expected_count))
  count=0
  local -a seen_records=()
  if ! : > "$records"; then
    echo "ERROR: cannot write project Lean $label records." >&2
    exec 3<&-
    return 1
  fi
  while IFS= read -r -d '' record <&3; do
    if [ -z "$record" ]; then
      echo "ERROR: project Lean $label contains an empty record." >&2
      exec 3<&-
      return 1
    fi
    if (( count >= expected_count )); then
      echo "ERROR: project Lean $label has extra records." >&2
      exec 3<&-
      return 1
    fi
    if (( count > 0 )); then
      for seen_record in "${seen_records[@]}"; do
        if [ "$seen_record" = "$record" ]; then
          echo "ERROR: project Lean $label repeats '$record'." >&2
          exec 3<&-
          return 1
        fi
      done
    fi
    seen_records[$count]="$record"
    if ! printf '%s\0' "$record" >> "$records"; then
      echo "ERROR: cannot write project Lean $label records." >&2
      exec 3<&-
      return 1
    fi
    count=$((count + 1))
  done
  exec 3<&-
  if (( count != expected_count )); then
    echo "ERROR: project Lean $label count does not match its records." >&2
    return 1
  fi
}

if ! read_source_records "$inventory-dirs" "source directory list" "$dirs" || \
    ! read_source_records "$inventory-roots" "source root list" "$roots"; then
  exit 1
fi

while IFS= read -r -d '' source_root; do
  if [ ! -f "$source_root" ]; then
    echo "ERROR: project Lean source root '$source_root' is missing." >&2
    exit 1
  fi
  printf '%s\0' "$source_root" >> "$list"
done < "$roots"

while IFS= read -r -d '' source_dir; do
  if [ ! -d "$source_dir" ]; then
    echo "ERROR: project Lean source directory '$source_dir' is missing." >&2
    exit 1
  fi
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
      -e 's/include_str/sorryAx/g' "$source_file" > "$scan_file"; then
    echo "ERROR: cannot prepare Lean source '$source_file' for the shared lexer." >&2
    exit 1
  fi
  printf '%s\0' "$scan_file" >> "$scan_list"
  scan_index=$((scan_index + 1))
done < "$list"

if ! violations="$(LC_ALL=C xargs -0 awk -v mode=stable -f scripts/lean-code-scan.awk < "$scan_list")"; then
  echo "ERROR: cannot scan project Lean sources with the shared lexer." >&2
  exit 1
fi
if [ -n "$violations" ]; then
  echo "ERROR: include_str is not allowed in project Lean source code." >&2
  exit 1
fi
echo "OK: no include_str in project Lean source code."
