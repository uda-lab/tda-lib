#!/usr/bin/env bash
# scripts/check.sh must stop before any compiling `lake build` when mathlib is not fully cached.
# The real entry point, preflight and Lake wrapper run in a fixture; the other steps are stubs
# and a fake lake answers the `--no-build` probe with $PROBE_STATUS.
set -euo pipefail
SOURCE_ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)"
test_dir=$(mktemp -d)
trap 'rm -rf -- "$test_dir"' EXIT
root="$test_dir/repo"
mkdir -p "$test_dir/bin" "$root/scripts/lib" "$root/frontier"
cp "$SOURCE_ROOT/scripts/"{check.sh,check-mathlib-cache.sh,lean.sh} "$root/scripts/"
cp "$SOURCE_ROOT/scripts/lib/"{build-lock.sh,build-resources.py,resources.sh,lake-artifact-cache.sh} "$root/scripts/lib/"
printf 'name = "root-fixture"\n' > "$root/lakefile.toml"
printf 'name = "frontier-fixture"\n' > "$root/frontier/lakefile.toml"
for stub in check-no-sorry check-no-custom-axiom check-no-include-str check-transient-artifacts \
    check-conflict-markers check-no-bare-mathlib-import check-root-aggregator check-axioms \
    check-axiom-coverage check-comparator check-comparator-closure; do
  printf '#!/usr/bin/env bash\n' > "$root/scripts/$stub.sh"
done
printf '#!/usr/bin/env bash\n' > "$root/scripts/lib/frontier-visibility.sh"
printf 'raise SystemExit(0)\n' > "$root/scripts/lib/comparator-coverage.py"
printf '#!/usr/bin/env bash\n"$(dirname "$0")/lean.sh" lake build\n' > "$root/scripts/check-incremental.sh"
git init -q "$root"
git -C "$root" symbolic-ref HEAD refs/heads/topic
cat > "$test_dir/bin/lake" <<'FAKE'
#!/usr/bin/env bash
printf '%s|%s\n' "$(basename "$PWD")" "$*" >> "$CALLS"
case "$*" in *--no-build*) exit "$PROBE_STATUS" ;; esac
FAKE
chmod +x "$test_dir/bin/lake"
export PATH="$test_dir/bin:$PATH" CALLS="$test_dir/calls" LEAN_GUARD_MIN_AVAIL_MIB=0 \
  CODEX_STOP_FILE="$test_dir/no-stop" HOME="$test_dir"
unset TDA_STABLE_RELEASE LAKE_CACHE_DIR LEAN_RESOURCE_LOCK_FDS LEAN_NUM_THREADS

expect() {  # expect <probe status> <gate status> <calls> [check.sh option]
  local got=0 out
  : > "$CALLS"
  out="$(PROBE_STATUS="$1" bash "$root/scripts/check.sh" ${4:+"$4"} 2>&1)" || got=$?
  if [ "$got" -ne "$2" ] || [ "$(cat "$CALLS")" != "$3" ]; then
    echo "FAIL [mathlib-cache ${4:-full} probe=$1]: exit $got, calls: $(cat "$CALLS")"; echo "$out"; exit 1
  fi
  if [ "$1" -ne 0 ] && [[ "$out" != *'mathlib cache is incomplete'* ]]; then
    echo "FAIL [mathlib-cache ${4:-full}]: no cache diagnosis"; echo "$out"; exit 1
  fi
}
probe='build --no-build +Mathlib'
for option in '' --stable --incremental; do
  expect 0 0 "repo|$probe"$'\n''repo|build' "$option"
  expect 3 1 "repo|$probe" "$option"
done
expect 0 0 "frontier|$probe"$'\n''frontier|build' --frontier
expect 3 1 "frontier|$probe" --frontier
echo 'mathlib cache preflight self-tests OK (8 cases)'
