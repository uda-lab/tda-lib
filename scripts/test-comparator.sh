#!/usr/bin/env bash
# Stub regression tests for the Comparator wrapper's fail-closed behavior and exit handling.
# These tests do not exercise Comparator's Lean statement/axiom semantics (see
# scripts/test-comparator-semantics.sh for that, against the real sandboxed `lake comparator`).
set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$ROOT"
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT

repo="$tmp/repo"
mkdir -p "$repo/scripts/lib" "$repo/scripts/print_axioms" "$repo/TDA/Probability" \
  "$repo/ComparatorChallenge" "$repo/ComparatorStatements/Challenge" \
  "$repo/ComparatorStatements/Solution" "$tmp/home/.elan/bin"
cp scripts/check-comparator.sh scripts/lean.sh "$repo/scripts/"
cp scripts/lib/build-lock.sh scripts/lib/build-resources.py scripts/lib/resources.sh \
  scripts/lib/lake-artifact-cache.sh scripts/lib/write-sorry-markers.sh \
  scripts/lib/all-declarations-sorry-audit.lean scripts/lib/check-comparator-sorry.py \
  scripts/lib/frontier-visibility.sh "$repo/scripts/lib/"
cp scripts/lean-code-scan.awk "$repo/scripts/"
cp comparator.json lake-manifest.json lakefile.toml lean-toolchain "$repo/"
python3 -I -B - "$repo" <<'PY'
import json
import sys
from pathlib import Path

repo = Path(sys.argv[1])
names = json.loads((repo / "comparator.json").read_text())["theorem_names"]
pins = [*names, "TDA.placeholder_add_zero"]
(repo / "scripts/print_axioms/ComparatorFixture.lean").write_text(
    "".join(f"#print axioms {name}\n" for name in pins)
)
PY
printf '%s\n' '{"challenge_module":"ComparatorStatements.Challenge",' \
  '"solution_module":"ComparatorStatements.Solution",' \
  '"theorem_names":["ComparatorStatement.TDA.placeholder_add_zero"],' \
  '"definition_names":[],"permitted_axioms":["propext","Classical.choice","Quot.sound"]}' \
  > "$repo/comparator-statements.json"
cp TDA.lean "$repo/"
cat > "$repo/TDA.lean" <<'LEAN'
import TDA.Library
LEAN
cat > "$repo/TDA/Library.lean" <<'LEAN'
import TDA.Probability.SamplingCoverage
LEAN
cat > "$repo/TDA/Probability/SamplingCoverage.lean" <<'LEAN'
namespace TDA.Probability

theorem measure_missedCover_le_card_mul : True := by trivial

end TDA.Probability
LEAN
cat > "$repo/ComparatorChallenge.lean" <<'LEAN'
import ComparatorChallenge.Reference
LEAN
write_challenge_reference() {
  python3 -I -B - "$1" "$repo/ComparatorChallenge/Reference.lean" <<'PY'
import json
import sys
from pathlib import Path

config = json.loads(Path(sys.argv[1]).read_text(encoding="utf-8"))
lines = []
for name in config["theorem_names"]:
    *namespace, theorem = name.split(".")
    scope = ".".join(namespace)
    lines.extend((f"namespace {scope}", f"theorem {theorem} : True := by sorry",
                  f"end {scope}", ""))
Path(sys.argv[2]).write_text("\n".join(lines), encoding="utf-8")
PY
}
write_challenge_reference "$repo/comparator.json"
printf 'import ComparatorStatements.Challenge.Reference\n' > "$repo/ComparatorStatements/Challenge.lean"
printf 'import ComparatorStatements.Solution.Reference\n' > "$repo/ComparatorStatements/Solution.lean"
cat > "$repo/ComparatorStatements/Challenge/Reference.lean" <<'LEAN'
import TDA

namespace ComparatorStatement.TDA

theorem placeholder_add_zero : 0 + 0 = 0 := by sorry

end ComparatorStatement.TDA
LEAN
cat > "$repo/ComparatorStatements/Solution/Reference.lean" <<'LEAN'
import TDA

namespace ComparatorStatement.TDA

theorem placeholder_add_zero : 0 + 0 = 0 := by exact Nat.add_zero 0

end ComparatorStatement.TDA
LEAN
printf '\n#print axioms TDA.placeholder_add_zero\n' >> \
  "$repo/scripts/print_axioms/Probability.lean"

# The Frontier package: one production theorem, its pin, and its statement-only contract.
mkdir -p "$repo/frontier/scripts/print_axioms" "$repo/frontier/TDAFrontier" \
  "$repo/frontier/FrontierComparatorStatements/Challenge" \
  "$repo/frontier/FrontierComparatorStatements/Solution"
cp frontier/lakefile.toml frontier/lake-manifest.json frontier/lean-toolchain "$repo/frontier/"
printf 'import TDAFrontier.Basic\n' > "$repo/frontier/TDAFrontier.lean"
cat > "$repo/frontier/TDAFrontier/Basic.lean" <<'LEAN'
import TDA.Probability.SamplingCoverage

namespace TDA.Frontier

theorem frontier_true : True := by trivial

end TDA.Frontier
LEAN
printf '#print axioms TDA.Frontier.frontier_true\n' \
  > "$repo/frontier/scripts/print_axioms/Basic.lean"
printf '%s\n' '{"challenge_module":"FrontierComparatorStatements.Challenge",' \
  '"solution_module":"FrontierComparatorStatements.Solution",' \
  '"theorem_names":["ComparatorStatement.TDA.Frontier.frontier_true"],' \
  '"definition_names":[],"permitted_axioms":["propext","Classical.choice","Quot.sound"]}' \
  > "$repo/frontier/comparator-statements.json"
printf 'import FrontierComparatorStatements.Challenge.Basic\n' \
  > "$repo/frontier/FrontierComparatorStatements/Challenge.lean"
printf 'import FrontierComparatorStatements.Solution.Basic\n' \
  > "$repo/frontier/FrontierComparatorStatements/Solution.lean"
cat > "$repo/frontier/FrontierComparatorStatements/Challenge/Basic.lean" <<'LEAN'
import TDAFrontier.Basic

namespace ComparatorStatement.TDA.Frontier

theorem frontier_true : True := by sorry

end ComparatorStatement.TDA.Frontier
LEAN
cat > "$repo/frontier/FrontierComparatorStatements/Solution/Basic.lean" <<'LEAN'
import TDAFrontier.Basic

namespace ComparatorStatement.TDA.Frontier

theorem frontier_true : True := by exact _root_.TDA.Frontier.frontier_true

end ComparatorStatement.TDA.Frontier
LEAN

make_bin() {
  local dir="$1" have_lake="$2" have_bwrap="$3" tool source
  mkdir -p "$dir"
  for tool in jq awk find xargs sed dirname readlink flock python3 mktemp cat rm grep perl bash sort comm mkdir tr wc date; do
    source="$(command -v "$tool" 2>/dev/null || true)"
    [ -n "$source" ] || { echo "ERROR: test prerequisite '$tool' is unavailable." >&2; exit 1; }
    ln -s "$source" "$dir/$tool"
  done
  if [ "$have_bwrap" = yes ]; then
    # Logs its arguments when asked, fails when they contain COMPARATOR_TEST_BWRAP_FAIL_ON, and
    # runs the command after `--` in place.
    cat > "$dir/bwrap" <<'EOF'
#!/bin/bash
[ -z "${COMPARATOR_TEST_BWRAP_LOG:-}" ] || printf '%s\n' "$*" >> "$COMPARATOR_TEST_BWRAP_LOG"
[ -z "${COMPARATOR_TEST_EVENT_LOG:-}" ] || printf 'bwrap %s\n' "$*" >> "$COMPARATOR_TEST_EVENT_LOG"
if [ -n "${COMPARATOR_TEST_BWRAP_FAIL_ON:-}" ]; then
  case "$*" in *"$COMPARATOR_TEST_BWRAP_FAIL_ON"*) echo 'stub sandbox: path hidden' >&2; exit 1 ;; esac
fi
while [ "$#" -gt 0 ]; do
  if [ "$1" = -- ]; then shift; exec "$@"; fi
  shift
done
exit 0
EOF
    chmod +x "$dir/bwrap"
  fi
  if [ "$have_lake" = yes ]; then
    cat > "$dir/lake" <<'EOF'
#!/bin/bash
[ -z "${COMPARATOR_TEST_EVENT_LOG:-}" ] || printf 'lake %s\n' "$*" >> "$COMPARATOR_TEST_EVENT_LOG"
case "${1:-}" in
  comparator)
    call_number=1
    if [ -f "${COMPARATOR_TEST_LOG:?}" ]; then
      call_number=$(( $(grep -Fxc 'comparator' "$COMPARATOR_TEST_LOG" || true) + 1 ))
    fi
    printf '%s\n' "$@" "cwd=$PWD" >> "${COMPARATOR_TEST_LOG:?}"
    case "$call_number" in
      1) message="${COMPARATOR_TEST_MESSAGE_1:-${COMPARATOR_TEST_MESSAGE:-stub Comparator result}}"
         status="${COMPARATOR_TEST_STATUS_1:-${COMPARATOR_TEST_STATUS:-0}}" ;;
      *) message="${COMPARATOR_TEST_MESSAGE_2:-${COMPARATOR_TEST_MESSAGE:-stub Comparator result}}"
         status="${COMPARATOR_TEST_STATUS_2:-${COMPARATOR_TEST_STATUS:-0}}" ;;
    esac
    printf '%s\n' "$message" >&2
    exit "$status"
    ;;
  build|env)
    if [ -n "${COMPARATOR_TEST_BUILD_LOG:-}" ]; then
      {
        printf '%s ' "$@"
        printf 'cwd=%s' "$PWD"
        if [ "$1" = env ]; then
          printf ' library=%s targets=%s modules=%s markers=%s' "${TDA_SORRY_AUDIT_LIBRARY:-}" \
            "$(tr '\n' , < "${TDA_SORRY_AUDIT_COMPARATOR_TARGETS_FILE:-/dev/null}")" \
            "$(tr '\n' , < "${TDA_SORRY_AUDIT_EXPECTED_MODULES_FILE:-/dev/null}")" \
            "$(wc -c < "${TDA_SORRY_AUDIT_MARKERS_FILE:-/dev/null}" | tr -d ' ')"
        fi
        echo
      } >> "$COMPARATOR_TEST_BUILD_LOG"
    fi
    exit 0 ;;
  *) echo "unexpected lake subcommand: ${1:-<empty>}" >&2; exit 64 ;;
esac
EOF
    chmod +x "$dir/lake"
  fi
}

all_bin="$tmp/bin-all"
no_bwrap_bin="$tmp/bin-no-bwrap"
no_lake_bin="$tmp/bin-no-lake"
no_jq_bin="$tmp/bin-no-jq"
no_awk_bin="$tmp/bin-no-awk"
no_find_bin="$tmp/bin-no-find"
no_xargs_bin="$tmp/bin-no-xargs"
no_python_bin="$tmp/bin-no-python"
make_bin "$all_bin" yes yes
make_bin "$no_bwrap_bin" yes no
make_bin "$no_lake_bin" no yes
make_bin "$no_jq_bin" yes yes
make_bin "$no_awk_bin" yes yes
make_bin "$no_find_bin" yes yes
make_bin "$no_xargs_bin" yes yes
make_bin "$no_python_bin" yes yes
rm "$no_jq_bin/jq"
rm "$no_awk_bin/awk"
rm "$no_find_bin/find"
rm "$no_xargs_bin/xargs"
rm "$no_python_bin/python3"

failures=0
cases=0
run_case() {
  local name="$1" want_status="$2" want_text="$3" want_call="$4" path="$5"
  local lake_status="${6:-0}" lake_message="${7:-stub Comparator result}" override="${8:-}"
  local argument="${9:-}"
  local first_status="${10:-}" second_status="${11:-}"
  local second_message="${12:-}"
  local output status
  local log="$tmp/lake-args"
  local args=()
  [ -n "$argument" ] && args=("$argument")
  rm -f "$log"
  if [ -n "$override" ]; then
    set +e
    output="$(env HOME="$tmp/home" PATH="$path" \
      COMPARATOR_TEST_LOG="$log" COMPARATOR_TEST_STATUS="$lake_status" \
      COMPARATOR_TEST_MESSAGE="$lake_message" COMPARATOR_TEST_STATUS_1="$first_status" \
      COMPARATOR_TEST_STATUS_2="$second_status" \
      COMPARATOR_TEST_MESSAGE_2="$second_message" COMPARATOR_BWRAP="$override" \
      /bin/bash "$repo/scripts/check-comparator.sh" "${args[@]}" 2>&1)"
    status=$?
    set -e
  else
    set +e
    output="$(env -u COMPARATOR_BWRAP HOME="$tmp/home" PATH="$path" \
      COMPARATOR_TEST_LOG="$log" COMPARATOR_TEST_STATUS="$lake_status" \
      COMPARATOR_TEST_MESSAGE="$lake_message" COMPARATOR_TEST_STATUS_1="$first_status" \
      COMPARATOR_TEST_STATUS_2="$second_status" \
      COMPARATOR_TEST_MESSAGE_2="$second_message" \
      /bin/bash "$repo/scripts/check-comparator.sh" "${args[@]}" 2>&1)"
    status=$?
    set -e
  fi
  cases=$((cases + 1))
  if [ "$status" -ne "$want_status" ] || [[ "$output" != *"$want_text"* ]]; then
    printf 'FAIL [%s]: expected exit %s and text %q; got exit %s: %s\n' \
      "$name" "$want_status" "$want_text" "$status" "$output" >&2
    failures=$((failures + 1))
  fi
  if [ "$want_call" = yes ]; then
    expected_comparator_calls=1
    [ "$lake_status" -ne 0 ] || expected_comparator_calls=2
    if [ ! -s "$log" ] || [ "$(grep -Fxc 'comparator' "$log")" -ne "$expected_comparator_calls" ] \
      || [ "$(grep -Fxc -- '--config' "$log")" -ne "$expected_comparator_calls" ] \
      || [ "$(grep -Fxc "$repo/comparator.json" "$log")" -ne 1 ] \
      || { [ "$expected_comparator_calls" -eq 2 ] && \
           [ "$(grep -Fxc "$repo/comparator-statements.json" "$log")" -ne 1 ]; } \
      || grep -Fq -- '--inadvisably-no-sandbox' "$log"; then
      printf 'FAIL [%s]: expected both sandboxed lake comparator --config invocations; args: ' "$name" >&2
      cat "$log" >&2 2>/dev/null || true
      failures=$((failures + 1))
    fi
  elif [ -e "$log" ]; then
    printf 'FAIL [%s]: lake was invoked before the prerequisite/config check failed.\n' "$name" >&2
    failures=$((failures + 1))
  fi
}

run_case accepted 0 'stub Comparator result' yes "$all_bin" 0
run_case second_contract_rejected 1 'stub second contract rejection' yes "$all_bin" 0 \
  'stub Comparator result' '' '' 0 1 'stub second contract rejection'
run_case rejected 1 'stub Comparator rejection' yes "$all_bin" 1 'stub Comparator rejection'
run_case cannot_start 2 'stub Comparator cannot start' yes "$all_bin" 2 'stub Comparator cannot start'
run_case unexpected_status 2 'unexpected exit status 23' yes "$all_bin" 23 'stub unexpected status'
run_case missing_bwrap 2 'bubblewrap (bwrap) is unavailable' no "$no_bwrap_bin"
run_case missing_lake 2 'lake is unavailable' no "$no_lake_bin"
run_case missing_jq 2 'jq is required' no "$no_jq_bin"
run_case missing_awk 2 'awk is required' no "$no_awk_bin"
run_case missing_find 2 'find is required' no "$no_find_bin"
run_case missing_xargs 2 'xargs is required' no "$no_xargs_bin"
run_case missing_python 2 'python3 (with the standard tomllib module) is required' no "$no_python_bin"
cp "$all_bin/bwrap" "$tmp/bwrap.success"
cat > "$all_bin/bwrap" <<'EOF'
#!/bin/bash
echo 'user namespace is unavailable' >&2
exit 1
EOF
chmod +x "$all_bin/bwrap"
run_case unsupported_bwrap_namespace 2 'bubblewrap sandbox startup probe failed' no "$all_bin"
cp "$tmp/bwrap.success" "$all_bin/bwrap"
run_case wrong_bwrap_override 2 'refusing a sandbox override' no "$all_bin" 0 'must not run' "$tmp/other-bwrap"
run_case sandbox_bypass_argument_rejected 2 'refusing sandbox bypass' no "$all_bin" 0 'must not run' '' '--inadvisably-no-sandbox'
run_case stale_export_argument_rejected 2 'externally supplied exports' no "$all_bin" 0 'must not run' '' '--solution-from-export'
run_case challenge_export_argument_rejected 2 'externally supplied exports' no "$all_bin" 0 'must not run' '' '--challenge-from-export'

cp "$repo/TDA.lean" "$tmp/TDA.lean.saved"
printf '\nimport ComparatorChallenge.Reference\n' >> "$repo/TDA.lean"
run_case production_root_import_rejected 2 'must not import ComparatorChallenge' no "$all_bin"
cp "$tmp/TDA.lean.saved" "$repo/TDA.lean"
printf '\npublic import ComparatorChallenge.Reference\n' >> "$repo/TDA.lean"
run_case production_root_public_import_rejected 2 'must not import ComparatorChallenge' no "$all_bin"
cp "$tmp/TDA.lean.saved" "$repo/TDA.lean"
printf '\nmodule\npublic import ComparatorChallenge.Reference\n' >> "$repo/TDA.lean"
run_case production_module_header_public_import_rejected 2 'must not import ComparatorChallenge' no "$all_bin"
cp "$tmp/TDA.lean.saved" "$repo/TDA.lean"
printf '\npublic meta import all ComparatorChallenge.Reference\n' >> "$repo/TDA.lean"
run_case production_root_full_import_modifiers_rejected 2 'must not import ComparatorChallenge' no "$all_bin"
cp "$tmp/TDA.lean.saved" "$repo/TDA.lean"
cp "$repo/TDA/Probability/SamplingCoverage.lean" "$tmp/SamplingCoverage.lean.saved"
printf '\nimport ComparatorChallenge.Reference\n' >> "$repo/TDA/Probability/SamplingCoverage.lean"
run_case production_module_import_rejected 2 'must not import ComparatorChallenge' no "$all_bin"
cp "$tmp/SamplingCoverage.lean.saved" "$repo/TDA/Probability/SamplingCoverage.lean"
printf '\npublic import ComparatorChallenge.Reference\n' >> "$repo/TDA/Probability/SamplingCoverage.lean"
run_case production_module_public_import_rejected 2 'must not import ComparatorChallenge' no "$all_bin"
cp "$tmp/SamplingCoverage.lean.saved" "$repo/TDA/Probability/SamplingCoverage.lean"
printf '\nimport all ComparatorChallenge.Reference\n' >> "$repo/TDA/Probability/SamplingCoverage.lean"
run_case production_module_import_all_rejected 2 'must not import ComparatorChallenge' no "$all_bin"
cp "$tmp/SamplingCoverage.lean.saved" "$repo/TDA/Probability/SamplingCoverage.lean"

cp "$repo/ComparatorChallenge/Reference.lean" "$tmp/Reference.lean.saved"
printf '\nimport TDA.Probability.SamplingCoverage\n' >> "$repo/ComparatorChallenge/Reference.lean"
run_case challenge_reference_production_import_rejected 2 'ComparatorChallenge modules must not import TDA' no "$all_bin"
cp "$tmp/Reference.lean.saved" "$repo/ComparatorChallenge/Reference.lean"
printf '\npublic meta import all TDA.Probability.SamplingCoverage\n' >> "$repo/ComparatorChallenge/Reference.lean"
run_case challenge_reference_full_production_import_rejected 2 'ComparatorChallenge modules must not import TDA' no "$all_bin"
cp "$tmp/Reference.lean.saved" "$repo/ComparatorChallenge/Reference.lean"
cp "$repo/TDA.lean" "$tmp/TDA.lean.saved"
printf '\nimport ComparatorStatements.Challenge\n' >> "$repo/TDA.lean"
run_case production_root_statement_import_rejected 2 'must not import ComparatorStatements' no "$all_bin"
cp "$tmp/TDA.lean.saved" "$repo/TDA.lean"
cp "$repo/ComparatorStatements/Challenge/Reference.lean" "$tmp/StatementChallenge.lean.saved"
printf '\nimport ComparatorStatements.Solution.Reference\n' >> \
  "$repo/ComparatorStatements/Challenge/Reference.lean"
run_case statement_challenge_solution_import_rejected 2 \
  'ComparatorStatements subtrees must not import each other' no "$all_bin"
cp "$tmp/StatementChallenge.lean.saved" "$repo/ComparatorStatements/Challenge/Reference.lean"
cp "$repo/ComparatorStatements/Solution/Reference.lean" "$tmp/StatementSolution.lean.saved"
printf '\nimport ComparatorStatements.Challenge.Reference\n' >> \
  "$repo/ComparatorStatements/Solution/Reference.lean"
run_case statement_solution_challenge_import_rejected 2 \
  'ComparatorStatements subtrees must not import each other' no "$all_bin"
cp "$tmp/StatementSolution.lean.saved" "$repo/ComparatorStatements/Solution/Reference.lean"
cp "$repo/ComparatorChallenge.lean" "$tmp/ComparatorChallenge.lean.saved"
printf '\nimport TDA\n' >> "$repo/ComparatorChallenge.lean"
run_case challenge_root_production_import_rejected 2 'ComparatorChallenge modules must not import TDA' no "$all_bin"
cp "$tmp/ComparatorChallenge.lean.saved" "$repo/ComparatorChallenge.lean"

printf 'public meta import all ComparatorChallenge.Reference\n' > "$repo/Auxiliary.lean"
run_case auxiliary_module_challenge_import_rejected 2 'project production and auxiliary modules must not import ComparatorChallenge' no "$all_bin"
rm "$repo/Auxiliary.lean"

cp "$repo/ComparatorChallenge/Reference.lean" "$tmp/Reference.lean.saved"
printf 'import TDA.Probability.SamplingCoverage\n' > "$repo/ComparatorBridge.lean"
printf '\nimport ComparatorBridge\n' >> "$repo/ComparatorChallenge/Reference.lean"
run_case transitive_local_bridge_rejected 2 'must not import project-local modules outside ComparatorChallenge' no "$all_bin"
cp "$tmp/Reference.lean.saved" "$repo/ComparatorChallenge/Reference.lean"
printf '\nimport «ComparatorBridge»\n' >> "$repo/ComparatorChallenge/Reference.lean"
run_case transitive_escaped_local_bridge_rejected 2 'must not import project-local modules outside ComparatorChallenge' no "$all_bin"
cp "$tmp/Reference.lean.saved" "$repo/ComparatorChallenge/Reference.lean"
rm "$repo/ComparatorBridge.lean"

cp lakefile.toml "$repo/lakefile.toml"
sed -i '1i srcDir = "/tmp"' "$repo/lakefile.toml"
run_case external_source_dir_rejected 2 'configures a srcDir' no "$all_bin"
cp lakefile.toml "$repo/lakefile.toml"
sed -i '1i srcDir = "src"' "$repo/lakefile.toml"
mkdir -p "$repo/src"
printf 'import TDA.Probability.SamplingCoverage\n' > "$repo/src/ComparatorBridge.lean"
run_case configured_srcdir_rejected 2 'configures a srcDir' no "$all_bin"
cp lakefile.toml "$repo/lakefile.toml"
rm -rf "$repo/src"
cat >> "$repo/lakefile.toml" <<'EOF'

[[lean_lib]]
name = "ComparatorBridge"
srcDir = "bridge"
EOF
run_case target_source_dir_rejected 2 'configures a srcDir' no "$all_bin"
# A tomllib.py in the checkout root, or on PYTHONPATH, must not replace the TOML parser.
printf 'def load(f):\n    return {}\n' > "$repo/tomllib.py"
run_case planted_tomllib_rejected 2 'configures a srcDir' no "$all_bin"
mkdir -p "$tmp/pythonpath"
mv "$repo/tomllib.py" "$tmp/pythonpath/tomllib.py"
PYTHONPATH="$tmp/pythonpath" run_case pythonpath_tomllib_rejected 2 'configures a srcDir' no "$all_bin"
rm -r "$tmp/pythonpath"
cp lakefile.toml "$repo/lakefile.toml"

printf 'public meta import all ComparatorChallenge.Reference\n' > "$tmp/symlink-source.lean"
ln -s "$tmp/symlink-source.lean" "$repo/TDA/Linked.lean"
run_case production_module_symlink_rejected 2 'hidden behind symlinks' no "$all_bin"
rm "$repo/TDA/Linked.lean"
# A venv-style directory symlink under ignored build output is still rejected, and the message
# names the remedy.
mkdir -p "$repo/build/curated-docs/venv/lib"
ln -s lib "$repo/build/curated-docs/venv/lib64"
run_case build_output_directory_symlink_rejected 2 'keep any Python virtual environment, such as the docsite one, outside the checkout' no "$all_bin"
rm -rf "$repo/build"
mv "$repo/TDA.lean" "$tmp/TDA.lean.saved"
ln -s "$tmp/symlink-source.lean" "$repo/TDA.lean"
run_case production_root_symlink_rejected 2 'roots must not be symlinks' no "$all_bin"
rm "$repo/TDA.lean"
mv "$tmp/TDA.lean.saved" "$repo/TDA.lean"
mv "$repo/ComparatorChallenge.lean" "$tmp/ComparatorChallenge.lean.saved"
ln -s "$tmp/ComparatorChallenge.lean.saved" "$repo/ComparatorChallenge.lean"
run_case challenge_root_symlink_rejected 2 'roots must not be symlinks' no "$all_bin"
rm "$repo/ComparatorChallenge.lean"
mv "$tmp/ComparatorChallenge.lean.saved" "$repo/ComparatorChallenge.lean"

cp "$repo/comparator.json" "$tmp/comparator.json.saved"
: > "$repo/comparator.json"
run_case empty_config 2 'comparator.json is missing or empty' no "$all_bin"
printf '{\n' > "$repo/comparator.json"
run_case malformed_config 2 'differs from the reviewed contract shape' no "$all_bin"
cp "$tmp/comparator.json.saved" "$repo/comparator.json"

mv "$repo/lake-manifest.json" "$tmp/lake-manifest.json.saved"
run_case missing_manifest 2 'lake-manifest.json is missing or empty' no "$all_bin"
mv "$tmp/lake-manifest.json.saved" "$repo/lake-manifest.json"
mv "$repo/lean-toolchain" "$tmp/lean-toolchain.saved"
run_case missing_toolchain_pin 2 'lean-toolchain is missing or empty' no "$all_bin"
mv "$tmp/lean-toolchain.saved" "$repo/lean-toolchain"
mv "$repo/scripts/lean.sh" "$tmp/lean.sh.saved"
run_case missing_lean_sh 2 'scripts/lean.sh is missing or not executable' no "$all_bin"
mv "$tmp/lean.sh.saved" "$repo/scripts/lean.sh"
mv "$repo/scripts/print_axioms" "$tmp/print_axioms.saved"
run_case missing_print_axioms_dir 2 'scripts/print_axioms/ is missing or unreadable' no "$all_bin"
mv "$tmp/print_axioms.saved" "$repo/scripts/print_axioms"

jq '.definition_names = ["TDA.Probability.someDefinition"]' "$repo/comparator.json" > "$tmp/config.json"
mv "$tmp/config.json" "$repo/comparator.json"
run_case definition_hole_rejected 2 'differs from the reviewed contract shape' no "$all_bin"
cp "$tmp/comparator.json.saved" "$repo/comparator.json"
jq '.permitted_axioms += ["Fake.CustomAxiom"]' "$repo/comparator.json" > "$tmp/config.json"
mv "$tmp/config.json" "$repo/comparator.json"
run_case axiom_allowlist_expansion_rejected 2 'differs from the reviewed contract shape' no "$all_bin"
cp "$tmp/comparator.json.saved" "$repo/comparator.json"
jq '.solution_module = "TDA.Probability.SamplingCoverage"' "$repo/comparator.json" > "$tmp/config.json"
mv "$tmp/config.json" "$repo/comparator.json"
run_case stale_solution_module_rejected 2 'differs from the reviewed contract shape' no "$all_bin"
cp "$tmp/comparator.json.saved" "$repo/comparator.json"

# A grown pinned inventory (another area file, or another pin in an existing one) is accepted
# as long as theorem_names stays a (not necessarily proper) subset of the union of
# scripts/print_axioms/*.lean. A further pinned target is accepted here; that every target is a
# listed headline result is the coverage step's rule (scripts/test-comparator-coverage.sh).
printf '\n#print axioms TDA.Probability.unlisted\n' >> "$repo/scripts/print_axioms/Probability.lean"
run_case pinned_subset_accepted 0 'stub Comparator result' yes "$all_bin"
jq '.theorem_names += ["TDA.Probability.unlisted"]' "$repo/comparator.json" > "$tmp/config.json"
mv "$tmp/config.json" "$repo/comparator.json"
write_challenge_reference "$repo/comparator.json"
run_case second_pinned_target_accepted 0 'stub Comparator result' yes "$all_bin"
cp "$tmp/comparator.json.saved" "$repo/comparator.json"
rm "$repo/scripts/print_axioms/Probability.lean"

# One contract names targets from different production areas; TDA.Library is the single
# imports-only solution module that makes all declarations available to this one run.
jq '.theorem_names = [
  "TDA.Probability.measure_missedCover_le_card_mul",
  "TDA.Filtration.exists_compatibleOrder",
  "TDA.Persistence.nonempty_iso_iff_structureMapRank_eq",
  "TDA.Stability.Flow.interleavingDist_triangle"
]' "$repo/comparator.json" > "$tmp/config.json"
mv "$tmp/config.json" "$repo/comparator.json"
write_challenge_reference "$repo/comparator.json"
run_case multi_area_targets_accepted 0 'stub Comparator result' yes "$all_bin"
cp "$tmp/comparator.json.saved" "$repo/comparator.json"

jq '.theorem_names += ["TDA.Probability.not_pinned"]' "$repo/comparator.json" > "$tmp/config.json"
mv "$tmp/config.json" "$repo/comparator.json"
run_case theorem_name_not_pinned_rejected 2 'differs from the reviewed contract shape' no "$all_bin"
cp "$tmp/comparator.json.saved" "$repo/comparator.json"

jq '.theorem_names += .theorem_names' "$repo/comparator.json" > "$tmp/config.json"
mv "$tmp/config.json" "$repo/comparator.json"
run_case duplicate_theorem_name_rejected 2 'differs from the reviewed contract shape' no "$all_bin"
cp "$tmp/comparator.json.saved" "$repo/comparator.json"

jq '.theorem_names = []' "$repo/comparator.json" > "$tmp/config.json"
mv "$tmp/config.json" "$repo/comparator.json"
run_case empty_theorem_names_rejected 2 'differs from the reviewed contract shape' no "$all_bin"
cp "$tmp/comparator.json.saved" "$repo/comparator.json"

cp "$repo/comparator-statements.json" "$tmp/comparator-statements.json.saved"
jq '.definition_names = ["TDA.someDefinition"]' "$repo/comparator-statements.json" \
  > "$tmp/statement-config.json"
mv "$tmp/statement-config.json" "$repo/comparator-statements.json"
run_case statement_definition_hole_rejected 2 'comparator-statements.json' no "$all_bin"
cp "$tmp/comparator-statements.json.saved" "$repo/comparator-statements.json"
jq '.theorem_names = ["TDA.placeholder_add_zero"]' "$repo/comparator-statements.json" \
  > "$tmp/statement-config.json"
mv "$tmp/statement-config.json" "$repo/comparator-statements.json"
run_case statement_alias_prefix_rejected 2 'comparator-statements.json' no "$all_bin"
cp "$tmp/comparator-statements.json.saved" "$repo/comparator-statements.json"
jq '.theorem_names += ["ComparatorStatement.TDA.not_pinned"]' \
  "$repo/comparator-statements.json" > "$tmp/statement-config.json"
mv "$tmp/statement-config.json" "$repo/comparator-statements.json"
run_case statement_unpinned_target_rejected 2 'not pinned' no "$all_bin"
cp "$tmp/comparator-statements.json.saved" "$repo/comparator-statements.json"
jq '.theorem_names += .theorem_names' "$repo/comparator-statements.json" \
  > "$tmp/statement-config.json"
mv "$tmp/statement-config.json" "$repo/comparator-statements.json"
run_case statement_duplicate_target_rejected 2 'comparator-statements.json' no "$all_bin"
cp "$tmp/comparator-statements.json.saved" "$repo/comparator-statements.json"

# `--frontier` runs only the Frontier statement-only contract, from frontier/, after probing that
# Lake's sandbox shows the TDA package at `..`.
repo_real="$(cd "$repo" && pwd -P)"
frontier_bwrap_fail_on=""
frontier_skip=""
run_frontier_case() {
  # run_frontier_case <name> <status> <text> <yes|no: Comparator called> <PATH> [lake status]
  #   [lake message] [further argument]
  local name="$1" want_status="$2" want_text="$3" want_call="$4" path="$5"
  local lake_status="${6:-0}" lake_message="${7:-stub Comparator result}" extra="${8:-}"
  local output status log="$tmp/lake-args" build_log="$tmp/lake-build-args"
  local bwrap_log="$tmp/bwrap-args" event_log="$tmp/events"
  local args=(--frontier)
  [ -z "$extra" ] || args+=("$extra")
  rm -f "$log" "$build_log" "$bwrap_log" "$event_log"
  set +e
  output="$(env -u COMPARATOR_BWRAP HOME="$tmp/home" PATH="$path" \
    COMPARATOR_TEST_LOG="$log" COMPARATOR_TEST_STATUS="$lake_status" \
    COMPARATOR_TEST_MESSAGE="$lake_message" COMPARATOR_TEST_BUILD_LOG="$build_log" \
    COMPARATOR_TEST_BWRAP_LOG="$bwrap_log" COMPARATOR_TEST_BWRAP_FAIL_ON="$frontier_bwrap_fail_on" \
    COMPARATOR_TEST_EVENT_LOG="$event_log" TDA_COMPARATOR_SKIP_SANDBOXED_RUN="$frontier_skip" \
    /bin/bash "$repo/scripts/check-comparator.sh" "${args[@]}" 2>&1)"
  status=$?
  set -e
  cases=$((cases + 1))
  if [ "$status" -ne "$want_status" ] || [[ "$output" != *"$want_text"* ]]; then
    printf 'FAIL [%s]: expected exit %s and text %q; got exit %s: %s\n' \
      "$name" "$want_status" "$want_text" "$status" "$output" >&2
    failures=$((failures + 1))
  fi
  if [ "$want_call" = yes ]; then
    if [ ! -s "$log" ] || [ "$(grep -Fxc 'comparator' "$log")" -ne 1 ] \
      || [ "$(grep -Fxc "$repo/frontier/comparator-statements.json" "$log")" -ne 1 ] \
      || [ "$(grep -Fxc "cwd=$repo/frontier" "$log")" -ne 1 ] \
      || grep -Fxq "$repo/comparator.json" "$log" \
      || grep -Fq -- '--inadvisably-no-sandbox' "$log"; then
      printf 'FAIL [%s]: expected one sandboxed lake comparator run of the Frontier contract from frontier/; args: ' "$name" >&2
      cat "$log" >&2 2>/dev/null || true
      failures=$((failures + 1))
    fi
    # The visibility probe, then the build and both audits.
    if [ "$(grep -c . "$build_log" 2>/dev/null)" -ne 3 ] \
      || [ "$(sed -n 1p "$build_log")" != "build FrontierComparatorStatements.Challenge FrontierComparatorStatements.Solution cwd=$repo/frontier" ] \
      || ! sed -n 2p "$build_log" | grep -Eq "^env lean [^ ]*/frontier-Challenge-audit[.]lean cwd=$repo/frontier library=FrontierComparatorStatements[.]Challenge targets=ComparatorStatement[.]TDA[.]Frontier[.]frontier_true, modules=FrontierComparatorStatements[.]Challenge,FrontierComparatorStatements[.]Challenge[.]Basic, markers=0$" \
      || ! sed -n 3p "$build_log" | grep -Eq "^env lean [^ ]*/frontier-Solution-audit[.]lean cwd=$repo/frontier library=FrontierComparatorStatements[.]Solution targets= modules=FrontierComparatorStatements[.]Solution,FrontierComparatorStatements[.]Solution[.]Basic, markers=0$" \
      || [ "$(sed -n 1p "$bwrap_log")" != "--unshare-all --ro-bind / / --tmpfs /home --tmpfs /root --tmpfs /run/user --tmpfs /tmp --proc /proc --dev /dev --tmpfs /run --tmpfs /var --ro-bind $repo_real/frontier $repo_real/frontier --die-with-parent --new-session -- /bin/sh -c test -r \"\$1/lakefile.toml\" && test -r \"\$1/lake-manifest.json\" sh $repo_real" ] \
      || [ "$(sed -n 1p "$event_log" | cut -c1-20)" != "bwrap --unshare-all " ] \
      || [ "$(grep -n '^lake ' "$event_log" | sed -n 1p)" != "2:lake build FrontierComparatorStatements.Challenge FrontierComparatorStatements.Solution" ]; then
      printf 'FAIL [%s]: expected the visibility probe, then the build and both audits; lake: ' "$name" >&2
      cat "$build_log" >&2 2>/dev/null || true
      printf 'bwrap:\n' >&2
      cat "$bwrap_log" >&2 2>/dev/null || true
      failures=$((failures + 1))
    fi
  elif [ -e "$log" ] || [ -e "$build_log" ]; then
    printf 'FAIL [%s]: lake was invoked before the prerequisite/config check failed.\n' "$name" >&2
    failures=$((failures + 1))
  fi
}

run_frontier_case frontier_accepted 0 \
  'COMPARATOR CONTRACT TIMING — frontier/comparator-statements.json' yes "$all_bin"
run_frontier_case frontier_rejected 1 'stub Comparator rejection' yes "$all_bin" 1 \
  'stub Comparator rejection'
run_frontier_case frontier_cannot_start 2 'stub Comparator cannot start' yes "$all_bin" 2 \
  'stub Comparator cannot start'
run_frontier_case frontier_sandbox_bypass_rejected 2 'refusing sandbox bypass' no "$all_bin" \
  0 'must not run' '--inadvisably-no-sandbox'
frontier_bwrap_fail_on=lakefile.toml
run_frontier_case frontier_parent_package_hidden 2 "sudo mount --bind $(printf %q "$repo_real") /mnt/tda-lib" \
  no "$all_bin"
frontier_bwrap_fail_on=""
mv "$repo/lake-manifest.json" "$tmp/root-lake-manifest.json.saved"
run_frontier_case frontier_probe_payload_fails 2 "sudo mount --bind $(printf %q "$repo_real") /mnt/tda-lib" \
  no "$all_bin"
mv "$tmp/root-lake-manifest.json.saved" "$repo/lake-manifest.json"
# The printed mount command quotes a checkout path with a space for the shell.
cases=$((cases + 1))
spaced="$tmp/with space/tda-lib"
mkdir -p "$spaced/scripts/lib" "$spaced/frontier"
cp "$ROOT/scripts/lib/frontier-visibility.sh" "$spaced/scripts/lib/"
spaced_real="$(cd "$spaced" && pwd -P)"
got=0
out="$(PATH="$all_bin" COMPARATOR_TEST_BWRAP_FAIL_ON=lakefile.toml \
  bash "$spaced/scripts/lib/frontier-visibility.sh" 2>&1)" || got=$?
if [ "$got" -ne 2 ] \
  || ! grep -Fxq "  sudo mount --bind $(printf %q "$spaced_real") /mnt/tda-lib" <<< "$out"; then
  printf 'FAIL [frontier_probe_spaced_path]: want exit 2 and a quoted mount command, got %s: %s\n' \
    "$got" "$out" >&2
  failures=$((failures + 1))
fi
# scripts/check.sh --frontier runs the same preflight first: with a failing probe it exits 2
# before any other script it names (every one a logging stub here) runs.
cases=$((cases + 1))
dispatch="$tmp/dispatch"
mkdir -p "$dispatch/scripts/lib"
for named in $(grep -oE 'scripts/[A-Za-z0-9_./-]+[.]sh' "$ROOT/scripts/check.sh" | sort -u); do
  mkdir -p "$dispatch/$(dirname "$named")"
  printf '#!/bin/bash\nprintf "%%s\\n" "%s" >> "$DISPATCH_EVENT_LOG"\n' "$named" > "$dispatch/$named"
done
printf '%s\n' '#!/bin/bash' 'printf "%s\n" probe >> "$DISPATCH_EVENT_LOG"' 'exit 2' \
  > "$dispatch/scripts/lib/frontier-visibility.sh"
cp "$ROOT/scripts/check.sh" "$dispatch/scripts/check.sh"
got=0
out="$(DISPATCH_EVENT_LOG="$tmp/dispatch-events" bash "$dispatch/scripts/check.sh" --frontier 2>&1)" \
  || got=$?
if [ "$got" -ne 2 ] || [ "$(cat "$tmp/dispatch-events" 2>/dev/null)" != probe ] \
  || [ "$(grep -c '^==> ' <<< "$out")" -ne 1 ]; then
  printf 'FAIL [check_frontier_preflight_first]: want exit 2 after the probe alone, got %s; events: %s; output: %s\n' \
    "$got" "$(cat "$tmp/dispatch-events" 2>/dev/null)" "$out" >&2
  failures=$((failures + 1))
fi
# The incremental gate's skip applies to the root contracts only.
frontier_skip=1
run_frontier_case frontier_skip_variable_ignored 0 \
  'COMPARATOR CONTRACT TIMING — frontier/comparator-statements.json' yes "$all_bin"
frontier_skip=""

cp "$repo/frontier/comparator-statements.json" "$tmp/frontier-statements.json.saved"
rm "$repo/frontier/comparator-statements.json"
run_frontier_case frontier_missing_contract 2 \
  'frontier/comparator-statements.json is missing or empty' no "$all_bin"
jq '.challenge_module = "ComparatorStatements.Challenge"' "$tmp/frontier-statements.json.saved" \
  > "$repo/frontier/comparator-statements.json"
run_frontier_case frontier_root_library_rejected 2 \
  'frontier/comparator-statements.json is malformed' no "$all_bin"
jq '.theorem_names = ["ComparatorStatement.TDA.Probability.measure_missedCover_le_card_mul"]' \
  "$tmp/frontier-statements.json.saved" > "$repo/frontier/comparator-statements.json"
run_frontier_case frontier_root_pin_rejected 2 \
  'frontier/comparator-statements.json is malformed, has a target that is not pinned' no "$all_bin"
cp "$tmp/frontier-statements.json.saved" "$repo/frontier/comparator-statements.json"

cp "$repo/frontier/TDAFrontier/Basic.lean" "$tmp/FrontierBasic.lean.saved"
printf '\nimport FrontierComparatorStatements.Challenge.Basic\n' \
  >> "$repo/frontier/TDAFrontier/Basic.lean"
run_frontier_case frontier_production_statement_import_rejected 2 \
  'must not import FrontierComparatorStatements' no "$all_bin"
cp "$tmp/FrontierBasic.lean.saved" "$repo/frontier/TDAFrontier/Basic.lean"
cp "$repo/TDA/Probability/SamplingCoverage.lean" "$tmp/SamplingCoverage.lean.saved"
printf '\nimport FrontierComparatorStatements.Solution\n' \
  >> "$repo/TDA/Probability/SamplingCoverage.lean"
run_frontier_case frontier_root_production_statement_import_rejected 2 \
  'must not import FrontierComparatorStatements' no "$all_bin"
cp "$tmp/SamplingCoverage.lean.saved" "$repo/TDA/Probability/SamplingCoverage.lean"
# Root mode's import boundaries hold unchanged with --frontier: every edge root mode rejects is
# rejected and every edge it permits is permitted.
printf '\nimport ComparatorStatements.Solution\n' >> "$repo/frontier/TDAFrontier/Basic.lean"
run_frontier_case frontier_production_root_statement_import_rejected 2 \
  'production, Frontier and auxiliary modules must not import ComparatorStatements' no "$all_bin"
cp "$tmp/FrontierBasic.lean.saved" "$repo/frontier/TDAFrontier/Basic.lean"
printf '\nimport ComparatorChallenge\n' >> "$repo/TDA/Probability/SamplingCoverage.lean"
run_frontier_case frontier_root_production_challenge_import_rejected 2 \
  'project production and auxiliary modules must not import ComparatorChallenge' no "$all_bin"
cp "$tmp/SamplingCoverage.lean.saved" "$repo/TDA/Probability/SamplingCoverage.lean"
# Frontier Challenge -> TDAFrontier.Basic (its fixture import) -> auxiliary module ->
# ComparatorStatements.Solution.
printf '\nimport AuxBridge\n' >> "$repo/frontier/TDAFrontier/Basic.lean"
printf 'import ComparatorStatements.Solution\n' > "$repo/AuxBridge.lean"
run_frontier_case frontier_auxiliary_bridge_rejected 2 \
  "production, Frontier and auxiliary modules must not import ComparatorStatements: $repo/AuxBridge.lean imports ComparatorStatements.Solution" \
  no "$all_bin"
rm "$repo/AuxBridge.lean"
cp "$tmp/FrontierBasic.lean.saved" "$repo/frontier/TDAFrontier/Basic.lean"
# A helper inside the ComparatorStatements directory but outside both subtrees is outside the
# library's statement sides, as in root mode.
printf 'import ComparatorStatements.Solution\n' > "$repo/ComparatorStatements/AuxBridge.lean"
run_frontier_case frontier_statement_directory_helper_rejected 2 \
  "production, Frontier and auxiliary modules must not import ComparatorStatements: $repo/ComparatorStatements/AuxBridge.lean imports ComparatorStatements.Solution" \
  no "$all_bin"
rm "$repo/ComparatorStatements/AuxBridge.lean"
# ComparatorChallenge may import a dependency module that has no project source, as in root mode.
cp "$repo/ComparatorChallenge/Reference.lean" "$tmp/ReferenceDependency.lean.saved"
printf '\nimport ComparatorStatements.Toolkit\n' >> "$repo/ComparatorChallenge/Reference.lean"
run_frontier_case frontier_reference_dependency_import_accepted 0 \
  'COMPARATOR CONTRACT TIMING — frontier/comparator-statements.json' yes "$all_bin"
cp "$tmp/ReferenceDependency.lean.saved" "$repo/ComparatorChallenge/Reference.lean"
# Only the root reference contract needs ComparatorChallenge sources.
mv "$repo/ComparatorChallenge.lean" "$tmp/ComparatorChallenge.lean.absent"
mv "$repo/ComparatorChallenge" "$tmp/ComparatorChallenge.absent"
run_frontier_case frontier_without_reference_sources_accepted 0 \
  'COMPARATOR CONTRACT TIMING — frontier/comparator-statements.json' yes "$all_bin"
mv "$tmp/ComparatorChallenge.lean.absent" "$repo/ComparatorChallenge.lean"
mv "$tmp/ComparatorChallenge.absent" "$repo/ComparatorChallenge"
frontier_challenge="$repo/frontier/FrontierComparatorStatements/Challenge/Basic.lean"
cp "$frontier_challenge" "$tmp/FrontierChallenge.lean.saved"
printf '\nimport FrontierComparatorStatements.Solution.Basic\n' >> "$frontier_challenge"
run_frontier_case frontier_statement_subtrees_import_rejected 2 \
  'FrontierComparatorStatements subtrees must not import each other' no "$all_bin"
cp "$tmp/FrontierChallenge.lean.saved" "$frontier_challenge"
printf '\nimport ComparatorStatements.Challenge.Reference\n' >> "$frontier_challenge"
run_frontier_case frontier_statement_root_statement_import_rejected 2 \
  'production, Frontier and auxiliary modules must not import ComparatorStatements' no "$all_bin"
cp "$tmp/FrontierChallenge.lean.saved" "$frontier_challenge"
# The Frontier statement library may import, among project sources, only its own subtree and the
# production TDA and TDAFrontier sources.
mkdir -p "$repo/frontier/Helper"
printf 'theorem helper_true : True := trivial\n' > "$repo/frontier/Helper/Basic.lean"
printf '\nimport Helper.Basic\n' >> "$frontier_challenge"
run_frontier_case frontier_statement_local_helper_rejected 2 \
  'may import only its own subtree and production TDA and TDAFrontier modules' no "$all_bin"
rm -r "$repo/frontier/Helper"
cp "$tmp/FrontierChallenge.lean.saved" "$frontier_challenge"

cp "$repo/frontier/lakefile.toml" "$tmp/frontier-lakefile.toml.saved"
sed -i '1i srcDir = "src"' "$repo/frontier/lakefile.toml"
run_frontier_case frontier_srcdir_rejected 2 'frontier/lakefile.toml configures a srcDir' no \
  "$all_bin"
cp "$tmp/frontier-lakefile.toml.saved" "$repo/frontier/lakefile.toml"
run_frontier_case frontier_restored_accepted 0 'stub Comparator result' yes "$all_bin"

if [ "$failures" -eq 0 ]; then
  printf 'Comparator wrapper stub self-test OK (%s cases; semantic Comparator checks not run).\n' "$cases"
else
  exit 1
fi
