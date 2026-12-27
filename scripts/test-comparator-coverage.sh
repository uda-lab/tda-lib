#!/usr/bin/env bash
# Seeded self-test of the Comparator coverage step (scripts/lib/comparator-coverage-body.lean),
# run on request: it needs the pinned toolchain, not a library build. Each case runs the gate's
# own pair of files, scripts/check_axiom_coverage.lean followed by the coverage body, unchanged
# against a fixture package in a scratch directory: one fixture module, its pins, a headline
# list, an exemption file and a contract file. A failing case must exit nonzero and print the
# exact line it seeds; the unchanged fixture must pass.
set -euo pipefail
unset TDA_COVERAGE_LIBRARY TDA_COMPARATOR_COVERAGE_SCOPE TDA_PIN_ADVISORY_BASE
ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$ROOT"
if [ "$#" -ne 0 ]; then
  echo 'usage: scripts/test-comparator-coverage.sh' >&2
  exit 64
fi
mkdir -p "$ROOT/.agents/scratch"
tmp="$(mktemp -d "$ROOT/.agents/scratch/comparator-coverage.XXXXXX")"
trap 'rm -rf -- "$tmp"' EXIT
mkdir -p "$tmp/TDA" "$tmp/scripts/print_axioms" "$tmp/scripts/comparator" "$tmp/docs"
cat scripts/check_axiom_coverage.lean scripts/lib/comparator-coverage-body.lean \
  > "$tmp/scripts/check.lean"
printf '%s\n' 'import TDA.CoverageFixture' > "$tmp/TDA.lean"
cat > "$tmp/TDA/CoverageFixture.lean" <<'LEAN'
import Lean
namespace CoverageFixture
theorem covered : True := trivial
theorem pending : True := trivial
private def hidden : Nat := 1
def usesHidden : Nat := hidden
theorem privateClosure : usesHidden = 1 := rfl
theorem autoUniverse (α : Sort _) (a : α) : a = a := rfl
def notTheorem : Nat := 2
theorem plain : (1 : Nat) = 1 := rfl
end CoverageFixture
LEAN
{ echo 'import TDA'
  for n in covered pending privateClosure autoUniverse plain; do
    echo "#print axioms CoverageFixture.$n"
  done; } > "$tmp/scripts/print_axioms/Fixture.lean"

# See scripts/test-private-axioms.sh: the guarded entry point runs the child Lean processes with
# the fixture root first on LEAN_PATH.
base_lean_path="$("$ROOT/scripts/lean.sh" lake env printenv LEAN_PATH)"
fixture_lean() {
  (cd "$tmp" && LEAN_PATH="$tmp${base_lean_path:+:$base_lean_path}" "$ROOT/scripts/lean.sh" lean "$@")
}
if ! fixture_lean -o TDA/CoverageFixture.olean TDA/CoverageFixture.lean > "$tmp/compile.log" 2>&1 || \
   ! fixture_lean -o TDA.olean TDA.lean >> "$tmp/compile.log" 2>&1; then
  cat "$tmp/compile.log" >&2
  echo 'FAIL: fixture did not compile' >&2
  exit 1
fi

list() {  # list <doc> <name>...: a headline section naming the arguments
  { printf '%s\n' '# Fixture' '' 'Prose before the list.' '' '## Headline results' '' 'Read by the gate.' ''
    for n in "${@:2}"; do printf -- '- `CoverageFixture.%s` — fixture\n' "$n"; done
    printf '%s\n' '' '## Elsewhere' '' '- `CoverageFixture.plain` is outside the section.'; } > "$tmp/$1"
}
exemption() {  # exemption <name> <reason>
  printf '{"name": "CoverageFixture.%s", "reason": "%s", "detail": "fixture", "issue": 1931}' "$1" "$2"
}
exemptions() {  # exemptions <name:reason>...
  local first=1 pair
  { printf '['
    for pair in "$@"; do
      [ "$first" = 1 ] || printf ','
      first=0
      exemption "${pair%%:*}" "${pair#*:}"
    done
    printf ']\n'; } > "$tmp/scripts/comparator/exemptions.json"
}
contract() {  # contract <name>...
  local names
  names="$(printf '"CoverageFixture.%s",' "$@")"
  printf '{"theorem_names": [%s], "definition_names": []}\n' "${names%,}" > "$tmp/comparator.json"
}
reset() {
  list docs/api.md covered pending privateClosure autoUniverse notTheorem
  exemptions pending:not-yet-authored privateClosure:private-closure \
    autoUniverse:auto-universe notTheorem:definition-not-theorem
  contract covered
  rm -f "$tmp/README.md"
}

fail=0
# run_case <name> <pass|fail> <exact line>...: every given line must occur as a whole line.
run_case() {
  local name="$1" expected="$2" status=0 line
  shift 2
  fixture_lean -DwarningAsError=true scripts/check.lean > "$tmp/check.log" 2>&1 || status=$?
  if { [ "$expected" = pass ] && [ "$status" -ne 0 ]; } || \
     { [ "$expected" = fail ] && [ "$status" -eq 0 ]; }; then
    cat "$tmp/check.log"
    echo "FAIL [$name]: expected $expected, got exit $status"
    fail=1
    return
  fi
  for line in "$@"; do
    if ! grep -Fxq -- "$line" "$tmp/check.log"; then
      cat "$tmp/check.log"
      echo "FAIL [$name]: missing line '$line'"
      fail=1
      return
    fi
  done
  echo "PASS [$name]"
  grep -E '^(UNCOVERED|STALE EXEMPTION|UNLISTED CONTRACT TARGET|UNKNOWN HEADLINE|COMPARATOR COVERAGE)|^  ' \
    "$tmp/check.log" | sed 's/^/    /' || true
}

reset
run_case accepted pass 'COMPARATOR COVERAGE OK — 5 headline: 1 covered, 4 exempt' \
  'COVERAGE OK — 5 public theorems, all pinned'

list docs/api.md covered pending privateClosure autoUniverse notTheorem plain
run_case uncovered fail 'UNCOVERED: CoverageFixture.plain'

for reason in private-closure auto-universe definition-not-theorem; do
  exemptions pending:not-yet-authored privateClosure:private-closure \
    autoUniverse:auto-universe notTheorem:definition-not-theorem "plain:$reason"
  case "$reason" in
    private-closure) why='reason private-closure, but its statement closure has no private constant' ;;
    auto-universe) why='reason auto-universe, but no universe parameter u_N in its statement closure' ;;
    definition-not-theorem) why='reason definition-not-theorem, but it is a theorem' ;;
  esac
  run_case "stale_$reason" fail 'STALE EXEMPTION: CoverageFixture.plain' "  $why"
done
reset

exemptions pending:not-yet-authored privateClosure:private-closure \
  autoUniverse:auto-universe notTheorem:definition-not-theorem plain:not-yet-authored
run_case stale_unlisted fail 'STALE EXEMPTION: CoverageFixture.plain' '  not a listed headline result'

list docs/api.md covered pending privateClosure autoUniverse notTheorem absent
exemptions pending:not-yet-authored privateClosure:private-closure \
  autoUniverse:auto-universe notTheorem:definition-not-theorem absent:not-yet-authored
run_case stale_absent fail 'STALE EXEMPTION: CoverageFixture.absent' '  not in the environment' \
  'UNKNOWN HEADLINE: CoverageFixture.absent'
# With a partial environment an absent name is left to the full gate.
TDA_COMPARATOR_COVERAGE_SCOPE=partial run_case partial_unresolved pass \
  'COMPARATOR COVERAGE UNRESOLVED: CoverageFixture.absent'
if [ "$(cat "$tmp/.agents/scratch/comparator-coverage-unresolved.txt")" != CoverageFixture.absent ] || \
   grep -q '^COMPARATOR COVERAGE OK' "$tmp/check.log"; then
  echo 'FAIL [partial_unresolved]: unresolved name not recorded, or reported as covered'
  fail=1
fi
reset

exemptions pending:not-yet-authored privateClosure:private-closure \
  autoUniverse:auto-universe notTheorem:definition-not-theorem covered:not-yet-authored
run_case stale_target fail 'STALE EXEMPTION: CoverageFixture.covered' \
  '  already a Comparator contract target'
reset

contract covered plain
run_case unlisted_target fail 'UNLISTED CONTRACT TARGET: CoverageFixture.plain'
reset

list docs/api.md covered pending privateClosure autoUniverse notTheorem
printf '%s\n' '## Headline results' >> "$tmp/docs/api.md"
run_case two_headings fail \
  "COMPARATOR COVERAGE INPUT ERROR: docs/api.md: more than one line '## Headline results'"
list docs/api.md
run_case empty_list fail 'COMPARATOR COVERAGE INPUT ERROR: docs/api.md: the headline list is empty'
printf '%s\n' '# Fixture' > "$tmp/docs/api.md"
run_case no_list fail "COMPARATOR COVERAGE INPUT ERROR: docs/api.md: no line '## Headline results'"
list docs/api.md covered pending privateClosure autoUniverse notTheorem
sed -i 's/^- `CoverageFixture.pending` — fixture$/* `CoverageFixture.pending`/' "$tmp/docs/api.md"
run_case malformed_entry fail \
  'COMPARATOR COVERAGE INPUT ERROR: docs/api.md: malformed headline entry: * `CoverageFixture.pending`'
list docs/api.md covered pending privateClosure autoUniverse notTheorem
sed -i 's/^- `CoverageFixture.pending` — fixture$/- `pending`/' "$tmp/docs/api.md"
run_case unqualified_entry fail \
  'COMPARATOR COVERAGE INPUT ERROR: docs/api.md: malformed headline entry: - `pending`'
reset

exemptions pending:unknown-reason privateClosure:private-closure \
  autoUniverse:auto-universe notTheorem:definition-not-theorem
run_case unknown_reason fail "COMPARATOR COVERAGE INPUT ERROR: scripts/comparator/exemptions.json: CoverageFixture.pending: reason unknown-reason is not one of private-closure, auto-universe, definition-not-theorem, no-digest, closure-too-large, no-runner, not-yet-authored"
rm "$tmp/scripts/comparator/exemptions.json"
run_case no_exemption_file fail
if ! grep -q '^COMPARATOR COVERAGE INPUT ERROR: scripts/comparator/exemptions.json: cannot read' "$tmp/check.log"; then
  echo 'FAIL [no_exemption_file]: no input error for the missing exemption file'
  fail=1
fi
reset

# The Frontier package reads its list from README.md.
mv "$tmp/docs/api.md" "$tmp/README.md"
TDA_COVERAGE_LIBRARY=TDA run_case frontier_readme pass \
  'COMPARATOR COVERAGE OK — 5 headline: 1 covered, 4 exempt'

if [ "$fail" -ne 0 ]; then exit 1; fi
echo 'Comparator coverage self-test OK'
