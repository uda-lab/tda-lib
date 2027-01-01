#!/usr/bin/env bash
# Seeded self-test of the Comparator coverage step (scripts/lib/comparator-coverage-body.lean),
# run on request: it needs the pinned toolchain, not a library build. Each case renders the step
# with scripts/lib/comparator-coverage.py from a fixture checkout in a scratch directory (one
# fixture module, its pins, a headline list, an exemption file and a contract) and runs it after
# scripts/check_axiom_coverage.lean, as the gate does. The coverage lines of each run must be
# exactly the expected ones. scripts/test-comparator-coverage.py tests the reader.
set -euo pipefail
unset TDA_COVERAGE_LIBRARY TDA_PIN_ADVISORY_BASE
ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$ROOT"
if [ "$#" -ne 0 ]; then
  echo 'usage: scripts/test-comparator-coverage.sh' >&2
  exit 64
fi
mkdir -p "$ROOT/.agents/scratch"
tmp="$(mktemp -d "$ROOT/.agents/scratch/comparator-coverage.XXXXXX")"
trap 'rm -rf -- "$tmp"' EXIT
mkdir -p "$tmp/TDA" "$tmp/scripts/print_axioms" "$tmp/scripts/comparator" "$tmp/docs" \
  "$tmp/ComparatorStatements/Challenge"
printf '%s\n' 'import TDA.CoverageFixture' > "$tmp/TDA.lean"
# viaTheorem and viaOpaque reach a private constant only through the proof of a theorem or the
# value of an opaque constant, which Comparator compares in full.
cat > "$tmp/TDA/CoverageFixture.lean" <<'LEAN'
import Lean
universe u
namespace TDA.CoverageFixture
theorem covered : True := trivial
theorem pending {α : Type u} (x : α) : x = x := rfl
private def hidden : Nat := 1
def usesHidden : Nat := hidden
theorem privateClosure : usesHidden = 1 := rfl
private def hiddenProof : True := trivial
theorem witness : True := hiddenProof
theorem viaTheorem : witness = True.intro := rfl
private def secret : Nat := 3
opaque sealed : Nat := secret
theorem viaOpaque : sealed = sealed := rfl
theorem autoUniverse (α : Sort _) (a : α) : a = a := rfl
def notTheorem : Nat := 2
theorem plain : (1 : Nat) = 1 := rfl
end TDA.CoverageFixture
LEAN
cat > "$tmp/ComparatorStatements/Challenge/Fixture.lean" <<'LEAN'
import TDA.CoverageFixture
universe v
namespace ComparatorStatement.TDA.CoverageFixture
theorem pending {β : Type v} (y : β) : y = y := by sorry
theorem plain : (1 : Nat) = 1 := by sorry
end ComparatorStatement.TDA.CoverageFixture
LEAN
printf 'import ComparatorStatements.Challenge.Fixture\n' \
  > "$tmp/ComparatorStatements/Challenge.lean"
{ echo 'import TDA'
  for n in covered pending privateClosure witness viaTheorem viaOpaque autoUniverse plain; do
    echo "#print axioms TDA.CoverageFixture.$n"
  done; } > "$tmp/scripts/print_axioms/Fixture.lean"

# See scripts/test-private-axioms.sh: the guarded entry point runs the child Lean processes with
# the fixture root first on LEAN_PATH.
base_lean_path="$("$ROOT/scripts/lean.sh" lake env printenv LEAN_PATH)"
fixture_lean() {
  (cd "$tmp" &&
    LEAN_PATH="$tmp${base_lean_path:+:$base_lean_path}" "$ROOT/scripts/lean.sh" lean "$@")
}
if ! fixture_lean -o TDA/CoverageFixture.olean TDA/CoverageFixture.lean \
     > "$tmp/compile.log" 2>&1 || \
   ! fixture_lean -o TDA.olean TDA.lean >> "$tmp/compile.log" 2>&1 || \
   ! fixture_lean -o ComparatorStatements/Challenge/Fixture.olean \
     ComparatorStatements/Challenge/Fixture.lean >> "$tmp/compile.log" 2>&1 || \
   ! fixture_lean -o ComparatorStatements/Challenge.olean \
     ComparatorStatements/Challenge.lean >> "$tmp/compile.log" 2>&1; then
  cat "$tmp/compile.log" >&2
  echo 'FAIL: fixture did not compile' >&2
  exit 1
fi

list() {  # list <name>...: docs/api.md with a headline section naming the arguments
  { printf '%s\n' '# Fixture' '' '## Headline results' '' '<!-- headline-results:begin -->'
    for n in "$@"; do printf -- '- `TDA.CoverageFixture.%s`\n' "$n"; done
    printf '%s\n' '<!-- headline-results:end -->' '' '- `TDA.CoverageFixture.plain` is outside.'
  } > "$tmp/docs/api.md"
}
exemptions() {  # exemptions <name:reason>...
  local first=1 pair
  { printf '['
    for pair in "$@"; do
      [ "$first" = 1 ] || printf ','
      first=0
      printf '{"name": "TDA.CoverageFixture.%s", "reason": "%s", "detail": "fixture", "issue": 1}' \
        "${pair%%:*}" "${pair#*:}"
    done
    printf ']\n'; } > "$tmp/scripts/comparator/exemptions.json"
}
contract() {  # contract <name>...: a contract of the shape scripts/check-comparator.sh accepts
  local names
  names="$(printf '"TDA.CoverageFixture.%s",' "$@")"
  printf '%s\n' '{"challenge_module": "ComparatorChallenge.Reference",' \
    '"solution_module": "TDA.Library", "definition_names": [],' \
    '"permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],' \
    "\"theorem_names\": [${names%,}]}" > "$tmp/comparator.json"
}
statement_contract() {  # statement_contract <production-name>...: second Comparator contract
  local aliases
  aliases="$(printf '"ComparatorStatement.TDA.CoverageFixture.%s",' "$@")"
  printf '%s\n' '{"challenge_module": "ComparatorStatements.Challenge",' \
    '"solution_module": "ComparatorStatements.Solution",' \
    '"definition_names": [], "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],' \
    "\"theorem_names\": [${aliases%,}]}" > "$tmp/comparator-statements.json"
}
headlines=(covered pending privateClosure viaTheorem viaOpaque autoUniverse notTheorem)
exempt=(privateClosure:private-closure viaTheorem:private-closure
  viaOpaque:private-closure autoUniverse:auto-universe notTheorem:definition-not-theorem)
reset() {
  list "${headlines[@]}"
  exemptions "${exempt[@]}"
  contract covered
  statement_contract pending
}

coverage_lines='UNCOVERED|STALE EXEMPTION|UNLISTED CONTRACT TARGET|UNKNOWN HEADLINE'
coverage_lines+='|UNLISTED STATEMENT-ONLY TARGET|STATEMENT TARGET HAS TWO FORMS'
coverage_lines+='|STATEMENT TYPE MISMATCH|NOT A THEOREM|COMPARATOR COVERAGE'
fail=0
# run_case <name> <pass|fail> [--partial] [--edit <sed script>] <line>...: the run must pass or
# fail, and its coverage lines must be exactly the given lines, in order. `--edit` changes the
# rendered step before Lean runs it.
run_case() {
  local name="$1" expected="$2" status=0 partial=() edit=""
  shift 2
  if [ "${1:-}" = --partial ]; then partial=(--partial); shift; fi
  if [ "${1:-}" = --edit ]; then edit="$2"; shift 2; fi
  python3 -I -B "$ROOT/scripts/lib/comparator-coverage.py" step --package root --repo "$tmp" \
    "${partial[@]}" --out-lean "$tmp/step.lean"
  if [ -n "$edit" ]; then sed -i "$edit" "$tmp/step.lean"; fi
  awk '{ print; if ($0 == "import TDA") print "import ComparatorStatements.Challenge" }' \
    "$ROOT/scripts/check_axiom_coverage.lean" > "$tmp/scripts/check.lean"
  cat "$tmp/step.lean" >> "$tmp/scripts/check.lean"
  fixture_lean -DwarningAsError=true scripts/check.lean > "$tmp/check.log" 2>&1 || status=$?
  grep -E "^($coverage_lines)|^  [a-z]" "$tmp/check.log" > "$tmp/got" || true
  if [ "$#" -gt 0 ]; then printf '%s\n' "$@"; fi > "$tmp/want"
  if { [ "$expected" = pass ] && [ "$status" -ne 0 ]; } || \
     { [ "$expected" = fail ] && [ "$status" -eq 0 ]; } || ! cmp -s "$tmp/want" "$tmp/got"; then
    cat "$tmp/check.log"
    echo "FAIL [$name]: expected $expected, got exit $status; coverage lines differ:"
    diff "$tmp/want" "$tmp/got" || true
    fail=1
    return
  fi
  echo "PASS [$name]"
}
F=TDA.CoverageFixture

reset
run_case accepted pass 'COMPARATOR COVERAGE BACKLOG — 0 not-yet-authored' \
  'COMPARATOR COVERAGE OK — 7 headline: 1 reference, 1 statement-only, 5 exempt'

# Statement-only targets cover a headline only when the alias has the production theorem's type.
statement_contract plain
run_case statement_unlisted fail "UNCOVERED: $F.pending" \
  "UNLISTED STATEMENT-ONLY TARGET: ComparatorStatement.$F.plain"
reset
contract covered pending
run_case statement_duplicate_form fail \
  "COMPARATOR COVERAGE INPUT ERROR: $F.pending is targeted in both Comparator forms"
reset
sed -i 's/(y : β) : y = y/(y : β) : True/' \
  "$tmp/ComparatorStatements/Challenge/Fixture.lean"
fixture_lean -o "$tmp/ComparatorStatements/Challenge/Fixture.olean" \
  "$tmp/ComparatorStatements/Challenge/Fixture.lean" > "$tmp/compile.log" 2>&1
fixture_lean -o "$tmp/ComparatorStatements/Challenge.olean" \
  "$tmp/ComparatorStatements/Challenge.lean" >> "$tmp/compile.log" 2>&1
run_case statement_type_mismatch fail \
  'STATEMENT TYPE MISMATCH: ComparatorStatement.TDA.CoverageFixture.pending does not have the type of TDA.CoverageFixture.pending'
sed -i 's/(y : β) : True/(y : β) : y = y/' \
  "$tmp/ComparatorStatements/Challenge/Fixture.lean"
fixture_lean -o "$tmp/ComparatorStatements/Challenge/Fixture.olean" \
  "$tmp/ComparatorStatements/Challenge/Fixture.lean" > "$tmp/compile.log" 2>&1
fixture_lean -o "$tmp/ComparatorStatements/Challenge.olean" \
  "$tmp/ComparatorStatements/Challenge.lean" >> "$tmp/compile.log" 2>&1
reset

list "${headlines[@]}" plain
run_case uncovered fail "UNCOVERED: $F.plain"

list "${headlines[@]}" plain
for reason in private-closure auto-universe definition-not-theorem; do
  exemptions "${exempt[@]}" "plain:$reason"
  case "$reason" in
    private-closure)
      why='reason private-closure, but Comparator would compare no private constant for it' ;;
    auto-universe)
      why='reason auto-universe, but no project constant it reaches has a universe parameter u_N' ;;
    definition-not-theorem) why='reason definition-not-theorem, but it is a theorem' ;;
  esac
  run_case "stale_$reason" fail "STALE EXEMPTION: $F.plain" "  $why"
done
reset

exemptions privateClosure:private-closure viaTheorem:private-closure \
  viaOpaque:private-closure autoUniverse:auto-universe notTheorem:not-yet-authored
run_case kind_not_theorem fail "STALE EXEMPTION: $F.notTheorem" \
  '  not a theorem, so its reason must be definition-not-theorem, not not-yet-authored'
reset

exemptions "${exempt[@]}" plain:not-yet-authored
run_case stale_unlisted fail "STALE EXEMPTION: $F.plain" '  not a listed headline result'

list "${headlines[@]}" absent
exemptions "${exempt[@]}" absent:not-yet-authored
run_case stale_absent fail "UNKNOWN HEADLINE: $F.absent" "STALE EXEMPTION: $F.absent" \
  '  not in the environment'
# With a partial environment an absent name is left to the full gate.
run_case partial_unresolved pass --partial "COMPARATOR COVERAGE UNRESOLVED: $F.absent"
reset

exemptions "${exempt[@]}" covered:not-yet-authored
run_case stale_target fail "STALE EXEMPTION: $F.covered" '  already a Comparator contract target'
reset

contract covered plain
run_case unlisted_target fail "UNLISTED CONTRACT TARGET: $F.plain"
reset

# A definition as a contract target (its pin makes the contract one the wrapper accepts).
echo "#print axioms $F.notTheorem" > "$tmp/scripts/print_axioms/Target.lean"
contract covered notTheorem
exemptions privateClosure:private-closure viaTheorem:private-closure \
  viaOpaque:private-closure autoUniverse:auto-universe
run_case target_not_theorem fail "NOT A THEOREM: $F.notTheorem"
rm "$tmp/scripts/print_axioms/Target.lean"
reset

# An input error suppresses the comparison lines (here: UNCOVERED for plain).
list "${headlines[@]}" plain
rm "$tmp/comparator.json"
run_case input_error fail \
  "COMPARATOR COVERAGE INPUT ERROR: comparator.json: cannot read: No such file or directory"
reset

# A snapshot without names, as only a damaged step could hand over, fails in Lean as well.
no_names='s/^def headlines : Array String := .*/def headlines : Array String := #[]/'
run_case empty_snapshot fail --edit "$no_names" \
  'COMPARATOR COVERAGE INPUT ERROR: docs/api.md: the headline list is empty'

# The Frontier package: a fixture TDAFrontier module under frontier/, whose statement-only
# contract covers one headline, as `scripts/check-axiom-coverage.sh --frontier` runs it.
fr="$tmp/frontier"
mkdir -p "$fr/TDAFrontier" "$fr/scripts/print_axioms" "$fr/scripts/comparator" \
  "$fr/FrontierComparatorStatements/Challenge"
printf '%s\n' 'import TDAFrontier.CoverageFixture' > "$fr/TDAFrontier.lean"
cat > "$fr/TDAFrontier/CoverageFixture.lean" <<'LEAN'
import TDA.CoverageFixture
namespace TDA.FrontierFixture
theorem reached : TDA.CoverageFixture.notTheorem = 2 := rfl
theorem pending : (2 : Nat) = 2 := rfl
end TDA.FrontierFixture
LEAN
cat > "$fr/FrontierComparatorStatements/Challenge/Fixture.lean" <<'LEAN'
import TDAFrontier.CoverageFixture
namespace ComparatorStatement.TDA.FrontierFixture
theorem reached : TDA.CoverageFixture.notTheorem = 2 := by sorry
end ComparatorStatement.TDA.FrontierFixture
LEAN
printf 'import FrontierComparatorStatements.Challenge.Fixture\n' \
  > "$fr/FrontierComparatorStatements/Challenge.lean"
printf '%s\n' 'import TDAFrontier' '#print axioms TDA.FrontierFixture.reached' \
  '#print axioms TDA.FrontierFixture.pending' > "$fr/scripts/print_axioms/Fixture.lean"
printf '%s\n' '{"challenge_module": "FrontierComparatorStatements.Challenge",' \
  '"solution_module": "FrontierComparatorStatements.Solution",' \
  '"definition_names": [], "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],' \
  '"theorem_names": ["ComparatorStatement.TDA.FrontierFixture.reached"]}' \
  > "$fr/comparator-statements.json"
frontier_lean() {
  (cd "$fr" && LEAN_PATH="$fr:$tmp${base_lean_path:+:$base_lean_path}" \
    "$ROOT/scripts/lean.sh" lean "$@")
}
if ! frontier_lean -o TDAFrontier/CoverageFixture.olean TDAFrontier/CoverageFixture.lean \
     > "$tmp/compile.log" 2>&1 || \
   ! frontier_lean -o TDAFrontier.olean TDAFrontier.lean >> "$tmp/compile.log" 2>&1 || \
   ! frontier_lean -o FrontierComparatorStatements/Challenge/Fixture.olean \
     FrontierComparatorStatements/Challenge/Fixture.lean >> "$tmp/compile.log" 2>&1 || \
   ! frontier_lean -o FrontierComparatorStatements/Challenge.olean \
     FrontierComparatorStatements/Challenge.lean >> "$tmp/compile.log" 2>&1; then
  cat "$tmp/compile.log" >&2
  echo 'FAIL: Frontier fixture did not compile' >&2
  exit 1
fi
frontier_list() {  # frontier_list <name>...: frontier/README.md naming the arguments
  { printf '%s\n' '# Fixture' '' '<!-- headline-results:begin -->'
    for n in "$@"; do printf -- '- `TDA.FrontierFixture.%s`\n' "$n"; done
    printf '%s\n' '<!-- headline-results:end -->'
  } > "$fr/README.md"
}
frontier_exemptions() {  # frontier_exemptions <name>...: not-yet-authored exemptions
  local first=1 n
  { printf '['
    for n in "$@"; do
      [ "$first" = 1 ] || printf ','
      first=0
      printf '{"name": "TDA.FrontierFixture.%s", "reason": "not-yet-authored", ' "$n"
      printf '"detail": "fixture", "issue": 1}'
    done
    printf ']\n'; } > "$fr/scripts/comparator/exemptions.json"
}
# run_frontier_case <name> <pass|fail> <line>...: as run_case, for the Frontier package.
run_frontier_case() {
  local name="$1" expected="$2" status=0
  shift 2
  python3 -I -B "$ROOT/scripts/lib/comparator-coverage.py" step --package frontier \
    --repo "$tmp" --out-lean "$tmp/step.lean"
  awk '{ if ($0 == "import TDA") print "import TDAFrontier\nimport FrontierComparatorStatements.Challenge"; else print }' \
    "$ROOT/scripts/check_axiom_coverage.lean" > "$fr/scripts/check.lean"
  cat "$tmp/step.lean" >> "$fr/scripts/check.lean"
  TDA_COVERAGE_LIBRARY=TDAFrontier frontier_lean -DwarningAsError=true scripts/check.lean \
    > "$tmp/check.log" 2>&1 || status=$?
  rm "$fr/scripts/check.lean"
  grep -E "^($coverage_lines)|^  [a-z]" "$tmp/check.log" > "$tmp/got" || true
  if [ "$#" -gt 0 ]; then printf '%s\n' "$@"; fi > "$tmp/want"
  if { [ "$expected" = pass ] && [ "$status" -ne 0 ]; } || \
     { [ "$expected" = fail ] && [ "$status" -eq 0 ]; } || ! cmp -s "$tmp/want" "$tmp/got"; then
    cat "$tmp/check.log"
    echo "FAIL [frontier_$name]: expected $expected, got exit $status; coverage lines differ:"
    diff "$tmp/want" "$tmp/got" || true
    fail=1
    return
  fi
  echo "PASS [frontier_$name]"
}
frontier_list reached pending
frontier_exemptions pending
run_frontier_case accepted pass 'COMPARATOR COVERAGE BACKLOG — 1 not-yet-authored' \
  'COMPARATOR COVERAGE OK — 2 headline: 0 reference, 1 statement-only, 1 exempt'
# Seeded: a Frontier headline that is neither a target nor exempt.
frontier_exemptions
run_frontier_case uncovered fail 'UNCOVERED: TDA.FrontierFixture.pending'
# Seeded: a statement-only target that is not a listed Frontier headline.
frontier_list pending
frontier_exemptions pending
run_frontier_case statement_unlisted fail \
  'UNLISTED STATEMENT-ONLY TARGET: ComparatorStatement.TDA.FrontierFixture.reached'
# Seeded: a Frontier alias whose statement is not the production statement.
frontier_list reached pending
frontier_exemptions pending
frontier_alias="$fr/FrontierComparatorStatements/Challenge/Fixture.lean"
sed -i 's/theorem reached : TDA.CoverageFixture.notTheorem = 2 := by sorry/theorem reached : True := by sorry/' \
  "$frontier_alias"
frontier_compile_alias() {
  frontier_lean -o FrontierComparatorStatements/Challenge/Fixture.olean \
    FrontierComparatorStatements/Challenge/Fixture.lean > "$tmp/compile.log" 2>&1 &&
  frontier_lean -o FrontierComparatorStatements/Challenge.olean \
    FrontierComparatorStatements/Challenge.lean >> "$tmp/compile.log" 2>&1 || {
    cat "$tmp/compile.log" >&2
    echo 'FAIL: Frontier alias fixture did not compile' >&2
    exit 1
  }
}
frontier_compile_alias
run_frontier_case statement_type_mismatch fail \
  'STATEMENT TYPE MISMATCH: ComparatorStatement.TDA.FrontierFixture.reached does not have the type of TDA.FrontierFixture.reached'
sed -i 's/theorem reached : True := by sorry/theorem reached : TDA.CoverageFixture.notTheorem = 2 := by sorry/' \
  "$frontier_alias"
frontier_compile_alias

if [ "$fail" -ne 0 ]; then exit 1; fi
echo 'Comparator coverage self-test OK'
