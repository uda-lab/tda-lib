#!/usr/bin/env bash
set -euo pipefail
ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$ROOT"
tmp="$(mktemp -d "$ROOT/.agents/scratch/all-declaration-sorry.XXXXXX")"
trap 'rm -rf -- "$tmp"' EXIT
mkdir -p "$tmp/TDA" "$tmp/scripts/print_axioms" "$tmp/scripts"
cp scripts/check_axiom_coverage.lean "$tmp/scripts/"
printf '%s\n' 'import Lean' 'import TDA.AxiomAuditFixture' > "$tmp/TDA.lean"
printf '%s\n' 'import TDA' > "$tmp/scripts/print_axioms/Fixture.lean"
base_lean_path="$("$ROOT/scripts/lean.sh" lake env printenv LEAN_PATH)"
fixture_lean() {
  (cd "$tmp" && LEAN_PATH="$tmp${base_lean_path:+:$base_lean_path}" "$ROOT/scripts/lean.sh" lean "$@")
}

cat > "$tmp/TDA/AxiomAuditFixture.lean" <<'LEAN'
import Lean
namespace AxiomAuditFixture
def stopDef : Nat := by
  stop
  exact 0
class StopClass where
  value : Nat
instance stopInstance : StopClass where
  value := by
    stop
    exact 0
syntax "generatedSorry" : term
macro_rules
  | `(generatedSorry) => `(by stop rfl)
def viaMacro : Nat := generatedSorry
def markedHole : Nat := by sorry -- ALLOW_SORRY: #1904 exact fixture marker
def adjacentHole : Nat := by
  stop
  exact 0
end AxiomAuditFixture
LEAN
if ! fixture_lean -o TDA/AxiomAuditFixture.olean TDA/AxiomAuditFixture.lean > "$tmp/compile.log" 2>&1 || \
   ! fixture_lean -o TDA.olean TDA.lean >> "$tmp/compile.log" 2>&1; then
  cat "$tmp/compile.log" >&2
  echo 'FAIL [all-declarations]: fixture did not compile' >&2
  exit 1
fi
fixture_lean -DwarningAsError=true scripts/check_axiom_coverage.lean > "$tmp/before.log" 2>&1
grep -Fq 'COVERAGE OK — 0 public theorems, all pinned' "$tmp/before.log"
bash scripts/lib/write-sorry-markers.sh "$tmp" TDA "$tmp/markers.tsv"
{
  printf '%s\n' 'import TDA' 'import Lean.Util.CollectAxioms'
  cat scripts/lib/all-declarations-sorry-audit.lean
} > "$tmp/AllDeclarationAudit.lean"
status=0
(cd "$tmp" && LEAN_PATH="$tmp${base_lean_path:+:$base_lean_path}" \
  TDA_SORRY_AUDIT_LIBRARY=TDA TDA_SORRY_AUDIT_MARKERS_FILE="$tmp/markers.tsv" \
  "$ROOT/scripts/lean.sh" lean AllDeclarationAudit.lean) > "$tmp/after.log" 2>&1 || status=$?
if [ "$status" -eq 0 ]; then
  cat "$tmp/after.log" >&2
  echo 'FAIL [all-declarations]: old checker fixtures unexpectedly passed the new audit' >&2
  exit 1
fi
for name in stopDef stopInstance viaMacro adjacentHole; do
  grep -Fq "AxiomAuditFixture.$name contains direct sorryAx" "$tmp/after.log" || {
    cat "$tmp/after.log" >&2
    echo "FAIL [all-declarations]: missing direct-use failure for $name" >&2
    exit 1
  }
done
if grep -Fq 'AxiomAuditFixture.markedHole contains direct sorryAx' "$tmp/after.log"; then
  cat "$tmp/after.log" >&2
  echo 'FAIL [all-declarations]: a marked declaration was rejected' >&2
  exit 1
fi
echo 'PASS [all-declarations]: stop in def, stop in instance, macro-produced sorryAx and adjacent unmarked hole fail; exact marker stays scoped'

# The selective body must run the same scan for its named modules and marker map.
mkdir -p "$tmp/.agents/scratch"
printf '%s\n' 'TDA.AxiomAuditFixture' > "$tmp/.agents/scratch/incremental-audit-scope.txt"
{
  printf '%s\n' 'import TDA'
  cat scripts/lib/incremental-audit-body.lean
  cat scripts/lib/all-declarations-sorry-audit.lean
} > "$tmp/IncrementalAudit.lean"
status=0
(cd "$tmp" && LEAN_PATH="$tmp${base_lean_path:+:$base_lean_path}" \
  TDA_SORRY_AUDIT_LIBRARY=TDA TDA_SORRY_AUDIT_MARKERS_FILE="$tmp/markers.tsv" \
  TDA_SORRY_AUDIT_SCOPE_FILE="$tmp/.agents/scratch/incremental-audit-scope.txt" \
  "$ROOT/scripts/lean.sh" lean IncrementalAudit.lean) > "$tmp/incremental.log" 2>&1 || status=$?
if [ "$status" -eq 0 ]; then
  cat "$tmp/incremental.log" >&2
  echo 'FAIL [incremental audit]: direct declaration fixtures escaped the selective scan' >&2
  exit 1
fi
for name in stopDef stopInstance viaMacro adjacentHole; do
  grep -Fq "AxiomAuditFixture.$name contains direct sorryAx" "$tmp/incremental.log" || {
    cat "$tmp/incremental.log" >&2
    echo "FAIL [incremental audit]: missing direct-use failure for $name" >&2
    exit 1
  }
done
echo 'PASS [incremental audit]: scoped declarations receive the same direct-use check'

# The Comparator exception reads exact theorem names from the contract target file.
comp="$tmp/comparator"
mkdir -p "$comp/ComparatorChallenge"
printf '%s\n' 'import ComparatorChallenge.Reference' > "$comp/ComparatorChallenge.lean"
cat > "$comp/ComparatorChallenge/Reference.lean" <<'LEAN'
import Lean
namespace TDA.Probability
theorem contractTarget : True := by sorry
end TDA.Probability
LEAN
printf '%s\n' 'TDA.Probability.contractTarget' > "$comp/targets.txt"
bash scripts/lib/write-sorry-markers.sh "$comp" ComparatorChallenge "$comp/markers.tsv"
{
  printf '%s\n' 'import ComparatorChallenge' 'import Lean.Util.CollectAxioms'
  cat scripts/lib/all-declarations-sorry-audit.lean
} > "$comp/AllDeclarationAudit.lean"
comp_lean() {
  (cd "$comp" && LEAN_PATH="$comp:$base_lean_path" \
    TDA_SORRY_AUDIT_LIBRARY=ComparatorChallenge \
    TDA_SORRY_AUDIT_MARKERS_FILE="$comp/markers.tsv" \
    TDA_SORRY_AUDIT_COMPARATOR_TARGETS_FILE="$comp/targets.txt" \
    "$ROOT/scripts/lean.sh" lean "$@")
}
if ! comp_lean -o ComparatorChallenge/Reference.olean ComparatorChallenge/Reference.lean > "$tmp/comparator-compile.log" 2>&1 || \
   ! comp_lean -o ComparatorChallenge.olean ComparatorChallenge.lean >> "$tmp/comparator-compile.log" 2>&1; then
  cat "$tmp/comparator-compile.log" >&2
  echo 'FAIL [Comparator exception]: target fixture did not compile' >&2
  exit 1
fi
comp_lean AllDeclarationAudit.lean > "$tmp/comparator-pass.log" 2>&1 || {
  cat "$tmp/comparator-pass.log" >&2
  echo 'FAIL [Comparator exception]: exact whole-proof target was not permitted' >&2
  exit 1
}
if ! grep -Fq '1 Comparator contract exception(s), 0 failure(s)' "$tmp/comparator-pass.log"; then
  cat "$tmp/comparator-pass.log" >&2
  echo 'FAIL [Comparator exception]: target pass did not report exactly one exception' >&2
  exit 1
fi
cat >> "$comp/ComparatorChallenge/Reference.lean" <<'LEAN'
namespace TDA.Probability
class HiddenClass where
  value : Nat
def hiddenHelper : Nat := by
  stop
  exact 0
theorem hiddenLemma : True := by
  stop
  trivial
theorem nonTargetTheorem : True := by sorry
instance hiddenInstance : HiddenClass where
  value := by
    stop
    exact 0
def markedHidden : Nat := by sorry -- ALLOW_SORRY: #1904 must not authorize Comparator helpers
end TDA.Probability
LEAN
bash scripts/lib/write-sorry-markers.sh "$comp" ComparatorChallenge "$comp/markers.tsv"
if ! comp_lean -o ComparatorChallenge/Reference.olean ComparatorChallenge/Reference.lean > "$tmp/comparator-compile.log" 2>&1 || \
   ! comp_lean -o ComparatorChallenge.olean ComparatorChallenge.lean >> "$tmp/comparator-compile.log" 2>&1; then
  cat "$tmp/comparator-compile.log" >&2
  echo 'FAIL [Comparator exception]: non-target fixture did not compile' >&2
  exit 1
fi
status=0
comp_lean AllDeclarationAudit.lean > "$tmp/comparator-fail.log" 2>&1 || status=$?
if [ "$status" -eq 0 ] || \
   ! grep -Fq 'TDA.Probability.hiddenHelper contains direct sorryAx' "$tmp/comparator-fail.log" || \
   ! grep -Fq 'TDA.Probability.hiddenLemma contains direct sorryAx' "$tmp/comparator-fail.log" || \
   ! grep -Fq 'TDA.Probability.nonTargetTheorem contains direct sorryAx' "$tmp/comparator-fail.log" || \
   ! grep -Fq 'TDA.Probability.hiddenInstance contains direct sorryAx' "$tmp/comparator-fail.log" || \
   ! grep -Fq 'TDA.Probability.markedHidden contains direct sorryAx' "$tmp/comparator-fail.log" || \
   ! grep -Fq 'cannot authorize a non-target Comparator declaration' "$tmp/comparator-fail.log"; then
  cat "$tmp/comparator-fail.log" >&2
  echo 'FAIL [Comparator exception]: non-target definition escaped the audit' >&2
  exit 1
fi
echo 'PASS [Comparator exception]: exact whole-proof target is permitted; non-target definition, lemma, theorem, instance and marker fail'

# An empty Comparator target list is invalid input, never an implicit no-exception contract.
: > "$comp/targets.txt"
status=0
comp_lean AllDeclarationAudit.lean > "$tmp/comparator-empty-targets.log" 2>&1 || status=$?
if [ "$status" -eq 0 ] || ! grep -Fq 'the Comparator theorem target list is empty' "$tmp/comparator-empty-targets.log"; then
  cat "$tmp/comparator-empty-targets.log" >&2
  echo 'FAIL [malformed Comparator input]: empty target list did not fail closed' >&2
  exit 1
fi
echo 'PASS [malformed Comparator input]: empty target list fails closed'

# A malformed marker map is input failure, never an empty/clean authorization map.
printf '%s\n' 'malformed marker row' > "$tmp/bad-markers.tsv"
status=0
(cd "$tmp" && LEAN_PATH="$tmp${base_lean_path:+:$base_lean_path}" \
  TDA_SORRY_AUDIT_LIBRARY=TDA TDA_SORRY_AUDIT_MARKERS_FILE="$tmp/bad-markers.tsv" \
  "$ROOT/scripts/lean.sh" lean AllDeclarationAudit.lean) > "$tmp/malformed.log" 2>&1 || status=$?
if [ "$status" -eq 0 ] || ! grep -Fq 'could not read the all-declarations sorry marker map' "$tmp/malformed.log"; then
  cat "$tmp/malformed.log" >&2
  echo 'FAIL [malformed input]: marker map did not fail closed' >&2
  exit 1
fi
echo 'PASS [malformed input]: malformed marker map fails closed'
