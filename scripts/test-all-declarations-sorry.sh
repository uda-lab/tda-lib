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

# Dotted path components collapse distinct Lean source paths to the same dotted module name.
mkdir -p "$tmp/TDA/Dot.Name"
printf '%s\n' 'import Lean' 'def escaped : Nat := 0' > "$tmp/TDA/Dot.Name/Fixture.lean"
status=0
bash scripts/lib/write-sorry-markers.sh "$tmp" TDA "$tmp/dotted-markers.tsv" > "$tmp/dotted-path.log" 2>&1 || status=$?
if [ "$status" -eq 0 ] || ! grep -Fq 'paths containing dots before the .lean extension' "$tmp/dotted-path.log"; then
  cat "$tmp/dotted-path.log" >&2
  echo 'FAIL [marker ownership]: dotted source path did not fail closed' >&2
  exit 1
fi
echo 'PASS [marker ownership]: dotted source paths fail closed before module-name collisions'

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
printf '%s\n' 'ComparatorChallenge' 'ComparatorChallenge.Reference' > "$comp/expected-modules.txt"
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
    TDA_SORRY_AUDIT_EXPECTED_MODULES_FILE="$comp/expected-modules.txt" \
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

# Every ComparatorChallenge source must be imported by its audit root, even if it has no
# sorryAx of its own. An unimported source with a hole must not disappear from the scan.
cat > "$comp/ComparatorChallenge/Unloaded.lean" <<'LEAN'
import Lean
def unloadedHole : Nat := by
  stop
  exact 0
LEAN
comp_lean -o ComparatorChallenge/Unloaded.olean ComparatorChallenge/Unloaded.lean > "$tmp/comparator-unloaded-compile.log" 2>&1 || {
  cat "$tmp/comparator-unloaded-compile.log" >&2
  echo 'FAIL [Comparator modules]: unloaded source fixture did not compile' >&2
  exit 1
}
printf '%s\n' 'ComparatorChallenge' 'ComparatorChallenge.Reference' 'ComparatorChallenge.Unloaded' > "$comp/expected-modules.txt"
status=0
comp_lean AllDeclarationAudit.lean > "$tmp/comparator-unloaded.log" 2>&1 || status=$?
if [ "$status" -eq 0 ] || ! grep -Fq 'ComparatorChallenge/Unloaded.lean was not loaded' "$tmp/comparator-unloaded.log"; then
  cat "$tmp/comparator-unloaded.log" >&2
  echo 'FAIL [Comparator modules]: an unloaded source escaped the Comparator audit' >&2
  exit 1
fi
printf '%s\n' 'ComparatorChallenge' 'ComparatorChallenge.Reference' > "$comp/expected-modules.txt"
echo 'PASS [Comparator modules]: an unimported source fails with its source path'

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

# The Frontier statement-only solution has no exception: an unused helper whose proof was compiled
# as sorryAx fails, and every solution source must be loaded by the solution root.
sol="$tmp/frontier-solution"
mkdir -p "$sol/FrontierComparatorStatements/Solution"
printf '%s\n' 'import FrontierComparatorStatements.Solution.Target' \
  > "$sol/FrontierComparatorStatements/Solution.lean"
cat > "$sol/FrontierComparatorStatements/Solution/Target.lean" <<'LEAN'
import Lean
namespace ComparatorStatement.TDA.Fixture
theorem target : True := trivial
set_option debug.proofAsSorry true in
theorem unusedHelper : 1 + 1 = 2 := rfl
end ComparatorStatement.TDA.Fixture
LEAN
cat > "$sol/FrontierComparatorStatements/Solution/Unloaded.lean" <<'LEAN'
namespace ComparatorStatement.TDA.Fixture
theorem unloaded : True := trivial
end ComparatorStatement.TDA.Fixture
LEAN
: > "$sol/markers.tsv"
{
  printf '%s\n' 'import FrontierComparatorStatements.Solution' 'import Lean.Util.CollectAxioms'
  cat scripts/lib/all-declarations-sorry-audit.lean
} > "$sol/AllDeclarationAudit.lean"
sol_lean() {
  (cd "$sol" && unset TDA_SORRY_AUDIT_COMPARATOR_TARGETS_FILE &&
    LEAN_PATH="$sol:$base_lean_path" \
    TDA_SORRY_AUDIT_LIBRARY=FrontierComparatorStatements.Solution \
    TDA_SORRY_AUDIT_MARKERS_FILE="$sol/markers.tsv" \
    TDA_SORRY_AUDIT_EXPECTED_MODULES_FILE="$sol/expected-modules.txt" \
    "$ROOT/scripts/lean.sh" lean "$@")
}
printf '%s\n' FrontierComparatorStatements.Solution FrontierComparatorStatements.Solution.Target \
  > "$sol/expected-modules.txt"
if ! sol_lean -o FrontierComparatorStatements/Solution/Target.olean \
     FrontierComparatorStatements/Solution/Target.lean > "$tmp/solution-compile.log" 2>&1 || \
   ! sol_lean -o FrontierComparatorStatements/Solution/Unloaded.olean \
     FrontierComparatorStatements/Solution/Unloaded.lean >> "$tmp/solution-compile.log" 2>&1 || \
   ! sol_lean -o FrontierComparatorStatements/Solution.olean \
     FrontierComparatorStatements/Solution.lean >> "$tmp/solution-compile.log" 2>&1; then
  cat "$tmp/solution-compile.log" >&2
  echo 'FAIL [Frontier solution]: fixture did not compile' >&2
  exit 1
fi
status=0
sol_lean AllDeclarationAudit.lean > "$tmp/solution-fail.log" 2>&1 || status=$?
if [ "$status" -eq 0 ] || ! grep -Fq \
    'ComparatorStatement.TDA.Fixture.unusedHelper contains direct sorryAx without an exact ALLOW_SORRY marker' \
    "$tmp/solution-fail.log"; then
  cat "$tmp/solution-fail.log" >&2
  echo 'FAIL [Frontier solution]: a helper compiled as sorryAx escaped the solution audit' >&2
  exit 1
fi
printf '%s\n' FrontierComparatorStatements.Solution FrontierComparatorStatements.Solution.Target \
  FrontierComparatorStatements.Solution.Unloaded > "$sol/expected-modules.txt"
status=0
sol_lean AllDeclarationAudit.lean > "$tmp/solution-unloaded.log" 2>&1 || status=$?
if [ "$status" -eq 0 ] || ! grep -Fq \
    'FrontierComparatorStatements/Solution/Unloaded.lean was not loaded' \
    "$tmp/solution-unloaded.log"; then
  cat "$tmp/solution-unloaded.log" >&2
  echo 'FAIL [Frontier solution]: an unloaded solution source escaped the audit' >&2
  exit 1
fi
echo 'PASS [Frontier solution]: a sorryAx helper and an unloaded source fail the solution audit'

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

# A marker-only edit must invalidate the audit record even when the compiled artifact digest
# remains exactly the same.
python3 -B - "$ROOT/scripts/lib/incremental-cache.py" <<'PY'
import hashlib
import importlib.util
import sys

spec = importlib.util.spec_from_file_location("incremental_cache_fixture", sys.argv[1])
cache = importlib.util.module_from_spec(spec)
spec.loader.exec_module(cache)
common = (b"toolchain", b"manifest", b"tools", b"allowlist")
artifacts = {"TDA.Fixture": hashlib.sha256(b"unchanged olean").digest()}
closure = ["TDA.Fixture"]
before = cache.module_key(closure, common, artifacts, {"TDA.Fixture": b"17"})
after = cache.module_key(closure, common, artifacts, {})
if before == after:
    raise SystemExit("marker eligibility change reused the old module key")
print("PASS [incremental marker key]: marker-only eligibility change invalidates the same artifact key")
PY
