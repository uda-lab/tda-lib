#!/usr/bin/env bash
# Seeded test of the statement-closure record walk and its fail-closed comparison.
set -euo pipefail
unset TDA_COVERAGE_LIBRARY TDA_PIN_ADVISORY_BASE
ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$ROOT"
if [ "$#" -ne 0 ]; then
  echo 'usage: scripts/test-comparator-closure.sh' >&2
  exit 64
fi

mkdir -p "$ROOT/.agents/scratch"
tmp="$(mktemp -d "$ROOT/.agents/scratch/comparator-closure-test.XXXXXX")"
trap 'rm -rf -- "$tmp"' EXIT
mkdir -p "$tmp/scripts/lib" "$tmp/scripts/comparator" "$tmp/TDA" \
  "$tmp/ComparatorStatements/Challenge"
cp scripts/lib/comparator-closure-record.py scripts/lib/comparator-closure-record-body.lean \
  scripts/lib/comparator-coverage-body.lean "$tmp/scripts/lib/"

cat > "$tmp/comparator-statements.json" <<'JSON'
{
  "challenge_module": "ComparatorStatements.Challenge",
  "solution_module": "ComparatorStatements.Solution",
  "theorem_names": [
    "ComparatorStatement.TDA.CoverageFixture.target",
    "ComparatorStatement.TDA.CoverageFixture.hashTarget",
    "ComparatorStatement.TDA.CoverageFixture.proofTarget",
    "ComparatorStatement.TDA.CoverageFixture.privateTarget",
    "ComparatorStatement.TDA.CoverageFixture.generatedTarget"
  ],
  "definition_names": [],
  "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"]
}
JSON

write_fixture() {
  cat > "$tmp/TDA/CoverageFixture.lean" <<'LEAN'
namespace TDA.CoverageFixture

def stableDep : Nat := 1
def otherDep : Nat := 2
def binderDep : ∀ {n : Nat}, Nat := fun {n} => n
def renamedDep : Nat → Nat := fun x => x
def literalDep : Nat := 1
def hashLinked := (stableDep, literalDep, renamedDep, @binderDep)
def linked : Nat := stableDep
private def hidden : Nat := 7
def privateUsesHidden : Nat := hidden

theorem helper (n : Nat) : n = n := by
  have h : n = n := rfl
  exact h

def theoremUse : {n : Nat // n = n} := ⟨0, helper 0⟩

def generatedRec (n : Nat) : Nat :=
  if h : n = 0 then 0 else generatedRec (n - 1)
termination_by n
decreasing_by omega

theorem target : linked = linked := rfl
theorem hashTarget : hashLinked = hashLinked := rfl
theorem proofTarget : theoremUse = theoremUse := rfl
theorem privateTarget : privateUsesHidden = privateUsesHidden := rfl
theorem generatedTarget : generatedRec 0 = 0 := by simp [generatedRec]

end TDA.CoverageFixture
LEAN
  cat > "$tmp/ComparatorStatements/Challenge/Fixture.lean" <<'LEAN'
import TDA.CoverageFixture

namespace ComparatorStatement.TDA.CoverageFixture

theorem target : TDA.CoverageFixture.linked = TDA.CoverageFixture.linked := by sorry
theorem hashTarget : TDA.CoverageFixture.hashLinked = TDA.CoverageFixture.hashLinked := by sorry
theorem proofTarget : TDA.CoverageFixture.theoremUse = TDA.CoverageFixture.theoremUse := by sorry
theorem privateTarget : TDA.CoverageFixture.privateUsesHidden =
    TDA.CoverageFixture.privateUsesHidden := by sorry
theorem generatedTarget : TDA.CoverageFixture.generatedRec 0 = 0 := by sorry

end ComparatorStatement.TDA.CoverageFixture
LEAN
  cat > "$tmp/TDA.lean" <<'LEAN'
import TDA.CoverageFixture
LEAN
  cat > "$tmp/ComparatorStatements/Challenge.lean" <<'LEAN'
import ComparatorStatements.Challenge.Fixture
LEAN
}

base_lean_path="$("$ROOT/scripts/lean.sh" lake env printenv LEAN_PATH)"
fixture_lean() {
  LEAN_PATH="$tmp${base_lean_path:+:$base_lean_path}" "$ROOT/scripts/lean.sh" lean "$@"
}
compile_fixture() {
  if ! fixture_lean -o "$tmp/TDA/CoverageFixture.olean" "$tmp/TDA/CoverageFixture.lean" \
      >"$tmp/compile.log" 2>&1 || \
     ! fixture_lean -o "$tmp/TDA.olean" "$tmp/TDA.lean" >>"$tmp/compile.log" 2>&1 || \
     ! fixture_lean -o "$tmp/ComparatorStatements/Challenge/Fixture.olean" \
       "$tmp/ComparatorStatements/Challenge/Fixture.lean" >>"$tmp/compile.log" 2>&1 || \
     ! fixture_lean -o "$tmp/ComparatorStatements/Challenge.olean" \
       "$tmp/ComparatorStatements/Challenge.lean" >>"$tmp/compile.log" 2>&1; then
    cat "$tmp/compile.log" >&2
    echo 'FAIL: closure fixture did not compile' >&2
    exit 1
  fi
}
render_and_run() {
  python3 -I -B "$tmp/scripts/lib/comparator-closure-record.py" render \
    --repo "$tmp" --out "$tmp/closure.lean"
  if ! fixture_lean "$tmp/closure.lean" >"$tmp/closure.out" 2>"$tmp/closure.err"; then
    cat "$tmp/closure.err" >&2
    tail -n 40 "$tmp/closure.out" >&2
    echo 'FAIL: closure fixture Lean pass failed' >&2
    exit 1
  fi
}
record_update() {
  python3 -I -B "$tmp/scripts/lib/comparator-closure-record.py" update \
    --repo "$tmp" --output "$tmp/closure.out" >/dev/null
}
record_check() {
  python3 -I -B "$tmp/scripts/lib/comparator-closure-record.py" check \
    --repo "$tmp" --output "$tmp/closure.out"
}
expect_check_failure() {
  local label="$1" expected="$2" status=0
  if record_check >"$tmp/check.log" 2>&1; then status=0; else status=$?; fi
  if [ "$status" -eq 0 ] || ! grep -Fq "$expected" "$tmp/check.log"; then
    cat "$tmp/check.log" >&2
    echo "FAIL [$label]: expected closure check to fail with $expected" >&2
    exit 1
  fi
  echo "PASS [$label]"
}

write_fixture
compile_fixture
render_and_run
record_update
if ! grep -Fq $'hidden\tdefinition, private\t' "$tmp/closure.out"; then
  grep -E 'private|hidden|privateUsesHidden' "$tmp/closure.out" >&2 || true
  echo 'FAIL [private declaration]: private closure declaration missing from the record walk' >&2
  exit 1
fi
if ! grep -Fq '_proof_' "$tmp/closure.out"; then
  echo 'FAIL [generated proof auxiliary]: no generated _proof_n reached by the fixture closure' >&2
  exit 1
fi
echo 'PASS [private declaration and generated _proof_n]'

# Hashes ignore source binder names but retain binder kinds and all literal value bits.
python3 - "$tmp/TDA/CoverageFixture.lean" <<'PY'
import pathlib, sys
path = pathlib.Path(sys.argv[1])
text = path.read_text()
old = 'def binderDep : ∀ {n : Nat}, Nat := fun {n} => n'
new = 'def binderDep : ∀ (n : Nat), Nat := fun n => n'
assert text.count(old) == 1
path.write_text(text.replace(old, new))
PY
compile_fixture
render_and_run
expect_check_failure binder_kind 'TDA.CoverageFixture.binderDep (definition): type hash'

write_fixture
compile_fixture
render_and_run
record_update
python3 - "$tmp/TDA/CoverageFixture.lean" <<'PY'
import pathlib, sys
path = pathlib.Path(sys.argv[1])
text = path.read_text()
old = 'def renamedDep : Nat → Nat := fun x => x'
new = 'def renamedDep : Nat → Nat := fun renamed => renamed'
assert text.count(old) == 1
path.write_text(text.replace(old, new))
PY
compile_fixture
render_and_run
if ! record_check >"$tmp/check.log" 2>&1; then
  cat "$tmp/check.log" >&2
  echo 'FAIL [bound-variable rename]: alpha-renaming changed the closure record' >&2
  exit 1
fi
echo 'PASS [bound-variable rename ignored]'

write_fixture
compile_fixture
render_and_run
record_update
sed -i 's/def literalDep : Nat := 1/def literalDep : Nat := 2/' "$tmp/TDA/CoverageFixture.lean"
compile_fixture
render_and_run
expect_check_failure literal_change 'TDA.CoverageFixture.literalDep (definition): value hash'

# A changed definition body is detected by the value hash.
sed -i 's/def stableDep : Nat := 1/def stableDep : Nat := 3/' "$tmp/TDA/CoverageFixture.lean"
compile_fixture
render_and_run
expect_check_failure definition_body 'value hash'

# The theorem proof changes structurally, but its closure record stores only its type.
write_fixture
sed -i 's/exact h/exact Eq.trans h rfl/' "$tmp/TDA/CoverageFixture.lean"
compile_fixture
render_and_run
record_update
sed -i 's/exact Eq.trans h rfl/exact h/' "$tmp/TDA/CoverageFixture.lean"
compile_fixture
render_and_run
if ! record_check >"$tmp/check.log" 2>&1; then
  cat "$tmp/check.log" >&2
  echo 'FAIL [theorem proof change]: theorem proof changed the statement closure record' >&2
  exit 1
fi
echo 'PASS [theorem proof change ignored]'

# Adding and then removing a dependency emits NEW and STALE for the declaration.
write_fixture
compile_fixture
render_and_run
record_update
sed -i 's/def linked : Nat := stableDep/def linked : Nat := stableDep + otherDep/' "$tmp/TDA/CoverageFixture.lean"
compile_fixture
render_and_run
expect_check_failure new_dependency 'COMPARATOR CLOSURE NEW: TDA.CoverageFixture.otherDep'
record_update
sed -i 's/def linked : Nat := stableDep + otherDep/def linked : Nat := stableDep/' "$tmp/TDA/CoverageFixture.lean"
compile_fixture
render_and_run
expect_check_failure removed_dependency 'COMPARATOR CLOSURE STALE: TDA.CoverageFixture.otherDep'

# The Frontier package: its record contains the TDA and TDAFrontier declarations its targets
# reach, and a changed TDAFrontier definition fails the check.
write_fixture
mkdir -p "$tmp/frontier/scripts/comparator" "$tmp/frontier/TDAFrontier" \
  "$tmp/frontier/FrontierComparatorStatements/Challenge"
cat > "$tmp/frontier/comparator-statements.json" <<'JSON'
{
  "challenge_module": "FrontierComparatorStatements.Challenge",
  "solution_module": "FrontierComparatorStatements.Solution",
  "theorem_names": ["ComparatorStatement.TDA.FrontierFixture.frontierTarget"],
  "definition_names": [],
  "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"]
}
JSON
write_frontier_fixture() {
  cat > "$tmp/frontier/TDAFrontier/FrontierFixture.lean" <<'LEAN'
import TDA.CoverageFixture

namespace TDA.FrontierFixture

def frontierDep : Nat := TDA.CoverageFixture.stableDep + 1

theorem frontierTarget : frontierDep = frontierDep := rfl

end TDA.FrontierFixture
LEAN
  cat > "$tmp/frontier/TDAFrontier.lean" <<'LEAN'
import TDAFrontier.FrontierFixture
LEAN
  cat > "$tmp/frontier/FrontierComparatorStatements/Challenge/Fixture.lean" <<'LEAN'
import TDAFrontier.FrontierFixture

namespace ComparatorStatement.TDA.FrontierFixture

theorem frontierTarget :
    TDA.FrontierFixture.frontierDep = TDA.FrontierFixture.frontierDep := by sorry

end ComparatorStatement.TDA.FrontierFixture
LEAN
  cat > "$tmp/frontier/FrontierComparatorStatements/Challenge.lean" <<'LEAN'
import FrontierComparatorStatements.Challenge.Fixture
LEAN
}
frontier_lean() {
  LEAN_PATH="$tmp/frontier:$tmp${base_lean_path:+:$base_lean_path}" \
    "$ROOT/scripts/lean.sh" lean "$@"
}
compile_frontier_fixture() {
  local module
  for module in TDAFrontier/FrontierFixture TDAFrontier \
      FrontierComparatorStatements/Challenge/Fixture FrontierComparatorStatements/Challenge; do
    if ! frontier_lean -o "$tmp/frontier/$module.olean" "$tmp/frontier/$module.lean" \
        >>"$tmp/compile.log" 2>&1; then
      cat "$tmp/compile.log" >&2
      echo 'FAIL: Frontier closure fixture did not compile' >&2
      exit 1
    fi
  done
}
frontier_record() {
  local command="$1"
  shift
  python3 -I -B "$tmp/scripts/lib/comparator-closure-record.py" "$command" --lake-package frontier \
    --repo "$tmp" "$@"
}
frontier_render_and_run() {
  frontier_record render --out "$tmp/frontier-closure.lean"
  if ! frontier_lean "$tmp/frontier-closure.lean" >"$tmp/frontier-closure.out" \
      2>"$tmp/frontier-closure.err"; then
    cat "$tmp/frontier-closure.err" >&2
    tail -n 40 "$tmp/frontier-closure.out" >&2
    echo 'FAIL: Frontier closure fixture Lean pass failed' >&2
    exit 1
  fi
}
compile_fixture
write_frontier_fixture
compile_frontier_fixture
frontier_render_and_run
frontier_record update --output "$tmp/frontier-closure.out" >/dev/null
frontier_closure_record="$tmp/frontier/scripts/comparator/closure-record.tsv"
for name in TDA.FrontierFixture.frontierDep TDA.CoverageFixture.stableDep; do
  if ! grep -q "^$name"$'\t' "$frontier_closure_record"; then
    cat "$frontier_closure_record" >&2
    echo "FAIL [frontier record]: $name is missing from the Frontier closure record" >&2
    exit 1
  fi
done
if [ -e "$tmp/scripts/comparator/closure-record.tsv" ] \
    && grep -q '^TDA.FrontierFixture' "$tmp/scripts/comparator/closure-record.tsv"; then
  echo 'FAIL [frontier record]: the Frontier walk wrote to the root closure record' >&2
  exit 1
fi
if ! frontier_record check --output "$tmp/frontier-closure.out" >"$tmp/check.log" 2>&1; then
  cat "$tmp/check.log" >&2
  echo 'FAIL [frontier record]: an unchanged Frontier closure failed its check' >&2
  exit 1
fi
echo 'PASS [frontier record holds TDA and TDAFrontier declarations]'
sed -i 's/def frontierDep : Nat := TDA.CoverageFixture.stableDep + 1/def frontierDep : Nat := TDA.CoverageFixture.stableDep + 2/' \
  "$tmp/frontier/TDAFrontier/FrontierFixture.lean"
compile_frontier_fixture
frontier_render_and_run
status=0
frontier_record check --output "$tmp/frontier-closure.out" >"$tmp/check.log" 2>&1 || status=$?
if [ "$status" -eq 0 ] \
    || ! grep -Fq 'TDA.FrontierFixture.frontierDep (definition): value hash' "$tmp/check.log" \
    || ! grep -Fq 'scripts/check-comparator-closure.sh --frontier update' "$tmp/check.log"; then
  cat "$tmp/check.log" >&2
  echo 'FAIL [frontier value change]: expected the Frontier closure check to fail with a value hash' >&2
  exit 1
fi
echo 'PASS [frontier value change]'

echo 'Comparator closure record self-test OK'
