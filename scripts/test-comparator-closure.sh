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
  scripts/lib/comparator-closure-pretty-body.lean scripts/lib/comparator-coverage-body.lean \
  "$tmp/scripts/lib/"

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
def binderPair : (∀ {n : Nat}, Nat) × (Nat → Nat) :=
  (fun {n : Nat} => n, fun (n : Nat) => n)
def hashLinked := (stableDep, literalDep, renamedDep, @binderDep, binderPair)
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

python3 -I - "$tmp/scripts/lib/comparator-closure-record.py" <<'PY'
import importlib.util
import pathlib
import sys

path = pathlib.Path(sys.argv[1])
spec = importlib.util.spec_from_file_location("closure_record", path)
module = importlib.util.module_from_spec(spec)
sys.modules[spec.name] = module
spec.loader.exec_module(module)
script = module.pretty_script([
    "_private.TDA.Persistence.FaceOrderTemplate.0.TDA.Persistence.birthFaceIndex"
])
if "Lean.Name.num" not in script or "Lean.Name.str" not in script:
    raise SystemExit("private numeric name was not emitted with Name constructors")
print("PASS [private numeric name uses Lean Name constructors]")
PY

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
old = '(fun {n : Nat} => n, fun (n : Nat) => n)'
new = '(fun {n : Nat} => n, fun {n : Nat} => n)'
assert text.count(old) == 1
path.write_text(text.replace(old, new))
PY
compile_fixture
render_and_run
expect_check_failure binder_kind_cache_collision \
  'TDA.CoverageFixture.binderPair (definition): value hash'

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
sed -i 's/def literalDep : Nat := 2/def literalDep : Nat := 1/' "$tmp/TDA/CoverageFixture.lean"
compile_fixture
render_and_run
if ! record_check >"$tmp/check.log" 2>&1; then
  cat "$tmp/check.log" >&2
  echo 'FAIL [literal restore]: the fixture did not return to its recorded baseline' >&2
  exit 1
fi
echo 'PASS [literal fixture restored before definition-body mutation]'
sed -i 's/def stableDep : Nat := 1/def stableDep : Nat := 3/' "$tmp/TDA/CoverageFixture.lean"
compile_fixture
render_and_run
expect_check_failure definition_body \
  'TDA.CoverageFixture.stableDep (definition): value hash'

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

# Base worktrees get independent package directories and reject unavailable revisions offline.
python3 - "$tmp/scripts/lib/comparator-closure-record.py" "$tmp/base-preparation" <<'PY'
import importlib.util, json, pathlib, subprocess, sys
module_path, scratch = pathlib.Path(sys.argv[1]), pathlib.Path(sys.argv[2])
spec = importlib.util.spec_from_file_location("closure_record", module_path)
module = importlib.util.module_from_spec(spec)
sys.modules[spec.name] = module
spec.loader.exec_module(module)
repo = scratch / "repo"
source = repo / ".lake/packages/fake"
source.mkdir(parents=True)
subprocess.run(["git", "init", "-q", str(source)], check=True)
subprocess.run(["git", "-C", str(source), "config", "user.name", "fixture"], check=True)
subprocess.run(["git", "-C", str(source), "config", "user.email", "fixture@example.invalid"], check=True)
(source / "Fixture.lean").write_text("def fixtureValue : Nat := 1\n")
subprocess.run(["git", "-C", str(source), "add", "Fixture.lean"], check=True)
subprocess.run(["git", "-C", str(source), "commit", "-qm", "fixture"], check=True)
revision = subprocess.run(["git", "-C", str(source), "rev-parse", "HEAD"],
                          check=True, capture_output=True, text=True).stdout.strip()
base = scratch / "base"
base.mkdir(parents=True)
(base / "lake-manifest.json").write_text(json.dumps({"packages": [
    {"type": "git", "name": "fake", "rev": revision}
]}))
module.prepare_base_worktree(repo, base)
destination = base / ".lake/packages/fake"
assert not destination.is_symlink()
checked_out = subprocess.run(["git", "-C", str(destination), "rev-parse", "HEAD"],
                             check=True, capture_output=True, text=True).stdout.strip()
assert checked_out == revision
(destination / "Fixture.lean").write_text("def fixtureValue : Nat := 2\n")
assert (source / "Fixture.lean").read_text() == "def fixtureValue : Nat := 1\n"
bad = scratch / "bad-base"
bad.mkdir()
(bad / "lake-manifest.json").write_text(json.dumps({"packages": [
    {"type": "git", "name": "fake", "rev": "0" * 40}
]}))
try:
    module.prepare_base_worktree(repo, bad)
except module.ClosureError as error:
    assert "not available locally; refusing to fetch an external repository" in str(error)
else:
    raise AssertionError("unavailable base package revision was not rejected")
print("PASS [base diff uses isolated local package checkouts and fails closed offline]")
PY

echo 'Comparator closure record self-test OK'
