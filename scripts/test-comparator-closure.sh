#!/usr/bin/env bash
# Seeded test of the statement-closure record walk and its fail-closed comparison.
set -euo pipefail
unset TDA_COVERAGE_LIBRARY TDA_PIN_ADVISORY_BASE
# Git acts on the repository each command names; no inherited variable may route it elsewhere.
for name in $(compgen -e); do
  case "$name" in
    GIT_DIR|GIT_WORK_TREE|GIT_INDEX_FILE|GIT_OBJECT_DIRECTORY|GIT_ALTERNATE_OBJECT_DIRECTORIES|\
    GIT_COMMON_DIR|GIT_NAMESPACE|GIT_PREFIX|GIT_CONFIG|GIT_CONFIG_PARAMETERS|GIT_CONFIG_COUNT|\
    GIT_CONFIG_KEY_*|GIT_CONFIG_VALUE_*) unset "$name" ;;
  esac
done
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
script = module.pretty_script(module.PACKAGES["root"], [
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
module.prepare_base_worktree(repo, base, module.PACKAGES["root"])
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
    module.prepare_base_worktree(repo, bad, module.PACKAGES["root"])
except module.ClosureError as error:
    assert "not available locally; refusing to fetch an external repository" in str(error)
else:
    raise AssertionError("unavailable base package revision was not rejected")
# The Frontier project keeps its checkouts under frontier/; its path dependency on the
# repository root must stay inside the base worktree.
frontier_source = repo / "frontier/.lake/packages/fake"
frontier_source.parent.mkdir(parents=True)
subprocess.run(["git", "clone", "-q", "--", str(source), str(frontier_source)], check=True)
frontier_base = scratch / "frontier-base"
(frontier_base / "frontier").mkdir(parents=True)
# Lake keeps a package named «fake» in the directory `fake`.
(frontier_base / "frontier/lake-manifest.json").write_text(json.dumps({"packages": [
    {"type": "git", "name": "«fake»", "rev": revision},
    {"type": "path", "name": "TDA", "dir": ".."},
]}))
module.prepare_base_worktree(repo, frontier_base, module.PACKAGES["frontier"])
assert (frontier_base / "frontier/.lake/packages/fake/Fixture.lean").is_file()
escaping = scratch / "frontier-escaping-base"
(escaping / "frontier").mkdir(parents=True)
(escaping / "frontier/lake-manifest.json").write_text(json.dumps({"packages": [
    {"type": "path", "name": "TDA", "dir": "../.."},
]}))
try:
    module.prepare_base_worktree(repo, escaping, module.PACKAGES["frontier"])
except module.ClosureError as error:
    assert "path package outside the base worktree" in str(error)
else:
    raise AssertionError("a path package outside the base worktree was not rejected")
# The root project, unlike Frontier, accepts locked git packages only.
root_path = scratch / "root-path-base"
root_path.mkdir()
(root_path / "lake-manifest.json").write_text(json.dumps({"packages": [
    {"type": "path", "name": "TDA", "dir": "."},
]}))
try:
    module.prepare_base_worktree(repo, root_path, module.PACKAGES["root"])
except module.ClosureError as error:
    assert "cannot prepare base worktree: only locked git packages are supported" in str(error)
else:
    raise AssertionError("a path package of the root project was not rejected")
print("PASS [base diff uses isolated local package checkouts and fails closed offline]")
PY

# TDA_COMPARATOR_CLOSURE_OUTPUT_FILE, through a copy of the wrapper in its own directory. Its
# stand-in scripts/lean.sh logs each call, lets the build succeed (or fail with
# GUARD_BUILD_STATUS) and prints `raw closure output` for the closure walk, so the copy runs; the
# `check` step after the copy then fails on that output.
guard="$tmp/output-guard"
mkdir -p "$guard/scripts/lib" "$guard/scripts/comparator" "$guard/frontier/scripts/comparator"
cp scripts/check-comparator-closure.sh "$guard/scripts/"
cp scripts/lib/comparator-closure-record.py scripts/lib/comparator-closure-record-body.lean \
  scripts/lib/comparator-closure-pretty-body.lean scripts/lib/comparator-coverage-body.lean \
  "$guard/scripts/lib/"
cp "$tmp/comparator-statements.json" "$guard/"
cat > "$guard/frontier/comparator-statements.json" <<'JSON'
{
  "challenge_module": "FrontierComparatorStatements.Challenge",
  "solution_module": "FrontierComparatorStatements.Solution",
  "theorem_names": ["ComparatorStatement.TDA.FrontierFixture.frontierTarget"],
  "definition_names": [],
  "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"]
}
JSON
cat > "$guard/scripts/lean.sh" <<'SH'
#!/usr/bin/env bash
printf '%s\n' "$*" >>"$(dirname "$0")/../lean.log"
case "$1 ${2:-}" in
  'lake build') exit "${GUARD_BUILD_STATUS:-0}" ;;
  'lake env') echo 'raw closure output'; exit 0 ;;
esac
exit 97
SH
chmod +x "$guard/scripts/lean.sh"
echo root >"$guard/scripts/comparator/closure-record.tsv"
echo frontier >"$guard/frontier/scripts/comparator/closure-record.tsv"
records_intact() {
  [ "$(cat "$guard/scripts/comparator/closure-record.tsv")" = root ] \
    && [ "$(cat "$guard/frontier/scripts/comparator/closure-record.tsv")" = frontier ]
}
run_guarded() {  # run_guarded <wrapper directory> <output file> <wrapper arguments...>
  rm -f "$1/lean.log"
  status=0
  TDA_COMPARATOR_CLOSURE_OUTPUT_FILE="$2" bash "$1/scripts/check-comparator-closure.sh" "${@:3}" \
    >"$1/out.log" 2>&1 || status=$?
}
expect_refused() {  # expect_refused <output file> <message> <wrapper arguments...>
  run_guarded "$guard" "$1" "${@:3}"
  if [ "$status" -ne 1 ] || ! grep -Fq "$2" "$guard/out.log" || [ -e "$guard/lean.log" ] \
      || ! records_intact; then
    cat "$guard/out.log" >&2
    echo "FAIL [closure output refused]: $(printf %q "$1") was not refused before any build" >&2
    exit 1
  fi
}
expect_copied() {  # expect_copied <absolute destination> <output file> <wrapper arguments...>
  run_guarded "$guard" "$2" "${@:3}"
  if ! grep -Fq 'Lean closure output has no consistent summary' "$guard/out.log" || [ -L "$1" ] \
      || [ "$(cat -- "$1")" != 'raw closure output' ] || ! records_intact \
      || [ -n "$(find "$guard" -name '.closure-output.*')" ]; then
    cat "$guard/out.log" >&2
    echo "FAIL [closure output copied]: $(printf %q "$2") did not receive the raw output" >&2
    exit 1
  fi
}

expect_refused scripts/comparator/closure-record.tsv \
  'names the tracked closure record scripts/comparator/closure-record.tsv' check
expect_refused "$guard/frontier/scripts/comparator/closure-record.tsv" \
  'names the tracked closure record frontier/scripts/comparator/closure-record.tsv' check
expect_refused ../scripts/comparator/closure-record.tsv \
  'names the tracked closure record scripts/comparator/closure-record.tsv' --frontier check
ln -s frontier/scripts/comparator "$guard/records-link"
expect_refused "$guard/records-link/closure-record.tsv" \
  'names the tracked closure record frontier/scripts/comparator/closure-record.tsv' check
mkdir "$guard/output-directory"
expect_refused "$guard/output-directory" 'names a directory' check
expect_refused "$guard/output-directory/" 'names a directory (it ends in /)' check
expect_refused "$guard/new-name/" 'names a directory (it ends in /)' check
expect_refused "$guard/missing/raw.out" 'its directory does not exist' check
echo 'PASS [closure output refuses a tracked record, a directory, a trailing slash and a missing directory before any build]'

expect_copied "$guard/raw.out" "$guard/raw.out" check
expect_copied "$guard/frontier/raw.out" raw.out --frontier check
echo 'PASS [closure output copies the raw output to an ordinary file named relative to the package directory]'

ln "$guard/scripts/comparator/closure-record.tsv" "$guard/hard.tsv"
expect_copied "$guard/hard.tsv" "$guard/hard.tsv" check
ln -s "$guard/frontier/scripts/comparator/closure-record.tsv" "$guard/soft.tsv"
expect_copied "$guard/soft.tsv" "$guard/soft.tsv" --frontier check
newline_name="$guard/newline.tsv"$'\n'
ln "$guard/scripts/comparator/closure-record.tsv" "$newline_name"
expect_copied "$newline_name" "$newline_name" check
if [ -e "$guard/newline.tsv" ] || [ "$guard/hard.tsv" -ef "$guard/scripts/comparator/closure-record.tsv" ]; then
  echo 'FAIL [closure output copied]: a link at the destination was written through or misnamed' >&2
  exit 1
fi
echo 'PASS [closure output replaces a hard link or symlink to a record, also one named with a final newline, and leaves the records unchanged]'

# A Frontier diff checks that its base commit has a Frontier record before any build. The wrapper
# copy gets its own throwaway repository; fixture git ignores global and system configuration
# and never looks for a repository above the suite's temporary directory.
based="$tmp/recorded-base"
mkdir -p "$based/frontier"
cp -R "$guard/scripts" "$based/"
rm "$based/scripts/comparator/closure-record.tsv"
fixture_git() {
  GIT_CONFIG_GLOBAL=/dev/null GIT_CONFIG_NOSYSTEM=1 GIT_CEILING_DIRECTORIES="$tmp" \
    git -C "$based" "$@"
}
fixture_commit() {
  if [ "$(fixture_git rev-parse --show-toplevel)" != "$(cd "$based" && pwd -P)" ]; then
    echo 'FAIL [frontier recorded base]: the fixture directory is not the root of its repository' >&2
    exit 1
  fi
  case "$(fixture_git rev-parse --absolute-git-dir)" in
    "$(cd "$tmp" && pwd -P)"/*) ;;
    *) echo 'FAIL [frontier recorded base]: the fixture repository lies outside the suite' >&2; exit 1 ;;
  esac
  fixture_git -c user.name=fixture -c user.email=fixture@example.invalid add -A
  fixture_git -c user.name=fixture -c user.email=fixture@example.invalid commit -qm fixture
}
printf '/.agents/\n/lean.log\n/out.log\n' >"$based/.gitignore"
fixture_git init -q
fixture_commit
run_guarded "$based" "" --frontier diff HEAD
if [ "$status" -ne 1 ] || ! grep -Fq 'diff requires a recorded base' "$based/out.log" \
    || [ -e "$based/lean.log" ]; then
  cat "$based/out.log" >&2
  echo 'FAIL [frontier recorded base]: a base commit without a Frontier record reached a build' >&2
  exit 1
fi
mkdir -p "$based/frontier/scripts/comparator"
echo frontier >"$based/frontier/scripts/comparator/closure-record.tsv"
fixture_commit
GUARD_BUILD_STATUS=1 run_guarded "$based" "" --frontier diff HEAD
if [ "$status" -ne 1 ] || ! grep -Fq 'could not build' "$based/out.log" \
    || [ "$(cat "$based/lean.log")" != 'lake build TDAFrontier FrontierComparatorStatements.Challenge' ]; then
  cat "$based/out.log" >&2
  echo 'FAIL [frontier recorded base]: a base commit with a Frontier record did not reach the build' >&2
  exit 1
fi
echo 'PASS [Frontier diff refuses a base commit without a Frontier record before any build and builds for a recorded one]'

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
