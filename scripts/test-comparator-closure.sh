#!/usr/bin/env bash
# Seeded test of the statement-closure record walk and its fail-closed comparison.
set -euo pipefail
unset TDA_COVERAGE_LIBRARY TDA_PIN_ADVISORY_BASE
# Unset every exported variable of the suite's environment whose name starts with GIT_.
for name in $(compgen -e); do
  case "$name" in GIT_*) unset "$name" ;; esac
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
import importlib.util, json, os, pathlib, subprocess, sys
module_path, scratch = pathlib.Path(sys.argv[1]), pathlib.Path(sys.argv[2])
scratch.mkdir()
# Git here acts only on repositories created below `scratch`: no inherited git variables, no
# global or system configuration, no repository discovery above `scratch`, no template copied
# into a new repository and no hook run, for these calls and those of the module under test.
for key in [key for key in os.environ if key.startswith("GIT_")]:
    del os.environ[key]
os.environ.update(GIT_CONFIG_GLOBAL=os.devnull, GIT_CONFIG_NOSYSTEM="1",
                  GIT_CEILING_DIRECTORIES=str(scratch), GIT_TEMPLATE_DIR="",
                  GIT_CONFIG_COUNT="1", GIT_CONFIG_KEY_0="core.hooksPath",
                  GIT_CONFIG_VALUE_0=os.devnull)
spec = importlib.util.spec_from_file_location("closure_record", module_path)
module = importlib.util.module_from_spec(spec)
sys.modules[spec.name] = module
spec.loader.exec_module(module)

def require_own_repository(directory):
    def ask(*args):
        return pathlib.Path(subprocess.run(["git", "-C", str(directory), "rev-parse", *args],
                                           check=True, capture_output=True, text=True)
                            .stdout.strip()).resolve()
    if (ask("--show-toplevel") != directory.resolve()
            or scratch.resolve() not in ask("--absolute-git-dir").parents):
        raise AssertionError(f"{directory} is not the root of a fixture repository")

repo = scratch / "repo"
source = repo / ".lake/packages/fake"
source.mkdir(parents=True)
subprocess.run(["git", "init", "-q", str(source)], check=True)
require_own_repository(source)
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

# A Frontier diff checks that its base commit has a Frontier record before any build. A copy of the
# wrapper runs in its own throwaway repository, with a stand-in scripts/lean.sh that logs each call
# and each GIT_ variable it receives, and fails. Fixture git reads no global or system configuration, installs no template, runs no
# hook and never looks for a repository above the suite's temporary directory.
based="$tmp/recorded-base"
mkdir -p "$based/scripts" "$based/frontier"
cp scripts/check-comparator-closure.sh "$based/scripts/"
cat > "$based/scripts/lean.sh" <<'SH'
#!/usr/bin/env bash
{
  printf '%s\n' "$*"
  for name in $(compgen -e); do
    case "$name" in GIT_*) printf 'environment %s\n' "$name" ;; esac
  done
} >>"$(dirname "$0")/../lean.log"
exit 1
SH
chmod +x "$based/scripts/lean.sh"
fixture_git() {
  GIT_CONFIG_GLOBAL=/dev/null GIT_CONFIG_NOSYSTEM=1 GIT_CEILING_DIRECTORIES="$tmp" \
    git -c core.hooksPath=/dev/null -C "$based" "$@"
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
# Any arguments are variable assignments for the wrapper's environment only.
run_frontier_diff() {
  rm -f "$based/lean.log"
  status=0
  env "$@" bash "$based/scripts/check-comparator-closure.sh" --frontier diff HEAD \
    >"$based/out.log" 2>&1 || status=$?
}
printf '/.agents/\n/lean.log\n/out.log\n' >"$based/.gitignore"
fixture_git init -q --template=
fixture_commit
run_frontier_diff
if [ "$status" -ne 1 ] || ! grep -Fq 'diff requires a recorded base' "$based/out.log" \
    || [ -e "$based/lean.log" ]; then
  cat "$based/out.log" >&2
  echo 'FAIL [frontier recorded base]: a base commit without a Frontier record reached a build' >&2
  exit 1
fi
mkdir -p "$based/frontier/scripts/comparator"
echo frontier >"$based/frontier/scripts/comparator/closure-record.tsv"
fixture_commit
run_frontier_diff
if [ "$status" -ne 1 ] || ! grep -Fq 'could not build' "$based/out.log" \
    || [ "$(cat "$based/lean.log")" != 'lake build TDAFrontier FrontierComparatorStatements.Challenge' ]; then
  cat "$based/out.log" >&2
  echo 'FAIL [frontier recorded base]: a base commit with a Frontier record did not reach the build' >&2
  exit 1
fi
echo 'PASS [Frontier diff refuses a base commit without a Frontier record before any build; a recorded base passes preflight and reaches the current-side build stub]'
run_frontier_diff GIT_DIR="$tmp/no-such-git-dir" GIT_INDEX_FILE="$tmp/decoy-index"
if [ "$status" -ne 1 ]; then
  cat "$based/out.log" >&2
  echo "FAIL [frontier caller Git variables]: expected the wrapper to exit 1, got $status" >&2
  exit 1
fi
if ! grep -Fq 'could not build' "$based/out.log"; then
  cat "$based/out.log" >&2
  echo 'FAIL [frontier caller Git variables]: the wrapper did not report the current-side build failure' >&2
  exit 1
fi
if [ ! -f "$based/lean.log" ] \
    || [ "$(sed -n '1p' "$based/lean.log")" != 'lake build TDAFrontier FrontierComparatorStatements.Challenge' ]; then
  cat "$based/lean.log" 2>/dev/null || true
  echo 'FAIL [frontier caller Git variables]: the wrapper did not reach the expected current-side build stub' >&2
  exit 1
fi
if grep -Fqx 'environment GIT_DIR' "$based/lean.log" \
    || grep -Fqx 'environment GIT_INDEX_FILE' "$based/lean.log"; then
  { cat "$based/out.log"; cat "$based/lean.log" 2>/dev/null || true; } >&2
  echo "FAIL [frontier caller Git variables]: GIT_DIR or GIT_INDEX_FILE reached the current-side build stub" >&2
  exit 1
fi
if [ -e "$tmp/decoy-index" ]; then
  echo 'FAIL [frontier caller Git variables]: the decoy GIT_INDEX_FILE was created' >&2
  exit 1
fi
echo 'PASS [Frontier diff with caller GIT_DIR and GIT_INDEX_FILE passes the recorded-base preflight, reaches the current-side build stub without either variable, and leaves the decoy index absent]'

# diff <base> first runs `lake build --no-build` on the base build targets and builds the base
# tree only when every job it lists is a module of the base worktree; a dependency module or
# any other job stops it before any build. The temporary worktree and its directory are removed.
python3 - "$tmp/scripts/lib/comparator-closure-record.py" "$tmp/diff-dependencies" <<'PY'
import argparse, contextlib, importlib.util, io, json, os, pathlib, subprocess, sys
module_path, scratch = pathlib.Path(sys.argv[1]), pathlib.Path(sys.argv[2])
scratch.mkdir()
# Git here acts only on repositories created below `scratch`: no inherited git variables, no
# global or system configuration, no repository discovery above `scratch`, no template copied
# into a new repository and no hook run, for these calls and those of the module under test.
for key in [key for key in os.environ if key.startswith("GIT_")]:
    del os.environ[key]
os.environ.update(GIT_CONFIG_GLOBAL=os.devnull, GIT_CONFIG_NOSYSTEM="1",
                  GIT_CEILING_DIRECTORIES=str(scratch), GIT_TEMPLATE_DIR="",
                  GIT_CONFIG_COUNT="1", GIT_CONFIG_KEY_0="core.hooksPath",
                  GIT_CONFIG_VALUE_0=os.devnull)
spec = importlib.util.spec_from_file_location("closure_record", module_path)
module = importlib.util.module_from_spec(spec)
sys.modules[spec.name] = module
spec.loader.exec_module(module)

def git(directory, *args):
    return subprocess.run(["git", "-C", str(directory), *args], check=True,
                          capture_output=True, text=True).stdout.strip()

def require_own_repository(directory):
    top = pathlib.Path(git(directory, "rev-parse", "--show-toplevel")).resolve()
    git_dir = pathlib.Path(git(directory, "rev-parse", "--absolute-git-dir")).resolve()
    if top != directory.resolve() or scratch.resolve() not in git_dir.parents:
        raise AssertionError(f"{directory} is not the root of a fixture repository")

def commit_all(directory):
    require_own_repository(directory)
    git(directory, "config", "user.name", "fixture")
    git(directory, "config", "user.email", "fixture@example.invalid")
    git(directory, "add", "-A")
    git(directory, "commit", "-qm", "fixture")
    return git(directory, "rev-parse", "HEAD")

repo = scratch / "repo"
package = repo / ".lake/packages/fake"
package.mkdir(parents=True)
git(package, "init", "-q")
(package / "lakefile.toml").write_text(
    '[[lean_lib]]\nname = "Fake"\nsrcDir = "vendor/.lake/src"\n')
(package / "vendor/.lake/src/Fake").mkdir(parents=True)
(package / "vendor/.lake/src/Fake.lean").write_text("def fakeValue : Nat := 1\n")
(package / "vendor/.lake/src/Fake/Deep.lean").write_text("def deepValue : Nat := 1\n")
revision = commit_all(package)
git(scratch, "clone", "-q", "--", str(package), str(repo / "frontier/.lake/packages/fake"))
git(repo, "init", "-q")
(repo / ".gitignore").write_text(".lake/\n/.agents/\n")
(repo / "lakefile.toml").write_text('''[[lean_lib]]
name = "TDA"

[[lean_lib]]
name = "ComparatorStatements"
roots = ["ComparatorStatements.Challenge", "ComparatorStatements.Solution"]

[[lean_lib]]
name = "RootedLib"
roots = ["AliasRoot"]

[[lean_lib]]
name = "Fake"

[[lean_lib]]
name = "FakeAlias"
''')
(repo / "frontier/lakefile.toml").write_text('''[[lean_lib]]
name = "TDAFrontier"

[[lean_lib]]
name = "FrontierComparatorStatements"
roots = ["FrontierComparatorStatements.Challenge", "FrontierComparatorStatements.Solution"]
''')
(repo / "TDA.lean").write_text("import Fake\n")
(repo / "TDA").mkdir()
(repo / "TDA/Sub.lean").write_text("import Fake.Deep\n")
(repo / ".examples/Fake").mkdir(parents=True)
(repo / ".examples/Fake/Deep.lean").write_text("def unrelated : Nat := 0\n")
(repo / "Fake").mkdir()
(repo / "Fake/Deep.lean").symlink_to(
    "../.lake/packages/fake/vendor/.lake/src/Fake/Deep.lean")
(repo / "FakeAlias").symlink_to(
    ".lake/packages/fake/vendor/.lake/src/Fake", target_is_directory=True)
(repo / "AliasRoot").mkdir()
(repo / "AliasRoot/Child.lean").write_text("def rootedValue : Nat := 0\n")
(repo / "ComparatorStatements").mkdir()
(repo / "ComparatorStatements/Challenge.lean").write_text("import TDA\n")
(repo / "frontier/TDAFrontier.lean").write_text("import TDA\n")
(repo / "frontier/FrontierComparatorStatements").mkdir()
(repo / "frontier/FrontierComparatorStatements/Challenge.lean").write_text("import TDAFrontier\n")
(repo / "lake-manifest.json").write_text(json.dumps({"packages": [
    {"type": "git", "name": "fake", "rev": revision, "subDir": None}
]}))
# Lake keeps the package named «fake» in the directory `fake`.
(repo / "frontier/lake-manifest.json").write_text(json.dumps({"packages": [
    {"type": "git", "name": "«fake»", "rev": revision, "subDir": None},
    {"type": "path", "name": "TDA", "dir": "..", "configFile": "lakefile.toml"},
]}))
for record in ("scripts/comparator", "frontier/scripts/comparator"):
    (repo / record).mkdir(parents=True)
    (repo / record / "closure-record.tsv").write_text("TDA.X\tdefinition\t\tt0\tv0\n")
wrapper = repo / "scripts/lean.sh"
wrapper.write_text("""#!/usr/bin/env bash
printf '%s %s\\n' "${PWD##*/}" "$*" >>"$FIXTURE_LAKE_LOG"
case "$*" in
  'lake build --no-build '*)
    printf '%b' "$FIXTURE_NO_BUILD_OUTPUT"
    if [ -n "$FIXTURE_LOCK_BASE" ]; then git worktree lock "$(git rev-parse --show-toplevel)"; fi
    exit "$FIXTURE_NO_BUILD_STATUS" ;;
  'lake build '*) exit 0 ;;
  'lake env lean '*) printf 'TDA.X\\tNat\\t1\\n' >"$TDA_CLOSURE_PRETTY_OUT"; exit 0 ;;
esac
exit 97
""")
wrapper.chmod(0o755)
commit_all(repo)
output = scratch / "lean.out"
output.write_text("COMPARATOR_CLOSURE_DECL\tTDA.X\tdefinition\t\tt0\tv1\tTDA.T\n"
                  "COMPARATOR_CLOSURE_SUMMARY\t1\t1\n")
log = scratch / "lake.log"
os.environ["FIXTURE_LAKE_LOG"] = str(log)
ROOT_PROBE = "base lake build --no-build TDA ComparatorStatements.Challenge"
ROOT_BUILD = "base lake build TDA ComparatorStatements.Challenge"
FRONTIER_PROBE = "frontier lake build --no-build TDAFrontier FrontierComparatorStatements.Challenge"
FRONTIER_BUILD = "frontier lake build TDAFrontier FrontierComparatorStatements.Challenge"

def lake_output(*jobs):
    lines = [
        f"✖ [{index}/{len(jobs)}] {verb} {job}\\nerror: target is out-of-date "
        "and needs to be rebuilt"
        for index, (verb, job) in enumerate(jobs)
    ]
    return "\\n".join([*lines, "Some required targets logged failures:",
                      *(f"- {job}" for _verb, job in jobs)]) + "\\n"

def run_diff(no_build_status, no_build_output="", package="root", lock_base=""):
    log.write_text("")
    os.environ.update(FIXTURE_NO_BUILD_STATUS=str(no_build_status),
                      FIXTURE_NO_BUILD_OUTPUT=no_build_output, FIXTURE_LOCK_BASE=lock_base)
    out, err = io.StringIO(), io.StringIO()
    with contextlib.redirect_stdout(out), contextlib.redirect_stderr(err):
        status = module.command_diff(argparse.Namespace(repo=str(repo), base="HEAD",
                                                        output=str(output), package=package))
    if lock_base:
        assert "could not remove the temporary base worktree" in err.getvalue(), err.getvalue()
        registered = [
            line[len("worktree ") :]
            for line in git(repo, "worktree", "list", "--porcelain").splitlines()
            if line.startswith("worktree ")
        ][1:]
        assert len(registered) == 1, registered
        git(repo, "worktree", "unlock", registered[0])
        git(repo, "worktree", "prune")
    if len(git(repo, "worktree", "list").splitlines()) != 1:
        raise AssertionError("temporary base worktree is still registered")
    if list((repo / ".agents/scratch").glob("comparator-closure-diff-*")):
        raise AssertionError("temporary base worktree directory was not removed")
    return status, out.getvalue(), err.getvalue(), log.read_text().splitlines()

status, out, err, calls = run_diff(
    3, lake_output(("Building", "Fake.Deep"), ("Building", "FakeAlias.Deep")))
assert (
    status == 1
    and "Fake.Deep (not a declared module of the base worktree)" in err
    and "FakeAlias.Deep (not a declared module of the base worktree)" in err
), err
assert calls == [ROOT_PROBE], calls
print("PASS [base diff rejects tracked file and directory symlinks into dependency sources before any build]")
(repo / "Fake/Deep.lean").unlink()
(repo / "Fake/Deep.lean").write_text("def localDeepValue : Nat := 0\n")
nested_src_lakefile = (repo / "lakefile.toml").read_text().replace(
    'name = "Fake"\n', 'name = "Fake"\nsrcDir = "FakeAlias/.."\n')
(repo / "lakefile.toml").write_text(nested_src_lakefile)
commit_all(repo)
status, out, err, calls = run_diff(3, lake_output(("Building", "Fake.Deep")))
assert status == 1 and "Fake.Deep (not a declared module of the base worktree)" in err, err
assert calls == [ROOT_PROBE], calls
print("PASS [base diff rejects a module source with a symlinked srcDir parent before any build]")
(repo / "lakefile.toml").write_text(nested_src_lakefile.replace(
    'srcDir = "FakeAlias/.."\n', ""))
(repo / "Fake/Deep.lean").unlink()
(repo / "Fake").rmdir()
(repo / "FakeAlias").unlink()
commit_all(repo)

status, out, err, calls = run_diff(
    3, lake_output(("Building", "Fake"), ("Building", "Fake.Deep"), ("Building", "TDA")))
assert status == 1, (status, out, err)
assert (
    "Fake (not a declared module of the base worktree)" in err
    and "Fake.Deep (not a declared module of the base worktree)" in err
    and "refusing to build it" in err
), err
assert calls == [ROOT_PROBE], calls
assert "scripts/lean.sh lake build --no-build TDA ComparatorStatements.Challenge" in err, err
assert "exits 3 if any are listed, or 0 when all required artifacts are present" in err, err
print("PASS [base diff rejects dependency modules under vendor/.lake paths and .examples lookalikes before any build]")

status, out, err, calls = run_diff(3, lake_output(("Running", "fake:extraDep")))
assert (
    status == 1
    and "fake:extraDep (not a declared module of the base worktree)" in err
), (status, err)
assert calls == [ROOT_PROBE], calls
status, out, err, calls = run_diff(1, lake_output(("Building", "TDA")))
assert status == 1 and "exited with 1, not with 3 and a list of jobs to build" in err, (status, err)
assert calls == [ROOT_PROBE], calls
status, out, err, calls = run_diff(3, "✖ unexpected\n")
assert (
    status == 1
    and "✖ unexpected (not a declared module of the base worktree)" in err
), (status, err)
assert calls == [ROOT_PROBE], calls
print("PASS [base diff stops before any build on an unattributed job or status]")

root_lakefile = repo / "lakefile.toml"
valid_root_lakefile = root_lakefile.read_text()
root_lakefile.write_text('[[lean_lib]]\nname = "TDA"\nglobs = ["**/*.lean"]\n')
commit_all(repo)
status, out, err, calls = run_diff(3, lake_output(("Building", "TDA")))
assert status == 1 and "library with globs" in err, (status, err)
assert calls == [ROOT_PROBE], calls
root_lakefile.write_text(valid_root_lakefile)
commit_all(repo)
print("PASS [base diff blocks an undecidable library with globs]")

root_lakefile.write_text('[[lean_lib]\nname = "TDA"\n')
commit_all(repo)
status, out, err, calls = run_diff(3, lake_output(("Building", "TDA")))
assert status == 1 and "cannot read base Lake TOML config" in err, (status, err)
assert calls == [ROOT_PROBE], calls
root_lakefile.write_text(valid_root_lakefile)
commit_all(repo)
print("PASS [base diff blocks an unparsable Lake TOML configuration]")

valid_manifest = (repo / "lake-manifest.json").read_text()
(repo / "lake-manifest.json").write_text(json.dumps({"packages": [
    {"type": "git", "name": "fake", "rev": "\x00", "subDir": None}
]}))
commit_all(repo)
status, out, err, calls = run_diff(3, lake_output(("Building", "Fake")))
assert status == 1 and "malformed package entry" in err and "\\x00" in err, (status, err)
assert not calls, calls
(repo / "lake-manifest.json").write_text(valid_manifest)
commit_all(repo)
print("PASS [base diff reports a malformed package revision without an uncaught subprocess error]")

original_mkdtemp = module.tempfile.mkdtemp
def fail_mkdtemp(*args, **kwargs):
    raise PermissionError("fixture temporary directory failure")
module.tempfile.mkdtemp = fail_mkdtemp
try:
    status, out, err, calls = run_diff(0)
finally:
    module.tempfile.mkdtemp = original_mkdtemp
assert status == 1 and "could not create temporary base worktree directory" in err, (status, err)
assert not calls, calls
print("PASS [base diff reports failure to create its temporary worktree directory]")

for no_build_status, no_build_output in (
        (0, ""),
        (3, lake_output(("Building", "TDA"),
                        ("Building", "ComparatorStatements.Challenge"),
                        ("Building", "AliasRoot.Child"))),
):
    status, out, err, calls = run_diff(no_build_status, no_build_output)
    assert status == 0, (status, out, err)
    assert calls[:2] == [ROOT_PROBE, ROOT_BUILD], calls
    assert "COMPARATOR CLOSURE DIFF: TDA.X (definition)" in out, out
    assert "pretty-printed value: same" in out, out
print("PASS [base diff builds the base tree when only its own modules need building]")

# Checking the Frontier project uses both its own declared library and the root package's path
# dependency library roots.
status, out, err, calls = run_diff(
    3, lake_output(("Building", "TDA.Sub"), ("Building", "TDAFrontier"), ("Building", "Fake.Deep")),
    package="frontier")
assert (
    status == 1
    and "Fake.Deep (not a declared module of the base worktree)" in err
), err
assert "TDA.Sub (" not in err and "TDAFrontier (" not in err, err
assert calls == [FRONTIER_PROBE], calls
assert (
    "../scripts/lean.sh lake build --no-build TDAFrontier "
    "FrontierComparatorStatements.Challenge" in err
), err
assert "exits 3 if any are listed, or 0 when all required artifacts are present" in err, err
status, out, err, calls = run_diff(
    3, lake_output(("Building", "TDA"), ("Building", "TDA.Sub"),
                   ("Building", "TDAFrontier"),
                   ("Building", "FrontierComparatorStatements.Challenge")),
    package="frontier")
assert status == 0 and calls[:2] == [FRONTIER_PROBE, FRONTIER_BUILD], (status, err, calls)
print("PASS [Frontier base diff checks the Frontier base build the same way]")

frontier_manifest = repo / "frontier/lake-manifest.json"
valid_frontier_manifest = frontier_manifest.read_text()
manifest_data = json.loads(valid_frontier_manifest)
path_package = next(entry for entry in manifest_data["packages"] if entry["type"] == "path")
path_package["configFile"] = "lakefile.lean"
frontier_manifest.write_text(json.dumps(manifest_data))
commit_all(repo)
status, out, err, calls = run_diff(
    3, lake_output(("Building", "TDA")), package="frontier")
assert status == 1 and "base Lake config is not TOML" in err, (status, err)
assert calls == [FRONTIER_PROBE], calls
frontier_manifest.write_text(valid_frontier_manifest)
commit_all(repo)
print("PASS [Frontier diff blocks a path package whose configFile is not .toml]")

manifest_data = json.loads(valid_frontier_manifest)
path_package = next(entry for entry in manifest_data["packages"] if entry["type"] == "path")
del path_package["configFile"]
frontier_manifest.write_text(json.dumps(manifest_data))
commit_all(repo)
status, out, err, calls = run_diff(
    3, lake_output(("Building", "TDA")), package="frontier")
assert status == 1 and "malformed path package" in err, (status, err)
assert calls == [FRONTIER_PROBE], calls
frontier_manifest.write_text(valid_frontier_manifest)
commit_all(repo)
print("PASS [Frontier diff blocks a path package with a missing lakefile entry]")

manifest_data = json.loads(valid_frontier_manifest)
path_package = next(entry for entry in manifest_data["packages"] if entry["type"] == "path")
path_package["dir"] = "../../outside"
frontier_manifest.write_text(json.dumps(manifest_data))
commit_all(repo)
status, out, err, calls = run_diff(
    3, lake_output(("Building", "TDA")), package="frontier")
assert status == 1 and "path package outside the base worktree" in err, (status, err)
assert not calls, calls
frontier_manifest.write_text(valid_frontier_manifest)
commit_all(repo)
print("PASS [Frontier diff blocks a path package outside the base worktree]")

status, out, err, calls = run_diff(0, lock_base="1")
assert status == 1 and "COMPARATOR CLOSURE DIFF" not in out, (status, out, err)
print("PASS [base diff reports a temporary worktree it could not remove]")
PY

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
