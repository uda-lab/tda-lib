#!/usr/bin/env bash
# Real Lean regressions for #38 using isolated package roots and the shared checker.
# Unsafe fixture proofs exist only in a cleaned temporary directory, never in project sources.
# This tests the existing coverage gate; it adds no gate to check.sh and no mathlib build.
set -euo pipefail
ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$ROOT"
if [ "$#" -gt 1 ] || { [ "$#" -eq 1 ] && [ "$1" != --frontier-only ]; }; then
  echo 'usage: scripts/test-private-axioms.sh [--frontier-only]' >&2
  exit 64
fi
mkdir -p "$ROOT/.agents/scratch"
tmp="$(mktemp -d "$ROOT/.agents/scratch/private-axioms.XXXXXX")"
trap 'rm -rf -- "$tmp"' EXIT
mkdir -p "$tmp/.agents/scratch" "$tmp/TDA" "$tmp/scripts/print_axioms"
printf '%s\n' 'import TDA.AxiomAuditFixture' > "$tmp/TDA.lean"
{
  printf '%s\n' 'import TDA'
  cat scripts/check_axiom_coverage.lean
} > "$tmp/check_axiom_coverage.lean"

# lake env supplies the pinned toolchain paths. Only these child Lean processes see
# the temporary package overlay; the real library and its build cache are never overwritten.
fixture_lean_at() {
  local fixture_root="$1"
  shift
  "$ROOT/scripts/lean.sh" lake env bash -c '
    fixture_root=$1; project_root=$2; shift 2
    export LEAN_PATH="$fixture_root:$LEAN_PATH"
    cd "$fixture_root" || exit 1
    exec "$project_root/scripts/lean.sh" lean "$@"
  ' fixture "$fixture_root" "$ROOT" "$@"
}

fixture_lean() {
  fixture_lean_at "$tmp" "$@"
}

run_case() {
  local name="$1" expected="$2" pattern="$3" status=0
  { printf '%s\n' 'import Lean' 'namespace AxiomAuditFixture'; cat; printf '%s\n' 'end AxiomAuditFixture'; } > "$tmp/TDA/AxiomAuditFixture.lean"
  if ! fixture_lean -o TDA/AxiomAuditFixture.olean TDA/AxiomAuditFixture.lean > "$tmp/compile.log" 2>&1 || \
     ! fixture_lean -o TDA.olean TDA.lean >> "$tmp/compile.log" 2>&1; then
    cat "$tmp/compile.log" >&2
    echo "FAIL [$name]: fixture did not compile" >&2
    exit 1
  fi
  # The production checker runs unchanged, including disk/import reachability and pin
  # discovery, against genuine imported module metadata and kernel declarations.
  fixture_lean -DwarningAsError=true "$tmp/check_axiom_coverage.lean" > "$tmp/check.log" 2>&1 || status=$?
  if { [ "$expected" = pass ] && [ "$status" -ne 0 ]; } || \
     { [ "$expected" = fail ] && [ "$status" -eq 0 ]; } || \
     ! grep -F -- "$pattern" "$tmp/check.log" >/dev/null; then
    cat "$tmp/check.log" >&2
    echo "FAIL [$name]: expected $expected with diagnostic '$pattern', got exit $status" >&2
    exit 1
  fi
  echo "PASS [$name]"
  grep -E '^COVERAGE TIMING|^PRIVATE AUDIT|^COVERAGE OK|^PRIVATE AXIOM FAILURE:' "$tmp/check.log"
}

# The public root reaches one private proof. The others must be independently audited;
# computation, including native execution, is not itself a theorem trust claim.
if [ "${1:-}" != --frontier-only ]; then
printf '%s\n' 'import TDA' '#print axioms AxiomAuditFixture.publicRoot' > "$tmp/scripts/print_axioms/Fixture.lean"
run_case allowed pass 'COVERAGE OK — 1 public theorems, all pinned' <<'LEAN'
private theorem reached : True := by trivial
theorem publicRoot : True := reached
private theorem kernelDecide : (2 : Nat) + 2 = 4 := by decide
private theorem ext : True := by trivial
private theorem proof_explicit : True := by trivial
private theorem classicalAllowed (p : Prop) : p ∨ ¬p := Classical.em p
private instance privatePropInstance : Nonempty Unit := ⟨()⟩
#eval (2 : Nat) + 2
LEAN
if ! grep -F '6 private theorem root(s), each audited directly with collectAxioms' "$tmp/check.log" >/dev/null; then
  cat "$tmp/check.log" >&2
  echo 'FAIL [allowed]: private root classification changed' >&2
  exit 1
fi
printf '%s\n' 'import TDA' > "$tmp/scripts/print_axioms/Fixture.lean"

# The same private helper appears in both theorem types. Only the globally new pin
# should produce a single worker-facing line, including when warnings are errors.
git -C "$tmp" init -q
printf '%s\n' '#print axioms AxiomAuditFixture.existing' > "$tmp/scripts/print_axioms/Former.lean"
git -C "$tmp" add -f scripts/print_axioms/Former.lean
pin_base="$(git -C "$tmp" write-tree)"
rm "$tmp/scripts/print_axioms/Former.lean"
printf 'import TDA\n#print axioms AxiomAuditFixture.existing\n#print axioms \tAxiomAuditFixture.fresh\t-- new\n' \
  > "$tmp/scripts/print_axioms/Éxamples.lean"
TDA_PIN_ADVISORY_BASE="$pin_base" run_case pin_type_advisory pass 'COVERAGE OK — 2 public theorems, all pinned' <<'LEAN'
private def hidden : Nat := 1
theorem existing : hidden = 1 := rfl
theorem fresh : hidden = 1 := rfl
LEAN
if [ "$(grep -c '^PIN TYPE ADVISORY:' "$tmp/check.log")" != 1 ] || \
   ! grep -Eq '^PIN TYPE ADVISORY: AxiomAuditFixture.fresh mentions private .*AxiomAuditFixture.hidden;' "$tmp/check.log"; then
  cat "$tmp/check.log" >&2
  echo 'FAIL [pin_type_advisory]: expected one direct-reference advisory for the new pin' >&2
  exit 1
fi
rm "$tmp/scripts/print_axioms/Éxamples.lean"

# #1154 check 2: PIN DOC ADVISORY lists new pins whose last name component is absent from
# docs/api.md or the CHANGELOG.md "Unreleased" section; it never changes the exit status.
# `fresh` is named in the guide and only in an older changelog section; `fresh2` nowhere.
mkdir -p "$tmp/docs"
printf '%s\n' '# API' 'See `AxiomAuditFixture.fresh`.' > "$tmp/docs/api.md"
printf '%s\n' '# Changelog' '' '## Unreleased' '' '- Nothing new.' '' '## v1' '' '- fresh and fresh2.' > "$tmp/CHANGELOG.md"
printf 'import TDA\n#print axioms AxiomAuditFixture.existing\n#print axioms AxiomAuditFixture.fresh\n#print axioms AxiomAuditFixture.fresh2\n' \
  > "$tmp/scripts/print_axioms/Éxamples.lean"
TDA_PIN_ADVISORY_BASE="$pin_base" run_case pin_doc_advisory pass 'COVERAGE OK — 3 public theorems, all pinned' <<'LEAN'
theorem existing : True := trivial
theorem fresh : True := trivial
theorem fresh2 : True := trivial
LEAN
if [ "$(grep -c '^PIN DOC ADVISORY:' "$tmp/check.log")" != 2 ] || \
   ! grep -Fq 'PIN DOC ADVISORY: 1 of 2 new pin(s) not named in docs/api.md: AxiomAuditFixture.fresh2;' "$tmp/check.log" || \
   ! grep -Fq 'not named in the CHANGELOG.md "Unreleased" section: AxiomAuditFixture.fresh, AxiomAuditFixture.fresh2;' "$tmp/check.log"; then
  cat "$tmp/check.log" >&2
  echo 'FAIL [pin_doc_advisory]: expected one api.md and one changelog advisory' >&2
  exit 1
fi
printf '%s\n' '# API' 'See `AxiomAuditFixture.fresh`, and fresh2.' > "$tmp/docs/api.md"
printf '%s\n' '# Changelog' '' '## Unreleased' '' '- `fresh`, `Foo.fresh2.`' '' '## v1' > "$tmp/CHANGELOG.md"
TDA_PIN_ADVISORY_BASE="$pin_base" run_case pin_doc_covered pass 'COVERAGE OK — 3 public theorems, all pinned' <<'LEAN'
theorem existing : True := trivial
theorem fresh : True := trivial
theorem fresh2 : True := trivial
LEAN
if grep -q '^PIN DOC ADVISORY:' "$tmp/check.log"; then
  cat "$tmp/check.log" >&2
  echo 'FAIL [pin_doc_covered]: documented pins produced an advisory' >&2
  exit 1
fi
rm "$tmp/scripts/print_axioms/Éxamples.lean"

# #949: coverage no longer computes a pinned-dependency closure to skip a private root
# just because a public pin already reaches it. A `sorryAx` in such a root — one that
# would have been "inside the pinned closure" under the old design, and so skipped by
# this checker, relying only on the live audit of the public pin to catch it
# transitively — must still fail coverage directly, on its own, here.
printf '%s\n' 'import TDA' '#print axioms AxiomAuditFixture.publicRootOverSorry' > "$tmp/scripts/print_axioms/Fixture.lean"
run_case forbidden_private_in_closure fail 'PRIVATE AXIOM FAILURE: AxiomAuditFixture.reachedBySorry' <<'LEAN'
private theorem reachedBySorry : True := by sorry
theorem publicRootOverSorry : True := reachedBySorry
LEAN
if ! grep -F 'sorryAx' "$tmp/check.log" >/dev/null; then
  cat "$tmp/check.log" >&2
  echo 'FAIL [forbidden_private_in_closure]: sorryAx not reported for a root reachable from a public pin' >&2
  exit 1
fi
printf '%s\n' 'import TDA' > "$tmp/scripts/print_axioms/Fixture.lean"

# One failing module contains independent native, generated-looking-name and transitive
# private claims. Require each diagnostic, so one detected failure cannot hide a missed root.
run_case forbidden_private fail 'PRIVATE AXIOM FAILURE: AxiomAuditFixture.nativeClaim' <<'LEAN'
private theorem nativeClaim : (2 : Nat) + 2 = 4 := by native_decide
private theorem proof_bad : (2 : Nat) + 2 = 4 := by native_decide
private axiom forbidden : True
private theorem helper : True := forbidden
private theorem standalone : True := helper
LEAN
for pattern in \
  'PRIVATE AXIOM FAILURE: AxiomAuditFixture.proof_bad' \
  'PRIVATE AXIOM FAILURE: AxiomAuditFixture.helper' \
  'PRIVATE AXIOM FAILURE: AxiomAuditFixture.standalone' \
  'native_decide.ax' \
  'AxiomAuditFixture.forbidden'; do
  if ! grep -F -- "$pattern" "$tmp/check.log" >/dev/null; then
    cat "$tmp/check.log" >&2
    echo "FAIL [forbidden_private]: missing diagnostic '$pattern'" >&2
    exit 1
  fi
done
fi

# Frontier coverage uses the same checker body with a package import and directory supplied
# by its wrapper. An unpinned public theorem in that imported package must fail coverage.
frontier_tmp="$tmp/frontier"
mkdir -p "$frontier_tmp/.agents/scratch" "$frontier_tmp/TDAFrontier" \
  "$frontier_tmp/scripts/print_axioms"
cat > "$frontier_tmp/TDAFrontier/AxiomAuditFixture.lean" <<'LEAN'
import Lean
namespace TDAFrontier.AxiomAuditFixture
theorem proof_unpinned : True := by trivial
theorem «_underbar» : True := by trivial
end TDAFrontier.AxiomAuditFixture
LEAN
cat > "$frontier_tmp/TDA.lean" <<'LEAN'
import Lean
register_option linter.auxLemma : Bool := {
  defValue := true
  descr := "Fixture option for the shared live axiom-audit input."
}
LEAN
printf '%s\n' 'import TDA' 'import TDAFrontier.AxiomAuditFixture' \
  > "$frontier_tmp/TDAFrontier.lean"
printf '%s\n' 'import TDAFrontier' > "$frontier_tmp/scripts/print_axioms/Simplicial.lean"
if ! fixture_lean_at "$frontier_tmp" -o TDA.olean TDA.lean \
     > "$tmp/frontier-compile.log" 2>&1 || \
   ! fixture_lean_at "$frontier_tmp" -o TDAFrontier/AxiomAuditFixture.olean \
     TDAFrontier/AxiomAuditFixture.lean >> "$tmp/frontier-compile.log" 2>&1 || \
   ! fixture_lean_at "$frontier_tmp" -o TDAFrontier.olean TDAFrontier.lean \
     >> "$tmp/frontier-compile.log" 2>&1; then
  cat "$tmp/frontier-compile.log" >&2
  echo 'FAIL [frontier-unpinned-public]: fixture did not compile' >&2
  exit 1
fi
cp scripts/check-axiom-coverage.sh scripts/check_axiom_coverage.lean "$tmp/scripts/"
cat > "$tmp/scripts/lean.sh" <<'LEAN'
#!/usr/bin/env bash
set -euo pipefail
input="$4"
exec "$TDA_REPO_ROOT/scripts/lean.sh" lake env bash -c '
  fixture_root=$1; repo_root=$2; input=$3
  export LEAN_PATH="$fixture_root:$LEAN_PATH"
  cd "$fixture_root"
  exec "$repo_root/scripts/lean.sh" lean "$input"
' fixture "$TDA_FRONTIER_FIXTURE" "$TDA_REPO_ROOT" "$input"
LEAN
chmod +x "$tmp/scripts/lean.sh"
coverage_status=0
TDA_REPO_ROOT="$ROOT" TDA_FRONTIER_FIXTURE="$frontier_tmp" \
  bash "$tmp/scripts/check-axiom-coverage.sh" --frontier \
    > "$tmp/frontier-coverage.log" 2>&1 || coverage_status=$?
if [ "$coverage_status" -eq 0 ] || \
   ! grep -F 'MISSING: TDAFrontier.AxiomAuditFixture.proof_unpinned' \
     "$tmp/frontier-coverage.log" >/dev/null || \
   ! grep -F 'MISSING:' "$tmp/frontier-coverage.log" | grep -F '_underbar' >/dev/null; then
  cat "$tmp/frontier-coverage.log" >&2
  echo 'FAIL [frontier-unpinned-public]: coverage accepted a hand-written generated-name theorem' >&2
  exit 1
fi

# The live Frontier audit must reject a public theorem whose actual Lean closure reaches an
# unaccepted axiom. The fixture wrapper runs the real guarded Lean entry point with this
# isolated package on LEAN_PATH; only the temporary fixture contains the axiom.
cat > "$frontier_tmp/TDAFrontier/AxiomAuditFixture.lean" <<'LEAN'
import Lean
namespace TDAFrontier.AxiomAuditFixture
axiom forbidden : True
theorem customRoot : True := forbidden
end TDAFrontier.AxiomAuditFixture
LEAN
printf '%s\n' 'import TDA' 'import TDAFrontier.AxiomAuditFixture' \
  > "$frontier_tmp/TDAFrontier.lean"
printf '%s\n' 'import TDAFrontier' \
  '#print axioms TDAFrontier.AxiomAuditFixture.customRoot' \
  > "$frontier_tmp/scripts/print_axioms/Simplicial.lean"
if ! fixture_lean_at "$frontier_tmp" -o TDAFrontier/AxiomAuditFixture.olean \
     TDAFrontier/AxiomAuditFixture.lean > "$tmp/frontier-compile.log" 2>&1 || \
   ! fixture_lean_at "$frontier_tmp" -o TDAFrontier.olean TDAFrontier.lean \
     >> "$tmp/frontier-compile.log" 2>&1; then
  cat "$tmp/frontier-compile.log" >&2
  echo 'FAIL [frontier-nonaccepted-closure]: fixture did not compile' >&2
  exit 1
fi
cp scripts/check-axioms.sh "$tmp/scripts/check-axioms.sh"
cat > "$tmp/scripts/lean.sh" <<'LEAN'
#!/usr/bin/env bash
set -euo pipefail
repo_root="$TDA_REPO_ROOT"
fixture_root="$TDA_FRONTIER_FIXTURE"
input="$4"
cd "$repo_root"
exec "$repo_root/scripts/lean.sh" lake env bash -c '
  fixture_root=$1; repo_root=$2; input=$3
  export LEAN_PATH="$fixture_root:$LEAN_PATH"
  exec "$repo_root/scripts/lean.sh" lean "$input"
' fixture "$fixture_root" "$repo_root" "$input"
LEAN
chmod +x "$tmp/scripts/lean.sh"
audit_status=0
TDA_REPO_ROOT="$ROOT" TDA_FRONTIER_FIXTURE="$frontier_tmp" \
  bash "$tmp/scripts/check-axioms.sh" --frontier \
    > "$tmp/frontier-live-audit.log" 2>&1 || audit_status=$?
if [ "$audit_status" -eq 0 ] || \
   ! grep -F 'depends on project axiom TDAFrontier.AxiomAuditFixture.forbidden' \
     "$tmp/frontier-live-audit.log" >/dev/null; then
  cat "$tmp/frontier-live-audit.log" >&2
  echo 'FAIL [frontier-nonaccepted-closure]: live audit accepted the custom axiom' >&2
  exit 1
fi

# A missing declaration is rejected by the real live-audit path when Lean evaluates the
# generated `#print axioms` input, not only by the parser fixture in test-guards.sh.
printf '%s\n' 'import TDAFrontier' \
  '#print axioms TDAFrontier.AxiomAuditFixture.missing' \
  > "$frontier_tmp/scripts/print_axioms/Simplicial.lean"
missing_status=0
TDA_REPO_ROOT="$ROOT" TDA_FRONTIER_FIXTURE="$frontier_tmp" \
  bash "$tmp/scripts/check-axioms.sh" --frontier \
    > "$tmp/frontier-missing-live-audit.log" 2>&1 || missing_status=$?
if [ "$missing_status" -eq 0 ] || \
   ! grep -iF 'unknown constant' "$tmp/frontier-missing-live-audit.log" >/dev/null || \
   ! grep -F 'TDAFrontier.AxiomAuditFixture.missing' \
     "$tmp/frontier-missing-live-audit.log" >/dev/null; then
  cat "$tmp/frontier-missing-live-audit.log" >&2
  echo 'FAIL [frontier-missing-declaration]: live audit did not reject the absent declaration' >&2
  exit 1
fi
echo 'Frontier guard regressions OK — unpinned theorem, non-accepted closure and missing declaration rejected'

echo 'PRIVATE AXIOM REGRESSIONS OK — kernel proofs accepted; forbidden private proofs rejected'
