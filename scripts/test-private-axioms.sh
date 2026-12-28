#!/usr/bin/env bash
# Real Lean regressions for #38 using an isolated TDA root and the unchanged checker, then
# for the Frontier package's `--frontier` audit and coverage wrappers on an isolated package.
# Unsafe fixture proofs exist only in a cleaned temporary directory, never in TDA/ or frontier/.
# This tests the existing gates; it adds no gate to check.sh and no mathlib build.
set -euo pipefail
# The TDA cases run the coverage file directly; this variable would make it strict.
unset TDA_COVERAGE_LIBRARY
ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$ROOT"
if [ "$#" -ne 0 ]; then
  echo 'usage: scripts/test-private-axioms.sh' >&2
  exit 64
fi
mkdir -p "$ROOT/.agents/scratch"
tmp="$(mktemp -d "$ROOT/.agents/scratch/private-axioms.XXXXXX")"
trap 'rm -rf -- "$tmp"' EXIT
mkdir -p "$tmp/TDA" "$tmp/scripts/print_axioms"
cp scripts/check_axiom_coverage.lean "$tmp/scripts/"
printf '%s\n' 'import TDA.AxiomAuditFixture' > "$tmp/TDA.lean"

# lake env supplies the pinned toolchain's search path, read once here. The guarded entry point
# is not nested inside `lake env`: a process Lake spawns need not inherit the outer resource
# locks (it does not on macOS), and the nested lock check then refuses to run. Only these child
# Lean processes see the temporary TDA overlay; the real library and its build cache are never
# overwritten.
base_lean_path="$("$ROOT/scripts/lean.sh" lake env printenv LEAN_PATH)"
fixture_lean() {
  (cd "$tmp" && LEAN_PATH="$tmp${base_lean_path:+:$base_lean_path}" "$ROOT/scripts/lean.sh" lean "$@")
}

run_case() {
  local name="$1" expected="$2" pattern="$3" status=0
  { if [ -n "${fixture_module:-}" ]; then printf '%s\n' 'module'; fi
    printf '%s\n' 'import Lean' 'namespace AxiomAuditFixture'; cat; printf '%s\n' 'end AxiomAuditFixture'; } > "$tmp/TDA/AxiomAuditFixture.lean"
  if ! fixture_lean -o TDA/AxiomAuditFixture.olean TDA/AxiomAuditFixture.lean > "$tmp/compile.log" 2>&1 || \
     ! fixture_lean -o TDA.olean TDA.lean >> "$tmp/compile.log" 2>&1; then
    cat "$tmp/compile.log" >&2
    echo "FAIL [$name]: fixture did not compile" >&2
    exit 1
  fi
  # The production checker runs unchanged, including disk/import reachability and pin
  # discovery, against genuine imported module metadata and kernel declarations.
  fixture_lean -DwarningAsError=true scripts/check_axiom_coverage.lean > "$tmp/check.log" 2>&1 || status=$?
  if { [ "$expected" = pass ] && [ "$status" -ne 0 ]; } || \
     { [ "$expected" = fail ] && [ "$status" -eq 0 ]; } || \
     ! rg -F -- "$pattern" "$tmp/check.log" >/dev/null; then
    cat "$tmp/check.log" >&2
    echo "FAIL [$name]: expected $expected with diagnostic '$pattern', got exit $status" >&2
    exit 1
  fi
  echo "PASS [$name]"
  rg '^COVERAGE TIMING|^PRIVATE AUDIT|^COVERAGE OK|^PRIVATE AXIOM FAILURE:' "$tmp/check.log"
}

# The public root reaches one private proof. The others must be independently audited;
# computation, including native execution, is not itself a theorem trust claim.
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
if ! rg -F '6 private theorem root(s), each audited directly with collectAxioms' "$tmp/check.log" >/dev/null; then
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
if ! rg -F 'sorryAx' "$tmp/check.log" >/dev/null; then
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
  if ! rg -F -- "$pattern" "$tmp/check.log" >/dev/null; then
    cat "$tmp/check.log" >&2
    echo "FAIL [forbidden_private]: missing diagnostic '$pattern'" >&2
    exit 1
  fi
done

# Lean accepts a hand-written theorem whose name Lean reserves or treats as generated: an
# equation lemma `f.eq_2` written before a `def f` with two equations, private or public, and a
# public `g.proof_1`. Neither classifier selects them, so they must be audited directly; a
# generated equation lemma of the same shape (no declaration range) stays out of the audit.
hand_written_generated_names='theorem recursive.eq_2 : (2 : Nat) + 2 = 4 := by native_decide
def recursive : Nat → Nat | 0 => 0 | n + 1 => recursive n
private theorem privateRecursive.eq_2 : (2 : Nat) + 2 = 4 := by native_decide
private def privateRecursive : Nat → Nat | 0 => 0 | n + 1 => privateRecursive n
theorem helper.proof_1 : (2 : Nat) + 2 = 4 := by native_decide
def generated : Nat → Nat | 0 => 0 | n + 1 => generated n
theorem usesGenerated : generated 0 = 0 := by rw [generated.eq_1]'
printf '%s\n' 'import TDA' '#print axioms AxiomAuditFixture.usesGenerated' > "$tmp/scripts/print_axioms/Fixture.lean"
for fixture_module in '' module; do
  # In a module, declarations are private unless public: keep the public ones public.
  if [ -n "$fixture_module" ]; then
    fixture_source="$(printf 'public section\n%s\nend\n' "$hand_written_generated_names")"
  else
    fixture_source="$hand_written_generated_names"
  fi
  run_case "hand_written_generated_names${fixture_module:+_$fixture_module}" fail \
    'HAND-WRITTEN GENERATED-NAME AXIOM FAILURE: AxiomAuditFixture.recursive.eq_2' \
    <<<"$fixture_source"
  for pattern in \
    'HAND-WRITTEN GENERATED-NAME AXIOM FAILURE: AxiomAuditFixture.privateRecursive.eq_2' \
    'HAND-WRITTEN GENERATED-NAME AXIOM FAILURE: AxiomAuditFixture.helper.proof_1' \
    'HAND-WRITTEN GENERATED-NAME AUDIT — 3 theorem(s)'; do
    if ! rg -F -- "$pattern" "$tmp/check.log" >/dev/null; then
      cat "$tmp/check.log" >&2
      echo "FAIL [hand_written_generated_names${fixture_module:+_$fixture_module}]: missing '$pattern'" >&2
      exit 1
    fi
  done
  # The incremental gate's audit body (scripts/check-incremental.sh) applies the same rule.
  mkdir -p "$tmp/.agents/scratch"
  printf '%s\n' TDA.AxiomAuditFixture > "$tmp/.agents/scratch/incremental-audit-scope.txt"
  { printf '%s\n' 'import TDA.AxiomAuditFixture'; cat scripts/lib/incremental-audit-body.lean; } \
    > "$tmp/IncrementalAudit.lean"
  status=0; fixture_lean IncrementalAudit.lean > "$tmp/check.log" 2>&1 || status=$?
  for pattern in recursive.eq_2 privateRecursive.eq_2 helper.proof_1; do
    if [ "$status" -eq 0 ] || ! grep -E "^INCREMENTAL AXIOM FAILURE: .*AxiomAuditFixture\.$pattern depends" "$tmp/check.log" >/dev/null; then
      cat "$tmp/check.log" >&2
      echo "FAIL [incremental_hand_written_generated_names${fixture_module:+_$fixture_module}]: $pattern not rejected (exit $status)" >&2
      exit 1
    fi
  done
  if grep -F 'generated.eq_' "$tmp/check.log" >/dev/null; then
    cat "$tmp/check.log" >&2
    echo 'FAIL [incremental_hand_written_generated_names]: a generated equation lemma was audited as hand-written' >&2
    exit 1
  fi
  echo "PASS [incremental_hand_written_generated_names${fixture_module:+_$fixture_module}]"
done
fixture_module=''
printf '%s\n' 'import TDA' > "$tmp/scripts/print_axioms/Fixture.lean"

# Frontier package: the production wrappers `check-axiom-coverage.sh --frontier` and
# `check-axioms.sh --frontier`, copied into the fixture root, run on an isolated
# `frontier/` package compiled here. Their Lean calls go through a stub `scripts/lean.sh`
# that runs the real guarded entry point with the fixture package first on LEAN_PATH.
f="$tmp/frontier"
mkdir -p "$f/TDAFrontier" "$f/scripts/print_axioms"
printf 'name = "TDA"\n' > "$tmp/lakefile.toml"
cp scripts/check-axioms.sh scripts/check-axiom-coverage.sh "$tmp/scripts/"
mkdir -p "$tmp/scripts/lib"
cp scripts/lib/comparator-coverage.py scripts/lib/comparator-coverage-body.lean \
  scripts/lib/all-declarations-sorry-audit.lean scripts/lib/write-sorry-markers.sh \
  "$tmp/scripts/lib/"
cp scripts/lean-code-scan.awk "$tmp/scripts/"
cat > "$tmp/scripts/lean.sh" <<'SH'
#!/usr/bin/env bash
set -euo pipefail
# Called as `scripts/lean.sh lake env lean <file>`.
cd "$TDA_TEST_FIXTURE"
LEAN_PATH="$TDA_TEST_FIXTURE:$TDA_TEST_LEAN_PATH" exec "$TDA_TEST_REPO_ROOT/scripts/lean.sh" lean "$4"
SH
chmod +x "$tmp/scripts/lean.sh"
# The live audit's input sets this option, which the real TDA library provides.
printf '%s\n' 'import Lean' \
  'register_option linter.auxLemma : Bool := { defValue := true, descr := "fixture" }' \
  > "$f/TDA.lean"
printf '%s\n' 'import TDA' 'import TDAFrontier.AuditFixture' > "$f/TDAFrontier.lean"
frontier_lean() {
  (cd "$f" && LEAN_PATH="$f${base_lean_path:+:$base_lean_path}" "$ROOT/scripts/lean.sh" lean "$@")
}
frontier_case() {  # frontier_case <name> <wrapper> <pin list> <expected diagnostic> <<'LEAN' module LEAN
  local name="$1" wrapper="$2" pins="$3" pattern="$4" status=0
  { printf '%s\n' 'namespace TDA.Basic.AuditFixture'; cat; printf '%s\n' 'end TDA.Basic.AuditFixture'; } \
    > "$f/TDAFrontier/AuditFixture.lean"
  printf '%b' "$pins" > "$f/scripts/print_axioms/Basic.lean"
  if ! frontier_lean -o TDA.olean TDA.lean > "$tmp/compile.log" 2>&1 || \
     ! frontier_lean -o TDAFrontier/AuditFixture.olean TDAFrontier/AuditFixture.lean \
       >> "$tmp/compile.log" 2>&1 || \
     ! frontier_lean -o TDAFrontier.olean TDAFrontier.lean >> "$tmp/compile.log" 2>&1; then
    cat "$tmp/compile.log" >&2
    echo "FAIL [frontier:$name]: fixture did not compile" >&2
    exit 1
  fi
  TDA_TEST_REPO_ROOT="$ROOT" TDA_TEST_FIXTURE="$f" TDA_TEST_LEAN_PATH="$base_lean_path" \
    bash "$tmp/scripts/$wrapper" --frontier \
    > "$tmp/check.log" 2>&1 || status=$?
  if [ "$status" -eq 0 ] || ! grep -F -- "$pattern" "$tmp/check.log" >/dev/null; then
    cat "$tmp/check.log" >&2
    echo "FAIL [frontier:$name]: expected failure with diagnostic '$pattern', got exit $status" >&2
    exit 1
  fi
  echo "PASS [frontier:$name]"
}
# Strict classification: a hand-written name that looks generated still needs a pin.
frontier_case unpinned_public check-axiom-coverage.sh 'import TDAFrontier\n' \
  'MISSING: TDA.Basic.AuditFixture.proof_unpinned' <<'LEAN'
theorem proof_unpinned : True := trivial
theorem «_underbar» : True := trivial
LEAN
if ! grep -F 'MISSING: TDA.Basic.AuditFixture._underbar' "$tmp/check.log" >/dev/null && \
   ! grep -F 'MISSING: TDA.Basic.AuditFixture.«_underbar»' "$tmp/check.log" >/dev/null; then
  cat "$tmp/check.log" >&2
  echo 'FAIL [frontier:unpinned_public]: «_underbar» not reported' >&2
  exit 1
fi
# Strict classification skips reserved names; a hand-written one is audited directly.
frontier_case hand_written_reserved_name check-axiom-coverage.sh 'import TDAFrontier\n' \
  'HAND-WRITTEN GENERATED-NAME AXIOM FAILURE: TDA.Basic.AuditFixture.recursive.eq_2' <<'LEAN'
theorem recursive.eq_2 : (2 : Nat) + 2 = 4 := by native_decide
def recursive : Nat → Nat | 0 => 0 | n + 1 => recursive n
LEAN
frontier_case missing_declaration check-axioms.sh \
  'import TDAFrontier\n#print axioms TDA.Basic.AuditFixture.missing\n' \
  'TDA.Basic.AuditFixture.missing' <<'LEAN'
theorem present : True := trivial
LEAN
frontier_case nonaccepted_closure check-axioms.sh \
  'import TDAFrontier\n#print axioms TDA.Basic.AuditFixture.customRoot\n' \
  'depends on project axiom TDA.Basic.AuditFixture.forbidden' <<'LEAN'
axiom forbidden : True
theorem customRoot : True := forbidden
LEAN

echo 'PRIVATE AXIOM REGRESSIONS OK — kernel proofs accepted; forbidden private proofs rejected'
bash scripts/test-all-declarations-sorry.sh
