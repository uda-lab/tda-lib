#!/usr/bin/env bash
# Self-test for the textual guards' shared lexer (scripts/lean-code-scan.awk), the
# root-aggregator guard, the merge-conflict marker guard, the exposition note check, the live
# axiom audit's record parsing, the embedded cloud-setup pins and the build lock.
# Each case is a Lean snippet plus the expected number of violating lines per mode.
# Run after every edit of the lexer:  bash scripts/test-guards.sh
set -euo pipefail
ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$ROOT"
tmp="$(mktemp -d)"; trap 'rm -rf "$tmp"' EXIT
# Test-owned Git repositories and the guards run against them in a private, predictable
# Git environment. Never let linked-worktree variables redirect fixture Git commands.
fenv() { env -u GIT_DIR -u GIT_WORK_TREE -u GIT_INDEX_FILE GIT_CONFIG_GLOBAL=/dev/null GIT_CONFIG_NOSYSTEM=1 "$@"; }
fgit() { fenv git "$@"; }
fail=0; n=0

# Lexer calls here run in C, as in the guard scripts; the root:locale fixtures cover UTF-8 callers.
# case <name> <expected-sorry-hits> <expected-axiom-hits> <<'EOF' ... EOF
case_() {
  local name="$1" want_s="$2" want_a="$3" f="$tmp/$1.lean" got_s got_a
  cat > "$f"
  n=$((n + 1))
  got_s="$(LC_ALL=C awk -v mode=sorry -f scripts/lean-code-scan.awk "$f" | wc -l)"
  got_a="$(LC_ALL=C awk -v mode=axiom -f scripts/lean-code-scan.awk "$f" | wc -l)"
  if [ "$got_s" -ne "$want_s" ] || [ "$got_a" -ne "$want_a" ]; then
    echo "FAIL [$name]: sorry want $want_s got $got_s; axiom want $want_a got $got_a"; fail=1
  fi
}

# Multibyte text and non-UTF-8 bytes are scanned byte-wise (case_ forces C; see root:locale).
case_ multibyte_bytes 1 0 < <(printf '%b\n' 'example : True := \xe2\x9f\xa8rfl\xe2\x9f\xa9' 'def x := \xff -- sorry' 'example : True := sorry')

# Character literals with a multibyte character (2-, 3- and 4-byte) close at their own quote.
case_ char_literal_guillemet 1 0 <<'EOF'
example : Char × True := ('«', sorry)
EOF
case_ char_literal_guillemet_admit 1 0 <<'EOF'
def c := '«'; admit
EOF
case_ char_literal_3byte 1 0 <<'EOF'
def c := 'ℝ'; sorry
EOF
case_ char_literal_4byte 1 0 <<'EOF'
def c := '😀'; sorry
EOF
case_ char_literal_escape 1 0 <<'EOF'
def c := '\n'; sorry
EOF
case_ char_literal_then_string 2 0 <<'EOF'
def c := ('«', "sorry"); sorry
example : True := sorry
def d := ('«', "sorry")
EOF

case_ plain_sorry 1 0 <<'EOF'
theorem t : True := by sorry
EOF
case_ marked_sorry 0 0 <<'EOF'
theorem t : True := by sorry -- ALLOW_SORRY: #12 statement contract
EOF
case_ sorry_in_comments 0 0 <<'EOF'
-- sorry in a line comment
/- sorry in a block comment
   /- nested sorry -/ still comment -/
/-- docstring: this lemma is sorry-free -/
theorem t : True := trivial
EOF
case_ sorry_in_string 0 0 <<'EOF'
def msg : String := "sorry, admit nothing"
EOF
case_ string_with_comment_opener 1 1 <<'EOF'
def marker : String := "/-"
theorem hidden : False := sorry
axiom bad : False
EOF
case_ escaped_quote_in_string 1 0 <<'EOF'
def s : String := "say \"/-\" here"
theorem t : True := by sorry
EOF
case_ multiline_string 1 0 <<'EOF'
def s : String := "line one /-
line two -- sorry inside string
end"
theorem t : True := by admit
EOF
case_ char_literal_quote 1 0 <<'EOF'
def c : Char := '"'
theorem t : True := by sorry
EOF
case_ char_literal_escaped 1 0 <<'EOF'
def c : Char := '\''
def d : Char := '\n'
theorem t : True := by sorry
EOF
case_ primed_identifiers 1 0 <<'EOF'
theorem h' (h'' : True) : True := by sorry
EOF
case_ axiom_forms 0 4 <<'EOF'
axiom a : True
@[simp] private axiom b : True
noncomputable opaque c : Nat
unsafe def d : Nat := 0
EOF
case_ axiom_marked_and_prose 0 0 <<'EOF'
axiom a : True -- ALLOW_AXIOM: #3 owner-authorised
/-- axiom of choice is used via Classical -/
def axiomatic : Nat := 0
def s := "axiom in a string"
EOF
case_ raw_string_with_hash 1 1 <<'EOF'
def raw : String := r#"text" /- still raw"#
theorem hidden : False := sorry
axiom bad : False
EOF
case_ raw_string_plain_and_double_hash 1 0 <<'EOF'
def a : String := r"no escapes \ here /-"
def b : String := r##"one "# inside"##
theorem t : True := by sorry
EOF
case_ raw_string_multiline 1 0 <<'EOF'
def a : String := r#"first
second /- line
third"#
theorem t : True := by sorry
EOF
case_ r_identifier_not_raw 0 0 <<'EOF'
theorem r (hr : True) : True := hr
def arr : Array Nat := #[]
EOF
case_ marker_inside_string_does_not_count 1 1 <<'EOF'
theorem t : True := by let s := "ALLOW_SORRY: #12"; sorry
axiom bad : "ALLOW_AXIOM: #1" = "ALLOW_AXIOM: #1"
EOF
case_ marker_in_block_comment_does_not_count 1 0 <<'EOF'
theorem t : True := by sorry /- ALLOW_SORRY: #12 -/
EOF
case_ marker_in_trailing_comment_counts 0 0 <<'EOF'
theorem t : True := by sorry -- ALLOW_SORRY: #12 landed incomplete on purpose
EOF
case_ interpolated_string 0 0 <<'EOF'
def m (x : Nat) : String := s!"sorry {x} /- not a comment"
theorem t : True := trivial
EOF
case_ interpolation_hole_is_code 1 0 <<'EOF'
def hidden : String := s!"{(by sorry : Nat)}"
EOF
case_ interpolation_hole_nested 1 0 <<'EOF'
def a (x : Nat) : String := s!"{x} and {toString (f "text /-" x)} and {(by admit : Nat)}"
EOF
case_ interpolation_hole_comment_brace 1 0 <<'EOF'
def hidden := s!"{/- } -/ (by sorry : Nat)}"
EOF
case_ interpolation_hole_line_comment 1 0 <<'EOF'
def hidden := s!"{ -- } comment
  (by sorry : Nat)}"
EOF
case_ keyword_ends_line 0 2 <<'EOF'
axiom
  bad : False
unsafe
  def bad2 : Nat := 0
EOF
case_ keyword_ends_line_marked 0 0 <<'EOF'
axiom -- ALLOW_AXIOM: #7 owner-authorised
  ok : True
EOF
case_ interpolation_escaped_brace 0 0 <<'EOF'
def a : String := s!"\{ sorry \} literal braces"
def b : String := m!"sorry in message text"
EOF
case_ escaped_identifier_with_delimiters 2 1 <<'EOF'
def «a--b» : Nat := sorry
theorem «x/-y» : True := by admit
def «sorry» : Nat := 0
def «say "hi"» : Nat := 0
axiom «c--» : False
EOF

# #1882: a direct use of `sorryAx`, the axiom behind `sorry`, plain or escaped, also inside an
# interpolation hole or through `_root_`; other names containing it are not uses.
case_ direct_sorryAx 11 0 <<'EOF'
def hidden1 : True := sorryAx True false
def hidden2 : True := «sorryAx» True false
def hidden3 : String := s!"{(«sorryAx» Nat false : Nat)}"
def hidden4 : True := _root_.sorryAx True false
def hidden5 : True ∧ True := ⟨sorryAx True false, trivial⟩
def hidden6 : False → False := fun _ ↦sorryAx False false
def hidden7 : True := «sorryAx»True false
def hidden8 : True := (h ▸sorryAx True false)
def hidden9 : Bool := !sorryAx Bool false
def hidden10 : String := s!"{!sorryAx Bool false}"
def hidden11 : Nat := 0sorryAx Nat false
def other : Nat := «sorryAx'» + mySorryAx + Foo.sorryAxiom + «x sorryAx» + sorryAx' + sorryAx₁ + foo!sorryAx + x₁sorryAx + sorryAxé + αsorryAx
EOF
# #1882: an axiom, opaque or unsafe keyword after a command prefix or behind any modifier,
# including `public`; `constant` (no Lean 4 command) only at the start of a line.
case_ prefixed_axiom 0 6 <<'EOF'
set_option linter.all false in axiom bad : False
open Nat in opaque hidden : Nat
public axiom pbad : False
@[simp] public noncomputable opaque o : Nat
private constant c : Nat
def iterate (constant : List Nat) : IO Unit := for x in constant do IO.println x
def u : Nat := unsafe (0 : Nat)
def ok : Nat := Lean.Parser.Command.axiom + 0
def useConstant (constant : Nat) : Nat := constant
theorem axioms_ok : True := trivial
#print axioms axioms_ok
EOF

# A keyword inside a longer name (letter-like or subscript characters included) is no keyword;
# one directly before an escaped name is.
case_ keyword_inside_unicode_name 0 4 <<'EOF'
def f (axiom₁ opaqueα : Nat) : Nat := axiom₁ + opaqueα + βunsafe + ℝopaque + opaqueₐ + axiomé + unsafeⱼ + éunsafe + h'axiom
def b : Bool := !unsafe (pure true : IO Bool) |>.isEmpty
def unsafe₁ : Nat := 0
axiom«hidden» : False
def p : Nat × Nat := ⟨unsafe (0 : Nat), 1⟩
def q : Unit := ⟨⟩axiom bad : False
EOF

# Stable releases reject Issue-authorized holes too; comments remain harmless.
for fixture in marked_sorry plain_sorry; do
  hits="$(LC_ALL=C awk -v mode=stable -f scripts/lean-code-scan.awk "$tmp/$fixture.lean" | wc -l)"
  if [ "$hits" -ne 1 ]; then echo "FAIL [stable:$fixture]: expected one hole"; fail=1; fi
done
for fixture in sorry_in_comments sorry_in_string; do
  hits="$(LC_ALL=C awk -v mode=stable -f scripts/lean-code-scan.awk "$tmp/$fixture.lean" | wc -l)"
  if [ "$hits" -ne 0 ]; then echo "FAIL [stable:$fixture]: comment/string counted"; fail=1; fi
done

# ComparatorChallenge may use sorry only as the entire proof of a configured theorem target.
# Run the real two-mode guard in isolated miniature repositories so the allow and every
# disallowed declaration form are exercised without compiling Lean.
csn=0; cscases=0; csfail=0
comparator_sorry_guard_case() {  # comparator_sorry_guard_case <name> <want> [target] [required output]
  local name="$1" want="$2" target="${3:-TDA.Fixture.target}" expected="${4:-}" \
    d="$tmp/comparator-sorry-$1" got mode out
  cscases=$((cscases + 1))
  mkdir -p "$d/scripts/lib" "$d/ComparatorChallenge"
  cp scripts/check-no-sorry.sh scripts/lean-code-scan.awk "$d/scripts/"
  cp scripts/lib/check-comparator-sorry.py "$d/scripts/lib/"
  printf '%s\n' '{"challenge_module":"ComparatorChallenge.Reference",' \
    '"solution_module":"TDA.Library",' \
    '"theorem_names":["'"$target"'"],"definition_names":[],' \
    '"permitted_axioms":["propext","Classical.choice","Quot.sound"]}' > "$d/comparator.json"
  printf 'import ComparatorChallenge.Reference\n' > "$d/ComparatorChallenge.lean"
  cat > "$d/ComparatorChallenge/Reference.lean"
  for mode in default --stable; do
    got=0; out=""
    if [ "$mode" = default ]; then
      out="$(cd "$d" && bash scripts/check-no-sorry.sh 2>&1)" || got=$?
    else
      out="$(cd "$d" && bash scripts/check-no-sorry.sh --stable 2>&1)" || got=$?
    fi
    csn=$((csn + 1))
    if { [ "$want" -eq 0 ] && [ "$got" -ne 0 ]; } || \
       { [ "$want" -eq 1 ] && [ "$got" -eq 0 ]; }; then
      echo "FAIL [comparator-sorry:$name:$mode]: want $want got $got: $out"
      csfail=1
    fi
    if [ -n "$expected" ] && [[ "$out" != *"$expected"* ]]; then
      echo "FAIL [comparator-sorry:$name:$mode]: missing expected output '$expected': $out"
      csfail=1
    fi
  done
}
comparator_sorry_guard_two_file_case() {
  # comparator_sorry_guard_two_file_case <name> <want> <target> <required output> <second file>
  local name="$1" want="$2" target="$3" expected="$4" second="$5" \
    d="$tmp/comparator-sorry-$1" got mode out
  cscases=$((cscases + 1))
  mkdir -p "$d/scripts/lib" "$d/ComparatorChallenge"
  cp scripts/check-no-sorry.sh scripts/lean-code-scan.awk "$d/scripts/"
  cp scripts/lib/check-comparator-sorry.py "$d/scripts/lib/"
  printf '%s\n' '{"challenge_module":"ComparatorChallenge.Reference",' \
    '"solution_module":"TDA.Library",' \
    '"theorem_names":["'"$target"'"],"definition_names":[],' \
    '"permitted_axioms":["propext","Classical.choice","Quot.sound"]}' > "$d/comparator.json"
  printf 'import ComparatorChallenge.Reference\n' > "$d/ComparatorChallenge.lean"
  cat > "$d/ComparatorChallenge/Reference.lean"
  printf '%s\n' "$second" > "$d/ComparatorChallenge/Other.lean"
  for mode in default --stable; do
    got=0; out=""
    if [ "$mode" = default ]; then
      out="$(cd "$d" && bash scripts/check-no-sorry.sh 2>&1)" || got=$?
    else
      out="$(cd "$d" && bash scripts/check-no-sorry.sh --stable 2>&1)" || got=$?
    fi
    csn=$((csn + 1))
    if { [ "$want" -eq 0 ] && [ "$got" -ne 0 ]; } || \
       { [ "$want" -eq 1 ] && [ "$got" -eq 0 ]; }; then
      echo "FAIL [comparator-sorry:$name:$mode]: want $want got $got: $out"
      csfail=1
    fi
    if [ -n "$expected" ] && [[ "$out" != *"$expected"* ]]; then
      echo "FAIL [comparator-sorry:$name:$mode]: missing expected output '$expected': $out"
      csfail=1
    fi
  done
}
comparator_sorry_guard_case target_whole_proof 0 <<'EOF'
namespace TDA.Fixture
theorem target : True := by
  sorry
end TDA.Fixture
EOF
comparator_sorry_guard_case sorry_after_end 1 <<'EOF'
namespace TDA.Fixture
theorem target : True := by sorry
end TDA.Fixture
#check (sorry : False)
EOF
comparator_sorry_guard_case sorry_in_following_command 1 <<'EOF'
namespace TDA.Fixture
theorem target : True := by sorry
#check (sorry : False)
end TDA.Fixture
EOF
comparator_sorry_guard_case target_then_end_only 0 <<'EOF'
namespace TDA.Fixture
theorem target : True := by sorry
end TDA.Fixture
EOF
comparator_sorry_guard_case qualified_target_at_root 0 <<'EOF'
theorem TDA.Fixture.target : True := by sorry
EOF
comparator_sorry_guard_case qualified_relative_target_in_namespace 0 <<'EOF'
namespace TDA
theorem Fixture.target : True := by sorry
end TDA
EOF
comparator_sorry_guard_case root_qualified_target_in_namespace 0 <<'EOF'
namespace Other
theorem _root_.TDA.Fixture.target : True := by sorry
end Other
EOF
comparator_sorry_guard_case target_explicit_universe_binders 0 <<'EOF'
theorem TDA.Fixture.target.{u_1, u_2, u_3} : True := by sorry
EOF
comparator_sorry_guard_case target_private_preceding_explicit_universes 1 \
  TDA.Fixture.target 'ComparatorChallenge contract target TDA.Fixture.target is not declared as a public theorem in ComparatorChallenge.Reference' <<'EOF'
private
theorem TDA.Fixture.target.{u_1, u_2, u_3} : True := by sorry
EOF
comparator_sorry_guard_case target_private_preceding_no_universes 1 \
  TDA.Fixture.target 'ComparatorChallenge contract target TDA.Fixture.target is not declared as a public theorem in ComparatorChallenge.Reference' <<'EOF'
private
theorem TDA.Fixture.target : True := by sorry
EOF
comparator_sorry_guard_case target_private_multiline_modifiers 1 \
  TDA.Fixture.target 'ComparatorChallenge contract target TDA.Fixture.target is not declared as a public theorem in ComparatorChallenge.Reference' <<'EOF'
private
/-- A doc comment does not detach the visibility modifier. -/
noncomputable
theorem TDA.Fixture.target : True := by sorry
EOF
comparator_sorry_guard_case target_modifier_with_unexpected_code 1 \
  TDA.Fixture.target 'Comparator modifier/attribute prefix could not be attached to a declaration' <<'EOF'
private unexpected
theorem TDA.Fixture.target : True := by sorry
EOF
comparator_sorry_guard_case target_private_nonrec_prefix 1 \
  TDA.Fixture.target 'ComparatorChallenge contract target TDA.Fixture.target is not declared as a public theorem in ComparatorChallenge.Reference' <<'EOF'
private nonrec
theorem TDA.Fixture.target : True := by sorry
EOF
comparator_sorry_guard_case target_private_nonrec_same_line 1 \
  TDA.Fixture.target 'ComparatorChallenge contract target TDA.Fixture.target is not declared as a public theorem in ComparatorChallenge.Reference' <<'EOF'
private nonrec theorem TDA.Fixture.target : True := by sorry
EOF
comparator_sorry_guard_case target_nested_attribute_modifier_unexpected 1 \
  TDA.Fixture.target \
  'Comparator modifier/attribute prefix could not be attached to a declaration' <<'EOF'
@[aesop safe (rule_sets := [rules])] private unexpected
theorem TDA.Fixture.target : True := by sorry
EOF
comparator_sorry_guard_case target_nested_attribute_private_nonrec 1 \
  TDA.Fixture.target 'ComparatorChallenge contract target TDA.Fixture.target is not declared as a public theorem in ComparatorChallenge.Reference' <<'EOF'
@[aesop safe (rule_sets := [rules])] private nonrec
theorem TDA.Fixture.target : True := by sorry
EOF
comparator_sorry_guard_case target_nested_attribute_before_public 0 <<'EOF'
@[simp, aesop safe (rule_sets := [rules])]
theorem TDA.Fixture.target : True := by sorry
EOF
comparator_sorry_guard_case private_in_macro_quote 1 \
  TDA.Fixture.target \
  'Comparator modifier/attribute prefix could not be attached to a declaration' <<'EOF'
macro "t" : command => `(private theorem x : True := trivial)
theorem TDA.Fixture.target : True := by sorry
EOF
comparator_sorry_guard_case pending_private_with_macro_quote 1 TDA.Fixture.target \
  'ComparatorChallenge/Reference.lean:3: Comparator modifier/attribute prefix' <<'EOF'
import Lean
private
def helper : Lean.MacroM (Lean.TSyntax `command) := `(private theorem x : True := trivial)
theorem TDA.Fixture.target : True := by sorry
EOF
comparator_sorry_guard_case inline_private_with_macro_quote 1 TDA.Fixture.target \
  'ComparatorChallenge/Reference.lean:1: Comparator modifier/attribute prefix' <<'EOF'
private def helper := `(private theorem x : True := trivial)
theorem TDA.Fixture.target : True := by sorry
EOF
comparator_sorry_guard_case private_question_mark_identifier 0 <<'EOF'
def private? := false
theorem TDA.Fixture.target : True := by sorry
EOF
comparator_sorry_guard_case target_multiline_attribute 0 <<'EOF'
@[
  simp
]
theorem TDA.Fixture.target : True := by sorry
EOF
comparator_sorry_guard_case helper_private_after_multiline_attribute 0 <<'EOF'
@[inline
  ] private
def helper := false
theorem TDA.Fixture.target : True := by sorry
EOF
comparator_sorry_guard_case target_private_after_multiline_attribute 1 TDA.Fixture.target \
  'ComparatorChallenge contract target TDA.Fixture.target is not declared as a public theorem in ComparatorChallenge.Reference' <<'EOF'
@[
  simp
] private
theorem TDA.Fixture.target : True := by sorry
EOF
comparator_sorry_guard_case private_inside_multiline_attribute 1 TDA.Fixture.target \
  'ComparatorChallenge/Reference.lean:2: Comparator modifier/attribute prefix' <<'EOF'
@[
  foo private
]
theorem TDA.Fixture.target : True := by sorry
EOF
comparator_sorry_guard_case target_protected_preceding 1 \
  TDA.Fixture.target 'ComparatorChallenge contract target TDA.Fixture.target is not declared as a public theorem in ComparatorChallenge.Reference' <<'EOF'
protected
theorem TDA.Fixture.target : True := by sorry
EOF
comparator_sorry_guard_case target_preceding_attribute 0 <<'EOF'
@[simp]
theorem TDA.Fixture.target : True := by sorry
EOF
comparator_sorry_guard_case target_preceding_doc_comment 0 <<'EOF'
/-- Public target documentation stays attached to the following theorem. -/
theorem TDA.Fixture.target : True := by sorry
EOF
comparator_sorry_guard_case qualified_relative_non_target 1 <<'EOF'
namespace Other
theorem TDA.Fixture.target : True := by sorry
end Other
EOF
comparator_sorry_guard_case nested_named_section_after_namespace 0 \
  TDA.Stability.Flow.target <<'EOF'
namespace TDA
namespace Stability
section Named
end Named
theorem Flow.target : True := by sorry
end Stability
end TDA
EOF
comparator_sorry_guard_case dotted_namespace_end_root_target 0 A.B.target <<'EOF'
namespace A.B
end A.B
theorem A.B.target : True := by sorry
EOF
comparator_sorry_guard_case dotted_namespace_end_does_not_leak 1 A.B.target <<'EOF'
namespace A.B
end A.B
theorem target : True := by sorry
EOF
comparator_sorry_guard_case dotted_namespace_end_component_mismatch 1 A.B.target <<'EOF'
namespace A.B
end A
theorem target : True := by sorry
EOF
comparator_sorry_guard_case bare_end_on_named_section 1 <<'EOF'
namespace TDA
section Named
end
theorem Fixture.target : True := by sorry
end TDA
EOF
comparator_sorry_guard_case target_without_reference 1 <<'EOF'
namespace TDA.Fixture
theorem unrelated : True := trivial
end TDA.Fixture
EOF
comparator_sorry_guard_case target_partial_proof 1 <<'EOF'
namespace TDA.Fixture
theorem target : True := by
  have h : True := sorry
  exact h
end TDA.Fixture
EOF
comparator_sorry_guard_case definition 1 <<'EOF'
namespace TDA.Fixture
theorem target : True := trivial
def hidden : True := sorry
end TDA.Fixture
EOF
comparator_sorry_guard_case instance 1 <<'EOF'
namespace TDA.Fixture
theorem target : True := trivial
instance : Inhabited Nat := ⟨sorry⟩
end TDA.Fixture
EOF
comparator_sorry_guard_case include_and_attribute_instance 0 TDA.Fixture.target <<'EOF'
namespace TDA.Fixture
variable (h : True)
include h
structure Holder where
  [inh : Inhabited Nat]
attribute [instance] Holder.inh
theorem target : True := by sorry
end TDA.Fixture
EOF
# `include` ends the target proof before it: the stray `sorry` after `include` is reported, and
# its diagnostic is the last one.
comparator_sorry_guard_case include_ends_target_proof 1 TDA.Fixture.target \
  $'Reference.lean:5: sorry is not the whole proof of a contract target theorem\nERROR: disallowed' <<'EOF'
namespace TDA.Fixture
variable (h : True)
theorem target : True := by sorry
include h
  · sorry
end TDA.Fixture
EOF
# The incomplete instance is reported, and the `attribute [instance]` row after it adds no
# diagnostic: the instance's diagnostic is the last one.
comparator_sorry_guard_case attribute_instance_after_sorry_instance 1 TDA.Fixture.target \
  $'Reference.lean:5: sorry is not the whole proof of a contract target theorem\nERROR: disallowed' <<'EOF'
namespace TDA.Fixture
structure Holder where
  [inh : Inhabited Nat]
theorem target : True := by sorry
instance : Inhabited Nat := sorry
attribute [instance] Holder.inh
end TDA.Fixture
EOF
comparator_sorry_guard_case helper_lemma 1 <<'EOF'
namespace TDA.Fixture
theorem target : True := trivial
theorem helper : True := by sorry
end TDA.Fixture
EOF
comparator_sorry_guard_case non_target_theorem 1 <<'EOF'
namespace TDA.Fixture
theorem target : True := trivial
theorem other : True := by sorry
end TDA.Fixture
EOF
comparator_sorry_guard_case target_statement 1 <<'EOF'
namespace TDA.Fixture
theorem target : sorry = True := by trivial
end TDA.Fixture
EOF
comparator_sorry_guard_case marker_does_not_authorize 1 <<'EOF'
namespace TDA.Fixture
theorem target : True := trivial
theorem helper : True := by sorry -- ALLOW_SORRY: #1931 no
end TDA.Fixture
EOF
comparator_sorry_guard_case direct_sorryAx 1 <<'EOF'
namespace TDA.Fixture
theorem target : True := by sorryAx True false
end TDA.Fixture
EOF
comparator_sorry_guard_case nested_string_before_sorryAx 1 \
  TDA.Fixture.target 'admit and sorryAx are never allowed in ComparatorChallenge' <<'EOF'
namespace TDA.Fixture
theorem target : True := sorry
def d := custom!"{("text", sorryAx Nat false)}"
end TDA.Fixture
EOF
comparator_sorry_guard_case equation_then_inline_theorem 1 TDA.Fixture.target \
  'unexpected command keyword theorem' <<'EOF'
namespace TDA.Fixture
theorem target : Nat → True | _ => trivial theorem other : False := by sorry
end TDA.Fixture
EOF
comparator_sorry_guard_case equation_then_inline_def 1 TDA.Fixture.target \
  'unexpected command keyword def' <<'EOF'
namespace TDA.Fixture
theorem target : Nat → True | _ => trivial def bad : False := by sorry
end TDA.Fixture
EOF
comparator_sorry_guard_case equation_then_inline_instance 1 TDA.Fixture.target \
  'unexpected command keyword instance' <<'EOF'
namespace TDA.Fixture
theorem target : Nat → True | _ => trivial instance : Inhabited Empty :=
  sorry
end TDA.Fixture
EOF
comparator_sorry_guard_case universes_then_inline_theorem 1 TDA.Fixture.target \
  'unexpected command keyword theorem' <<'EOF'
theorem TDA.Fixture.target.{u} : Nat → True | _ => trivial theorem other : False := by sorry
EOF
comparator_sorry_guard_case nonrec_then_inline_theorem 1 TDA.Fixture.target \
  'unexpected command keyword theorem' <<'EOF'
nonrec
theorem TDA.Fixture.target : Nat → True | _ => trivial theorem other : False := by sorry
EOF
comparator_sorry_guard_case multiline_attribute_then_inline_theorem 1 TDA.Fixture.target \
  'unexpected command keyword theorem' <<'EOF'
@[
  simp
] theorem TDA.Fixture.target : Nat → True | _ => trivial theorem other : False := by sorry
EOF
comparator_sorry_guard_case equation_then_separate_theorem 0 <<'EOF'
@[
  simp
] theorem TDA.Fixture.target.{u} : Nat → True | _ => trivial
theorem other : True := by trivial
EOF
comparator_sorry_guard_case inline_end 1 TDA.Fixture.target \
  'unexpected command keyword end' <<'EOF'
namespace TDA.Fixture
def helper : Nat := 0 end TDA.Fixture
theorem target : True := by sorry
theorem _root_.TDA.Fixture.target : True := trivial
EOF
comparator_sorry_guard_case inline_end_with_universes 1 TDA.Fixture.target \
  'unexpected command keyword end' <<'EOF'
namespace TDA.Fixture
def helper : Nat := 0 end TDA.Fixture
theorem target.{u} : True := by sorry
theorem _root_.TDA.Fixture.target : True := trivial
EOF
comparator_sorry_guard_case inline_end_with_multiline_attribute 1 TDA.Fixture.target \
  'unexpected command keyword end' <<'EOF'
namespace TDA.Fixture
def helper : Nat := 0 end TDA.Fixture
@[
  simp
] theorem target : True := by sorry
theorem _root_.TDA.Fixture.target : True := trivial
EOF
comparator_sorry_guard_case inline_end_with_nonrec 1 TDA.Fixture.target \
  'unexpected command keyword end' <<'EOF'
namespace TDA.Fixture
def helper : Nat := 0 end TDA.Fixture
nonrec
theorem target : True := by sorry
theorem _root_.TDA.Fixture.target : True := trivial
EOF
comparator_sorry_guard_case inline_namespace 1 TDA.Fixture.target \
  'unexpected command keyword namespace' <<'EOF'
theorem TDA.Fixture.target : True := by sorry
def helper : Nat := 0 namespace Hidden
EOF
comparator_sorry_guard_case inline_section 1 TDA.Fixture.target \
  'unexpected command keyword section' <<'EOF'
theorem TDA.Fixture.target : True := by sorry
def helper : Nat := 0 section Hidden
EOF
comparator_sorry_guard_case duplicate_qualified_name 1 TDA.Fixture.target \
  'duplicate declaration TDA.Fixture.target' <<'EOF'
namespace TDA.Fixture
theorem target : True := by sorry
end TDA.Fixture
theorem _root_.TDA.Fixture.target.{u} : True := trivial
EOF
comparator_sorry_guard_case distinct_qualified_names 0 <<'EOF'
namespace TDA.Fixture
theorem target : True := by sorry
end TDA.Fixture
namespace Other
theorem target : True := trivial
end Other
EOF
comparator_sorry_guard_case open_namespace 1 TDA.Fixture.target \
  'unclosed namespace at end of Comparator file' <<'EOF'
namespace TDA.Fixture
theorem target : True := by sorry
EOF
comparator_sorry_guard_case open_noncomputable_section 0 <<'EOF'
noncomputable section
namespace TDA.Fixture
theorem target : True := by sorry
end TDA.Fixture
EOF
comparator_sorry_guard_case open_named_section 0 <<'EOF'
section Named
theorem TDA.Fixture.target : True := by sorry
EOF
comparator_sorry_guard_case split_noncomputable_section 1 TDA.Fixture.target \
  'Comparator modifier/attribute prefix could not be attached to a declaration' <<'EOF'
noncomputable
section
theorem TDA.Fixture.target : True := by sorry
EOF
comparator_sorry_guard_case equation_then_simproc 1 TDA.Fixture.target \
  'unsupported Comparator command word simproc' <<'EOF'
namespace TDA.Fixture
theorem target : Nat → True | _ => trivial
simproc helper (Nat.succ _) := by sorry
end TDA.Fixture
EOF
comparator_sorry_guard_case equation_then_public 1 TDA.Fixture.target \
  'unsupported Comparator command word public' <<'EOF'
namespace TDA.Fixture
theorem target : Nat → True | _ => trivial
public theorem other : False := by sorry
end TDA.Fixture
EOF
comparator_sorry_guard_case nonrec_equation_then_public 1 TDA.Fixture.target \
  'unsupported Comparator command word public' <<'EOF'
nonrec
theorem TDA.Fixture.target : Nat → True | _ => trivial
public theorem other : False := by sorry
EOF
comparator_sorry_guard_case multiline_attribute_equation_then_simproc 1 TDA.Fixture.target \
  'unsupported Comparator command word simproc' <<'EOF'
@[
  simp
] theorem TDA.Fixture.target : Nat → True | _ => trivial
simproc helper (Nat.succ _) := by sorry
EOF
comparator_sorry_guard_case equation_then_unknown_word 1 TDA.Fixture.target \
  'unrecognized Comparator command' <<'EOF'
theorem TDA.Fixture.target : Nat → True | _ => trivial
customCommand helper := by sorry
EOF
comparator_sorry_guard_case indented_equation_continuation 0 <<'EOF'
theorem TDA.Fixture.target : Nat → True
  | _ => trivial
theorem other : True := by
  trivial
EOF
comparator_sorry_guard_case where_field_hole 1 TDA.Fixture.target \
  'sorry in a target with where is forbidden' <<'EOF'
namespace TDA.Fixture
theorem target : Subsingleton Unit where
  allEq := by sorry
end TDA.Fixture
EOF
comparator_sorry_guard_case where_field_proved 0 <<'EOF'
namespace TDA.Fixture
theorem target : Subsingleton Unit where
  allEq := by intro a b; cases a; cases b; rfl
end TDA.Fixture
EOF
comparator_sorry_guard_case module_header 1 TDA.Fixture.target \
  'module is forbidden in ComparatorChallenge' <<'EOF'
module
theorem TDA.Fixture.target : True := by sorry
EOF
comparator_sorry_guard_case module_declaration_name 0 TDA.Fixture.target <<'EOF'
namespace TDA.Fixture
noncomputable def module : Nat := 0
theorem target : True := by sorry
end TDA.Fixture
EOF
comparator_sorry_guard_case stop_tactic 1 TDA.Fixture.target \
  'stop is forbidden in ComparatorChallenge' <<'EOF'
theorem TDA.Fixture.target : True := by sorry
def helper : False := by stop exact trivial
EOF
comparator_sorry_guard_case ordinary_import_and_keyword_literals 0 <<'EOF'
import Lean
-- module, section, stop
def stop? := "module stop theorem end"
theorem TDA.Fixture.target : True := by sorry
EOF
comparator_sorry_guard_case adjacent_hash_commands 1 TDA.Fixture.target \
  'unexpected command keyword #check' <<'EOF'
theorem TDA.Fixture.target : True := by sorry
#check Nat#check Nat
EOF
comparator_sorry_guard_case separate_hash_commands 0 <<'EOF'
theorem TDA.Fixture.target : True := by sorry
#check Nat
#check Nat
EOF
comparator_sorry_guard_case duplicate_escaped_declaration 1 TDA.Fixture.target \
  'declaration requires an unescaped name on its row' <<'EOF'
theorem TDA.Fixture.target : True := by sorry
theorem TDA.Fixture.«target» : True := trivial
EOF
comparator_sorry_guard_case duplicate_split_declaration 1 TDA.Fixture.target \
  'declaration requires an unescaped name on its row' <<'EOF'
theorem TDA.Fixture.target : True := by sorry
theorem
  TDA.Fixture.target : True := trivial
EOF
comparator_sorry_guard_case escaped_namespace_name 1 TDA.Fixture.target \
  'namespace name must be unescaped' <<'EOF'
theorem TDA.Fixture.target : True := by sorry
namespace «Fixture»
def helper : Nat := 0
end «Fixture»
EOF
comparator_sorry_guard_case priority_instance_escaped_name 1 TDA.Fixture.target \
  'declaration requires an unescaped name on its row' <<'EOF'
theorem TDA.Fixture.target : True := by sorry
instance (priority := 100) TDA.Fixture.«helper» : Inhabited Unit := ⟨()⟩
EOF
comparator_sorry_guard_case priority_instance_split_name 1 TDA.Fixture.target \
  'declaration requires an unescaped name on its row' <<'EOF'
theorem TDA.Fixture.target : True := by sorry
instance (priority := 100)
  TDA.Fixture.target : Inhabited Unit := ⟨()⟩
EOF
comparator_sorry_guard_case priority_instance_duplicate_name 1 TDA.Fixture.target \
  'duplicate declaration TDA.Fixture.target' <<'EOF'
theorem TDA.Fixture.target : True := by sorry
instance (priority := 100) TDA.Fixture.target : Inhabited Unit := ⟨()⟩
EOF
comparator_sorry_guard_case priority_instance_anonymous 0 <<'EOF'
theorem TDA.Fixture.target : True := by sorry
instance (priority := 100) : Inhabited Unit := ⟨()⟩
EOF
comparator_sorry_guard_case priority_instance_named_fresh 0 <<'EOF'
theorem TDA.Fixture.target : True := by sorry
instance (priority := 100) TDA.Fixture.helper : Inhabited Unit := ⟨()⟩
EOF
comparator_sorry_guard_case anonymous_instance_next_row_colon 0 <<'EOF'
theorem TDA.Fixture.target : True := by sorry
instance
  : Inhabited Unit := ⟨()⟩
EOF
comparator_sorry_guard_case anonymous_priority_instance_next_row_colon 0 <<'EOF'
theorem TDA.Fixture.target : True := by sorry
instance (priority := 100)
  : Inhabited Unit := ⟨()⟩
EOF
comparator_sorry_guard_case anonymous_modified_instance_next_row_colon 0 <<'EOF'
theorem TDA.Fixture.target : True := by sorry
@[simp]
private instance (priority := 100)
  : Inhabited Unit := ⟨()⟩
EOF
comparator_sorry_guard_case anonymous_instance_next_row_paren 0 <<'EOF'
theorem TDA.Fixture.target : True := by sorry
instance
  (α : Type) [Inhabited α] : Inhabited (Option α) := ⟨some default⟩
EOF
comparator_sorry_guard_case anonymous_instance_next_row_square 0 <<'EOF'
theorem TDA.Fixture.target : True := by sorry
instance
  [Inhabited Unit] : Inhabited (Option Unit) := ⟨some default⟩
EOF
comparator_sorry_guard_case anonymous_instance_next_row_brace 0 <<'EOF'
theorem TDA.Fixture.target : True := by sorry
instance
  {α : Type} [Inhabited α] : Inhabited (Option α) := ⟨some default⟩
EOF
comparator_sorry_guard_case anonymous_instance_next_row_double_brace 0 <<'EOF'
theorem TDA.Fixture.target : True := by sorry
instance
  ⦃α : Type⦄ [Inhabited α] : Inhabited (Option α) := ⟨some default⟩
EOF
comparator_sorry_guard_case anonymous_instance_next_row_name 1 TDA.Fixture.target \
  'declaration requires an unescaped name on its row' <<'EOF'
theorem TDA.Fixture.target : True := by sorry
instance
  TDA.Fixture.helper : Inhabited Unit := ⟨()⟩
EOF
comparator_sorry_guard_case anonymous_instance_next_row_priority_name 1 TDA.Fixture.target \
  'declaration requires an unescaped name on its row' <<'EOF'
theorem TDA.Fixture.target : True := by sorry
instance
  (priority := 100) helper : Inhabited Unit := ⟨()⟩
EOF
comparator_sorry_guard_case anonymous_instance_next_row_split_priority_name 1 \
  TDA.Fixture.target 'declaration requires an unescaped name on its row' <<'EOF'
theorem TDA.Fixture.target : True := by sorry
instance
  (priority := 100)
  helper : Inhabited Unit := ⟨()⟩
EOF
comparator_sorry_guard_case anonymous_instance_next_row_split_priority_type 1 \
  TDA.Fixture.target 'declaration requires an unescaped name on its row' <<'EOF'
theorem TDA.Fixture.target : True := by sorry
instance
  (priority := 100)
  : Inhabited Unit := ⟨()⟩
EOF
comparator_sorry_guard_case anonymous_instance_next_row_assignment 1 TDA.Fixture.target \
  'declaration requires an unescaped name on its row' <<'EOF'
theorem TDA.Fixture.target : True := by sorry
instance
  := (inferInstance : Inhabited Unit)
EOF
comparator_sorry_guard_case anonymous_instance_next_row_existing_name 1 TDA.Fixture.target \
  'declaration requires an unescaped name on its row' <<'EOF'
theorem TDA.Fixture.target : True := by sorry
def helper : Unit := ()
instance
  (priority := 100) helper : Inhabited Unit := ⟨()⟩
EOF
comparator_sorry_guard_case anonymous_instance_next_row_multiline_priority_name 1 \
  TDA.Fixture.target 'declaration requires an unescaped name on its row' <<'EOF'
theorem TDA.Fixture.target : True := by sorry
instance
  (
    priority := 100) helper : Inhabited Unit := ⟨()⟩
EOF
comparator_sorry_guard_case anonymous_instance_next_row_split_priority_assignment 1 \
  TDA.Fixture.target 'declaration requires an unescaped name on its row' <<'EOF'
theorem TDA.Fixture.target : True := by sorry
instance
  (priority
    := 100) helper : Inhabited Unit := ⟨()⟩
EOF
comparator_sorry_guard_case anonymous_instance_next_row_split_priority_tokens 1 \
  TDA.Fixture.target 'declaration requires an unescaped name on its row' <<'EOF'
theorem TDA.Fixture.target : True := by sorry
instance
  (
    priority
    :=
    100) helper : Inhabited Unit := ⟨()⟩
EOF
comparator_sorry_guard_case anonymous_instance_next_row_priority_after_comment 1 \
  TDA.Fixture.target 'declaration requires an unescaped name on its row' <<'EOF'
theorem TDA.Fixture.target : True := by sorry
instance
  ( /- c -/ priority := 100) helper : Inhabited Unit := ⟨()⟩
EOF
comparator_sorry_guard_case anonymous_instance_next_row_multiline_binder_named_priority 0 \
  <<'EOF'
theorem TDA.Fixture.target : True := by sorry
instance
  (
    priority : Type) : Inhabited (Option priority) := ⟨none⟩
EOF
comparator_sorry_guard_case anonymous_instance_command_row_split_priority 1 \
  TDA.Fixture.target 'declaration requires an unescaped name on its row' <<'EOF'
theorem TDA.Fixture.target : True := by sorry
instance (priority
  := 100) helper : Inhabited Unit := ⟨()⟩
EOF
comparator_sorry_guard_case anonymous_instance_at_end_of_file 1 TDA.Fixture.target \
  'declaration requires an unescaped name on its row' <<'EOF'
theorem TDA.Fixture.target : True := by sorry
instance
EOF
comparator_sorry_guard_case duplicate_private_name_same_file 1 TDA.Fixture.target \
  'duplicate declaration helper' <<'EOF'
theorem TDA.Fixture.target : True := by sorry
private theorem helper : True := trivial
private theorem helper : True := trivial
EOF
comparator_sorry_guard_case duplicate_private_nonprivate_name_same_file 1 TDA.Fixture.target \
  'duplicate declaration helper' <<'EOF'
theorem TDA.Fixture.target : True := by sorry
private theorem helper : True := trivial
theorem helper : True := trivial
EOF
comparator_sorry_guard_case duplicate_nonprivate_private_name_same_file 1 TDA.Fixture.target \
  'duplicate declaration helper' <<'EOF'
theorem TDA.Fixture.target : True := by sorry
theorem helper : True := trivial
private theorem helper : True := trivial
EOF
comparator_sorry_guard_two_file_case private_name_in_two_files 0 TDA.Fixture.target '' \
  'private theorem helper : True := trivial' <<'EOF'
theorem TDA.Fixture.target : True := by sorry
private theorem helper : True := trivial
EOF
comparator_sorry_guard_two_file_case nonprivate_then_private_across_files 0 \
  TDA.Fixture.target '' 'theorem helper : True := trivial' <<'EOF'
theorem TDA.Fixture.target : True := by sorry
private theorem helper : True := trivial
EOF
comparator_sorry_guard_two_file_case private_then_nonprivate_across_files 0 \
  TDA.Fixture.target '' 'private theorem helper : True := trivial' <<'EOF'
theorem TDA.Fixture.target : True := by sorry
theorem helper : True := trivial
EOF
comparator_sorry_guard_two_file_case nonprivate_name_in_two_files 1 TDA.Fixture.target \
  'duplicate declaration helper' 'theorem helper : True := trivial' <<'EOF'
theorem TDA.Fixture.target : True := by sorry
theorem helper : True := trivial
EOF
statement_sorry_guard_case() {  # statement_sorry_guard_case <name> <want> [solution source]
  local name="$1" want="$2" solution_source="${3:-}" d="$tmp/statement-sorry-$1" got mode out
  cscases=$((cscases + 1))
  mkdir -p "$d/scripts/lib" "$d/ComparatorStatements/Challenge" \
    "$d/ComparatorStatements/Solution"
  cp scripts/check-no-sorry.sh scripts/lean-code-scan.awk "$d/scripts/"
  cp scripts/lib/check-comparator-sorry.py "$d/scripts/lib/"
  printf '%s\n' '{"challenge_module":"ComparatorStatements.Challenge",' \
    '"solution_module":"ComparatorStatements.Solution",' \
    '"theorem_names":["ComparatorStatement.TDA.Fixture.target"],' \
    '"definition_names":[],"permitted_axioms":["propext","Classical.choice","Quot.sound"]}' \
    > "$d/comparator-statements.json"
  printf 'import ComparatorStatements.Challenge.Target\n' \
    > "$d/ComparatorStatements/Challenge.lean"
  printf 'import ComparatorStatements.Solution.Target\n' \
    > "$d/ComparatorStatements/Solution.lean"
  cat > "$d/ComparatorStatements/Challenge/Target.lean"
  printf '%s\n' 'import Lean' 'namespace ComparatorStatement.TDA.Fixture' \
    'theorem target : True := by trivial' 'end ComparatorStatement.TDA.Fixture' \
    > "$d/ComparatorStatements/Solution/Target.lean"
  if [ -n "$solution_source" ]; then
    printf '%s\n' "$solution_source" > "$d/ComparatorStatements/Solution/Other.lean"
  fi
  for mode in default --stable; do
    got=0; out=""
    if [ "$mode" = default ]; then
      out="$(cd "$d" && bash scripts/check-no-sorry.sh 2>&1)" || got=$?
    else
      out="$(cd "$d" && bash scripts/check-no-sorry.sh --stable 2>&1)" || got=$?
    fi
    csn=$((csn + 1))
    if { [ "$want" -eq 0 ] && [ "$got" -ne 0 ]; } || \
       { [ "$want" -eq 1 ] && [ "$got" -eq 0 ]; }; then
      echo "FAIL [statement-sorry:$name:$mode]: want $want got $got: $out"
      csfail=1
    fi
  done
}
statement_sorry_guard_case statement_target_whole_proof 0 <<'EOF'
namespace ComparatorStatement.TDA.Fixture
theorem target : True := by sorry
end ComparatorStatement.TDA.Fixture
EOF
statement_sorry_guard_case statement_target_let_statement 0 <<'EOF'
namespace ComparatorStatement.TDA.Fixture
theorem target : (let n := 1; n = 1) := by sorry
end ComparatorStatement.TDA.Fixture
EOF
statement_sorry_guard_case statement_target_without_sorry 1 <<'EOF'
namespace ComparatorStatement.TDA.Fixture
theorem target : True := by trivial
end ComparatorStatement.TDA.Fixture
EOF
statement_sorry_guard_case statement_non_target_declaration 1 <<'EOF'
namespace ComparatorStatement.TDA.Fixture
theorem target : True := by sorry
theorem helper : True := by trivial
end ComparatorStatement.TDA.Fixture
EOF
statement_sorry_guard_case statement_non_target_definition 1 <<'EOF'
namespace ComparatorStatement.TDA.Fixture
theorem target : True := by sorry
def helper : Nat := 1
end ComparatorStatement.TDA.Fixture
EOF
statement_sorry_guard_case statement_solution_sorry 1 \
  'namespace ComparatorStatements.Solution; theorem target : True := by sorry; end ComparatorStatements.Solution' <<'EOF'
namespace ComparatorStatement.TDA.Fixture
theorem target : True := by sorry
end ComparatorStatement.TDA.Fixture
EOF
# The Frontier package's statement-only library obeys the same rules under frontier/
# (`check-comparator-sorry.py --frontier <root>`); like `ComparatorStatements/Challenge`, its
# challenge subtree is pruned from the textual scan and checked by that guard in both modes.
frontier_statement_sorry_guard_case() {
  # frontier_statement_sorry_guard_case <name> <want> <required output> [solution source]
  local name="$1" want="$2" expected="$3" solution_source="${4:-}" \
    d="$tmp/frontier-statement-sorry-$1" got mode out textual_want textual_expected
  local lib="$d/frontier/FrontierComparatorStatements"
  cscases=$((cscases + 1))
  mkdir -p "$d/scripts/lib" "$lib/Challenge" "$lib/Solution"
  cp scripts/check-no-sorry.sh scripts/lean-code-scan.awk "$d/scripts/"
  cp scripts/lib/check-comparator-sorry.py "$d/scripts/lib/"
  printf '%s\n' '{"challenge_module":"FrontierComparatorStatements.Challenge",' \
    '"solution_module":"FrontierComparatorStatements.Solution",' \
    '"theorem_names":["ComparatorStatement.TDA.Fixture.target"],' \
    '"definition_names":[],"permitted_axioms":["propext","Classical.choice","Quot.sound"]}' \
    > "$d/frontier/comparator-statements.json"
  printf 'import FrontierComparatorStatements.Challenge.Target\n' > "$lib/Challenge.lean"
  printf 'import FrontierComparatorStatements.Solution.Target\n' > "$lib/Solution.lean"
  cat > "$lib/Challenge/Target.lean"
  printf '%s\n' 'namespace ComparatorStatement.TDA.Fixture' \
    'theorem target : True := by trivial' 'end ComparatorStatement.TDA.Fixture' \
    > "$lib/Solution/Target.lean"
  if [ -n "$solution_source" ]; then
    printf '%s\n' "$solution_source" > "$lib/Solution/Other.lean"
  fi
  csn=$((csn + 1))
  got=0
  out="$(cd "$d" && python3 -I -B scripts/lib/check-comparator-sorry.py --frontier . 2>&1)" || got=$?
  if [ "$got" -ne "$want" ] || [[ "$out" != *"$expected"* ]]; then
    echo "FAIL [frontier-statement-sorry:$name]: want exit $want and '$expected', got $got: $out"
    csfail=1
  fi
  # The textual scan reports the Frontier solution itself and the challenge through the guard,
  # whose success line it does not print.
  if [ -n "$solution_source" ]; then
    textual_want=1
    textual_expected="./frontier/FrontierComparatorStatements/Solution/Other.lean:1:"
  elif [ "$want" -eq 0 ]; then
    textual_want=0
    textual_expected="no disallowed 'sorry'/'admit'/'sorryAx' in Lean sources."
  else
    textual_want="$want"
    textual_expected="$expected"
  fi
  for mode in default --stable; do
    csn=$((csn + 1))
    got=0
    if [ "$mode" = default ]; then
      out="$(cd "$d" && bash scripts/check-no-sorry.sh 2>&1)" || got=$?
    else
      out="$(cd "$d" && bash scripts/check-no-sorry.sh --stable 2>&1)" || got=$?
    fi
    if [ "$got" -ne "$textual_want" ] || [[ "$out" != *"$textual_expected"* ]] \
      || [[ "$out" == *"FrontierComparatorStatements sorry guard passed"* ]]; then
      echo "FAIL [frontier-statement-sorry:$name:textual:$mode]: want exit $textual_want and '$textual_expected', got $got: $out"
      csfail=1
    fi
  done
}
frontier_statement_sorry_guard_case whole_proof 0 \
  'OK: FrontierComparatorStatements sorry guard passed.' <<'EOF'
namespace ComparatorStatement.TDA.Fixture
theorem target : True := by sorry
end ComparatorStatement.TDA.Fixture
EOF
frontier_statement_sorry_guard_case target_without_sorry 1 \
  'FrontierComparatorStatements target ComparatorStatement.TDA.Fixture.target must use sorry as its whole proof' <<'EOF'
namespace ComparatorStatement.TDA.Fixture
theorem target : True := by trivial
end ComparatorStatement.TDA.Fixture
EOF
frontier_statement_sorry_guard_case non_target_declaration 1 \
  'only target theorems may be declared in FrontierComparatorStatements.Challenge' <<'EOF'
namespace ComparatorStatement.TDA.Fixture
theorem target : True := by sorry
theorem helper : True := by trivial
end ComparatorStatement.TDA.Fixture
EOF
frontier_statement_sorry_guard_case set_option_command 1 \
  'command set_option is forbidden in FrontierComparatorStatements.Challenge' <<'EOF'
namespace ComparatorStatement.TDA.Fixture
set_option debug.proofAsSorry true
theorem target : True := by sorry
end ComparatorStatement.TDA.Fixture
EOF
frontier_statement_sorry_guard_case non_target_sorry 1 \
  'sorry is not the whole proof of a contract target theorem' <<'EOF'
namespace ComparatorStatement.TDA.Fixture
theorem target : True := by sorry
theorem other : True := by sorry
end ComparatorStatement.TDA.Fixture
EOF
frontier_statement_sorry_guard_case marked_non_target_sorry 1 \
  'sorry is not the whole proof of a contract target theorem' <<'EOF'
namespace ComparatorStatement.TDA.Fixture
theorem target : True := by sorry
theorem other : True := by sorry -- ALLOW_SORRY: #1931 fixture
end ComparatorStatement.TDA.Fixture
EOF
frontier_statement_sorry_guard_case solution_sorry 1 \
  'frontier/FrontierComparatorStatements/Solution/Other.lean:1: sorry/admit/sorryAx is forbidden in FrontierComparatorStatements.Solution' \
  'namespace Other; theorem helper : True := by sorry; end Other' <<'EOF'
namespace ComparatorStatement.TDA.Fixture
theorem target : True := by sorry
end ComparatorStatement.TDA.Fixture
EOF
# The shared textual scan checks only the Frontier challenge; the Frontier Solution policy belongs
# to scripts/check-comparator.sh --frontier. A marked staging hole in a Frontier Solution helper,
# or a missing Solution root, leaves the default scan's outcome as it was without the library.
frontier_root_scan_case() {
  # frontier_root_scan_case <name> <want default> <want stable> <required default output>
  local name="$1" want_default="$2" want_stable="$3" expected="$4" \
    d="$tmp/frontier-root-scan-$1" got mode out want
  local lib="$d/frontier/FrontierComparatorStatements"
  cscases=$((cscases + 1))
  mkdir -p "$d/scripts/lib" "$lib/Challenge" "$lib/Solution"
  cp scripts/check-no-sorry.sh scripts/lean-code-scan.awk "$d/scripts/"
  cp scripts/lib/check-comparator-sorry.py "$d/scripts/lib/"
  printf '%s\n' '{"challenge_module":"FrontierComparatorStatements.Challenge",' \
    '"solution_module":"FrontierComparatorStatements.Solution",' \
    '"theorem_names":["ComparatorStatement.TDA.Fixture.target"],' \
    '"definition_names":[],"permitted_axioms":["propext","Classical.choice","Quot.sound"]}' \
    > "$d/frontier/comparator-statements.json"
  printf 'import FrontierComparatorStatements.Challenge.Target\n' > "$lib/Challenge.lean"
  printf '%s\n' 'namespace ComparatorStatement.TDA.Fixture' 'theorem target : True := by sorry' \
    'end ComparatorStatement.TDA.Fixture' > "$lib/Challenge/Target.lean"
  case "$name" in
    solution_marked_helper)
      printf 'import FrontierComparatorStatements.Solution.Target\n' > "$lib/Solution.lean"
      printf '%s\n' 'namespace Other' \
        'theorem helper : True := by sorry -- ALLOW_SORRY: #1931 staging fixture' 'end Other' \
        > "$lib/Solution/Target.lean" ;;
    solution_root_missing)
      printf '%s\n' 'namespace Other' 'theorem helper : True := trivial' 'end Other' \
        > "$lib/Solution/Target.lean" ;;
  esac
  for mode in default --stable; do
    csn=$((csn + 1))
    got=0
    if [ "$mode" = default ]; then
      want="$want_default"
      out="$(cd "$d" && bash scripts/check-no-sorry.sh 2>&1)" || got=$?
    else
      want="$want_stable"
      out="$(cd "$d" && bash scripts/check-no-sorry.sh --stable 2>&1)" || got=$?
    fi
    if [ "$got" -ne "$want" ] || { [ "$mode" = default ] && [[ "$out" != *"$expected"* ]]; }; then
      echo "FAIL [frontier-root-scan:$name:$mode]: want exit $want, got $got: $out"
      csfail=1
    fi
  done
}
frontier_root_scan_case solution_marked_helper 0 1 \
  "OK (sorry): no disallowed 'sorry'/'admit'/'sorryAx' in Lean sources."
frontier_root_scan_case solution_root_missing 0 0 \
  "OK (sorry): no disallowed 'sorry'/'admit'/'sorryAx' in Lean sources."
# A tree with no Lean source and no root or Frontier challenge inputs prints the baseline line
# without needing python3.
d="$tmp/frontier-source-free"
mkdir -p "$d/scripts" "$d/bin"
cp scripts/check-no-sorry.sh scripts/lean-code-scan.awk "$d/scripts/"
for tool in bash dirname find mktemp rm; do ln -s "$(command -v "$tool")" "$d/bin/$tool"; done
cscases=$((cscases + 1))
for mode in default --stable; do
  csn=$((csn + 1))
  got=0
  if [ "$mode" = default ]; then
    out="$(cd "$d" && PATH="$d/bin" bash scripts/check-no-sorry.sh 2>&1)" || got=$?
  else
    out="$(cd "$d" && PATH="$d/bin" bash scripts/check-no-sorry.sh --stable 2>&1)" || got=$?
  fi
  if [ "$got" -ne 0 ] || [ "$out" != "OK: no Lean sources to scan." ]; then
    echo "FAIL [frontier-source-free:$mode]: want exit 0 and the baseline line, got $got: $out"
    csfail=1
  fi
done
# The same holds for the root challenge subtrees, which the textual scan also prunes.
for library in ComparatorChallenge ComparatorStatements; do
  d="$tmp/root-challenge-only-$library"
  subtree="$library"
  [ "$library" = ComparatorChallenge ] || subtree="$library/Challenge"
  mkdir -p "$d/scripts/lib" "$d/$subtree"
  cp scripts/check-no-sorry.sh scripts/lean-code-scan.awk "$d/scripts/"
  cp scripts/lib/check-comparator-sorry.py "$d/scripts/lib/"
  printf '%s\n' 'theorem hole : True := by sorry' > "$d/$subtree/Hole.lean"
  cscases=$((cscases + 1))
  for mode in default --stable; do
    csn=$((csn + 1))
    got=0
    if [ "$mode" = default ]; then
      out="$(cd "$d" && bash scripts/check-no-sorry.sh 2>&1)" || got=$?
    else
      out="$(cd "$d" && bash scripts/check-no-sorry.sh --stable 2>&1)" || got=$?
    fi
    if [ "$got" -ne 2 ] || [[ "$out" != *"$library sorry guard inputs are missing"* ]] \
      || [[ "$out" == *OK* ]]; then
      echo "FAIL [root-challenge-only:$library:$mode]: want exit 2, got $got: $out"
      csfail=1
    fi
  done
done
# A source-only tree whose sole Lean file is an unlisted, unmarked hole in the Frontier challenge
# fails closed in both modes, with or without the contract (the challenge root is missing).
for contract in absent present; do
  d="$tmp/frontier-challenge-only-$contract"
  mkdir -p "$d/scripts/lib" "$d/frontier/FrontierComparatorStatements/Challenge"
  cp scripts/check-no-sorry.sh scripts/lean-code-scan.awk "$d/scripts/"
  cp scripts/lib/check-comparator-sorry.py "$d/scripts/lib/"
  printf '%s\n' 'theorem hole : True := by sorry' \
    > "$d/frontier/FrontierComparatorStatements/Challenge/Hole.lean"
  if [ "$contract" = present ]; then
    printf '%s\n' '{"challenge_module":"FrontierComparatorStatements.Challenge",' \
      '"solution_module":"FrontierComparatorStatements.Solution",' \
      '"theorem_names":["ComparatorStatement.TDA.Fixture.target"],' \
      '"definition_names":[],"permitted_axioms":["propext","Classical.choice","Quot.sound"]}' \
      > "$d/frontier/comparator-statements.json"
  fi
  want=2 expected='FrontierComparatorStatements sorry guard inputs are missing'
  cscases=$((cscases + 1))
  for mode in default --stable; do
    csn=$((csn + 1))
    got=0
    if [ "$mode" = default ]; then
      out="$(cd "$d" && bash scripts/check-no-sorry.sh 2>&1)" || got=$?
    else
      out="$(cd "$d" && bash scripts/check-no-sorry.sh --stable 2>&1)" || got=$?
    fi
    if [ "$got" -ne "$want" ] || [[ "$out" != *"$expected"* ]] || [[ "$out" == *OK* ]]; then
      echo "FAIL [frontier-challenge-only:$contract:$mode]: want exit $want, got $got: $out"
      csfail=1
    fi
  done
done
if [ "$csfail" -eq 0 ]; then
  echo "Comparator sorry guard self-test OK ($csn mode checks across $cscases fixtures)"
else
  exit 1
fi

printf 'private axiom staging : True -- ALLOW_AXIOM: #1 staging\n' > "$tmp/stable-axiom.lean"
hits="$(LC_ALL=C awk -v mode=stable_axiom -f scripts/lean-code-scan.awk "$tmp/stable-axiom.lean" | wc -l)"
if [ "$hits" -ne 1 ]; then echo "FAIL [stable:marked_axiom]: expected one declaration"; fail=1; fi

# Interpolated strings and character literals inside interpolation holes.
case_ interpolation_string_in_hole_sorryAx 1 0 <<'EOF'
def d := s!"{s!"{sorryAx Nat false}"}"
EOF
case_ interpolation_string_in_hole_sorry 3 0 <<'EOF'
def d := s!"{({ field := s!"admit \{ sorry /- {
  /- } -/ (by sorry : Nat)}"
  }, (by sorry : Nat))} and
  {(by sorry : Nat)}"
EOF
case_ interpolation_char_in_hole_brace 1 0 <<'EOF'
def d := s!"{(g '}', sorryAx Nat false)}"
EOF
case_ interpolation_char_in_hole_quote 1 0 <<'EOF'
def d := s!"{('"', (by sorry : Nat))}"
EOF

interpolation_modes() {
  local name="$1" want_sorry="$2" want_stable="$3" mode out want hits
  cat > "$tmp/$name.lean"
  for mode in sorry stable comparator-code; do
    n=$((n + 1))
    out="$(LC_ALL=C awk -v mode="$mode" -f scripts/lean-code-scan.awk "$tmp/$name.lean")"
    want="$want_stable"
    if [ "$mode" = sorry ]; then want="$want_sorry"; fi
    if [ "$mode" = comparator-code ]; then
      hits="$(grep -cF sorryAx <<<"$out" || true)"
    else
      hits="$(grep -c . <<<"$out" || true)"
    fi
    if [ "$hits" -ne "$want" ]; then
      echo "FAIL [$name:$mode]: want $want hole lines, got $hits: $out"; fail=1
    fi
  done
}
# Each probe has the same spelling in its clean control, apart from the hole term.
interpolation_probe() {
  local name="$1"
  interpolation_modes "$name" 1 1
  interpolation_modes "$name-clean" 0 0 < <(sed 's/sorryAx Nat false/0/g' "$tmp/$name.lean")
}
interpolation_probe nested_unknown_spaced <<'EOF'
def d := s!"{custom! "{sorryAx Nat false}"}"
EOF
interpolation_probe nested_unknown_attached <<'EOF'
def d := s!"{custom!"{sorryAx Nat false}"}"
EOF
interpolation_probe top_unknown_spaced <<'EOF'
#check custom! "{(g '}', sorryAx Nat false)}"
EOF
interpolation_probe top_unknown_attached <<'EOF'
#check custom!"{(g '}', sorryAx Nat false)}"
EOF
interpolation_probe top_unknown_nested_string <<'EOF'
def d := custom!"{("text", sorryAx Nat false)}"
EOF
interpolation_probe prefix_without_bang <<'EOF'
def d : MetaM Unit := throwError "{sorryAx Nat false}"
EOF
interpolation_probe prefix_on_previous_line <<'EOF'
def d := s!"{s!
  "{sorryAx Nat false}"}"
EOF
interpolation_probe prefix_ending_in_subscript <<'EOF'
def d := s!"{custom₁!"{sorryAx Nat false}"}"
EOF
interpolation_probe throw_error_with_nested_literals <<'EOF'
def d : MetaM Unit := throwError "{(nested! "{sorryAx Nat false}", r#"} " {"#)}"
EOF
interpolation_probe bare_string_multiline_brace_region <<'EOF'
def d := "{
  /- } -/ (g '}', sorryAx Nat false)
}"
EOF
case_ interpolation_candidate_preserves_surrounding_code 1 0 <<'EOF'
def d := ("{", sorryAx Nat false, "}")
EOF
interpolation_modes separate_ordinary_strings 0 0 <<'EOF'
def d := ("{", "sorryAx Nat false}")
EOF
# The candidate scan retains reports and staging-marker decisions of the prefix-based scan.
interpolation_modes throw_error_raw_literal 1 1 <<'EOF'
def d : MetaM Unit := throwError "{r#"sorryAx"#}"
EOF
interpolation_modes throw_error_trailing_marker 1 1 <<'EOF'
#check (sorryAx Nat false, throwError "{('"')}") -- ALLOW_SORRY: #1
EOF

case_ interpolation_raw_in_nested_hole 2 1 <<'EOF'
def a := s!"{s!"{(r#"a" /- "b sorryAx axiom"#, sorryAx Nat false)}"}"
def between := sorryAx Nat false
axiom bad : False
def b := s!"{s!"{r#"a" -/ "b sorryAx axiom"#}"}"
EOF
case_ interpolation_hole_comment_separates_tokens 3 0 <<'EOF'
def c := s!"{(g/- x -/'}', sorryAx Nat false)}"
def n := s!"{s!"{sorryAx/- x -/Nat false}"}"
def s := s!"{s!"{(by/- x -/sorry : Nat)}"}"
EOF
case_ interpolation_hole_ordinary_string_argument 2 1 <<'EOF'
def copyTexts! (x : String) := x
def a := s!"{copyTexts! "{/-"}"
def between := sorryAx Nat false
axiom bad : False
def b := s!"{copyTexts! "-/}"}"
def c := s!"{s! "{sorryAx Nat false}"}"
EOF
case_ interpolation_top_level_ordinary_string_argument 2 1 <<'EOF'
def copyTexts! (x : String) : String := x
def a := copyTexts! "{'}'/-"
def hidden := sorryAx Nat false
axiom bad : False
def b := copyTexts! "-/}"
def d := (copyTexts! "{'}'--", sorryAx Nat false)
EOF
case_ interpolation_top_level_ordinary_character_brace 1 0 <<'EOF'
def copyTexts! (x : String) : String := x
def a := copyTexts! "{'}'"
def hidden := sorryAx Nat false
EOF
case_ interpolation_marker_in_string_argument 1 0 <<'EOF'
def d := s!"{(copyTexts! "{a}", sorryAx Nat false, copyTexts! "{-- ALLOW_SORRY: #1
}")}"
EOF
body="$(printf '%s\n' 'def d := s!"{copyTexts! "{/- alpha -/}"}"' |
  LC_ALL=C awk -v mode=body -f scripts/lean-code-scan.awk)"
n=$((n + 1))
if [[ "$body" != *alpha* ]]; then echo "FAIL [interpolation_body_string_argument]: $body"; fail=1; fi
# A macro may take an attached string argument: only built-in prefixes open nested strings.
printf '%s\n' 'macro "copyTexts!" str : term => `("")' \
  'def d := s!"{(copyTexts!"{/-", sorryAx Nat false, copyTexts!"-/}")}"' \
  'def e := s!"{(copyTexts!"{/-", sorryAx Nat false)}"' > "$tmp/attached-string-argument.lean"
case_ interpolation_top_level_attached_string_argument 1 1 <<'EOF'
macro "copyTexts!" str : term => `("")
def a := copyTexts!"{'}'/-"
def hidden := sorryAx Nat false
axiom bad : False
def b := copyTexts!"-/}"
EOF
for mode in sorry body; do
  n=$((n + 1))
  status=0
  out="$(LC_ALL=C awk -v mode="$mode" -f scripts/lean-code-scan.awk \
    "$tmp/attached-string-argument.lean" 2>&1)" || status=$?
  if [ "$status" -ne 0 ] || [ "$(grep -c sorryAx <<< "$out")" -ne 2 ]; then
    echo "FAIL [interpolation_attached_string_argument:$mode]: status $status: $out"; fail=1
  fi
done
printf '%s\n' 'def d := s!"{s!"unfinished' > "$tmp/unfinished-interpolation.lean"
for following in "" "$tmp/interpolated_string.lean"; do
  n=$((n + 1))
  files=("$tmp/unfinished-interpolation.lean")
  if [ -n "$following" ]; then files+=("$following"); fi
  status=0
  out="$(LC_ALL=C awk -v mode=sorry -f scripts/lean-code-scan.awk "${files[@]}" 2>&1)" || status=$?
  if [ "$status" -ne 2 ] || [[ "$out" != *"unterminated nested interpolation"* ]]; then
    echo "FAIL [interpolation_unfinished]: want scanner error, got $status: $out"; fail=1
  fi
done

if [ "$fail" -eq 0 ]; then echo "guard lexer self-test OK ($n cases)"; else exit 1; fi

# --- no-bare-Mathlib-import guard (scripts/check-no-bare-mathlib-import.sh) -----------------
# Runs the real guard against a throwaway TDA/ tree, with the shared lexer it now depends on
# (scripts/lean-code-scan.awk, mode=imports) copied alongside it.
bfail=0; bn=0
bare_case() {  # bare_case <name> <want: 0 pass | 1 fail> <<'EOF' Lean source EOF
  local name="$1" want="$2" d="$tmp/bare-mathlib-$1" got
  mkdir -p "$d/TDA" "$d/scripts"
  cat > "$d/TDA/Fixture.lean"
  cp scripts/check-no-bare-mathlib-import.sh scripts/lean-code-scan.awk "$d/scripts/"
  bn=$((bn + 1))
  if (cd "$d" && bash scripts/check-no-bare-mathlib-import.sh > /dev/null 2>&1); then got=0; else got=1; fi
  if [ "$got" -ne "$want" ]; then
    echo "FAIL [bare-mathlib:$name]: want exit $want got $got"; bfail=1
  fi
}
bare_case bare_import 1 <<'EOF'
import Mathlib

theorem t : True := trivial
EOF
bare_case bare_import_trailing_comment 1 <<'EOF'
import Mathlib -- needed for tactics

theorem t : True := trivial
EOF
bare_case bare_import_in_block_comment_boundary 1 <<'EOF'
import/- -/Mathlib

theorem t : True := trivial
EOF
bare_case narrow_import 0 <<'EOF'
import Mathlib.Order.Basic

theorem t : True := trivial
EOF
bare_case narrow_import_with_mathlib_substring 0 <<'EOF'
import Mathlib.Tactic.MathlibExtras

theorem t : True := trivial
EOF
bare_case mathlib_mentioned_in_comment 0 <<'EOF'
-- import Mathlib would pull in every module; don't.
import Mathlib.Order.Basic

theorem t : True := trivial
EOF
bare_case bare_import_in_block_comment 0 <<'EOF'
/- import Mathlib -/
import Mathlib.Order.Basic

theorem t : True := trivial
EOF
# A lexer failure (unreadable source) must abort non-zero, not report a clean scan: the
# guard's fail-closed design relies on nothing swallowing that exit code.
bn=$((bn + 1))
d="$tmp/bare-mathlib-unreadable"; mkdir -p "$d/TDA" "$d/scripts"
printf 'import Mathlib\n' > "$d/TDA/Fixture.lean"
chmod 000 "$d/TDA/Fixture.lean"
cp scripts/check-no-bare-mathlib-import.sh scripts/lean-code-scan.awk "$d/scripts/"
if (cd "$d" && bash scripts/check-no-bare-mathlib-import.sh > /dev/null 2>&1); then got=0; else got=1; fi
chmod 644 "$d/TDA/Fixture.lean"
if [ "$got" -ne 1 ]; then echo "FAIL [bare-mathlib:unreadable]: want exit 1 got $got"; bfail=1; fi
if [ "$bfail" -eq 0 ]; then echo "no-bare-Mathlib-import guard self-test OK ($bn cases)"; else exit 1; fi

# --- root-aggregator guard (scripts/check-root-aggregator.sh) ------------------------------
# Each case runs the real guard inside a fixture repository: a copy of lakefile.toml, the guard,
# the lexer and scripts/rename-project.sh, plus the root module under test.
root_lib="$(sed -n 's/^name = "\(.*\)"$/\1/p' lakefile.toml | head -1)"
rfail=0; rn=0
fixture() {  # fixture <dir>: a minimal repository with the current library layout
  mkdir -p "$1/scripts/lib" "$1/$root_lib"
  cp lakefile.toml "$1/"
  cp scripts/check-root-aggregator.sh scripts/lean-code-scan.awk scripts/rename-project.sh "$1/scripts/"
  cp scripts/lib/check-comparator-sorry.py "$1/scripts/lib/"
  printf '%s\n' '{"challenge_module":"ComparatorChallenge.Reference",' \
    '"solution_module":"TDA.Library",' \
    '"theorem_names":["TDA.Fixture.target"],"definition_names":[],' \
    '"permitted_axioms":["propext","Classical.choice","Quot.sound"]}' > "$1/comparator.json"
  printf 'namespace %s\ntheorem basic_ok : True := trivial\nend %s\n' "$root_lib" "$root_lib" > "$1/$root_lib/Basic.lean"
  # Every root of every other [[lean_lib]] needs its own imports-only aggregator. This includes
  # ComparatorStatements, which has explicit Challenge and Solution roots rather than a
  # ComparatorStatements.lean root. $root_lib itself is excluded because root_case creates and
  # overwrites its root file for the current test. Keep loop variables local and distinct from
  # root_case's dynamically scoped `lib`.
  local extra_lib extra_root extra_root_path
  while IFS=$'\t' read -r extra_lib extra_root; do
    [ -n "$extra_lib" ] && [ -n "$extra_root" ] || continue
    extra_root_path="${extra_root//./\/}"
    [ "$extra_root_path" != "$root_lib" ] || continue
    if [ "$extra_lib" = ComparatorStatements ]; then
      mkdir -p "$(dirname "$1/$extra_root_path")"
      : > "$1/$extra_root_path.lean"
      continue
    fi
    mkdir -p "$1/$extra_root_path"
    printf 'namespace %s\ntheorem basic_ok : True := trivial\nend %s\n' \
      "$extra_root" "$extra_root" > "$1/$extra_root_path/Basic.lean"
    if [ "$extra_lib" = ComparatorChallenge ]; then
      printf 'theorem TDA.Fixture.target : True := trivial\n' \
        >> "$1/$extra_root_path/Basic.lean"
    fi
    printf 'import %s.Basic\n' "$extra_root" > "$1/$extra_root_path.lean"
  done < <(python3 -I -B -c '
import tomllib
with open("lakefile.toml", "rb") as f:
    cfg = tomllib.load(f)
for entry in cfg.get("lean_lib", []):
    name = entry.get("name")
    if isinstance(name, str) and name:
        roots = entry.get("roots", [name])
        if isinstance(roots, list):
            for root in roots:
                if isinstance(root, str) and root:
                    print(f"{name}\t{root}")
')
}
root_case() {  # root_case <name> <want: 0 pass | 1 fail> [<lib>] <<'EOF' root module EOF
  local name="$1" want="$2" lib="${3:-$root_lib}" d="$tmp/root-$1" got=0
  rn=$((rn + 1)); fixture "$d"; cat > "$d/$lib.lean"
  fenv bash "$d/scripts/check-root-aggregator.sh" >/dev/null 2>&1 || got=1
  if [ "$got" -ne "$want" ]; then echo "FAIL [root:$name]: want exit $want got $got"; rfail=1; fi
}
root_case valid_aggregator 0 <<'EOF'
-- Library root: imports only.
/-! # Root
Module docs may mention `theorem foo : True := trivial` and
/- a nested -/ block comment. -/
import Mathlib.Basic.Real.Basic
import TDA.Basic  -- trailing comment

EOF
root_case module_header_public_import 0 <<'EOF'
module
public import TDA.Basic
EOF
root_case unicode_and_escaped_module_names 0 <<'EOF'
import Foo.Δ
import Foo.«match».Bar
import h'.x?
EOF
root_case command_after_import_same_line 1 <<'EOF'
import TDA.Basic open Nat
EOF
root_case unlisted_command_after_import 1 <<'EOF'
import Lean declare_syntax_cat sneaky
EOF
root_case block_comment_as_separator 1 <<'EOF'
import Lean/-sep-/open/-sep-/Nat
EOF
root_case block_comment_separator_across_lines 1 <<'EOF'
import Lean /- starts here
-/open Nat
EOF
root_case escaped_name_with_comment_delimiter 0 <<'EOF'
import Foo.«A--».«B/-»
EOF
root_case escaped_name_hides_definition 1 <<'EOF'
import Foo.«A--» def leaked : Nat := 0
EOF
root_case two_modules_one_import 1 <<'EOF'
import A.B C.D
EOF
root_case introduced_proof 1 <<'EOF'
import TDA.Basic
theorem extra : True := trivial
EOF
root_case introduced_definition 1 <<'EOF'
import TDA.Basic
/-- a docstring does not excuse the definition -/
def helper : Nat := 0
EOF
root_case introduced_namespace_or_option 1 <<'EOF'
import TDA.Basic
set_option autoImplicit true
EOF
root_case code_after_block_comment_close 1 <<'EOF'
import TDA.Basic
/- looks like a comment
-/ lemma hidden : True := trivial
EOF
root_case continuation_line_proof 1 <<'EOF'
import TDA.Basic
example : True :=
  trivial
EOF
# An area sibling must exist and obey the same imports-only rule.
d="$tmp/root-area"; rn=$((rn + 1)); fixture "$d"
printf 'import %s.Basic\nimport %s.Zone\n' "$root_lib" "$root_lib" > "$d/$root_lib.lean"
mkdir -p "$d/$root_lib/Zone"
printf 'import %s.Basic\n' "$root_lib" > "$d/$root_lib/Zone.lean"
if ! fenv bash "$d/scripts/check-root-aggregator.sh" >/dev/null 2>&1; then
  echo 'FAIL [root:valid-area]: rejected imports-only area'; rfail=1; fi
rn=$((rn + 1))
printf 'theorem hidden : True := trivial\n' >> "$d/$root_lib/Zone.lean"
if fenv bash "$d/scripts/check-root-aggregator.sh" >/dev/null 2>&1; then
  echo 'FAIL [root:area-content]: proof in area aggregator not rejected'; rfail=1; fi
rn=$((rn + 1))
rm "$d/$root_lib/Zone.lean"
if fenv bash "$d/scripts/check-root-aggregator.sh" >/dev/null 2>&1; then
  echo 'FAIL [root:missing-area]: missing area aggregator not rejected'; rfail=1; fi
# A library whose directory holds modules but no area directory has no area aggregator to
# check: the guard passes, also under bash 3.2, where expanding an empty array is an error
# with `set -u`.
d="$tmp/root-no-area"; rn=$((rn + 1)); fixture "$d"
printf 'import %s.Basic\n' "$root_lib" > "$d/$root_lib.lean"
out="$(fenv bash "$d/scripts/check-root-aggregator.sh" 2>&1)" && got=0 || got=1
if [ "$got" -ne 0 ] || printf '%s' "$out" | grep -q 'unbound variable'; then
  echo 'FAIL [root:no-area]: a library without area directories was rejected'; rfail=1; fi
# Frontier's Persistence and Reeb area aggregators exist before their source directories.
d="$tmp/frontier-standalone-area"; rn=$((rn + 1)); mkdir -p "$d/frontier/TDAFrontier" "$d/scripts"
cp frontier/lakefile.toml "$d/frontier/"
cp scripts/check-root-aggregator.sh scripts/lean-code-scan.awk "$d/scripts/"
printf 'import TDAFrontier.Persistence\nimport TDAFrontier.Reeb\n' > "$d/frontier/TDAFrontier.lean"
printf 'def leaked : Nat := 0\n' > "$d/frontier/TDAFrontier/Persistence.lean"
: > "$d/frontier/TDAFrontier/Reeb.lean"
out="$(fenv bash "$d/scripts/check-root-aggregator.sh" --frontier 2>&1)" && got=0 || got=1
if [ "$got" -ne 1 ] || [[ "$out" != *'TDAFrontier/Persistence.lean is the area aggregator'* ]]; then
  echo "FAIL [root:frontier-standalone-area]: expected the empty area's aggregator to be checked: $out"
  rfail=1
fi
# Only the root and <root>/Library.lean may import an area aggregator; a module importing a
# module inside an area passes, and any other import of an area aggregator fails with its file
# and line, whatever its modifiers and trailing comment.
d="$tmp/root-area-import"; rn=$((rn + 1)); fixture "$d"
printf 'import %s.Library\nimport %s.Zone\n' "$root_lib" "$root_lib" > "$d/$root_lib.lean"
mkdir -p "$d/$root_lib/Zone"
printf 'import %s.Basic\n' "$root_lib" > "$d/$root_lib/Zone.lean"
printf 'import %s.Zone\n' "$root_lib" > "$d/$root_lib/Library.lean"
printf 'import %s.Zone.Part\n' "$root_lib" > "$d/$root_lib/Client.lean"
printf 'import %s.Basic\n' "$root_lib" > "$d/$root_lib/Zone/Part.lean"
if ! fenv bash "$d/scripts/check-root-aggregator.sh" >/dev/null 2>&1; then
  echo 'FAIL [root:area-import-allowed]: root, Library or a module inside an area rejected'
  rfail=1
fi
# Only the module header counts: `import` inside a command body (here a syntax quotation) is not
# an import.
rn=$((rn + 1))
printf '%s\n' 'import Lean' 'syntax "c" "import" ident : term' \
  "macro_rules | \`(c import $root_lib.Zone) => \`(0)" > "$d/$root_lib/Zone/Body.lean"
if ! fenv bash "$d/scripts/check-root-aggregator.sh" >/dev/null 2>&1; then
  echo 'FAIL [root:area-import-body]: an import inside a command body was reported'; rfail=1; fi
rm "$d/$root_lib/Zone/Body.lean"
# The line of an import is that of its own `import` keyword, also after an escaped name that
# contains the word `import`.
rn=$((rn + 1))
printf 'import %s.«Zone import x»\nimport %s.Zone\n' "$root_lib" "$root_lib" \
  > "$d/$root_lib/Zone/Escaped.lean"
out="$(fenv bash "$d/scripts/check-root-aggregator.sh" 2>&1)" && got=0 || got=1
if [ "$got" -ne 1 ] || [[ "$out" != *"$root_lib/Zone/Escaped.lean:2: import $root_lib.Zone"* ]]
then
  echo "FAIL [root:area-import-escaped-line]: want exit 1 naming line 2, got $got: $out"
  rfail=1
fi
rm "$d/$root_lib/Zone/Escaped.lean"
rn=$((rn + 1))
printf '/- header -/\nimport %s.Basic\npublic import %s.Zone -- trailing comment\n' \
  "$root_lib" "$root_lib" > "$d/$root_lib/Zone/Client.lean"
out="$(fenv bash "$d/scripts/check-root-aggregator.sh" 2>&1)" && got=0 || got=1
if [ "$got" -ne 1 ] || [[ "$out" != *"$root_lib/Zone/Client.lean:3: import $root_lib.Zone"* ]]
then
  echo "FAIL [root:area-import-violation]: want exit 1 naming file and line, got $got: $out"
  rfail=1
fi
# Renamed project: rename the fixture with the real script; the guard must check the renamed
# root and catch content in it, with no trace of the template name left to check.
d="$tmp/root-renamed"; rn=$((rn + 1)); fixture "$d"
printf 'import %s.Basic\n' "$root_lib" > "$d/$root_lib.lean"
if ! (cd "$d" && fenv bash scripts/rename-project.sh RenamedLib >/dev/null 2>&1); then
  echo "FAIL [root:renamed]: rename-project.sh failed in the fixture"; rfail=1
# Capture the guard's stdout into a variable before grepping it, rather than piping directly
# into `grep -q`: with three lean_lib entries the guard now prints three "OK:" lines, and `grep -q`
# exits as soon as it matches the first one, closing its end of a live pipe while the guard
# (an external `python3`/`awk` process per library) may still be writing its second line —
# under `set -o pipefail` that SIGPIPE makes the whole pipeline register as failed even though
# the match was found. Reproduced directly: piping as before failed this case even though the
# guard printed both "OK:" lines and exited 0.
elif [ -e "$d/$root_lib.lean" ] || { guard_out="$(fenv bash "$d/scripts/check-root-aggregator.sh" 2>/dev/null)"; ! printf '%s' "$guard_out" | grep -q 'RenamedLib.lean'; }; then
  echo "FAIL [root:renamed]: guard did not check and pass RenamedLib.lean"; rfail=1
else
  rn=$((rn + 1))
  printf 'def leaked : Nat := 0\n' >> "$d/RenamedLib.lean"
  if fenv bash "$d/scripts/check-root-aggregator.sh" >/dev/null 2>&1; then
    echo "FAIL [root:renamed-content]: definition in RenamedLib.lean not rejected"; rfail=1
  fi
fi
# A `roots` override (bare, quoted or escaped key) and `srcDir` move the root: the guard must
# scan the actual root, not the default <lib>.lean. The default root stays clean in each fixture.
for key in 'roots' '"roots"' "'roots'" '"roots"'; do
  d="$tmp/root-roots-$rn"; rn=$((rn + 1)); fixture "$d"; printf 'import %s.Basic\n' "$root_lib" > "$d/$root_lib.lean"
  python3 -I -B - "$d/lakefile.toml" "$key" <<'PY_FIXTURE'
import pathlib, sys
p = pathlib.Path(sys.argv[1])
key = sys.argv[2]
text = p.read_text()
needle = 'name = "ComparatorStatements"\n'
position = text.find(needle)
if position < 0:
    raise SystemExit("could not find ComparatorStatements library table")
root_start = text.find("roots =", position + len(needle))
root_end = text.find("\n", root_start)
if root_start < 0 or root_end < 0:
    raise SystemExit("could not find ComparatorStatements roots field")
p.write_text(text[:root_start] + f'{key} = ["Other.Top"]' + text[root_end:])
PY_FIXTURE
  mkdir -p "$d/Other"; printf 'import A\ntheorem hidden : True := trivial\n' > "$d/Other/Top.lean"
  out="$(fenv bash "$d/scripts/check-root-aggregator.sh" 2>&1 || true)"
  if [[ "$out" != *'Other/Top.lean is the root aggregator'* ]]; then
    echo "FAIL [root:roots $key]: declared root Other/Top.lean not scanned"; rfail=1; fi
done
d="$tmp/root-srcdir"; rn=$((rn + 1)); fixture "$d"; printf 'import %s.Basic\n' "$root_lib" > "$d/$root_lib.lean"
python3 -I -B - "$d/lakefile.toml" "$root_lib" <<'PY_FIXTURE'
import pathlib, sys
p = pathlib.Path(sys.argv[1])
root_lib = sys.argv[2]
text = p.read_text()
needle = f'name = "{root_lib}"\n'
if needle not in text:
    raise SystemExit(f"could not find first library name {root_lib}")
p.write_text(text.replace(needle, needle + 'srcDir = "src"\n', 1))
PY_FIXTURE
mkdir -p "$d/src"; printf 'import A\ndef x := 0\n' > "$d/src/$root_lib.lean"
out="$(fenv bash "$d/scripts/check-root-aggregator.sh" 2>&1 || true)"
if [[ "$out" != *"src/$root_lib.lean is the root aggregator"* ]]; then
  echo "FAIL [root:srcDir]: src/$root_lib.lean not scanned"; rfail=1; fi
d="$tmp/root-bad-toml"; rn=$((rn + 1)); fixture "$d"; printf 'import %s.Basic\n' "$root_lib" > "$d/$root_lib.lean"
printf 'roots = [`Other]\n' >> "$d/lakefile.toml"
if fenv bash "$d/scripts/check-root-aggregator.sh" >/dev/null 2>&1; then echo "FAIL [root:bad-toml]: not rejected"; rfail=1; fi
# TOML-permitted header spellings still locate the library (and so still scan its root).
for hdr in '[[lean_lib]] # primary library' '[[ lean_lib ]]' '[["lean_lib"]]'; do
  d="$tmp/root-header-$rn"; rn=$((rn + 1)); fixture "$d"; printf 'import %s.Basic\ndef x := 0\n' "$root_lib" > "$d/$root_lib.lean"
  python3 -I -B - "$d/lakefile.toml" "$hdr" <<'PY_FIXTURE'
import pathlib, sys
p = pathlib.Path(sys.argv[1])
p.write_text(p.read_text().replace('[[lean_lib]]', sys.argv[2]))
PY_FIXTURE
  out="$(fenv bash "$d/scripts/check-root-aggregator.sh" 2>&1 || true)"
  if ! grep -qF "$hdr" "$d/lakefile.toml" || [[ "$out" != *'is the root aggregator'* ]]; then
    echo "FAIL [root:header '$hdr']: library not found or root content not rejected"; rfail=1
  fi
done
# A root file that does not exist fails closed.
d="$tmp/root-missing"; rn=$((rn + 1)); fixture "$d"
if fenv bash "$d/scripts/check-root-aggregator.sh" >/dev/null 2>&1; then echo "FAIL [root:missing]: not rejected"; rfail=1; fi
# Portability: every awk found must parse the shared lexer and agree, in a UTF-8 locale.
# A character-aware awk (gawk) takes the lexer's character-mode path here; a byte-wise awk (mawk) uses the lead-byte table.
printf 'import Foo.Δ\nimport Foo.«match»\n' > "$tmp/uni.lean"; printf 'import A open B\n' > "$tmp/bad.lean"
printf "def c := '«'; sorry\n" > "$tmp/charlit.lean"
for a in gawk mawk nawk; do
  command -v "$a" >/dev/null 2>&1 || continue
  rn=$((rn + 1))
  if ! out="$(LC_ALL=C.UTF-8 "$a" -v mode=root -f scripts/lean-code-scan.awk "$tmp/uni.lean" 2>&1)" || [ -n "$out" ] \
     || [ "$(LC_ALL=C.UTF-8 "$a" -v mode=root -f scripts/lean-code-scan.awk "$tmp/bad.lean" | wc -l)" -ne 1 ]; then
    echo "FAIL [root:awk-$a]: lexer rejected or misjudged under $a: $out"; rfail=1
  fi
  if [ "$(LC_ALL=C.UTF-8 "$a" -v mode=sorry -f scripts/lean-code-scan.awk "$tmp/charlit.lean" | wc -l)" -ne 1 ]; then
    echo "FAIL [root:awk-$a-charlit]: multibyte character literal hid or duplicated a sorry under $a"; rfail=1
  fi
done
# The guards must not depend on the caller's locale: multibyte characters before an `r` in code, and a non-UTF-8 line.
for loc in en_US.UTF-8 C; do
  rn=$((rn + 1)); d="$tmp/root-locale-$rn"; fixture "$d"
  printf '%b\n' "import $root_lib.Basic" "import $root_lib.\xe2\x84\x9dr" > "$d/$root_lib.lean"
  printf '%b\n' 'example : True := \xe2\x9f\xa8rfl\xe2\x9f\xa9' '-- caf\xe9 \xff' > "$d/$root_lib/Multibyte.lean"
  cp scripts/check-no-sorry.sh scripts/check-no-custom-axiom.sh "$d/scripts/"
  for g in check-root-aggregator check-no-sorry check-no-custom-axiom; do
    if ! out="$(fenv env LC_ALL=$loc bash "$d/scripts/$g.sh" 2>&1)"; then
      echo "FAIL [root:locale $loc $g]: $out"; rfail=1
    fi
  done
done
if [ "$rfail" -eq 0 ]; then echo "root-aggregator guard self-test OK ($rn cases)"; else exit 1; fi

# The textual guards that scripts/check.sh --frontier runs also reject a hole or a custom axiom
# in a module of the Frontier package.
frontier_guard_case() {  # frontier_guard_case <name> <guard> <<'EOF' module source EOF
  local name="$1" guard="$2" d="$tmp/frontier-guard-$1" got=0 out
  mkdir -p "$d/frontier/TDAFrontier/Basic" "$d/scripts/lib" "$d/scripts"
  cp "scripts/$guard.sh" scripts/lean-code-scan.awk "$d/scripts/"
  cp scripts/lib/check-comparator-sorry.py "$d/scripts/lib/"
  cat > "$d/frontier/TDAFrontier/Basic/Fixture.lean"
  out="$(fenv bash "$d/scripts/$guard.sh" 2>&1)" || got=$?
  if [ "$got" -eq 0 ] || [[ "$out" != *'frontier/TDAFrontier/Basic/Fixture.lean'* ]]; then
    echo "FAIL [frontier-guard:$name]: expected rejection naming the source, got $got: $out"
    exit 1
  fi
}
frontier_guard_case sorry check-no-sorry <<'EOF'
theorem unfinished : True := by sorry
EOF
frontier_guard_case custom_axiom check-no-custom-axiom <<'EOF'
axiom forbidden : True
EOF
echo 'Frontier hole/custom-axiom guard self-tests OK'

# --- merge-conflict marker guard (scripts/check-conflict-markers.sh) -----------------------
# The real guard runs inside a fixture git repository. Marker lines are built with printf so this
# file never contains one at the start of a line (the guard scans this file too).
cfail=0; cn=0
m7() { printf "$1%.0s" 1 2 3 4 5 6 7; }   # m7 '<' → <<<<<<<
marker_case() {  # marker_case <name> <want: 0 pass | 1 fail> <<'EOF' tracked file content EOF
  local name="$1" want="$2" d="$tmp/marker-$1" got
  cn=$((cn + 1)); mkdir -p "$d/scripts"
  cp scripts/check-conflict-markers.sh "$d/scripts/"
  fgit -C "$d" init -q && fgit -C "$d" config user.email t@example.invalid && fgit -C "$d" config user.name t
  cat > "$d/doc.md"
  fgit -C "$d" add -A && fgit -C "$d" commit -q -m fixture
  got=0; fenv bash "$d/scripts/check-conflict-markers.sh" >/dev/null 2>&1 || got=$?
  if [ "$got" -ne "$want" ]; then echo "FAIL [marker:$name index]: want exit $want got $got"; cfail=1; fi
  got=0; fenv bash "$d/scripts/check-conflict-markers.sh" HEAD >/dev/null 2>&1 || got=$?
  if [ "$got" -ne "$want" ]; then echo "FAIL [marker:$name HEAD]: want exit $want got $got"; cfail=1; fi
}
marker_case clean 0 <<EOF
# Title
Prose with <<< and === and >>> inside a line, six- and eight-character rules:
======
$(m7 '=')=
$(m7 '=')x
$(m7 '>')x
 $(m7 '<') indented is not a marker
EOF
marker_case conflict 1 <<EOF
# Title
$(m7 '<') HEAD
ours
$(m7 '=')
theirs
$(m7 '>') origin/develop
EOF
marker_case bare_separator 1 <<EOF
text
$(m7 '=')
text
EOF
# Only tracked content counts: an untracked file with markers passes, a staged one fails.
d="$tmp/marker-untracked"; cn=$((cn + 1)); mkdir -p "$d/scripts"; cp scripts/check-conflict-markers.sh "$d/scripts/"
fgit -C "$d" init -q && fgit -C "$d" config user.email t@example.invalid && fgit -C "$d" config user.name t
printf 'clean\n' > "$d/a.md"; fgit -C "$d" add -A && fgit -C "$d" commit -q -m fixture
printf '%s HEAD\nx\n%s\ny\n%s theirs\n' "$(m7 '<')" "$(m7 '=')" "$(m7 '>')" > "$d/b.md"
if ! fenv bash "$d/scripts/check-conflict-markers.sh" >/dev/null 2>&1; then echo 'FAIL [marker:untracked]: untracked file rejected'; cfail=1; fi
fgit -C "$d" add b.md
if fenv bash "$d/scripts/check-conflict-markers.sh" >/dev/null 2>&1; then echo 'FAIL [marker:staged]: staged markers accepted'; cfail=1; fi
if fenv bash "$d/scripts/check-conflict-markers.sh" HEAD >/dev/null 2>&1; then :; else echo 'FAIL [marker:staged HEAD]: clean HEAD rejected'; cfail=1; fi
# The guard reports the offending path and line.
out="$(fenv bash "$tmp/marker-conflict/scripts/check-conflict-markers.sh" HEAD 2>&1)" || true
if [[ "$out" != *'doc.md:2:'* ]]; then echo "FAIL [marker:report]: missing path:line in: $out"; cfail=1; fi
# The repository itself is clean.
cn=$((cn + 1)); fenv bash scripts/check-conflict-markers.sh >/dev/null || { echo 'FAIL [marker:self]: repository index rejected'; cfail=1; }
if [ "$cfail" -eq 0 ]; then echo "merge-conflict marker guard self-test OK ($cn fixtures)"; else exit 1; fi

# --- tracked symlinks (scripts/check-transient-artifacts.sh) -------------------------------
# #1882: a tracked symlink may exist only under a top-level dot-directory other than .github/,
# or as a top-level Markdown file, and never with a .lean name. Each case commits one symlink in
# a fixture repository and runs the real guard on the index and on HEAD.
lfail=0; lnk=0
link_case() {  # link_case <name> <want: 0 pass | 1 fail> <link path> <target>
  local name="$1" want="$2" link="$3" target="$4" d="$tmp/link-$1" got mode
  lnk=$((lnk + 1)); mkdir -p "$d/scripts" "$(dirname "$d/$link")"
  cp scripts/check-transient-artifacts.sh "$d/scripts/"
  fgit -C "$d" init -q && fgit -C "$d" config user.email t@example.invalid && fgit -C "$d" config user.name t
  printf 'theorem t : True := sorry\naxiom bad : False\n' > "$d/hidden.txt"
  ln -s "$target" "$d/$link"
  fgit -C "$d" add -A && fgit -C "$d" commit -q -m fixture
  for mode in index HEAD; do
    got=0
    if [ "$mode" = index ]; then
      fenv bash "$d/scripts/check-transient-artifacts.sh" >/dev/null 2>&1 || got=$?
    else
      fenv bash "$d/scripts/check-transient-artifacts.sh" HEAD >/dev/null 2>&1 || got=$?
    fi
    if [ "$got" -ne "$want" ]; then echo "FAIL [symlink:$name $mode]: want exit $want got $got"; lfail=1; fi
  done
}
link_case lean_source 1 TDA/Link.lean ../hidden.txt                            # unscanned source
link_case pin_file 1 scripts/print_axioms/Extra.lean ../../hidden.txt          # unaudited pins
link_case frontier_source 1 frontier/TDAFrontier/X.lean ../sources/X.src       # unseen target
link_case source_directory 1 frontier/TDAFrontier/Data ../sources               # `..` through it
link_case area_directory 1 TDA/Area ../elsewhere                               # unchecked aggregator
link_case frontier_area_directory 1 frontier/TDAFrontier/Persistence ../elsewhere
link_case lean_name_in_dot_directory 1 .claude/Hidden.lean ../hidden.txt
link_case top_level_lean 1 Hidden.lean hidden.txt
link_case github_directory 1 .github/workflows/ci.yml ../../hidden.txt
link_case nested_markdown 1 docs/guide.md ../hidden.txt
link_case skill_compatibility 0 .claude/skills/x ../../.agents/skills/x
link_case agents_markdown 0 CLAUDE.md AGENTS.md
if [ "$lfail" -eq 0 ]; then echo "tracked-symlink rule self-test OK ($lnk fixtures)"; else exit 1; fi

# --- exposition note check (scripts/check-note.sh) ----------------------------------------
# Fixture repositories with a fake latexmk (deterministic) and, when TeX is installed, one real
# build. Asserts the four outcomes stay distinct: NOT CONFIGURED / NOT RUN / FAILED / PASSED.
nfail=0; nn=0
mkdir -p "$tmp/fakebin"
cat > "$tmp/fakebin/latexmk" <<'EOF'
#!/bin/sh
# fake latexmk: -outdir=DIR ... FILE.tex → DIR/FILE.pdf and DIR/FILE.log (content $FAKE_LOG)
out=.; for a in "$@"; do case "$a" in -outdir=*) out="${a#-outdir=}" ;; esac; f="$a"; done
stem="$(basename "$f" .tex)"; mkdir -p "$out"
[ "${FAKE_EXIT:-0}" -eq 0 ] || { echo "! LaTeX Error: fake"; exit "$FAKE_EXIT"; }
printf '%%PDF-1.5 fake\n' > "$out/$stem.pdf"; printf '%s\n' "${FAKE_LOG:-Output written}" > "$out/$stem.log"
EOF
chmod +x "$tmp/fakebin/latexmk"
note_fixture() {  # note_fixture <dir> [<conf-body>] — no conf body means not configured
  mkdir -p "$1/scripts" "$1/docs/note"; cp scripts/check-note.sh "$1/scripts/"
  printf '\\documentclass{article}\\begin{document}x\\end{document}\n' > "$1/docs/note/main.tex"
  [ $# -ge 2 ] && printf '%s\n' "$2" > "$1/docs/note/note.conf"
  return 0
}
note_case() {  # note_case <name> <want-exit> <want-word> <dir> [env…]
  local name="$1" want="$2" word="$3" d="$4" got=0 out; shift 4
  nn=$((nn + 1))
  out="$(fenv env "$@" bash "$d/scripts/check-note.sh" 2>&1)" || got=$?
  if [ "$got" -ne "$want" ] || [[ "$out" != *"$word"* ]]; then
    echo "FAIL [note:$name]: want exit $want with '$word', got $got: $out"; nfail=1; fi
}
FAKE="NOTE_LATEXMK=$tmp/fakebin/latexmk"
note_fixture "$tmp/n1";                              note_case not_configured 0 'NOT CONFIGURED' "$tmp/n1"
note_fixture "$tmp/n2" 'MAIN=main.tex';              note_case configured_no_toolchain 3 'NOT RUN' "$tmp/n2" NOTE_LATEXMK=/nonexistent/latexmk
note_fixture "$tmp/n3" 'MAIN=main.tex';              note_case configured_passes 0 'PASSED' "$tmp/n3" "$FAKE"
note_fixture "$tmp/n4" 'MAIN=main.tex';              note_case build_error 1 'FAILED' "$tmp/n4" "$FAKE" FAKE_EXIT=1
note_fixture "$tmp/n5" 'MAIN=main.tex';              note_case undefined_reference 1 'FAILED' "$tmp/n5" "$FAKE" "FAKE_LOG=LaTeX Warning: Reference \`x' on page 1 undefined on input line 3."
note_fixture "$tmp/n6" 'MAIN=main.tex';              note_case undefined_citation 1 'FAILED' "$tmp/n6" "$FAKE" "FAKE_LOG=LaTeX Warning: Citation \`k' on page 2 undefined on input line 9."
note_fixture "$tmp/n14" 'MAIN=main.tex';             note_case biblatex_undefined_citation 1 'FAILED' "$tmp/n14" "$FAKE" "FAKE_LOG=LaTeX Warning: Citation 'missing' on page 1 undefined on input line 5."
note_fixture "$tmp/n15" 'MAIN=main.tex';             note_case biblatex_missing_entry 1 'FAILED' "$tmp/n15" "$FAKE" "FAKE_LOG=Package biblatex Warning: The following entry could not be found"
note_fixture "$tmp/n7" 'ENGINE=pdflatex; rm -rf /';  note_case engine_injection_rejected 1 'FAILED' "$tmp/n7" "$FAKE"
note_fixture "$tmp/n8" 'MAIN=../../etc/passwd.tex';  note_case main_outside_note_dir 1 'FAILED' "$tmp/n8" "$FAKE"
note_fixture "$tmp/n9" 'MAIN=missing.tex';           note_case missing_main 1 'FAILED' "$tmp/n9" "$FAKE"
note_fixture "$tmp/n13" 'MAIN=escape.tex'; ln -s ../../outside.tex "$tmp/n13/docs/note/escape.tex"
cp "$tmp/n13/docs/note/main.tex" "$tmp/n13/outside.tex"
note_case main_symlink_escape 1 'FAILED' "$tmp/n13" "$FAKE"
note_fixture "$tmp/n10" 'MAIN=main.tex'
printf '\\documentclass{article}\\begin{document}trivially obvious clearly delve\\end{document}\n' > "$tmp/n10/docs/note/main.tex"
note_case no_vocabulary_gate 0 'PASSED' "$tmp/n10" "$FAKE"
if command -v latexmk >/dev/null 2>&1 && command -v pdflatex >/dev/null 2>&1; then
  note_fixture "$tmp/n11" 'ENGINE=pdflatex'
  printf '\\documentclass{article}\\begin{document}\\section{A}\\label{s}See \\ref{s}.\\end{document}\n' > "$tmp/n11/docs/note/main.tex"
  note_case real_build_passes 0 'PASSED' "$tmp/n11"
  note_fixture "$tmp/n12" 'ENGINE=pdflatex'
  printf '\\documentclass{article}\\begin{document}See \\ref{missing}.\\end{document}\n' > "$tmp/n12/docs/note/main.tex"
  note_case real_build_undefined_ref 1 'FAILED' "$tmp/n12"
fi
if [ "$nfail" -eq 0 ]; then echo "note-check self-test OK ($nn cases)"; else exit 1; fi

# --- live axiom audit record parsing (scripts/check-axioms.sh) ----------------------------
# Each case runs the real audit in a fixture repository whose scripts/lean.sh is a stub that
# prints canned `#print axioms` output. Input: the pins, a `---` line, then the Lean output.
# Each check is ='a whole output line that must occur exactly once', +'text the output must
# contain' or -'text it must not contain'.
afail=0; an=0
mkdir -p "$tmp/auditbin"; printf '#!/bin/sh\nexit 0\n' > "$tmp/auditbin/lake"; chmod +x "$tmp/auditbin/lake"
audit_case() {  # audit_case <name> <want-exit> [=line|+text|-text]... <<'EOF' pins --- output EOF
  local name="$1" want="$2" d="$tmp/audit-$1" got=0 out check input; shift 2
  an=$((an + 1)); mkdir -p "$d/scripts/print_axioms"
  cp lakefile.toml "$d/"; cp scripts/check-axioms.sh "$d/scripts/"
  input="$(cat)"
  { printf 'import TDA\n'; printf '%s\n' "$input" | sed '/^---$/,$d' | sed 's/^/#print axioms /'; } > "$d/scripts/print_axioms/Basic.lean"
  printf '%s\n' "$input" | sed '1,/^---$/d' > "$d/lean-output.txt"
  printf '#!/bin/sh\ncat "%s/lean-output.txt"\n' "$d" > "$d/scripts/lean.sh"; chmod +x "$d/scripts/lean.sh"
  out="$(fenv env PATH="$tmp/auditbin:$PATH" bash "$d/scripts/check-axioms.sh" 2>&1)" || got=$?
  if [ "$got" -ne "$want" ]; then echo "FAIL [audit:$name]: want exit $want got $got: $out"; afail=1; fi
  for check in "$@"; do
    case "$check" in
      =*) [ "$(grep -cxF -- "${check#=}" <<<"$out" || true)" -eq 1 ] \
            || { echo "FAIL [audit:$name]: want exactly one line '${check#=}': $out"; afail=1; } ;;
      +*) [[ "$out" == *"${check#+}"* ]] || { echo "FAIL [audit:$name]: missing '${check#+}': $out"; afail=1; } ;;
      -*) [[ "$out" != *"${check#-}"* ]] || { echo "FAIL [audit:$name]: unexpected '${check#-}': $out"; afail=1; } ;;
    esac
  done
}
ALLOWED='axioms ⊆ {propext Classical.choice Quot.sound}'
# A bad X must not be excused by an axiom-free X'.
audit_case bad_x_free_xprime 1 '=ERROR: TDA.X is incomplete (depends on sorryAx).' '=OK: TDA.X'"'"' — no axioms.' \
  '-OK: TDA.X — no axioms.' "-ERROR: TDA.X'" <<'EOF'
TDA.X
TDA.X'
---
'TDA.X' depends on axioms: [sorryAx]
'TDA.X'' does not depend on any axioms
EOF
# A bad X' is reported against X' only.
audit_case free_x_bad_xprime 1 "=ERROR: TDA.X' depends on unexpected trust Lean.ofReduceBool." \
  '=OK: TDA.X — no axioms.' '-ERROR: TDA.X ' <<'EOF'
TDA.X
TDA.X'
---
'TDA.X' does not depend on any axioms
'TDA.X'' depends on axioms: [propext, Lean.ofReduceBool]
EOF
# X depends only on allowed axioms, so the bad axiom of X' must not be blamed on X.
audit_case allowed_x_bad_xprime 1 "=ERROR: TDA.X' depends on unexpected trust Lean.ofReduceBool." \
  "=OK: TDA.X — $ALLOWED: [propext]" '-ERROR: TDA.X ' <<'EOF'
TDA.X
TDA.X'
---
'TDA.X' depends on axioms: [propext]
'TDA.X'' depends on axioms: [Lean.ofReduceBool]
EOF
# Each primed pin reports its own list exactly once, unmixed with its siblings.
audit_case primed_family_allowed 0 "=OK: TDA.X — $ALLOWED: [propext Quot.sound]" \
  "=OK: TDA.X' — $ALLOWED: [Classical.choice]" "=OK: TDA.X'' — no axioms." "=AXIOM AUDIT OK — 3 declaration(s) within the allowlist {propext Classical.choice Quot.sound}." <<'EOF'
TDA.X
TDA.X'
TDA.X''
---
'TDA.X' depends on axioms: [propext, Quot.sound]
'TDA.X'' depends on axioms: [Classical.choice]
'TDA.X''' does not depend on any axioms
EOF
audit_case exact_x_absent 1 "=ERROR: no '#print axioms' output for TDA.X (declaration missing or renamed?)." '-OK: TDA.X ' <<'EOF'
TDA.X
TDA.X'
---
'TDA.X'' does not depend on any axioms
EOF
# The name token must start the record: a quoted name later in a line selects nothing.
audit_case match_anchored_at_line_start 1 "=ERROR: no '#print axioms' output for TDA.X (declaration missing or renamed?)." '-OK: TDA.X ' <<'EOF'
TDA.X
TDA.Y
---
'TDA.Y' does not depend on any axioms
note: 'TDA.X' does not depend on any axioms
EOF
audit_case duplicate_pin 1 "+ERROR: TDA.X is pinned 2 times in scripts/print_axioms; pin it once." <<'EOF'
TDA.X
TDA.X
---
'TDA.X' does not depend on any axioms
'TDA.X' does not depend on any axioms
EOF
# A malformed producer that emits only one record must not hide duplicate pins.
audit_case duplicate_pin_single_record 1 "+ERROR: TDA.X is pinned 2 times in scripts/print_axioms; pin it once." <<'EOF'
TDA.X
TDA.X
---
'TDA.X' does not depend on any axioms
EOF
audit_case duplicate_exact_x 1 "=ERROR: 2 '#print axioms' records for TDA.X; expected exactly one." '-OK: TDA.X ' <<'EOF'
TDA.X
---
'TDA.X' does not depend on any axioms
'TDA.X' depends on axioms: [sorryAx]
EOF
# Lean wraps long lists over several lines; the no-axioms body stands alone.
audit_case wrapped_and_no_axioms 0 "=OK: TDA.W — $ALLOWED: [propext Classical.choice Quot.sound]" \
  '=OK: TDA.N — no axioms.' '-ERROR' <<'EOF'
TDA.W
TDA.N
---
'TDA.W' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'TDA.N' does not depend on any axioms
EOF
# Names are compared literally: `.`, `+`, `[...]`, `*` and `\` are neither pattern syntax nor
# escapes, and the decoys that a regex, an unanchored search or escape processing would select
# carry a disallowed axiom.
audit_case punctuation_literal 0 '=OK: TDA.a.b — no axioms.' "=OK: TDA.c+d' — $ALLOWED: [propext]" \
  '=OK: TDA.«e[f]*» — no axioms.' '=OK: TDA.«g\h» — no axioms.' '=OK: TDA.«i\\j» — no axioms.' \
  '=OK: TDA.«k\n» — no axioms.' '-ERROR' <<'EOF'
TDA.a.b
TDA.c+d'
TDA.«e[f]*»
TDA.«g\h»
TDA.«i\\j»
TDA.«k\n»
---
'TDA.aXb' depends on axioms: [sorryAx]
'TDA.a.b'' depends on axioms: [sorryAx]
'Foo.TDA.a.b' depends on axioms: [sorryAx]
'TDA.a.b' does not depend on any axioms
'TDA.c+d'' depends on axioms: [propext]
'TDA.ccd'' depends on axioms: [sorryAx]
'TDA.«ef»' depends on axioms: [sorryAx]
'TDA.«e[f]*»' does not depend on any axioms
'TDA.«g\h»' does not depend on any axioms
'TDA.«gh»' depends on axioms: [sorryAx]
'TDA.«i\j»' depends on axioms: [sorryAx]
'TDA.«i\\j»' does not depend on any axioms
'TDA.«k\n»' does not depend on any axioms
EOF
# A matched record whose body is neither form is rejected, never half-parsed.
for body in 'depends on axioms: propext' 'depends on axioms: []' 'depends on axioms: [propext,]' \
  'depends on axioms: [, propext]' 'depends on axioms: [propext,, Quot.sound]' \
  'depends on axioms: [propext] trailing' 'depends on axioms: [propext] [sorryAx]' \
  'depends on axioms: [propext Quot.sound]' 'depends on axioms: [propext' \
  'does not depend on any axioms, except sorryAx' 'depends on no axioms' ''; do
  audit_case "malformed_$an" 1 "+ERROR: malformed '#print axioms' record for TDA.X:" '-OK: TDA.X ' <<EOF
TDA.X
---
'TDA.X' $body
EOF
done
# Duplicate pins in different areas must fail the same live audit.
d="$tmp/audit-cross-area"; an=$((an + 1)); mkdir -p "$d/scripts/print_axioms"
cp lakefile.toml "$d/"; cp scripts/check-axioms.sh "$d/scripts/"
printf 'import TDA\n#print axioms TDA.X\n' > "$d/scripts/print_axioms/Persistence.lean"
printf 'import TDA\n#print axioms TDA.X\n' > "$d/scripts/print_axioms/Reeb.lean"
printf '%s\n' "'TDA.X' does not depend on any axioms" > "$d/lean-output.txt"
printf '#!/bin/sh\ncat "%s/lean-output.txt"\n' "$d" > "$d/scripts/lean.sh"
chmod +x "$d/scripts/lean.sh"
out="$(fenv env PATH="$tmp/auditbin:$PATH" bash "$d/scripts/check-axioms.sh" 2>&1)" && {
  echo 'FAIL [audit:cross-area-duplicate]: duplicate pin accepted'; afail=1;
}
if [[ "$out" != *'TDA.X is pinned 2 times in scripts/print_axioms'* ]]; then
  echo 'FAIL [audit:cross-area-duplicate]: missing duplicate diagnostic'; afail=1; fi

# #949: distinct (non-duplicate) pins from two different area files are both audited,
# and in a single process — one `lake env lean` invocation, not one per area file.
d="$tmp/audit-cross-area-ok"; an=$((an + 1)); mkdir -p "$d/scripts/print_axioms"
cp lakefile.toml "$d/"; cp scripts/check-axioms.sh "$d/scripts/"
printf 'import TDA\n#print axioms TDA.X\n' > "$d/scripts/print_axioms/Persistence.lean"
printf 'import TDA\n#print axioms TDA.Y\n' > "$d/scripts/print_axioms/Reeb.lean"
printf '%s\n' "'TDA.X' does not depend on any axioms" "'TDA.Y' depends on axioms: [propext]" > "$d/lean-output.txt"
printf '#!/bin/sh\necho called >> "%s/calls.txt"\ncat "%s/lean-output.txt"\n' "$d" "$d" > "$d/scripts/lean.sh"
chmod +x "$d/scripts/lean.sh"
out="$(fenv env PATH="$tmp/auditbin:$PATH" bash "$d/scripts/check-axioms.sh" 2>&1)" || {
  echo "FAIL [audit:cross-area-ok]: expected pass: $out"; afail=1; }
if [[ "$out" != *"OK: TDA.X — no axioms."* ]] || [[ "$out" != *"OK: TDA.Y — $ALLOWED: [propext]"* ]]; then
  echo "FAIL [audit:cross-area-ok]: missing OK line for a cross-area pin: $out"; afail=1; fi
calls="$(wc -l <"$d/calls.txt" 2>/dev/null | tr -d ' ')"; calls="${calls:-0}"
if [ "$calls" -ne 1 ]; then
  echo "FAIL [audit:cross-area-ok]: expected exactly one lean invocation (single environment load), got $calls"
  afail=1
fi

# A pin declared in one area file with no matching record still fails the audit, even
# though the other area file's own pin is fine.
d="$tmp/audit-cross-area-missing"; an=$((an + 1)); mkdir -p "$d/scripts/print_axioms"
cp lakefile.toml "$d/"; cp scripts/check-axioms.sh "$d/scripts/"
printf 'import TDA\n#print axioms TDA.X\n' > "$d/scripts/print_axioms/Persistence.lean"
printf 'import TDA\n#print axioms TDA.Y\n' > "$d/scripts/print_axioms/Reeb.lean"
printf '%s\n' "'TDA.X' does not depend on any axioms" > "$d/lean-output.txt"
printf '#!/bin/sh\ncat "%s/lean-output.txt"\n' "$d" > "$d/scripts/lean.sh"
chmod +x "$d/scripts/lean.sh"
out="$(fenv env PATH="$tmp/auditbin:$PATH" bash "$d/scripts/check-axioms.sh" 2>&1)" && {
  echo 'FAIL [audit:cross-area-missing]: missing pin in one area file accepted'; afail=1;
}
if [[ "$out" != *"no '#print axioms' output for TDA.Y (declaration missing or renamed?)."* ]]; then
  echo 'FAIL [audit:cross-area-missing]: missing diagnostic for the area file with the absent record'; afail=1; fi

if [ "$afail" -eq 0 ]; then echo "axiom-audit parser self-test OK ($an cases)"; else exit 1; fi

# --- embedded cloud-setup pins (scripts/claude-cloud-setup.sh) ----------------------------
# The setup script writes its own copies of lean-toolchain, lakefile.toml (including the package
# `version`) and lake-manifest.json from quoted heredocs. Each copy must stay byte-for-byte equal
# to the tracked file. This is the static part of scripts/test-claude-cloud-setup.py, run here
# because that test needs Linux and is not part of check.sh or CI.
pfail=0; pn=0
embedded_pin() {  # embedded_pin <setup-script> <file> <marker>: print the heredoc body, or fail
  LC_ALL=C awk -v start="cat > \"\$PROJECT_DIR/$2\" <<'$3'" -v end="$3" '
    !inside && !done && $0 == start { inside = 1; next }
    inside && $0 == end { inside = 0; done = 1; next }
    inside { print }
    END { exit (done ? 0 : 1) }
  ' "$1"
}
pin_drift() {  # pin_drift <setup-script> <dir>: print each pinned file whose embedded copy differs
  local file marker
  for file in lean-toolchain:TDA_LEAN_TOOLCHAIN lakefile.toml:TDA_LAKEFILE \
              lake-manifest.json:TDA_LAKE_MANIFEST; do
    marker="${file#*:}"; file="${file%%:*}"
    if ! embedded_pin "$1" "$file" "$marker" > "$tmp/pin-embedded"; then
      echo "$file (no '$marker' heredoc block)"
    elif ! cmp -s "$tmp/pin-embedded" "$2/$file"; then
      echo "$file"
    fi
  done
}
# The real setup script matches the tracked pins.
pn=$((pn + 1)); out="$(pin_drift scripts/claude-cloud-setup.sh .)"
if [ -n "$out" ]; then
  while IFS= read -r f; do
    echo "FAIL [pins:current]: scripts/claude-cloud-setup.sh embeds a stale copy of $f; copy the tracked file into its heredoc"
  done <<< "$out"
  pfail=1
fi
# Fixtures take their pins from the script's own blocks, so they do not depend on the case above:
# a one-byte change to one pin is reported by name, and so is an unterminated block.
d="$tmp/pins"; mkdir -p "$d"; cp scripts/claude-cloud-setup.sh "$d/"
pin_fixture() {
  embedded_pin "$d/claude-cloud-setup.sh" lean-toolchain TDA_LEAN_TOOLCHAIN > "$d/lean-toolchain" || :
  embedded_pin "$d/claude-cloud-setup.sh" lakefile.toml TDA_LAKEFILE > "$d/lakefile.toml" || :
  embedded_pin "$d/claude-cloud-setup.sh" lake-manifest.json TDA_LAKE_MANIFEST > "$d/lake-manifest.json" || :
}
pin_fixture
pn=$((pn + 1)); out="$(pin_drift "$d/claude-cloud-setup.sh" "$d")"
[ -z "$out" ] || { echo "FAIL [pins:fixture]: self-consistent fixture reported '$out'"; pfail=1; }
pn=$((pn + 1)); printf ' ' >> "$d/lakefile.toml"
out="$(pin_drift "$d/claude-cloud-setup.sh" "$d")"
[ "$out" = lakefile.toml ] || { echo "FAIL [pins:drift]: want 'lakefile.toml' got '$out'"; pfail=1; }
pin_fixture
pn=$((pn + 1)); sed 's/^TDA_LAKE_MANIFEST$/TDA_LAKE_MANIFEST_RENAMED/' scripts/claude-cloud-setup.sh > "$d/claude-cloud-setup.sh"
out="$(pin_drift "$d/claude-cloud-setup.sh" "$d")"
[[ "$out" == "lake-manifest.json (no 'TDA_LAKE_MANIFEST' heredoc block)" ]] \
  || { echo "FAIL [pins:missing-block]: unterminated block not reported: '$out'"; pfail=1; }
if [ "$pfail" -eq 0 ]; then echo "embedded cloud-setup pin check OK ($pn cases)"; else exit 1; fi

# #1154 check 3: the released-signature comparison is advisory. Both a triggering and a clean
# comparison must exit 0; the dumps are `name<TAB>type hash<TAB>type` lines (no Lean needed).
sg="$tmp/sig"; mkdir -p "$sg"
printf 'A.kept\t1\tNat\nA.changed\t2\tNat\nA.gone\t3\tNat\nB.listed\t4\tNat\n' > "$sg/base.tsv"
printf 'A.kept\t1\tNat\nA.changed\t9\tInt\nB.listed\t5\tInt\nC.added\t6\tNat\n' > "$sg/head.tsv"
printf '# Changelog\n\n## Unreleased\n\n- `B.listed` is stated over `Int`.\n\n## v1\n\n- A.changed.\n' > "$sg/CHANGELOG.md"
sn=0; sfail=0
sig_run() { TDA_SIG_CHANGELOG="$sg/CHANGELOG.md" bash scripts/check-released-signatures.sh --compare "$@"; }
sn=$((sn + 1)); sstatus=0; sout="$(sig_run "$sg/base.tsv" "$sg/head.tsv" v1)" || sstatus=$?
[ "$sstatus" -eq 0 ] || { echo "FAIL [sig:exit]: advisory exited $sstatus"; sfail=1; }
sn=$((sn + 1)); grep -Fq 'SIGNATURE ADVISORY: A.changed since v1: type changed; not named in the CHANGELOG.md "Unreleased" section.' <<<"$sout" \
  || { echo "FAIL [sig:changed]: missing advisory: $sout"; sfail=1; }
sn=$((sn + 1)); grep -Fq 'SIGNATURE ADVISORY: A.gone since v1: no longer pinned (removed or renamed); not named' <<<"$sout" \
  || { echo "FAIL [sig:removed]: missing advisory: $sout"; sfail=1; }
sn=$((sn + 1)); grep -Fq 'SIGNATURE ADVISORY: B.listed since v1: type changed; named in the CHANGELOG.md "Unreleased" section.' <<<"$sout" \
  || { echo "FAIL [sig:named]: missing advisory: $sout"; sfail=1; }
sn=$((sn + 1)); ! grep -Eq 'A\.kept|C\.added' <<<"$sout" \
  || { echo "FAIL [sig:quiet]: unchanged or added pin reported: $sout"; sfail=1; }
sn=$((sn + 1)); sstatus=0; sout="$(sig_run "$sg/head.tsv" "$sg/head.tsv" v1)" || sstatus=$?
[ "$sstatus" -eq 0 ] && grep -Fq 'SIGNATURE ADVISORY: 0 pin(s) differ from v1' <<<"$sout" \
  || { echo "FAIL [sig:clean]: identical dumps exit $sstatus: $sout"; sfail=1; }
sn=$((sn + 1)); : > "$sg/empty-changelog.md"
sstatus=0; sout="$(TDA_SIG_CHANGELOG="$sg/empty-changelog.md" bash scripts/check-released-signatures.sh --compare "$sg/base.tsv" "$sg/head.tsv" v1)" || sstatus=$?
[ "$sstatus" -eq 0 ] && grep -Fq 'A.gone since v1: no longer pinned' <<<"$sout" && grep -Fq 'A.changed since v1: type changed' <<<"$sout" \
  && ! grep -Eq 'A\.kept|C\.added' <<<"$sout" \
  || { echo "FAIL [sig:empty-changelog]: an empty Unreleased section shifted the inputs: $sout"; sfail=1; }
if [ "$sfail" -eq 0 ]; then echo "released-signature advisory OK ($sn cases)"; else exit 1; fi

# #1791: the pin type comparison. No Lean runs here: scripts/test-pin-types.sh holds the seeded
# elaborations. Fixture repositories decide when the comparison is strict.
tn=0; tfail=0
types_case() {  # types_case <name> <want exit> <want text> <mode> <base.tsv> <head.tsv>
  local name="$1" want="$2" text="$3" got=0 out
  shift 3; tn=$((tn + 1))
  out="$(bash scripts/check-pin-types.sh --compare "$@" 2>&1)" || got=$?
  if [ "$got" -ne "$want" ] || ! grep -Fq "$text" <<<"$out"; then
    echo "FAIL [types:$name]: want exit $want and '$text', got $got: $out"; tfail=1
  fi
}
ty="$tmp/types"; mkdir -p "$ty"
printf 'A.kept\t1\tNat\nA.inst\t2\tEq Rat Rat.instDivisionRing\nA.gone\t3\tNat\n' > "$ty/base.tsv"
printf 'A.kept\t1\tNat\nA.inst\t2\tEq Rat Rat.instDivisionRing\nA.gone\t3\tNat\nA.new\t9\tNat\n' > "$ty/added.tsv"
printf 'A.kept\t1\tNat\nA.inst\t7\tEq Field.toDivisionRing Rat\nA.gone\t3\tNat\n' > "$ty/instance.tsv"
printf 'A.kept\t1\tNat\nA.inst\t2\tEq Rat Rat.instDivisionRing\n' > "$ty/removed.tsv"
: > "$ty/empty.tsv"
types_case same 0 '0 of 3 base declaration(s) differ' strict "$ty/base.tsv" "$ty/base.tsv"
types_case added 0 '0 of 3 base declaration(s) differ' strict "$ty/base.tsv" "$ty/added.tsv"
types_case instance_strict 1 'PIN TYPE ERROR: A.inst: type changed' strict "$ty/base.tsv" "$ty/instance.tsv"
types_case instance_named 1 'only in the new type: Field.toDivisionRing' strict "$ty/base.tsv" "$ty/instance.tsv"
types_case instance_advisory 0 'PIN TYPE CHANGE: A.inst: type changed' advisory "$ty/base.tsv" "$ty/instance.tsv"
types_case removed_strict 1 'PIN TYPE ERROR: A.gone: missing' strict "$ty/base.tsv" "$ty/removed.tsv"
# The type changes that removing two repair imports of #1789 made with mathlib v4.35.0, cut to the
# constants that differ. With v4.37.0 these removals change no type, so scripts/test-pin-types.sh
# cannot seed them.
printf 'C.empty_coincide\t2866519840\tChainCompletePartialOrder.instOfCompleteLattice ChainCompletePartialOrder.toPartialOrder Disjoint\n' > "$ty/cech-base.tsv"
printf 'C.empty_coincide\t1907154922\tCompleteLattice.toConditionallyCompleteLattice ConditionallyCompletePartialOrderSup.toPartialOrder Disjoint\n' > "$ty/cech-head.tsv"
printf 'R.nonSplitPresentation_gradedBarcode\t946669546\tField.toDivisionRing Rat.instDivisionRing Rat.instField\n' > "$ty/real-base.tsv"
printf 'R.nonSplitPresentation_gradedBarcode\t3568370074\tField.toDivisionRing Rat.instDivisionRing Rat.instField\n' > "$ty/real-head.tsv"
types_case cech_import 1 'only in the base type: ChainCompletePartialOrder.instOfCompleteLattice' strict "$ty/cech-base.tsv" "$ty/cech-head.tsv"
types_case real_import 1 'same constants, combined differently' strict "$ty/real-base.tsv" "$ty/real-head.tsv"
types_case empty_head 2 'empty signature dump' strict "$ty/base.tsv" "$ty/empty.tsv"
types_case empty_base 2 'empty signature dump' advisory "$ty/empty.tsv" "$ty/base.tsv"

mr="$ty/repo"; mkdir -p "$mr/scripts/lib" "$mr/TDA"
cp scripts/check-pin-types.sh scripts/lean-code-scan.awk "$mr/scripts/"; cp scripts/lib/pin-signatures.sh "$mr/scripts/lib/"
printf 'import TDA.A\n' > "$mr/TDA.lean"; printf 'v4\n' > "$mr/lean-toolchain"
printf 'import Mathlib.Order.Basic\n-- first note\nimport Mathlib.Data.Set.Basic\n\n/-- Doc. -/\ntheorem a : "-- x" = "-- x" := by -- why\n  rfl\n' > "$mr/TDA/A.lean"
cp "$mr/TDA/A.lean" "$ty/A.lean"
fgit -C "$mr" init -q && fgit -C "$mr" config user.email t@example.invalid && fgit -C "$mr" config user.name t
fgit -C "$mr" add -A && fgit -C "$mr" commit -q -m fixture
mode_case() {  # mode_case <name> <want mode>: classify the edited fixture, then restore it
  local got; tn=$((tn + 1))
  got="$(fenv bash "$mr/scripts/check-pin-types.sh" --mode HEAD 2>&1)" || got="$got (failed)"
  [ "$got" = "$2" ] || { echo "FAIL [types:mode:$1]: want $2 got $got"; tfail=1; }
  rm -f "$mr/TDA/B.lean"; cp "$ty/A.lean" "$mr/TDA/A.lean"
  printf 'v4\n' > "$mr/lean-toolchain"; printf 'import TDA.A\n' > "$mr/TDA.lean"
}
edit_a() { sed "$1" "$ty/A.lean" > "$mr/TDA/A.lean"; }
mode_case untouched unchanged
edit_a '/Data.Set.Basic/d';                          mode_case import_removed strict
edit_a 's/^import Mathlib.Order.Basic$/public import Mathlib.Order.Lattice/'; mode_case import_changed strict
edit_a 's/first note/another note/; s/Doc\./Other doc./; s/ -- why//'; mode_case comments strict
edit_a 's/ := by/ \/- inline -\/ := by/';            mode_case inline_comment strict
edit_a 's/  rfl/  exact rfl/';                       mode_case proof advisory
edit_a 's/"-- x"/"-- y"/g';                          mode_case string_that_looks_like_a_comment advisory
printf 'theorem b : True := trivial\n' > "$mr/TDA/B.lean"; mode_case new_file advisory
rm "$mr/TDA/A.lean";                                 mode_case deleted_file advisory
printf 'import TDA.A\nimport TDA.C\n' > "$mr/TDA.lean"; mode_case root_import strict
edit_a '/Data.Set.Basic/d'; printf 'v5\n' > "$mr/lean-toolchain"; mode_case import_and_toolchain advisory

# A successful prefix of a pin-body scan is insufficient to classify the change.
cat >> "$mr/scripts/lean-code-scan.awk" <<'EOF'
mode == "pin-body" && FILENAME == "TDA/A.lean" && /rfl/ {
  print "fixture body scan failed" > "/dev/stderr"; exit 2
}
EOF
edit_a '/Data.Set.Basic/d'
tn=$((tn + 1)); status=0
out="$(fenv bash "$mr/scripts/check-pin-types.sh" --mode HEAD 2>"$ty/body.err")" || status=$?
if [ "$status" -ne 2 ] || [ -n "$out" ] || ! grep -Fq 'fixture body scan failed' "$ty/body.err"; then
  echo "FAIL [types:mode:failed_scan]: want scanner failure and no classification, got $status: $out"
  tfail=1
fi
if [ "$tfail" -eq 0 ]; then echo "pin type comparison OK ($tn cases)"; else exit 1; fi

# #1973 group S: only complete header imports and comment text may leave strict mode unchanged.
pn=0; pfail=0
pin_mode_repo_init() {  # create a small independent repository at the given path
  local d="$1"
  mkdir -p "$d/scripts/lib" "$d/TDA"
  cp scripts/check-pin-types.sh scripts/lean-code-scan.awk "$d/scripts/"
  cp scripts/lib/pin-signatures.sh "$d/scripts/lib/"
  printf 'import TDA.A\n' > "$d/TDA.lean"
  printf 'v4\n' > "$d/lean-toolchain"
}
pin_mode_case() {  # pin_mode_case <name> <want mode> <fixture repo>
  local name="$1" want="$2" d="$3" got
  pn=$((pn + 1))
  got="$(fenv bash "$d/scripts/check-pin-types.sh" --mode HEAD 2>&1)" || got="$got (failed)"
  [ "$got" = "$want" ] || { echo "FAIL [types:classifier:$name]: want $want got $got"; pfail=1; }
}
sm="$tmp/pin-mode-classifier"; pin_mode_repo_init "$sm"
cat > "$sm/TDA/A.lean" <<'EOF'
import Mathlib.Order.Basic
-- comment between imports
import Mathlib.Data.Set.Basic
/-- First declaration documentation. -/
private
theorem first : True := by trivial
private theorem second : True := by trivial
EOF
fgit -C "$sm" init -q && fgit -C "$sm" config user.email t@example.invalid && fgit -C "$sm" config user.name t
fgit -C "$sm" add -A && fgit -C "$sm" commit -q -m fixture
cp "$sm/TDA/A.lean" "$sm/A.base.lean"
pin_mode_edit() {  # pin_mode_edit <sed program> <name> <want mode>
  sed "$1" "$sm/A.base.lean" > "$sm/TDA/A.lean"
  pin_mode_case "$2" "$3" "$sm"
}
pin_mode_seed() {  # pin_mode_seed <repo> <one or more declaration rows>
  local d="$1"
  shift
  pin_mode_repo_init "$d"
  { printf '%s\n' 'import Mathlib.Order.Basic'; printf '%s\n' "$@"; } > "$d/TDA/A.lean"
  fgit -C "$d" init -q && fgit -C "$d" config user.email t@example.invalid
  fgit -C "$d" config user.name t && fgit -C "$d" add -A && fgit -C "$d" commit -q -m fixture
}
pin_mode_edit 's/^private$/public/' standalone_modifier advisory
pin_mode_edit 's/^private$/private  /' modifier_whitespace strict
pin_mode_edit 's/^private theorem second/public theorem second/' same_row_modifier advisory
pin_mode_edit 's/^import Mathlib.Order.Basic$/public import Mathlib.Order.Lattice/' public_import strict
pin_mode_edit \
  's/^import Mathlib.Order.Basic$/public import «Odd Module».Core/' escaped_public_import strict
pin_mode_edit 's/comment between imports/changed comment between imports/' comment_between_imports strict
pin_mode_edit \
  's@-- comment between imports@/- comment between imports -/@' block_comment_between_imports strict
pin_mode_edit 's/^import Mathlib.Data.Set.Basic$/import all Mathlib.Data.Set.Basic/' import_all strict

# Code whitespace is normalized per row, and rows that become empty are dropped.
wr="$tmp/pin-mode-whitespace"; pin_mode_seed "$wr" 'def first : Nat := 1'
cp "$wr/TDA/A.lean" "$wr/A.base.lean"
sed 's/def first/def  first/' "$wr/A.base.lean" > "$wr/TDA/A.lean"
pin_mode_case declaration_whitespace strict "$wr"
awk '
  { print; if ($0 == "import Mathlib.Order.Basic") print "" }
' "$wr/A.base.lean" > "$wr/TDA/A.lean"
pin_mode_case blank_source_row strict "$wr"

# An extra space before a line comment, a block comment appended with or without a space before
# it, and a block comment between spaced tokens are comment-only edits with the same normalized
# code: comment replacement is one separator and trailing blanks are discarded.
lc="$tmp/pin-mode-line-comment"; pin_mode_seed "$lc" 'def first : Nat := 1 -- note'
sed 's/ := 1 --/ := 1  --/' "$lc/TDA/A.lean" > "$lc/A.next.lean"
mv "$lc/A.next.lean" "$lc/TDA/A.lean"
pin_mode_case extra_space_before_line_comment strict "$lc"
bc="$tmp/pin-mode-block-trailing"; pin_mode_seed "$bc" 'def first : Nat := 1 '
sed 's/1 $/1 \/- note -\//' "$bc/TDA/A.lean" > "$bc/A.next.lean"
mv "$bc/A.next.lean" "$bc/TDA/A.lean"
pin_mode_case appended_block_comment_after_trailing_space strict "$bc"
bc2="$tmp/pin-mode-block-no-trailing"; pin_mode_seed "$bc2" 'def first : Nat := 1'
sed 's/1$/1\/- note -\//' "$bc2/TDA/A.lean" > "$bc2/A.next.lean"
mv "$bc2/A.next.lean" "$bc2/TDA/A.lean"
pin_mode_case appended_block_comment_without_trailing_space strict "$bc2"
bc3="$tmp/pin-mode-block-between-tokens"; pin_mode_seed "$bc3" 'def first : Nat := 1 + 2'
sed 's/1 + 2/1 \/- note -\/ + 2/' "$bc3/TDA/A.lean" > "$bc3/A.next.lean"
mv "$bc3/A.next.lean" "$bc3/TDA/A.lean"
pin_mode_case block_comment_between_spaced_tokens strict "$bc3"
sp="$tmp/pin-mode-token-separation"; pin_mode_seed "$sp" 'def first := f -x'
sed 's/f -x/f - x/' "$sp/TDA/A.lean" > "$sp/A.next.lean"
mv "$sp/A.next.lean" "$sp/TDA/A.lean"
pin_mode_case spacing_changes_token_separation advisory "$sp"
mg="$tmp/pin-mode-merge-tokens"; pin_mode_seed "$mg" 'def first := a /- c -/b'
printf '%s\n' 'import Mathlib.Order.Basic' 'def first := ab' > "$mg/TDA/A.lean"
pin_mode_case removed_comment_merges_tokens advisory "$mg"

# An attribute row above the first declaration must remain visible to the classifier.
ar="$tmp/pin-mode-attribute"; pin_mode_repo_init "$ar"
printf 'import Mathlib.Order.Basic\n@[simp]\ntheorem first : True := by trivial\n' > "$ar/TDA/A.lean"
fgit -C "$ar" init -q && fgit -C "$ar" config user.email t@example.invalid && fgit -C "$ar" config user.name t
fgit -C "$ar" add -A && fgit -C "$ar" commit -q -m fixture
sed -i 's/@\[simp\]/@[inline]/' "$ar/TDA/A.lean"
pin_mode_case attribute_row advisory "$ar"

# Trailing whitespace inside a multiline string is source content, even when it is at a
# physical line boundary. The classifier must see it through the pin-body scan.
sr="$tmp/pin-mode-string"; pin_mode_repo_init "$sr"
printf '%s\n' 'import Mathlib.Order.Basic' \
  'def first : String := "left ' 'right"' > "$sr/TDA/A.lean"
fgit -C "$sr" init -q
fgit -C "$sr" config user.email t@example.invalid
fgit -C "$sr" config user.name t
fgit -C "$sr" add -A && fgit -C "$sr" commit -q -m fixture
sed 's/left $/left  /' "$sr/TDA/A.lean" > "$sr/TDA/A.next.lean"
mv "$sr/TDA/A.next.lean" "$sr/TDA/A.lean"
pin_mode_case multiline_string_trailing advisory "$sr"
rr="$tmp/pin-mode-raw-string"; pin_mode_seed "$rr" \
  'def first : String := r###########"left  right"###########'
sed 's/left  right/left right/' "$rr/TDA/A.lean" > "$rr/A.next.lean"
mv "$rr/A.next.lean" "$rr/TDA/A.lean"
pin_mode_case raw_string_contents advisory "$rr"

# The classifier cannot distinguish an actual interpolator from a name followed by a string.
# Treat `name! "..."` as an opaque literal, including when nested in an interpolation.
ir="$tmp/pin-mode-ambiguous-interpolation"
pin_mode_seed "$ir" 'def keep! (s : String) : String := s' 'def first := keep! "{left  right}"'
sed 's/left  right/left right/' "$ir/TDA/A.lean" > "$ir/A.next.lean"
mv "$ir/A.next.lean" "$ir/TDA/A.lean"
pin_mode_case ambiguous_interpolator_string_contents advisory "$ir"
irn="$tmp/pin-mode-nested-ambiguous-interpolation"
pin_mode_seed "$irn" 'def keep! (s : String) : String := s' \
  'def first := s!"{keep! "{left  right}"}"'
sed 's/left  right/left right/' "$irn/TDA/A.lean" > "$irn/A.next.lean"
mv "$irn/A.next.lean" "$irn/TDA/A.lean"
pin_mode_case nested_ambiguous_interpolator_string_contents advisory "$irn"
# Limit (b): comment or blank changes inside any other literal, including an interpolation with a blank after `!`, are advisory.
cl="$tmp/pin-mode-spaced-interpolation-comment"
pin_mode_seed "$cl" $'def x := s! "{0\n\n}"'
printf '%s\n' 'import Mathlib.Order.Basic' 'def x := s! "{0' '-- c' '}"' > "$cl/TDA/A.lean"
pin_mode_case comment_inside_spaced_interpolation advisory "$cl"
# Limit: an inserted comment can leave a new separator between adjacent tokens.
p0="$tmp/pin-mode-comment-separator"; pin_mode_seed "$p0" '#check(0)'
printf '%s\n' 'import Mathlib.Order.Basic' '#check/-x-/(0)' > "$p0/TDA/A.lean"
pin_mode_case comment_separator advisory "$p0"
# Limit: blank-only edits inside «…» collapse away even if the identifier token changes.
p1="$tmp/pin-mode-escaped-identifier-blanks"; pin_mode_seed "$p1" 'def «a b» := 0'
printf '%s\n' 'import Mathlib.Order.Basic' 'def «a  b» := 0' > "$p1/TDA/A.lean"
pin_mode_case escaped_identifier_blank_change strict "$p1"
# Limit: comment edits inside a string-like interpolation can also collapse away.
p2="$tmp/pin-mode-spaced-interpolation-comment-text"
pin_mode_seed "$p2" $'#check s! "{0 -- x\n}"'
printf '%s\n' 'import Mathlib.Order.Basic' '#check s! "{0 -- y' '}"' > "$p2/TDA/A.lean"
pin_mode_case comment_text_inside_spaced_interpolation strict "$p2"
# Limit: blank-only edits inside string literals can also be advisory.
p3="$tmp/pin-mode-name-bang-blank"; pin_mode_seed "$p3" \
  $'def g! := @id String\n#check g!"{ a}"'
printf '%s\n' 'import Mathlib.Order.Basic' 'def g! := @id String' '#check g!"{a}"' > "$p3/TDA/A.lean"
pin_mode_case name_bang_literal_blank_change advisory "$p3"
if [ "$pfail" -eq 0 ]; then echo "pin type classifier fixtures OK ($pn cases)"; else exit 1; fi

# A failed root scan must abort selection even if another leaf could be returned.
leaf="$tmp/smallest-leaf"
mkdir -p "$leaf/scripts/lib" "$leaf/TDA/Fixture"
cp scripts/lib/incremental-cache.py "$leaf/scripts/lib/"
cp scripts/lean-code-scan.awk "$leaf/scripts/"
printf '%s\n' 'import TDA.Fixture.A' 'import TDA.Fixture.B' > "$leaf/TDA.lean"
printf '%s\n' 'def first := 0' > "$leaf/TDA/Fixture/A.lean"
printf '%s\n' 'def second := 1' > "$leaf/TDA/Fixture/B.lean"
out="$(fenv python3 -I -B "$leaf/scripts/lib/incremental-cache.py" smallest-leaf)"
if [ "$out" != $'TDA.Fixture.A\t2' ]; then
  echo "FAIL [smallest-leaf:fixture]: $out"; exit 1
fi
cat >> "$leaf/scripts/lean-code-scan.awk" <<'EOF'
mode == "root" && FILENAME ~ /Fixture\/B[.]lean$/ { exit 2 }
EOF
status=0
out="$(fenv python3 -I -B "$leaf/scripts/lib/incremental-cache.py" smallest-leaf \
  2>"$leaf/root.err")" || status=$?
if [ "$status" -ne 1 ] || [ -n "$out" ] || ! grep -Fq 'could not scan content of' "$leaf/root.err"; then
  echo "FAIL [smallest-leaf:failed_scan]: want scanner error and no leaf, got $status: $out"
  exit 1
fi
echo "smallest-leaf scanner failure OK"

# #1207: the public-theorem inventory is an advisory audit aid. No Lean runs here; this only
# keeps it out of the gate and its documented column list equal to the header it prints.
inv=scripts/public_theorem_inventory.lean
if grep -Rqs 'public_theorem_inventory' scripts/check.sh scripts/check-incremental.sh .github/workflows 2>/dev/null; then
  echo "FAIL [inventory:gate]: the advisory inventory is referenced from a gate"; exit 1
fi
cols="$(grep -o 'IO.println "name\\t[^"]*"' "$inv" | sed -e 's/^IO.println "//' -e 's/"$//')"
doc="$(awk '/^Columns/{on=1;next} on && /^  [a-z_]+ /{printf "%s%s", (n++ ? "\\t" : ""), $1} /^`scripts\/rename/{on=0}' "$inv")"
[ -n "$cols" ] && [ "$cols" = "$doc" ] \
  || { echo "FAIL [inventory:columns]: header '$cols' differs from documented '$doc'"; exit 1; }
echo "public-theorem inventory columns OK"

# The Comparator coverage inputs: reader, record key and CI routing (no Lean).
fenv python3 -I -B scripts/test-comparator-coverage.py

# Resource locking is tested in isolated fake workspaces, without the host's active locks.
fenv bash scripts/agent/test-build-resources.sh
fenv bash scripts/agent/test-build-docs-lock.sh
fenv bash scripts/agent/test-mathlib-cache.sh
fenv python3 -I -B scripts/agent/test-tda-cache.py
fenv python3 -I -B scripts/agent/test-develop-push-reuse.py
fenv python3 -I -B scripts/agent/test-docs-cache.py
fenv bash scripts/test-pre-push.sh

# Re-run the Git-sensitive suites with GIT_DIR and hostile caller configuration. The runner
# snapshots both the foreign fixture repository and this real checkout around those invocations.
if [ "${TDA_GIT_FIXTURE_ISOLATION_CHILD:-0}" != 1 ]; then
  fenv bash scripts/agent/test-git-fixture-isolation.sh
fi

pycache_dirs="$(find scripts frontier/scripts -name __pycache__ -print)"
if [ -n "$pycache_dirs" ]; then
  printf 'FAIL [python-bytecode-cache]: test suite left __pycache__ directories:\n%s\n' \
    "$pycache_dirs" >&2
  exit 1
fi
echo "Python bytecode cache guard OK"

# #1905/#1973: comments are ignored; balanced-brace regions in ordinary strings are scanned.
include_str_case() {
  # include_str_case <name> <want> [source path] [--frontier]
  local name="$1" want="$2" source_path="${3:-TDA/Fixture.lean}" mode="${4:-}" \
    fixture="$tmp/include-str-$1" got output expected
  mkdir -p "$fixture/TDA" "$fixture/Bench" "$fixture/ComparatorChallenge" \
    "$fixture/ComparatorStatements/Challenge" "$fixture/ComparatorStatements/Solution" \
    "$fixture/frontier/TDAFrontier" \
    "$fixture/scripts/lib"
  mkdir -p "$fixture/$(dirname "$source_path")"
  : > "$fixture/TDA.lean"
  : > "$fixture/Bench/ErosionFixture.lean"
  : > "$fixture/ComparatorChallenge.lean"
  : > "$fixture/ComparatorStatements/Challenge.lean"
  : > "$fixture/ComparatorStatements/Solution.lean"
  : > "$fixture/frontier/TDAFrontier.lean"
  # Only the Frontier mode requires the Frontier statement library.
  if [ "$mode" = --frontier ]; then
    mkdir -p "$fixture/frontier/FrontierComparatorStatements/Challenge" \
      "$fixture/frontier/FrontierComparatorStatements/Solution"
    : >> "$fixture/frontier/FrontierComparatorStatements/Challenge.lean"
    : >> "$fixture/frontier/FrontierComparatorStatements/Solution.lean"
  fi
  cp scripts/check-no-include-str.sh scripts/lean-code-scan.awk "$fixture/scripts/"
  cp scripts/lib/build-change-classifier.py "$fixture/scripts/lib/"
  cat > "$fixture/$source_path"
  if output="$(cd "$fixture" && bash scripts/check-no-include-str.sh ${mode:+"$mode"} 2>&1)"; then
    got=0
  else
    got=$?
  fi
  if [ "$want" -eq 0 ]; then
    expected='OK: no include_str in project Lean source code.'
  else
    expected='ERROR: include_str is not allowed in project Lean source code.'
  fi
  if [ "$got" -eq "$want" ] && grep -Fq "$expected" <<<"$output"; then
    echo "PASS [include-str:$name]"
  else
    echo "FAIL [include-str:$name]: want exit $want got $got" >&2
    exit 1
  fi
}
if grep -Eq '^[[:space:]]*declare[[:space:]]+-A([[:space:]]|$)' \
    scripts/check-no-include-str.sh; then
  echo 'FAIL [include-str:bash-3.2-record-tracking]: associative arrays are unsupported' >&2
  exit 1
fi
echo 'PASS [include-str:bash-3.2-record-tracking]'
include_str_case code 1 <<'EOF'
def source : String := include_str "fixture.txt"
EOF
include_str_case code_allow_sorry 1 <<'EOF'
def source : String := include_str "fixture.txt" -- ALLOW_SORRY: demo #1905
EOF
include_str_case line_comment 0 <<'EOF'
-- include_str "fixture.txt"
def source : String := "plain"
EOF
include_str_case block_comment 0 <<'EOF'
/- include_str "fixture.txt" -/
def source : String := "plain"
EOF
include_str_case string_literal 0 <<'EOF'
def source : String := "include_str"
def interpolated : String := s!"include_str"
def raw : String := r#"include_str"#
EOF
# The stable hole scan checks balanced-brace regions inside ordinary strings.
include_str_case balanced_braces_in_string_literal 1 <<'EOF'
def source : String := "{include_str}"
EOF
include_str_case escaped_identifier 1 <<'EOF'
def source : String := «include_str» "fixture.txt"
EOF
include_str_case nested_escaped_identifier_then_code 1 <<'EOF'
def «my «include_str» : String := include_str "fixture.txt"
EOF
include_str_case root_module 1 TDA.lean <<'EOF'
def source : String := include_str "fixture.txt"
EOF
include_str_case comparator_root_module 1 ComparatorChallenge.lean <<'EOF'
def source : String := include_str "fixture.txt"
EOF
include_str_case bench_executable_root_module 1 Bench/ErosionFixture.lean <<'EOF'
def source : String := include_str "fixture.txt"
EOF
include_str_case frontier_root_module 1 frontier/TDAFrontier.lean <<'EOF'
def source : String := include_str "fixture.txt"
EOF
include_str_case root_ignores_frontier_statement_library 0 \
  frontier/FrontierComparatorStatements/Solution/Fixture.lean <<'EOF'
def x : String := include_str "x"
EOF
include_str_case frontier_statement_solution 1 \
  frontier/FrontierComparatorStatements/Solution/Fixture.lean --frontier <<'EOF'
def x : String := include_str "x"
EOF
include_str_case frontier_statement_challenge_root 1 \
  frontier/FrontierComparatorStatements/Challenge.lean --frontier <<'EOF'
def x : String := include_str "x"
EOF
include_str_case frontier_statement_clean 0 \
  frontier/FrontierComparatorStatements/Challenge/Fixture.lean --frontier <<'EOF'
theorem x : True := trivial
EOF
include_str_case longer_escaped_identifier 0 <<'EOF'
def source : Nat := include_str'
def subscripted : Nat := include_str₁
def escaped : Nat := «my include_str»
EOF

# The source-directory stream is a counted binary protocol: a complete NUL-terminated prefix
# must not be accepted after later source directories have been omitted.
malformed="$tmp/include-str-malformed-dirs"
mkdir -p "$malformed/bin" "$malformed/TDA" "$malformed/Bench" \
  "$malformed/ComparatorChallenge" \
  "$malformed/frontier/TDAFrontier" "$malformed/scripts/lib"
: > "$malformed/TDA.lean"; : > "$malformed/ComparatorChallenge.lean"
: > "$malformed/Bench/ErosionFixture.lean"
: > "$malformed/frontier/TDAFrontier.lean"
cp scripts/check-no-include-str.sh scripts/lean-code-scan.awk "$malformed/scripts/"
cp scripts/lib/build-change-classifier.py "$malformed/scripts/lib/"
cat > "$malformed/bin/python3" <<'EOF'
#!/usr/bin/env bash
if [ "${@: -1}" = --source-dirs ]; then
  if [ "${OVERFLOW_COUNT:-}" = 1 ]; then
    printf '18446744073709551617\0Bench/\0'
  elif [ "${DUPLICATE_RECORDS:-}" = dirs ]; then
    printf '2\0TDA/\0TDA/\0'
  elif [ "${DUPLICATE_RECORDS:-}" = roots ]; then
    printf '4\0TDA/\0Bench/\0ComparatorChallenge/\0frontier/TDAFrontier/\0'
  else
    printf '4\0TDA/\0'
  fi
elif [ "${DUPLICATE_RECORDS:-}" = roots ]; then
  printf '2\0TDA.lean\0TDA.lean\0'
else
  printf '4\0TDA.lean\0Bench/ErosionFixture.lean\0ComparatorChallenge.lean\0frontier/TDAFrontier.lean\0'
fi
EOF
chmod +x "$malformed/bin/python3"
malformed_output="$(cd "$malformed" && PATH="$malformed/bin:$PATH" bash scripts/check-no-include-str.sh 2>&1)" \
  && malformed_status=0 || malformed_status=$?
if [ "$malformed_status" -eq 0 ] || \
   ! grep -Fq 'source directory list count does not match its records' <<<"$malformed_output"; then
  echo "FAIL [include-str:truncated_source_dir_stream]: status $malformed_status: $malformed_output" >&2
  exit 1
fi
overflow_output="$(cd "$malformed" && PATH="$malformed/bin:$PATH" OVERFLOW_COUNT=1 \
  bash scripts/check-no-include-str.sh 2>&1)" && overflow_status=0 || overflow_status=$?
if [ "$overflow_status" -eq 0 ] || \
   ! grep -Fq 'source directory list count is missing or invalid' <<<"$overflow_output"; then
  echo "FAIL [include-str:overflowing_source_dir_count]: status $overflow_status: $overflow_output" >&2
  exit 1
fi
echo "PASS [include-str:overflowing_source_dir_count]"
for duplicate_kind in dirs roots; do
  duplicate_output="$(cd "$malformed" && PATH="$malformed/bin:$PATH" \
    DUPLICATE_RECORDS="$duplicate_kind" bash scripts/check-no-include-str.sh 2>&1)" \
    && duplicate_status=0 || duplicate_status=$?
  if [ "$duplicate_kind" = dirs ]; then
    duplicate_label='project Lean source directory list repeats'
  else
    duplicate_label='project Lean source root list repeats'
  fi
  if [ "$duplicate_status" -eq 0 ] || ! grep -Fq "$duplicate_label" <<<"$duplicate_output"; then
    printf 'FAIL [include-str:duplicate-%s-record]: status %s: %s\n' \
      "$duplicate_kind" "$duplicate_status" "$duplicate_output" >&2
    exit 1
  fi
  echo "PASS [include-str:duplicate-$duplicate_kind-record]"
done

if [ -e /dev/full ]; then
  full="$tmp/include-str-full-write"
  mkdir -p "$full/bin" "$full/scripts/lib"
  cp scripts/check-no-include-str.sh scripts/lean-code-scan.awk "$full/scripts/"
  cp scripts/lib/build-change-classifier.py "$full/scripts/lib/"
  cat > "$full/bin/python3" <<'EOF'
#!/usr/bin/env bash
if [ "${@: -1}" = --source-dirs ]; then
  printf '4\0TDA/\0Bench/\0ComparatorChallenge/\0frontier/TDAFrontier/\0'
else
  printf '4\0TDA.lean\0Bench/ErosionFixture.lean\0ComparatorChallenge.lean\0frontier/TDAFrontier.lean\0'
fi
EOF
  real_mktemp="$(command -v mktemp)"
  cat > "$full/bin/mktemp" <<EOF
#!/usr/bin/env bash
tmp_dir="\$("$real_mktemp" -d)"
ln -s /dev/full "\$tmp_dir/source-dirs"
printf '%s\\n' "\$tmp_dir"
EOF
  chmod +x "$full/bin/python3" "$full/bin/mktemp"
  full_output="$(cd "$full" && PATH="$full/bin:$PATH" \
    bash scripts/check-no-include-str.sh 2>&1)" && full_status=0 || full_status=$?
  if [ "$full_status" -eq 0 ] || \
     ! grep -Fq 'cannot write project Lean source directory list records' <<<"$full_output"; then
    echo "FAIL [include-str:record_copy_write_failure]: status $full_status: $full_output" >&2
    exit 1
  fi
  echo "PASS [include-str:record_copy_write_failure]"
else
  echo "SKIP [include-str:record_copy_write_failure]: /dev/full is unavailable on this host"
fi
echo "include_str guard fixtures OK (13 source cases, malformed-count and" \
  "duplicate-record cases, and checked write failure)"
