import TDA.Persistence.InterleavingComplexity.Wire.Emitter
import TDA.Persistence.InterleavingComplexity.Wire.Mask
import TDA.Persistence.InterleavingComplexity.Wire.Size
import TDA.Persistence.RationalPresentationInput

set_option autoImplicit false

namespace TDA.Persistence.InterleavingComplexity

open TDA.Persistence.RationalPresentationInput

private def smallClause : CNFCode := [[(0, true), (1, true), (2, true)]]

private def sparseClause : CNFCode :=
  [[(1000000000000000000000000000000000001, true),
    (1000000000000000000000000000000000007, true),
    (1000000000000000000000000000000000011, true)]]

private def wraparoundClause : CNFCode :=
  [[(0, true), (1, false), (2 ^ 64, true)]]

private def zeroDenominator : PresCode :=
  ([((false, 0, 0), (false, 0, 1))], [], [])

private def raggedRows : PresCode :=
  ([((false, 0, 1), (false, 0, 1))], [((false, 0, 1), (false, 0, 1))], [[]])

private def missingRows : PresCode :=
  ([], [((false, 0, 1), (false, 0, 1))], [])

private def zeroRelationDenominator : PresCode :=
  ([], [((false, 0, 0), (false, 0, 1))], [[]])

private def supportViolationRaw : RawPresentation where
  generatorCount := 1
  relationCount := 1
  generatorGrade := fun _ c => if c.val = 0 then (1 : ℚ) / 1 else (0 : ℚ) / 1
  relationGrade := fun _ _ => (0 : ℚ) / 1
  coefficients := fun _ _ => 1

private def supportViolation : PresCode := encodePresentation supportViolationRaw

private theorem validate_supportViolationRaw :
    validate supportViolationRaw = .error .gradedSupportViolation := by
  let i : Fin supportViolationRaw.relationCount :=
    ⟨0, by simp [supportViolationRaw]⟩
  let j : Fin supportViolationRaw.generatorCount :=
    ⟨0, by simp [supportViolationRaw]⟩
  have hbad : ¬(supportViolationRaw.generatorGrade j 0 ≤
      supportViolationRaw.relationGrade i 0) := by
    change ¬((1 : ℚ) / 1 ≤ (0 : ℚ) / 1)
    norm_num
  have hnot : supportCheck supportViolationRaw ≠ true := by
    intro hcheck
    have hsupport := (supportCheck_eq_true_iff supportViolationRaw).mp hcheck
    have hcoeff : supportViolationRaw.coefficients i j ≠ 0 := by
      change (1 : ZMod 2) ≠ 0
      decide
    have hle := hsupport i j hcoeff 0
    exact hbad hle
  unfold validate
  simp [hnot]

private def zeroGeneratorEmptyRow : PresCode :=
  ([], [((false, 0, 1), (false, 0, 1))], [[]])

private def repeatedGeneratorGrades : PresCode :=
  ([((false, 2, 1), (false, 3, 1)), ((false, 2, 1), (false, 3, 1))], [], [])

private def sharedNamesFormula : CNFCode :=
  [[(0, true), (1, false), (2, true)], [(0, false), (3, true), (4, false)]]

private def fourOccurrencesThreeNames : CNFCode :=
  [[(4, true), (7, false), (9, false), (4, false)]]

private def fourDistinctNames : CNFCode :=
  [[(4, true), (7, false), (9, false), (12, true)]]

private def unreducedRationalPresentation : PresCode :=
  ([((true, 2, 4), (false, 0, 1))],
    [((false, 0, 1), (false, 0, 1))], [[false]])

example : GoodSat [] := by
  refine ⟨by simp [SyntaxOK], fun _ => false, ?_⟩
  simp

example : 0 < dim 2 1 1 := by
  unfold dim
  omega

example : ∃ n : ℕ, ∃ M : Mask n, maskOf [] = some ⟨n, M⟩ ∧ 0 < n := by
  let φ : CNFCode := []
  let hsyntax : SyntaxOK φ := by simp [SyntaxOK, φ]
  let n := dim ((denseNames φ).length + 2) (2 * (denseNames φ).length + 1)
    (1 + 3 * (denseNames φ).length + φ.length)
  let M : Mask n := corner (tests (denseFormula φ hsyntax))
  have hmask : maskOf φ = some ⟨n, M⟩ := by
    simpa [n, M] using maskOf_of_syntax φ hsyntax
  exact ⟨n, M, hmask, maskOf_success_pos hmask⟩

example : emit [] ∈ problem := by
  exact (emit_iff []).2 (by
    refine ⟨by simp [SyntaxOK], fun _ => false, ?_⟩
    simp)

example : GoodSat smallClause := by
  refine ⟨by decide, fun _ => true, ?_⟩
  intro c hc
  have hc' : c = [(0, true), (1, true), (2, true)] := by simpa [smallClause] using hc
  subst c
  exact ⟨(0, true), by simp, rfl⟩

example : emit smallClause ∈ problem :=
  (emit_iff smallClause).2 (by
    refine ⟨by decide, fun _ => true, ?_⟩
    intro c hc
    have hc' : c = [(0, true), (1, true), (2, true)] := by simpa [smallClause] using hc
    subst c
    exact ⟨(0, true), by simp, rfl⟩)

example : ¬ SyntaxOK [[(4, false), (4, true), (9, false)]] := by
  decide

example : ¬ SyntaxOK [[(4, false), (9, true)]] := by
  decide

example : ¬ SyntaxOK fourOccurrencesThreeNames := by
  decide

example : ¬ SyntaxOK fourDistinctNames := by
  decide

example : maskOf fourDistinctNames = none :=
  (maskOf_none_iff _).2 (by decide)

example : (parse (zeroDenominator, zeroDenominator)).isNone := by
  rfl

example : (parse (raggedRows, raggedRows)).isNone := by
  rfl

example : (parse (missingRows, missingRows)).isNone := by
  rfl

example : (parse (zeroRelationDenominator, zeroRelationDenominator)).isNone := by
  rfl

example : (parse (unreducedRationalPresentation, unreducedRationalPresentation)).map
    (fun I => if h : 0 < I.left.generatorCount then
      I.left.generatorGrade ⟨0, h⟩ 0 else 0) = some (-((2 : ℚ) / 4)) := by
  rfl

example : (parse (supportViolation, supportViolation)).map validateInput =
    some (.error .gradedSupportViolation) := by
  change (parse (encodePresentation supportViolationRaw,
    encodePresentation supportViolationRaw)).map validateInput =
      some (.error .gradedSupportViolation)
  rw [parse_encodePresentation]
  simp [validateInput, validate_supportViolationRaw]; rfl

example : (parse (zeroGeneratorEmptyRow, zeroGeneratorEmptyRow)).map
    (fun I => (I.left.generatorCount, I.left.relationCount)) = some (0, 1) := by
  rfl

example : (parse (repeatedGeneratorGrades, repeatedGeneratorGrades)).map
    (fun I => I.left.generatorCount) = some 2 := by
  rfl

example : literalCount sparseClause = 3 := by
  rfl

example : (denseNames sparseClause).length = 3 := by
  decide

example : denseNames wraparoundClause = [0, 1, 2 ^ 64] := by
  decide

example : GoodSat wraparoundClause := by
  refine ⟨by decide, fun _ => true, ?_⟩
  intro c hc
  have hc' : c = [(0, true), (1, false), (2 ^ 64, true)] := by
    simpa [wraparoundClause] using hc
  subst c
  exact ⟨(0, true), by simp, rfl⟩

example : (denseNames sharedNamesFormula).length = 5 := by
  decide

example : GoodSat sharedNamesFormula := by
  refine ⟨by decide, fun x => if x = 0 then true else if x = 3 then true else false, ?_⟩
  intro c hc
  simp [sharedNamesFormula] at hc
  rcases hc with rfl | rfl
  · exact ⟨(0, true), by simp, rfl⟩
  · exact ⟨(3, true), by simp, by simp⟩

example : GoodSat sparseClause := by
  refine ⟨by decide, fun _ => true, ?_⟩
  intro c hc
  have hc' := hc
  simp [sparseClause] at hc'
  subst c
  exact ⟨(1000000000000000000000000000000000001, true), by simp, rfl⟩

example : ∃ C : ℕ, wireSize (emit sparseClause) ≤
    C * (literalCount sparseClause + 1)^16 := by
  refine ⟨Classical.choose wireSize_emit_bound, ?_⟩
  exact wireSize_emit_bound.choose_spec sparseClause

end TDA.Persistence.InterleavingComplexity
