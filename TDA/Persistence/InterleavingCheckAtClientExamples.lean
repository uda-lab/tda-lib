import TDA.Persistence.InterleavingComplexity.Check

set_option autoImplicit false

/-!
# Example: checking client certificates at a natural shift other than one

The left presentation has one generator at `(0, 0)` and one relation at `(5, 5)`; the right one
has them at `(2, 3)` and `(6, 7)`. The generator grades differ by three in the second coordinate,
so the identity-like certificate is accepted at shift three and rejected at shift two.
-/

namespace TDA.Persistence.InterleavingCheckAtClientExamples

open TDA.Persistence.RationalPresentationInput TDA.Persistence.InterleavingComplexity
open TDA.Persistence.CoordinateShift
open scoped NNReal

private def leftRaw : RawPresentation where
  generatorCount := 1
  relationCount := 1
  generatorGrade := fun _ _ => 0
  relationGrade := fun _ _ => 5
  coefficients := fun _ _ => 1

private def rightRaw : RawPresentation where
  generatorCount := 1
  relationCount := 1
  generatorGrade := fun _ c => if c = 0 then 2 else 3
  relationGrade := fun _ c => if c = 0 then 6 else 7
  coefficients := fun _ _ => 1

private def input : RawInput := ⟨leftRaw, rightRaw⟩

private def validated : ValidatedInput where
  left := ⟨leftRaw, by
    intro _ _ _ _
    change (0 : ℚ) ≤ 5
    norm_num⟩
  right := ⟨rightRaw, by
    intro _ _ _ c
    fin_cases c
    · change (2 : ℚ) ≤ 6
      norm_num
    · change (3 : ℚ) ≤ 7
      norm_num⟩

private theorem validate_input : validateInput input = .ok validated :=
  validateInput_eq_ok_of_support input _ _

/-- The blocks `A`, `B`, `U`, `V` are `1` and the homotopy blocks `H`, `K` are `0`. -/
private def witness : List Bool := [true, true, true, true, false, false]

private theorem witness_length : witness.length = bits validated.left validated.right := by
  decide +kernel

#eval checkAt 3 input witness
#eval checkAt 2 input witness

private theorem accepted : checkAt 3 input witness = true := by decide +kernel

private theorem rejected : checkAt 2 input witness = false := by decide +kernel

/-- A certificate whose generator maps vanish is rejected at the same shift. -/
example : checkAt 3 input [false, false, true, true, false, false] = false := by decide +kernel

/-- A list that is too short is rejected. -/
example : checkAt 3 input [true, true] = false := by decide +kernel

/-- Acceptance at any shift is validity of the decoded certificate for the validated pair. -/
private theorem accepted_iff (δ : ℕ) :
    checkAt δ input witness = true ↔
      ValidAt (δ : ℝ≥0) validated.left validated.right
        (decode validated.left validated.right witness witness_length) :=
  checkAt_eq_true_iff δ validate_input witness_length

example : ValidAt ((3 : ℕ) : ℝ≥0) validated.left validated.right
    (decode validated.left validated.right witness witness_length) :=
  (accepted_iff 3).mp accepted

example : ¬ ValidAt ((2 : ℕ) : ℝ≥0) validated.left validated.right
    (decode validated.left validated.right witness witness_length) := by
  rw [← accepted_iff, rejected]
  decide

/-- The accepted list gives a three-interleaving of the presented modules. -/
example : Nonempty (CoordinateInterleaving ((3 : ℕ) : ℝ≥0) validated.left.presentedModule
    validated.right.presentedModule) := by
  obtain ⟨J, hJ, h⟩ := (checkAt_iff 3 input).mp ⟨witness, accepted⟩
  cases Except.ok.inj (validate_input.symm.trans hJ)
  exact h

end TDA.Persistence.InterleavingCheckAtClientExamples
