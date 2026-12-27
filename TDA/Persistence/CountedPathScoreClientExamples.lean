import TDA.Persistence.RationalSlicePolynomialCorrectness
import TDA.Persistence.RationalSlicePolynomialWinnerPath
import TDA.Persistence.RationalSliceMatchingDistanceWitness

set_option autoImplicit false

/-!
# Example: the winning score of a client input lies on the evaluator's rational path

A fresh pair of presentations with one generator and one relation on each side. The run value
is finite, equals the counted candidate score at the returned chart point, lies on the
construction path, and has numerator and denominator within the path's logarithmic bound.
-/

namespace TDA.Persistence.CountedPathScoreClientExamples

open TDA.Persistence.RationalPresentationInput
open TDA.Persistence.RationalSliceMatching

private def scoreLeftRaw : RawPresentation where
  generatorCount := 1
  relationCount := 1
  generatorGrade := fun _ _ => 0
  relationGrade := fun _ _ => 1
  coefficients := fun _ _ => 1

private def scoreRightRaw : RawPresentation where
  generatorCount := 1
  relationCount := 1
  generatorGrade := fun _ _ => 1
  relationGrade := fun _ _ => 2
  coefficients := fun _ _ => 1

private def scoreRaw : RawInput := ⟨scoreLeftRaw, scoreRightRaw⟩

private def scoreValidated : ValidatedInput where
  left := ⟨scoreLeftRaw, fun _ _ _ _ => zero_le_one' ℚ⟩
  right := ⟨scoreRightRaw, fun _ _ _ _ => one_le_two (α := ℚ)⟩

private theorem scoreRaw_gradeBound : storedGradeHeightBound (encode scoreRaw) 2 := by
  refine (storedGradeHeightBound_encode_iff scoreRaw 2).mpr ⟨?_, ?_, ?_, ?_⟩ <;> intro _ _
  · change rationalHeight (0 : ℚ) ≤ 2
    norm_num [rationalHeight]
  · change rationalHeight (1 : ℚ) ≤ 2
    norm_num [rationalHeight]
  · change rationalHeight (1 : ℚ) ≤ 2
    norm_num [rationalHeight]
  · change rationalHeight (2 : ℚ) ≤ 2
    norm_num [rationalHeight]

/-- Both sides have the same coefficient matrix, hence cokernels of equal dimension. -/
private theorem scoreRun_value_ne_top : (polynomialRun (encode scoreRaw)).value ≠ ⊤ := by
  have hrun : (polynomialRun (encode scoreRaw)).value = (run scoreValidated).value :=
    polynomialRun_value_eq_run scoreValidated
  rw [hrun, Ne, run_value_top_iff, not_not]
  rfl

private theorem client_winning_score_on_path_and_bounded :
    ∃ t : ℚ, (polynomialRun (encode scoreRaw)).value = (t : WithTop ℚ) ∧
      (polynomialCandidateScoreCounted (encode scoreRaw)
        (polynomialRun (encode scoreRaw)).chartPoint).1 = (t : WithTop ℚ) ∧
      polynomialRationalOnPath (encode scoreRaw) t ∧
      Nat.log2 t.num.natAbs ≤ 1542 * (Nat.log2 2 + 1) ∧
      Nat.log2 t.den ≤ 1542 * (Nat.log2 2 + 1) := by
  obtain ⟨t, ht, hpath, hnum, hden⟩ := polynomialRun_value_num_den_log2_le scoreRaw 2 le_rfl
    scoreRaw_gradeBound scoreRun_value_ne_top
  exact ⟨t, ht, (polynomialRun_winner_onPath scoreRaw).2.symm.trans ht, hpath, hnum, hden⟩

end TDA.Persistence.CountedPathScoreClientExamples
