import TDA.Persistence.RationalSliceMatchingDistanceCorrectness
import TDA.Persistence.RationalSliceMatchingDistanceWitness
import TDA.Persistence.RationalSliceMatchingDistanceFixtures
import TDA.Persistence.CompactSliceCandidateExamples

set_option autoImplicit false

namespace TDA.Persistence.RationalSliceMatching

open TDA.Persistence.RationalPresentationInput
open TDA.Persistence.RationalBottleneck
open TDA.Persistence

private theorem embedValue_eq_of_real_eq {q : WithTop ℚ} {r : ℚ}
    (hr : 0 ≤ r) (h : embedValue q = ENNReal.ofReal (r : ℝ)) :
    q = (r : WithTop ℚ) := by
  cases q using WithTop.recTopCoe with
  | top => simp [embedValue] at h
  | coe x =>
      have hreal : ENNReal.ofReal (x : ℝ) = ENNReal.ofReal (r : ℝ) := by
        simpa [embedValue] using h
      have hx : 0 ≤ x := by
        by_contra hn
        have hx' : x < 0 := lt_of_not_ge hn
        rw [ENNReal.ofReal_of_nonpos (by exact_mod_cast le_of_lt hx')] at hreal
        norm_num at hreal
      have hcast : (x : ℝ) = (r : ℝ) :=
        (ENNReal.ofReal_eq_ofReal_iff (by exact_mod_cast hx)
          (by exact_mod_cast hr)).mp hreal
      exact congrArg (fun a : ℚ => (a : WithTop ℚ)) (Rat.cast_injective hcast)

private theorem sharedMatrices :
    sharedAgainstEmptyValidated.left.toMatrixPresentation = f2SharedRelationPresentation ∧
    sharedAgainstEmptyValidated.right.toMatrixPresentation = f2ZeroPresentation := by
  constructor
  · ext i j c <;>
      simp [ValidatedPresentation.toMatrixPresentation, sharedAgainstEmptyValidated,
        sharedRelationValidatedPresentation, sharedRelationRawPresentation, grade,
        f2SharedRelationPresentation]
  · ext i j c <;>
      simp [ValidatedPresentation.toMatrixPresentation, sharedAgainstEmptyValidated,
        emptyValidatedPresentation, emptyRawPresentation, f2ZeroPresentation]

private theorem boundaryMatrices :
    boundaryAgainstEmptyValidated.left.toMatrixPresentation = boundaryDeletionPresentation ∧
    boundaryAgainstEmptyValidated.right.toMatrixPresentation = boundaryZeroPresentation := by
  constructor
  · ext i j c <;>
      simp [ValidatedPresentation.toMatrixPresentation, boundaryAgainstEmptyValidated,
        boundaryDeletionValidatedPresentation, boundaryDeletionRawPresentation, grade,
        boundaryDeletionPresentation]
  · ext i j c <;>
      simp [ValidatedPresentation.toMatrixPresentation, boundaryAgainstEmptyValidated,
        emptyValidatedPresentation, emptyRawPresentation, boundaryZeroPresentation,
        f2ZeroPresentation]

private theorem swappedBoundaryMatrices :
    swappedBoundaryAgainstEmptyValidated.left.toMatrixPresentation =
      boundaryDeletionSwappedPresentation ∧
    swappedBoundaryAgainstEmptyValidated.right.toMatrixPresentation =
      boundaryZeroPresentation := by
  constructor
  · ext i j c <;>
      simp [ValidatedPresentation.toMatrixPresentation, swappedBoundaryAgainstEmptyValidated,
        boundaryDeletionValidatedPresentation, boundaryDeletionRawPresentation, grade,
        boundaryDeletionSwappedPresentation]
  · ext i j c <;>
      simp [ValidatedPresentation.toMatrixPresentation, swappedBoundaryAgainstEmptyValidated,
        emptyValidatedPresentation, emptyRawPresentation, boundaryZeroPresentation,
        f2ZeroPresentation]

/-- The full run on the shared-relation matrix returns the exact half value. -/
theorem shared_run_full_maximum :
    (run sharedAgainstEmptyValidated).value = (↑(1 / 2 : ℚ) : WithTop ℚ) := by
  apply embedValue_eq_of_real_eq (by norm_num)
  rw [run_correct]
  have hmat := sharedMatrices
  simpa [ValidatedPresentation.presentedModule, hmat.1, hmat.2] using
    (f2SharedRelation_sliceMatchingDistance_eq_half)

/-- The full run on the lower-axis deletion matrix returns the exact value one. -/
theorem boundary_run_full_maximum :
    (run boundaryAgainstEmptyValidated).value = (1 : WithTop ℚ) := by
  apply embedValue_eq_of_real_eq (by norm_num)
  rw [run_correct]
  have hmat := boundaryMatrices
  simpa [ValidatedPresentation.presentedModule, hmat.1, hmat.2] using
    (boundaryDeletion_sliceMatchingDistance_eq_one)

/-- The full run on the coordinate-swapped deletion matrix returns the exact value one. -/
theorem swappedBoundary_run_full_maximum :
    (run swappedBoundaryAgainstEmptyValidated).value = (1 : WithTop ℚ) := by
  apply embedValue_eq_of_real_eq (by norm_num)
  rw [run_correct]
  have hmat := swappedBoundaryMatrices
  simpa [ValidatedPresentation.presentedModule, hmat.1, hmat.2] using
    (boundaryDeletionSwapped_sliceMatchingDistance_eq_one)

example : (run sharedAgainstEmptyValidated).value = (↑(1 / 2 : ℚ) : WithTop ℚ) :=
  shared_run_full_maximum

example : (run boundaryAgainstEmptyValidated).value = (1 : WithTop ℚ) :=
  boundary_run_full_maximum

example : (run swappedBoundaryAgainstEmptyValidated).value = (1 : WithTop ℚ) :=
  swappedBoundary_run_full_maximum

example :
    ((run sharedAgainstEmptyValidated).chartKind = .positiveLine ∧
      0 < (run sharedAgainstEmptyValidated).chartPoint.1 ∧
      (run sharedAgainstEmptyValidated).chartPoint.1 < 1) ∨
    ((run sharedAgainstEmptyValidated).chartKind = .lowerSlopeLimit ∧
      (run sharedAgainstEmptyValidated).chartPoint.1 = 0) ∨
    ((run sharedAgainstEmptyValidated).chartKind = .upperSlopeLimit ∧
      (run sharedAgainstEmptyValidated).chartPoint.1 = 1) :=
  run_chartPoint_classification sharedAgainstEmptyValidated

example :
    ((run boundaryAgainstEmptyValidated).chartKind = .positiveLine ∧
      0 < (run boundaryAgainstEmptyValidated).chartPoint.1 ∧
      (run boundaryAgainstEmptyValidated).chartPoint.1 < 1) ∨
    ((run boundaryAgainstEmptyValidated).chartKind = .lowerSlopeLimit ∧
      (run boundaryAgainstEmptyValidated).chartPoint.1 = 0) ∨
    ((run boundaryAgainstEmptyValidated).chartKind = .upperSlopeLimit ∧
      (run boundaryAgainstEmptyValidated).chartPoint.1 = 1) :=
  run_chartPoint_classification boundaryAgainstEmptyValidated

end TDA.Persistence.RationalSliceMatching
