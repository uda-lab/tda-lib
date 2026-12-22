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
    (hr : 0 < r) (h : embedValue q = ENNReal.ofReal (r : ℝ)) :
    q = (r : WithTop ℚ) := by
  cases q using WithTop.recTopCoe with
  | top => simp [embedValue] at h
  | coe x =>
      have hreal : ENNReal.ofReal (x : ℝ) = ENNReal.ofReal (r : ℝ) := by
        simpa [embedValue] using h
      have hx : 0 ≤ x := by
        by_contra hn
        have hx' : x < 0 := lt_of_not_ge hn
        have hxZero : ENNReal.ofReal (x : ℝ) = 0 :=
          ENNReal.ofReal_eq_zero.mpr (by exact_mod_cast le_of_lt hx')
        have hrPos : 0 < ENNReal.ofReal (r : ℝ) := by
          rw [ENNReal.ofReal_pos]
          exact_mod_cast hr
        rw [hxZero] at hreal
        rw [← hreal] at hrPos
        exact (lt_irrefl 0) hrPos
      have hcast : (x : ℝ) = (r : ℝ) :=
        (ENNReal.ofReal_eq_ofReal_iff (by exact_mod_cast hx)
          (by exact_mod_cast (le_of_lt hr))).mp hreal
      exact congrArg (fun a : ℚ => (a : WithTop ℚ)) (Rat.cast_injective hcast)

private theorem matrixPresentation_ext
    {g r : ℕ}
    {X Y : MatrixPresentation (ZMod 2) (Fin 2 → ℝ) g r}
    (hgen : ∀ j, X.generatorGrade j = Y.generatorGrade j)
    (hrel : ∀ i, X.relationGrade i = Y.relationGrade i)
    (hcoeff : ∀ i j, X.coefficients i j = Y.coefficients i j) : X = Y := by
  cases X with
  | mk xgen xrel xcoeff xsupport =>
    cases Y with
    | mk ygen yrel ycoeff ysupport =>
      have hgen' : xgen = ygen := funext hgen
      have hrel' : xrel = yrel := funext hrel
      have hcoeff' : xcoeff = ycoeff := funext fun i => funext (hcoeff i)
      cases hgen'
      cases hrel'
      cases hcoeff'
      rfl

private theorem sharedMatrices :
    sharedAgainstEmptyValidated.left.toMatrixPresentation = f2SharedRelationPresentation ∧
    sharedAgainstEmptyValidated.right.toMatrixPresentation = f2ZeroPresentation := by
  constructor
  · apply matrixPresentation_ext
    · intro j
      funext c
      show ((0 : ℚ) : ℝ) = 0
      exact Rat.cast_zero
    · show ∀ i : Fin 2,
          (fun c => ((sharedRelationRawPresentation.relationGrade i c : ℚ) : ℝ)) =
            f2SharedRelationPresentation.relationGrade i
      intro i
      funext c
      fin_cases i <;> fin_cases c <;>
        simp [sharedRelationRawPresentation, f2SharedRelationPresentation]
    · intro i j
      rfl
  · apply matrixPresentation_ext
    · intro j
      exact Fin.elim0 j
    · intro i
      exact Fin.elim0 i
    · intro i
      exact Fin.elim0 i

private theorem boundaryMatrices :
    boundaryAgainstEmptyValidated.left.toMatrixPresentation = boundaryDeletionPresentation ∧
    boundaryAgainstEmptyValidated.right.toMatrixPresentation = boundaryZeroPresentation := by
  constructor
  · apply matrixPresentation_ext
    · intro j
      funext c
      show ((0 : ℚ) : ℝ) = 0
      exact Rat.cast_zero
    · intro i
      funext c
      show (((boundaryDeletionRawPresentation false).relationGrade i c : ℚ) : ℝ) =
        boundaryDeletionPresentation.relationGrade i c
      fin_cases c <;>
        simp [boundaryDeletionRawPresentation, boundaryDeletionPresentation]
    · intro i j
      rfl
  · apply matrixPresentation_ext
    · intro j
      exact Fin.elim0 j
    · intro i
      exact Fin.elim0 i
    · intro i
      exact Fin.elim0 i

private theorem swappedBoundaryMatrices :
    swappedBoundaryAgainstEmptyValidated.left.toMatrixPresentation =
      boundaryDeletionSwappedPresentation ∧
    swappedBoundaryAgainstEmptyValidated.right.toMatrixPresentation =
      boundaryZeroPresentation := by
  constructor
  · apply matrixPresentation_ext
    · intro j
      funext c
      show ((0 : ℚ) : ℝ) = 0
      exact Rat.cast_zero
    · intro i
      funext c
      show (((boundaryDeletionRawPresentation true).relationGrade i c : ℚ) : ℝ) =
        boundaryDeletionSwappedPresentation.relationGrade i c
      fin_cases c <;>
        simp [boundaryDeletionRawPresentation, boundaryDeletionSwappedPresentation]
    · intro i j
      rfl
  · apply matrixPresentation_ext
    · intro j
      exact Fin.elim0 j
    · intro i
      exact Fin.elim0 i
    · intro i
      exact Fin.elim0 i

/-- The full run on the shared-relation matrix returns the exact half value. -/
private theorem shared_run_full_maximum :
    (run sharedAgainstEmptyValidated).value = (↑(1 / 2 : ℚ) : WithTop ℚ) := by
  apply embedValue_eq_of_real_eq (by norm_num)
  rw [run_correct]
  rw [sliceMatchingDistance_comm]
  have hmat := sharedMatrices
  have hcast : (1 / 2 : ENNReal) = ENNReal.ofReal ((1 / 2 : ℚ) : ℝ) := by
    rw [show ((1 / 2 : ℚ) : ℝ) = (1 : ℝ) / 2 by norm_num]
    rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2)]
    simp
  convert f2SharedRelation_sliceMatchingDistance_eq_half.trans hcast using 1
  simp [ValidatedPresentation.presentedModule, hmat.1, hmat.2]
  congr 1

/-- The full run on the lower-axis deletion matrix returns the exact value one. -/
private theorem boundary_run_full_maximum :
    (run boundaryAgainstEmptyValidated).value = (1 : WithTop ℚ) := by
  apply embedValue_eq_of_real_eq (by norm_num)
  rw [run_correct]
  rw [sliceMatchingDistance_comm]
  have hmat := boundaryMatrices
  have hcast : (1 : ENNReal) = ENNReal.ofReal (1 : ℝ) := by simp
  convert boundaryDeletion_sliceMatchingDistance_eq_one.trans hcast using 1
  simp [ValidatedPresentation.presentedModule, hmat.1, hmat.2]
  congr 1
  all_goals norm_num

/-- The full run on the coordinate-swapped deletion matrix returns the exact value one. -/
private theorem swappedBoundary_run_full_maximum :
    (run swappedBoundaryAgainstEmptyValidated).value = (1 : WithTop ℚ) := by
  apply embedValue_eq_of_real_eq (by norm_num)
  rw [run_correct]
  rw [sliceMatchingDistance_comm]
  have hmat := swappedBoundaryMatrices
  have hcast : (1 : ENNReal) = ENNReal.ofReal (1 : ℝ) := by simp
  convert boundaryDeletionSwapped_sliceMatchingDistance_eq_one.trans hcast using 1
  simp [ValidatedPresentation.presentedModule, hmat.1, hmat.2]
  congr 1
  all_goals norm_num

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
