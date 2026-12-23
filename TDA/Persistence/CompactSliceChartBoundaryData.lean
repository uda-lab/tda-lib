import TDA.Persistence.CompactSliceChartF2Data
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

set_option autoImplicit false

namespace TDA.Persistence

open scoped Classical

/-- The zero presentation used in the closed-strip boundary fixture. -/
def boundaryZeroPresentation : MatrixPresentation (ZMod 2) (Fin 2 → ℝ) 0 0 :=
  f2ZeroPresentation

/-- A generator at `(0,0)` and a relation at `(0,2)` with coefficient one. -/
def boundaryDeletionPresentation :
    MatrixPresentation (ZMod 2) (Fin 2 → ℝ) 1 1 where
  generatorGrade _ := fun _ => 0
  relationGrade _ j := if j = 1 then 2 else 0
  coefficients _ _ := 1
  support := by
    intro i j _
    intro k
    fin_cases j <;> fin_cases k <;> norm_num

/-- The coordinate swap of the single-deletion boundary fixture. -/
def boundaryDeletionSwappedPresentation :
    MatrixPresentation (ZMod 2) (Fin 2 → ℝ) 1 1 where
  generatorGrade _ := fun _ => 0
  relationGrade _ j := if j = 0 then 2 else 0
  coefficients _ _ := 1
  support := by
    intro i j _
    intro k
    fin_cases j <;> fin_cases k <;> norm_num

/-- The one-point finite diagram for the boundary deletion fixture. -/
noncomputable def boundaryDeletionIntervalDiagram : Diagram ℝ :=
  orderedQ 1 0 (fun _ => (0, 2), Fin.elim0)

/-- The left-axis regrading used by the boundary deletion fixture. -/
def boundaryDeletionLeftPresentation : MatrixPresentation (ZMod 2) ℝ 1 1 :=
  compactSliceRegrade boundaryDeletionPresentation ⟨0, by norm_num⟩ 0

/-- The right-axis regrading of the coordinate-swapped boundary fixture. -/
def boundaryDeletionRightPresentation : MatrixPresentation (ZMod 2) ℝ 1 1 :=
  compactSliceRegrade boundaryDeletionSwappedPresentation ⟨1, by norm_num⟩ 0

/-- The zero boundary presentation has zero-dimensional coefficient cokernel. -/
theorem boundaryZero_coefficientCokernel_finrank :
    Module.finrank (ZMod 2) boundaryZeroPresentation.coefficientCokernel = 0 := by
  change Module.finrank (ZMod 2) f2ZeroPresentation.coefficientCokernel = 0
  exact Module.finrank_eq_zero_of_subsingleton (ZMod 2) _

/-- The coefficient map of the boundary deletion presentation is surjective. -/
theorem boundaryDeletion_coefficientMap_surjective :
    Function.Surjective boundaryDeletionPresentation.coefficientMap := by
  intro y
  refine ⟨fun _ => y 0, ?_⟩
  ext j
  fin_cases j
  simp [MatrixPresentation.coefficientMap, Matrix.mulVecLin_apply,
    Matrix.mulVecLin_apply, Matrix.mulVec_eq_sum, Matrix.transpose_apply,
    Matrix.transpose, boundaryDeletionPresentation]

/-- The boundary deletion presentation has zero-dimensional coefficient cokernel. -/
theorem boundaryDeletion_coefficientCokernel_finrank :
    Module.finrank (ZMod 2) boundaryDeletionPresentation.coefficientCokernel = 0 := by
  change Module.finrank (ZMod 2)
    ((Fin 1 → ZMod 2) ⧸
      LinearMap.range boundaryDeletionPresentation.coefficientMap) = 0
  rw [LinearMap.range_eq_top.mpr boundaryDeletion_coefficientMap_surjective]
  have hdim : Module.finrank (ZMod 2) (Fin 1 → ZMod 2) = 1 := by simp
  have h := Submodule.finrank_quotient_add_finrank
    (⊤ : Submodule (ZMod 2) (Fin 1 → ZMod 2))
  rw [finrank_top] at h
  rw [hdim] at h
  omega

/-- Swapping the boundary coordinates preserves the zero cokernel dimension. -/
theorem boundaryDeletionSwapped_coefficientCokernel_finrank :
    Module.finrank (ZMod 2)
      boundaryDeletionSwappedPresentation.coefficientCokernel = 0 := by
  change Module.finrank (ZMod 2)
    boundaryDeletionPresentation.coefficientCokernel = 0
  exact boundaryDeletion_coefficientCokernel_finrank

end TDA.Persistence
