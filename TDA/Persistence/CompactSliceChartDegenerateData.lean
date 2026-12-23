import TDA.Persistence.CompactSliceChartF2Data
import Mathlib.Tactic.FinCases

set_option autoImplicit false

namespace TDA.Persistence

open scoped Classical

/-- The zero-generator, zero-relation presentation for the no-grade chart fixture. -/
def compactSliceNoGradePresentation : MatrixPresentation (ZMod 2) (Fin 2 → ℝ) 0 0 :=
  f2ZeroPresentation

/-- One generator and no relations, giving a nonzero essential tail. -/
def compactSliceUnequalTailPresentation : MatrixPresentation (ZMod 2) (Fin 2 → ℝ) 1 0 where
  generatorGrade _ := fun _ => 0
  relationGrade := Fin.elim0
  coefficients := Fin.elim0
  support := by
    intro i
    exact Fin.elim0 i

/-- The no-grade presentation has a zero-dimensional coefficient cokernel. -/
theorem compactSliceNoGrade_coefficientCokernel_finrank :
    Module.finrank (ZMod 2) compactSliceNoGradePresentation.coefficientCokernel = 0 := by
  exact Module.finrank_eq_zero_of_subsingleton (ZMod 2) _

private theorem compactSliceUnequalTail_coefficientMap_eq_zero :
    compactSliceUnequalTailPresentation.coefficientMap = 0 := by
  ext x j
  simp [MatrixPresentation.coefficientMap, Matrix.toLin'_apply', Matrix.mulVec]

/-- The one-generator zero-relation presentation has one essential generator. -/
theorem compactSliceUnequalTail_coefficientCokernel_finrank :
    Module.finrank (ZMod 2)
      compactSliceUnequalTailPresentation.coefficientCokernel = 1 := by
  change Module.finrank (ZMod 2)
    ((Fin 1 → ZMod 2) ⧸
      LinearMap.range compactSliceUnequalTailPresentation.coefficientMap) = 1
  rw [compactSliceUnequalTail_coefficientMap_eq_zero, LinearMap.range_zero]
  have h := Submodule.finrank_quotient_add_finrank
    (⊥ : Submodule (ZMod 2) (Fin 1 → ZMod 2))
  simpa [Module.finrank_pi_fintype] using h

end TDA.Persistence
