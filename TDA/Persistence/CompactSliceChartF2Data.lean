import TDA.Persistence.CompactSliceChart
import TDA.Persistence.MatrixPresentationEssentialCount
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

set_option autoImplicit false

namespace TDA.Persistence

open scoped Classical

/-- The zero matrix presentation over `F₂`. -/
def f2ZeroPresentation : MatrixPresentation (ZMod 2) (Fin 2 → ℝ) 0 0 where
  generatorGrade := Fin.elim0
  relationGrade := Fin.elim0
  coefficients := Fin.elim0
  support := by intro i; exact Fin.elim0 i

/-- One generator at `(0,0)` and two relation rows at `(1,0)` and `(0,1)`. -/
def f2SharedRelationPresentation : MatrixPresentation (ZMod 2) (Fin 2 → ℝ) 1 2 where
  generatorGrade _ := fun _ => 0
  relationGrade i := fun j =>
    if i = 0 then (if j = 0 then 1 else 0) else (if j = 1 then 1 else 0)
  coefficients _ _ := 1
  support := by
    intro i j _
    change ∀ k : Fin 2, 0 ≤
      (if i = 0 then (if k = 0 then 1 else 0) else (if k = 1 then 1 else 0))
    fin_cases i <;> fin_cases j <;> intro k <;> fin_cases k <;>
      norm_num

/-- The midpoint slope parameter for the F₂ shared-relation fixture. -/
noncomputable def f2CenterParameter : CompactSliceParameter := ⟨1 / 2, by norm_num⟩

/-- The shared-relation presentation regraded at the chart center. -/
noncomputable def f2CenterPresentation :=
  compactSliceRegrade f2SharedRelationPresentation f2CenterParameter 0

/-- The single finite interval diagram at the F₂ chart center. -/
noncomputable def f2CenterIntervalDiagram : Diagram ℝ where
  points := {(0, ((1 / 2 : ℝ) : WithTop ℝ))}
  offDiagonal := by norm_num

/-- The coefficient map of the F₂ shared-relation fixture is surjective. -/
theorem f2SharedRelation_coefficientMap_surjective :
    Function.Surjective f2SharedRelationPresentation.coefficientMap := by
  intro y
  refine ⟨Pi.single 0 (y 0), ?_⟩
  ext j
  fin_cases j
  rw [MatrixPresentation.coefficientMap, Matrix.toLin'_apply', Matrix.mulVecLin_apply]
  simp only [Matrix.mulVec_eq_sum]
  rw [Finset.sum_eq_single 0]
  · change (1 : ZMod 2) * y 0 = y 0
    simp
  · intro i hi hne
    simp [Pi.single, hne]
  · simp

/-- The F₂ shared-relation coefficient cokernel has dimension zero. -/
theorem f2SharedRelation_coefficientCokernel_finrank :
    Module.finrank (ZMod 2) f2SharedRelationPresentation.coefficientCokernel = 0 := by
  change Module.finrank (ZMod 2)
    ((Fin 1 → ZMod 2) ⧸
      LinearMap.range f2SharedRelationPresentation.coefficientMap) = 0
  rw [LinearMap.range_eq_top.mpr f2SharedRelation_coefficientMap_surjective]
  have hdim : Module.finrank (ZMod 2) (Fin 1 → ZMod 2) = 1 := by simp
  have h := Submodule.finrank_quotient_add_finrank
    (⊤ : Submodule (ZMod 2) (Fin 1 → ZMod 2))
  rw [finrank_top] at h
  rw [hdim] at h
  omega

/-- The two relation grades in the F₂ fixture coincide at the chart center. -/
theorem f2SharedRelation_tiedAtCenter :
    compactSliceHeight (f2SharedRelationPresentation.relationGrade 0) (1 / 2) 0 =
      compactSliceHeight (f2SharedRelationPresentation.relationGrade 1) (1 / 2) 0 := by
  norm_num [compactSliceHeight, f2SharedRelationPresentation]

end TDA.Persistence
