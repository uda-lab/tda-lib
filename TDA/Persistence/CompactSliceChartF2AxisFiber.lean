import TDA.Persistence.CompactSliceChartF2Data
import TDA.Persistence.MatrixPresentationEssentialCountRelationMap
import TDA.Persistence.MatrixPresentationEssentialCountFiber
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

set_option autoImplicit false

namespace TDA.Persistence

open CategoryTheory
open scoped Classical

private theorem f2AxisPresentedFiber_finrank_zero_at_relation
    (X : MatrixPresentation (ZMod 2) ℝ 1 2) (i : Fin 2)
    (hg : ∀ j, X.generatorGrade j ≤ X.relationGrade i)
    (hcoef : X.coefficients i 0 = 1) :
    Module.finrank (ZMod 2)
      (X.toPresentation.presented.obj (X.relationGrade i)) = 0 := by
  let t := X.relationGrade i
  let eG := MatrixPresentation.Internal.generatorFiberEquiv X t (by simpa [t] using hg)
  let F := MatrixPresentation.Internal.relationMapAt X t
  letI : FiniteDimensional (ZMod 2)
      ((GradedFree.module (R := ZMod 2) X.generators).obj t) :=
    eG.symm.finiteDimensional
  have hunit : eG (F (GradedFree.generator (R := ZMod 2) X.relations i le_rfl)) =
      Pi.single 0 (1 : ZMod 2) := by
    change eG (MatrixPresentation.Internal.relationMapAt X t
      (GradedFree.generator (R := ZMod 2) X.relations i le_rfl)) = _
    rw [MatrixPresentation.Internal.relationMapAt_generator X t i le_rfl]
    simp only [structureMapLinear_self, LinearMap.id_apply]
    ext j
    fin_cases j
    change (X.relationVector i).val (0 : Fin 1) = 1
    rw [MatrixPresentation.relationVector_apply]
    exact hcoef
  have hsurj : Function.Surjective F := by
    intro y
    let a := eG y 0
    refine ⟨a • GradedFree.generator (R := ZMod 2) X.relations i le_rfl, ?_⟩
    apply eG.injective
    calc
      eG (F (a • GradedFree.generator (R := ZMod 2) X.relations i le_rfl)) =
          a • eG (F (GradedFree.generator (R := ZMod 2) X.relations i le_rfl)) := by
        change (eG.toLinearMap.comp F)
            (a • GradedFree.generator (R := ZMod 2) X.relations i le_rfl) =
          a • (eG.toLinearMap.comp F)
            (GradedFree.generator (R := ZMod 2) X.relations i le_rfl)
        exact (eG.toLinearMap.comp F).map_smul a _
      _ = eG y := by
        rw [hunit]
        dsimp [a]
        ext j
        fin_cases j
        simp [Pi.single]
  have htop : LinearMap.range F = ⊤ := LinearMap.range_eq_top.mpr hsurj
  have hzeroTop : Module.finrank (ZMod 2)
      (((GradedFree.module (R := ZMod 2) X.generators).obj t) ⧸
        (⊤ : Submodule (ZMod 2)
          ((GradedFree.module (R := ZMod 2) X.generators).obj t))) = 0 := by
    have hdim := Submodule.finrank_quotient_add_finrank (LinearMap.range F)
    rw [htop, finrank_top] at hdim
    have hEq : Module.finrank (ZMod 2)
          (((GradedFree.module (R := ZMod 2) X.generators).obj t) ⧸
            (⊤ : Submodule (ZMod 2)
              ((GradedFree.module (R := ZMod 2) X.generators).obj t))) +
          Module.finrank (ZMod 2)
            ((GradedFree.module (R := ZMod 2) X.generators).obj t) =
        0 + Module.finrank (ZMod 2)
          ((GradedFree.module (R := ZMod 2) X.generators).obj t) := by
      simpa only [zero_add] using hdim
    exact Nat.add_right_cancel hEq
  calc
    Module.finrank (ZMod 2) (X.toPresentation.presented.obj t) =
        Module.finrank (ZMod 2)
          (((GradedFree.module (R := ZMod 2) X.generators).obj t) ⧸
            LinearMap.range F) :=
      (X.toPresentation.fiberIsoRangeQuotient t).toLinearEquiv.finrank_eq
    _ = 0 := by rw [htop]; exact hzeroTop

private theorem f2AxisPresentedFiber_finrank_zero
    (X : MatrixPresentation (ZMod 2) ℝ 1 2) (i : Fin 2)
    (hg : ∀ j, X.generatorGrade j ≤ 0)
    (hrel : X.relationGrade i = 0)
    (hcoef : X.coefficients i 0 = 1) :
    Module.finrank (ZMod 2) (X.toPresentation.presented.obj 0) = 0 := by
  have hg' : ∀ j, X.generatorGrade j ≤ X.relationGrade i := by
    intro j
    rw [hrel]
    exact hg j
  have h := f2AxisPresentedFiber_finrank_zero_at_relation X i hg' hcoef
  rw [← hrel]
  exact h

/-- The shared-relation presentation regraded to the left chart axis. -/
def f2SharedRelation_leftAxisPresentation :=
  compactSliceRegrade f2SharedRelationPresentation
    ⟨0, by norm_num⟩ 0

/-- The shared-relation presentation regraded to the right chart axis. -/
def f2SharedRelation_rightAxisPresentation :=
  compactSliceRegrade f2SharedRelationPresentation
    ⟨1, by norm_num⟩ 0

/-- The left-axis shared-relation fiber at zero has dimension zero. -/
theorem f2SharedRelation_leftAxisFiber_finrank_zero :
    Module.finrank (ZMod 2)
      (f2SharedRelation_leftAxisPresentation.toPresentation.presented.obj 0) = 0 := by
  apply f2AxisPresentedFiber_finrank_zero f2SharedRelation_leftAxisPresentation 0
  · intro j
    fin_cases j
    change compactSliceHeight (f2SharedRelationPresentation.generatorGrade 0) 0 0 ≤ 0
    norm_num [compactSliceHeight, f2SharedRelationPresentation]
  · change compactSliceHeight (f2SharedRelationPresentation.relationGrade 0) 0 0 = 0
    norm_num [compactSliceHeight, f2SharedRelationPresentation]
  · change f2SharedRelationPresentation.coefficients 0 0 = 1
    norm_num [f2SharedRelationPresentation]

/-- The right-axis shared-relation fiber at zero has dimension zero. -/
theorem f2SharedRelation_rightAxisFiber_finrank_zero :
    Module.finrank (ZMod 2)
      (f2SharedRelation_rightAxisPresentation.toPresentation.presented.obj 0) = 0 := by
  apply f2AxisPresentedFiber_finrank_zero f2SharedRelation_rightAxisPresentation 1
  · intro j
    fin_cases j
    change compactSliceHeight (f2SharedRelationPresentation.generatorGrade 0) 1 0 ≤ 0
    norm_num [compactSliceHeight, f2SharedRelationPresentation]
  · change compactSliceHeight (f2SharedRelationPresentation.relationGrade 1) 1 0 = 0
    norm_num [compactSliceHeight, f2SharedRelationPresentation]
  · change f2SharedRelationPresentation.coefficients 1 0 = 1
    norm_num [f2SharedRelationPresentation]

end TDA.Persistence
