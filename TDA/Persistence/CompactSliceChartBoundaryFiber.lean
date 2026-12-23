import TDA.Persistence.CompactSliceChartBoundaryData
import TDA.Persistence.MatrixPresentationEssentialCountRelationMap
import TDA.Persistence.MatrixPresentationEssentialCountFiber
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

set_option autoImplicit false

namespace TDA.Persistence

open CategoryTheory

private theorem boundaryDeletion_fiberFinrank_one
    (X : MatrixPresentation (ZMod 2) ℝ 1 1)
    (hgen : X.generatorGrade 0 = 0)
    (hrel : X.relationGrade 0 = 2) :
    Module.finrank (ZMod 2) (X.toPresentation.presented.obj 0) = 1 := by
  let eG := MatrixPresentation.Internal.generatorFiberEquiv X 0 (by
    intro j
    fin_cases j
    change X.generatorGrade 0 ≤ 0
    rw [hgen])
  let F := MatrixPresentation.Internal.relationMapAt X 0
  letI : FiniteDimensional (ZMod 2)
      ((GradedFree.module (R := ZMod 2) X.generators).obj 0) :=
    eG.symm.finiteDimensional
  have hgenFiber : Module.finrank (ZMod 2)
      ((GradedFree.module (R := ZMod 2) X.generators).obj 0) = 1 := by
    rw [eG.finrank_eq]
    simp
  let eR : Fin 1 ≃ X.relations.Carrier := Equiv.refl _
  letI : Fintype X.relations.Carrier := Fintype.ofEquiv (Fin 1) eR
  have hset : {i : X.relations.Carrier | X.relations.grade i ≤ 0} = ∅ := by
    ext i
    fin_cases i
    change X.relationGrade 0 ≤ 0 ↔ False
    simp [hrel]
  have hrelFiber : Subsingleton ((GradedFree.module (R := ZMod 2) X.relations).obj 0) := by
    change Subsingleton (GradedFree.fiber (R := ZMod 2) X.relations 0)
    unfold GradedFree.fiber
    rw [hset, Finsupp.supported_empty]
    infer_instance
  have hmap : F = 0 := by
    ext x
    have hx : x = 0 := Subsingleton.elim x 0
    rw [hx]
    simp [F]
  have hrange : LinearMap.range F = ⊥ := by rw [hmap, LinearMap.range_zero]
  have hquot : Module.finrank (ZMod 2)
      (((GradedFree.module (R := ZMod 2) X.generators).obj 0) ⧸
        LinearMap.range F) = 1 := by
    rw [hrange]
    have h := Submodule.finrank_quotient_add_finrank
      (⊥ : Submodule (ZMod 2)
        ((GradedFree.module (R := ZMod 2) X.generators).obj 0))
    simpa [hgenFiber] using h
  calc
    Module.finrank (ZMod 2) (X.toPresentation.presented.obj 0) =
        Module.finrank (ZMod 2)
          (((GradedFree.module (R := ZMod 2) X.generators).obj 0) ⧸
            LinearMap.range F) :=
      (X.toPresentation.fiberIsoRangeQuotient 0).toLinearEquiv.finrank_eq
    _ = 1 := hquot

/-- The left-axis deletion regrading has one-dimensional fiber at height zero. -/
theorem boundaryDeletion_leftAxisFiber_finrank_one :
    Module.finrank (ZMod 2)
      (boundaryDeletionLeftPresentation.toPresentation.presented.obj 0) = 1 := by
  apply boundaryDeletion_fiberFinrank_one boundaryDeletionLeftPresentation
  · change compactSliceHeight (boundaryDeletionPresentation.generatorGrade 0) 0 0 = 0
    norm_num [compactSliceHeight, boundaryDeletionPresentation]
  · change compactSliceHeight (boundaryDeletionPresentation.relationGrade 0) 0 0 = 2
    norm_num [compactSliceHeight, boundaryDeletionPresentation]

/-- The swapped right-axis regrading has one-dimensional fiber at height zero. -/
theorem boundaryDeletion_rightAxisFiber_finrank_one :
    Module.finrank (ZMod 2)
      (boundaryDeletionRightPresentation.toPresentation.presented.obj 0) = 1 := by
  apply boundaryDeletion_fiberFinrank_one boundaryDeletionRightPresentation
  · change compactSliceHeight (boundaryDeletionSwappedPresentation.generatorGrade 0) 1 0 = 0
    norm_num [compactSliceHeight, boundaryDeletionSwappedPresentation]
  · change compactSliceHeight (boundaryDeletionSwappedPresentation.relationGrade 0) 1 0 = 2
    norm_num [compactSliceHeight, boundaryDeletionSwappedPresentation]

end TDA.Persistence
