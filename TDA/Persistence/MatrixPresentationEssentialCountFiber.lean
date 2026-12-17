import TDA.Persistence.MatrixPresentationEssentialCountRelationMap
import TDA.Persistence.FinitePresentationComparison

set_option autoImplicit false

universe u

namespace TDA.Persistence.MatrixPresentation.Internal

variable {k : Type u} [Field k] {g r : ℕ}

theorem presentedFiber_finrank_eq_coefficientCokernel
    (X : MatrixPresentation k ℝ g r) (t : ℝ)
    (hg : ∀ j, X.generatorGrade j ≤ t)
    (hr : ∀ i, X.relationGrade i ≤ t) :
    Module.finrank k (X.toPresentation.presented.obj t) =
      Module.finrank k X.coefficientCokernel := by
  classical
  let eG := presentationGeneratorFiberEquiv (k := k) X t hg
  let eR := presentationRelationFiberEquiv (k := k) X t hr
  let F := (X.toPresentation.relationMap.app t).hom
  letI : Finite X.toPresentation.generators.Carrier := by
    change Finite (Fin g)
    infer_instance
  letI : Finite X.toPresentation.relations.Carrier := by
    change Finite (Fin r)
    infer_instance
  letI : FiniteDimensional k
      ((GradedFree.module (R := k) X.toPresentation.generators).obj t) :=
    eG.symm.finiteDimensional
  have hconj : eG.toLinearMap.comp (F.comp eR.symm.toLinearMap) = X.coefficientMap := by
    simpa [F] using relationMap_conjugate_at_gradeSup X t hg hr
  have hR : LinearMap.range eR.symm.toLinearMap = ⊤ :=
    LinearMap.range_eq_top.mpr eR.symm.surjective
  have hcompRange :
      LinearMap.range (eG.toLinearMap.comp (F.comp eR.symm.toLinearMap)) =
        Submodule.map eG.toLinearMap (LinearMap.range F) := by
    calc
      _ = Submodule.map eG.toLinearMap
          (LinearMap.range (F.comp eR.symm.toLinearMap)) := LinearMap.range_comp _ _
      _ = Submodule.map eG.toLinearMap (LinearMap.range F) := by
        rw [LinearMap.range_comp_of_range_eq_top F hR]
  have hmap :
      Submodule.map eG.toLinearMap (LinearMap.range F) =
        LinearMap.range X.coefficientMap := by
    calc
      _ = LinearMap.range (eG.toLinearMap.comp (F.comp eR.symm.toLinearMap)) :=
        hcompRange.symm
      _ = _ := by rw [hconj]; rfl
  have hRangeDim : Module.finrank k (LinearMap.range F) =
      Module.finrank k (LinearMap.range X.coefficientMap) := by
    calc
      _ = Module.finrank k (Submodule.map eG.toLinearMap (LinearMap.range F)) :=
        (LinearEquiv.finrank_map_eq eG (LinearMap.range F)).symm
      _ = Module.finrank k (LinearMap.range X.coefficientMap) := by rw [hmap]; rfl
  have hqFiber := Submodule.finrank_quotient_add_finrank (LinearMap.range F)
  have hqMatrix :=
    Submodule.finrank_quotient_add_finrank (LinearMap.range X.coefficientMap)
  rw [eG.finrank_eq, hRangeDim] at hqFiber
  have hCoker :
      Module.finrank k (((Fin g → k) ⧸ LinearMap.range X.coefficientMap)) =
        Module.finrank k X.coefficientCokernel := rfl
  have hQuot : Module.finrank k
        (((GradedFree.module (R := k) X.toPresentation.generators).obj t) ⧸
          LinearMap.range F) =
      Module.finrank k (((Fin g → k) ⧸ LinearMap.range X.coefficientMap)) :=
    Nat.add_right_cancel (hqFiber.trans hqMatrix.symm)
  calc
    Module.finrank k (X.toPresentation.presented.obj t) =
        Module.finrank k (((GradedFree.module (R := k) X.toPresentation.generators).obj t) ⧸
          LinearMap.range F) := by
        simpa [F, MatrixPresentation.toPresentation_generators] using
          (X.toPresentation.fiberIsoRangeQuotient t).toLinearEquiv.finrank_eq
    _ = Module.finrank k (((Fin g → k) ⧸ LinearMap.range X.coefficientMap)) := hQuot
    _ = Module.finrank k X.coefficientCokernel := hCoker

end TDA.Persistence.MatrixPresentation.Internal
