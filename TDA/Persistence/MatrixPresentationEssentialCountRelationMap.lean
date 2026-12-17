import TDA.Persistence.MatrixPresentationEssentialCount
import Mathlib.Data.Real.Basic

set_option autoImplicit false

universe u

namespace TDA.Persistence.MatrixPresentation.Internal

variable {k : Type u} [Field k] {g r : ℕ}

noncomputable def allFiberEquiv (W : GradedFree.GradedGenerators.{0,0} ℝ)
    (t : ℝ) [Finite W.Carrier] (hall : ∀ i, W.grade i ≤ t) :
    (GradedFree.module (R := k) W).obj t ≃ₗ[k] (W.Carrier → k) where
  toFun x := Finsupp.linearEquivFunOnFinite k k W.Carrier x.val
  invFun f := ⟨(Finsupp.linearEquivFunOnFinite k k W.Carrier).symm f, by
    change (Finsupp.linearEquivFunOnFinite k k W.Carrier).symm f ∈
      Finsupp.supported k k {i | W.grade i ≤ t}
    rw [Finsupp.mem_supported']
    intro i hi
    exact (hi (hall i)).elim⟩
  left_inv x := by
    apply Subtype.ext
    exact (Finsupp.linearEquivFunOnFinite k k W.Carrier).left_inv x.val
  right_inv f := (Finsupp.linearEquivFunOnFinite k k W.Carrier).right_inv f
  map_add' x y := by
    change Finsupp.linearEquivFunOnFinite k k W.Carrier (x.val + y.val) = _
    exact (Finsupp.linearEquivFunOnFinite k k W.Carrier).map_add _ _
  map_smul' a x := by
    change Finsupp.linearEquivFunOnFinite k k W.Carrier (a • x.val) = _
    exact (Finsupp.linearEquivFunOnFinite k k W.Carrier).map_smul _ _

noncomputable def presentationGeneratorFiberEquiv
    (X : MatrixPresentation k ℝ g r) (t : ℝ)
    (hg : ∀ j, X.generatorGrade j ≤ t) :
    (GradedFree.module (R := k) X.toPresentation.generators).obj t ≃ₗ[k]
      (X.toPresentation.generators.Carrier → k) := by
  letI : Finite X.toPresentation.generators.Carrier := by
    change Finite (Fin g)
    infer_instance
  exact allFiberEquiv X.toPresentation.generators t (by
    intro j
    simpa [MatrixPresentation.toPresentation_generators,
      MatrixPresentation.generators] using hg j)

noncomputable def presentationRelationFiberEquiv
    (X : MatrixPresentation k ℝ g r) (t : ℝ)
    (hr : ∀ i, X.relationGrade i ≤ t) :
    (GradedFree.module (R := k) X.toPresentation.relations).obj t ≃ₗ[k]
      (X.toPresentation.relations.Carrier → k) := by
  letI : Finite X.toPresentation.relations.Carrier := by
    change Finite (Fin r)
    infer_instance
  exact allFiberEquiv X.toPresentation.relations t (by
    intro i
    simpa [MatrixPresentation.toPresentation_relations,
      MatrixPresentation.relations] using hr i)

theorem relationMap_conjugate_at_gradeSup
    (X : MatrixPresentation k ℝ g r)
    (t : ℝ)
    (hg : ∀ j, X.generatorGrade j ≤ t)
    (hr : ∀ i, X.relationGrade i ≤ t) :
    let eG := presentationGeneratorFiberEquiv (k := k) X t hg
    let eR := presentationRelationFiberEquiv (k := k) X t hr
    eG.toLinearMap.comp
        ((X.toPresentation.relationMap.app t).hom.comp eR.symm.toLinearMap) =
      X.coefficientMap := by
  classical
  letI : Finite X.toPresentation.generators.Carrier := by
    change Finite (Fin g)
    infer_instance
  letI : Finite X.toPresentation.relations.Carrier := by
    change Finite (Fin r)
    infer_instance
  let eG := presentationGeneratorFiberEquiv (k := k) X t hg
  let eR := presentationRelationFiberEquiv (k := k) X t hr
  let e : (Fin r →₀ k) ≃ₗ[k] (Fin r → k) :=
    Finsupp.linearEquivFunOnFinite k k (Fin r)
  have hcomp :
      (eG.toLinearMap.comp
          ((X.toPresentation.relationMap.app t).hom.comp eR.symm.toLinearMap)).comp
          e.toLinearMap = X.coefficientMap.comp e.toLinearMap := by
    apply Finsupp.basisSingleOne.ext
    intro i
    have hinput : eR.symm (e (Finsupp.single i (1 : k))) =
        GradedFree.generator (R := k) X.toPresentation.relations i (hr i) := by
      apply Subtype.ext
      change (Finsupp.linearEquivFunOnFinite k k
        X.toPresentation.relations.Carrier).symm
          (e (Finsupp.single i (1 : k))) = Finsupp.single i (1 : k)
      rw [show e (Finsupp.single i (1 : k)) = Pi.single i (1 : k) by simp [e]]
      simpa using
        (Finsupp.linearEquivFunOnFinite_symm_single k k (Fin r) i (1 : k))
    have hrow : (X.toPresentation.relationMap.app t).hom
        (GradedFree.generator (R := k) X.toPresentation.relations i (hr i)) =
          structureMapLinear (GradedFree.module (R := k) X.toPresentation.generators) (hr i)
            (X.relationVector i) := by
      exact GradedFree.fiberLift_generator (R := k) X.toPresentation.relations t
        (fun j => structureMapLinear (GradedFree.module (R := k) X.toPresentation.generators)
          j.property (X.relationVector j.val)) i (hr i)
    have hcoeff : X.coefficientMap (e (Finsupp.single i (1 : k))) =
        X.coefficients i := by
      ext j
      rw [show e (Finsupp.single i (1 : k)) = Pi.single i (1 : k) by simp [e]]
      change (Matrix.toLin' X.coefficients.transpose (Pi.single i (1 : k))) j =
        X.coefficients i j
      rw [Matrix.toLin'_apply', Matrix.mulVecLin_apply]
      simp only [Matrix.mulVec_eq_sum, Matrix.transpose_apply, Pi.single]
      rw [Finset.sum_eq_single i]
      · simp
      · intro x hx hxi
        simp [Function.update, hxi]
      · simp
    have hGrow : eG
        (structureMapLinear (GradedFree.module (R := k) X.toPresentation.generators) (hr i)
          (X.relationVector i)) = X.coefficients i := by
      ext j
      change (X.relationVector i).val j = X.coefficients i j
      exact X.relationVector_apply i j
    change eG ((X.toPresentation.relationMap.app t).hom
      (eR.symm (e (Finsupp.single i (1 : k))))) =
        X.coefficientMap (e (Finsupp.single i (1 : k)))
    rw [hinput, hrow, hGrow, hcoeff]
  apply LinearMap.ext
  intro x
  let x' : Fin r → k := by
    simpa only [MatrixPresentation.toPresentation_relations,
      MatrixPresentation.relations] using x
  have h := congrArg (fun f => f (e.symm x')) hcomp
  change eG ((X.toPresentation.relationMap.app t).hom
      (eR.symm (e (e.symm x')))) = X.coefficientMap (e (e.symm x')) at h
  rw [e.apply_symm_apply] at h
  dsimp [x'] at h
  simpa only [MatrixPresentation.toPresentation_relations,
    MatrixPresentation.relations, MatrixPresentation.toPresentation_generators] using h

end TDA.Persistence.MatrixPresentation.Internal
