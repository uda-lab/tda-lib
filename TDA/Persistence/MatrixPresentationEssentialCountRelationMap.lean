import TDA.Persistence.MatrixPresentationEssentialCount
import Mathlib.Basic.Real.Basic

set_option autoImplicit false

universe u

namespace TDA.Persistence.MatrixPresentation.Internal

open CategoryTheory

variable {k : Type u} [Field k] {g r : ℕ}

@[simp] private theorem generators_carrier (X : MatrixPresentation k ℝ g r) :
    X.generators.Carrier = Fin g := rfl

@[simp] private theorem relations_carrier (X : MatrixPresentation k ℝ g r) :
    X.relations.Carrier = Fin r := rfl

@[simp] private theorem generators_grade (X : MatrixPresentation k ℝ g r) :
    X.generators.grade = X.generatorGrade := rfl

@[simp] private theorem relations_grade (X : MatrixPresentation k ℝ g r) :
    X.relations.grade = X.relationGrade := rfl

/-- When every grade in `W` is at most `t`, its graded free module fiber at `t` is linearly
equivalent to the full function space on its carrier. -/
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

/-- Identify a matrix presentation's generator fiber with its full coordinate space. -/
noncomputable def generatorFiberEquiv (X : MatrixPresentation k ℝ g r) (t : ℝ)
    (hg : ∀ j, X.generatorGrade j ≤ t) :
    (GradedFree.module (R := k) X.generators).obj t ≃ₗ[k] (Fin g → k) :=
  letI : Finite X.generators.Carrier := by
    rw [generators_carrier]
    infer_instance
  allFiberEquiv (k := k) X.generators t hg

/-- Identify a matrix presentation's relation fiber with its full coordinate space. -/
noncomputable def relationFiberEquiv (X : MatrixPresentation k ℝ g r) (t : ℝ)
    (hr : ∀ i, X.relationGrade i ≤ t) :
    (GradedFree.module (R := k) X.relations).obj t ≃ₗ[k] (Fin r → k) :=
  letI : Finite X.relations.Carrier := by
    rw [relations_carrier]
    infer_instance
  allFiberEquiv (k := k) X.relations t hr

/-- The inverse relation-fiber equivalence sends a coordinate basis vector to its generator. -/
theorem relationFiberEquiv_symm_single (X : MatrixPresentation k ℝ g r)
    (t : ℝ) (hr : ∀ i, X.relationGrade i ≤ t) (i : Fin r) :
    (relationFiberEquiv (k := k) X t hr).symm (Pi.single i (1 : k)) =
      GradedFree.generator (R := k) X.relations i (hr i) := by
  apply Subtype.ext
  simp only [relationFiberEquiv, allFiberEquiv, MatrixPresentation.relations]
  exact Finsupp.linearEquivFunOnFinite_symm_single k k (Fin r) i (1 : k)

/-- The relation map on the fiber at a real parameter. -/
noncomputable def relationMapAt (X : MatrixPresentation k ℝ g r) (t : ℝ) :
    (GradedFree.module (R := k) X.relations).obj t →ₗ[k]
      (GradedFree.module (R := k) X.generators).obj t :=
  (X.toPresentation.relationMap.app t).hom

/-- On a relation generator, the fiber relation map is its coefficient vector. -/
theorem relationMapAt_generator (X : MatrixPresentation k ℝ g r) (t : ℝ)
    (i : Fin r) (h : X.relationGrade i ≤ t) :
    relationMapAt (k := k) X t (GradedFree.generator (R := k) X.relations i h) =
      structureMapLinear (GradedFree.module (R := k) X.generators) h
        (X.relationVector i) := by
  simp only [MatrixPresentation.relations, GradedFree.generator_eq_structureMap]
  have hnat := X.toPresentation.relationMap.naturality (homOfLE h)
  have hnatBirth := congrArg
    (fun f => f.hom (GradedFree.birth (R := k) X.relations i)) hnat
  change relationMapAt (k := k) X t
      (structureMapLinear (GradedFree.module (R := k) X.relations) h
        (GradedFree.birth (R := k) X.relations i)) =
    structureMapLinear (GradedFree.module (R := k) X.generators) h
      ((X.toPresentation.relationMap.app (X.relationGrade i)).hom
        (GradedFree.birth (R := k) X.relations i)) at hnatBirth
  have hbirth :
      (X.toPresentation.relationMap.app (X.relationGrade i)).hom
        (GradedFree.birth (R := k) X.relations i) = X.relationVector i := by
    change (X.toPresentation.relationMap.app (X.relationGrade i))
      (GradedFree.birth (R := k) X.relations i) = X.relationVector i
    exact X.toPresentation_relation_at_birth i
  rw [hbirth] at hnatBirth
  exact hnatBirth

/-- Under the generator and relation grade bounds, the fiber relation map is conjugate by the
fiber equivalences to the coefficient map. -/
theorem relationMap_conjugate_at_gradeSup
    (X : MatrixPresentation k ℝ g r)
    (t : ℝ)
    (hg : ∀ j, X.generatorGrade j ≤ t)
    (hr : ∀ i, X.relationGrade i ≤ t) :
    (generatorFiberEquiv (k := k) X t hg).toLinearMap.comp
        ((relationMapAt (k := k) X t).comp
          (relationFiberEquiv (k := k) X t hr).symm.toLinearMap) =
      X.coefficientMap := by
  classical
  let e : (Fin r →₀ k) ≃ₗ[k] (Fin r → k) :=
    Finsupp.linearEquivFunOnFinite k k (Fin r)
  have hcomp :
      ((generatorFiberEquiv (k := k) X t hg).toLinearMap.comp
        ((relationMapAt (k := k) X t).comp
          (relationFiberEquiv (k := k) X t hr).symm.toLinearMap)).comp
          e.toLinearMap = X.coefficientMap.comp e.toLinearMap := by
    apply Finsupp.basisSingleOne.ext
    intro i
    have hinput :
        (relationFiberEquiv (k := k) X t hr).symm
            (e (Finsupp.single i (1 : k))) =
          GradedFree.generator (R := k) X.relations i (hr i) := by
      rw [show e (Finsupp.single i (1 : k)) = Pi.single i (1 : k) by simp [e]]
      exact relationFiberEquiv_symm_single X t hr i
    have hrow := relationMapAt_generator X t i (hr i)
    have hcoeff : X.coefficientMap (e (Finsupp.single i (1 : k))) =
        X.coefficients i := by
      ext j
      rw [show e (Finsupp.single i (1 : k)) = Pi.single i (1 : k) by simp [e]]
      change (Matrix.toLin' X.coefficients.transpose (Pi.single i (1 : k))) j =
        X.coefficients i j
      rw [Matrix.toLin'_apply', Matrix.mulVecLin_apply]
      simp only [Matrix.mulVec_eq_sum, Pi.single]
      rw [Finset.sum_eq_single i]
      · simp
      · intro x hx hxi
        simp [Function.update, hxi]
      · simp
    have hGrow : generatorFiberEquiv (k := k) X t hg
        (structureMapLinear (GradedFree.module (R := k) X.generators) (hr i)
          (X.relationVector i)) = X.coefficients i := by
      ext j
      unfold generatorFiberEquiv allFiberEquiv
      change (X.relationVector i).val j = X.coefficients i j
      exact X.relationVector_apply i j
    change generatorFiberEquiv (k := k) X t hg
        (relationMapAt (k := k) X t
          ((relationFiberEquiv (k := k) X t hr).symm
            (e (Finsupp.single i (1 : k)))) ) =
      X.coefficientMap (e (Finsupp.single i (1 : k)))
    rw [hinput, hrow, hGrow, hcoeff]
  apply LinearMap.ext
  intro x
  have h := congrArg (fun f => f (e.symm x)) hcomp
  simpa [LinearMap.comp_apply] using h

end TDA.Persistence.MatrixPresentation.Internal
