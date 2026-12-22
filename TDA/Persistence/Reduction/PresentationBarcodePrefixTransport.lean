import TDA.Persistence.Reduction.PresentationBarcodePrefixKernel
import TDA.Persistence.MatrixPresentationEssentialCountRelationMap

set_option autoImplicit false

namespace TDA.Persistence.Reduction.PresentationBarcode

open TDA.Persistence.Morse.ReducerDiagram
open TDA.Persistence.Reduction
open CategoryTheory

variable {g r : ℕ}
variable {k : Type*} [Field k] [DecidableEq k]
variable {P : Type*} [Preorder P]

namespace Internal

noncomputable def generatorFiberTransport
    (X : MatrixPresentation k P g r) (hg : Fin g → ℚ) (hr : Fin r → ℚ)
    (hsupport : ∀ i j, X.coefficients i j ≠ 0 → hg j ≤ hr i) (a : ℝ) :
    (GradedFree.module (R := k) (realGeneratorFamily hg)).obj a ≃ₗ[k]
      (GradedFree.module (R := k)
        (realPresentation X hg hr hsupport).generators).obj a := by
  apply LinearEquiv.ofEq _ _
  ext z
  simp [GradedFree.fiber, realGeneratorFamily, MatrixPresentation.generators,
    realPresentation, MatrixPresentation.regradeLabels]

noncomputable def presentationGeneratorFiberTransport
    (Y : MatrixPresentation k ℝ g r) (a : ℝ) :
    (GradedFree.module (R := k) Y.generators).obj a ≃ₗ[k]
      (GradedFree.module (R := k) Y.toPresentation.generators).obj a := by
  apply LinearEquiv.ofEq _ _
  ext z
  simp [GradedFree.fiber, MatrixPresentation.toPresentation_generators]

noncomputable def presentationFiberTransport
    (X : MatrixPresentation k P g r) (hg : Fin g → ℚ) (hr : Fin r → ℚ)
    (hsupport : ∀ i j, X.coefficients i j ≠ 0 → hg j ≤ hr i) (a : ℝ) :
    (GradedFree.module (R := k) (realGeneratorFamily hg)).obj a ≃ₗ[k]
      (GradedFree.module (R := k)
        (realPresentation X hg hr hsupport).toPresentation.generators).obj a :=
  (generatorFiberTransport X hg hr hsupport a).trans
    (presentationGeneratorFiberTransport (realPresentation X hg hr hsupport) a)

theorem boundaryRange_eq_relationRange
    (X : MatrixPresentation k P g r) (hg : Fin g → ℚ) (hr : Fin r → ℚ)
    (hsupport : ∀ i j, X.coefficients i j ≠ 0 → hg j ≤ hr i) (a : ℝ) :
    Submodule.map (presentationFiberTransport X hg hr hsupport a).toLinearMap
        (LinearMap.range ((cycleFiberEquiv X hg hr hsupport a).toLinearMap.comp
          (boundaryAt X hg hr hsupport a))) =
      LinearMap.range
        ((realPresentation X hg hr hsupport).toPresentation.relationMap.app a).hom := by
  have hcomp :
      (presentationFiberTransport X hg hr hsupport a).toLinearMap.comp
          ((cycleFiberEquiv X hg hr hsupport a).toLinearMap.comp
            (boundaryAt X hg hr hsupport a)) =
        ((realPresentation X hg hr hsupport).toPresentation.relationMap.app a).hom := by
    have hbase := relationMapAt_eq X hg hr hsupport a
    ext z
    apply Subtype.ext
    have happ := LinearMap.congr_fun hbase z
    have hval :
        ((cycleFiberEquiv X hg hr hsupport a)
          (boundaryAt X hg hr hsupport a z)).val =
          (((realPresentation X hg hr hsupport).toPresentation.relationMap.app a).hom z).val := by
      have hraw := congrArg Subtype.val happ.symm
      change
        ((cycleFiberEquiv X hg hr hsupport a
            (boundaryAt X hg hr hsupport a z)).val =
          (((realPresentation X hg hr hsupport).toPresentation.relationMap.app a).hom z).val)
        at hraw
      exact hraw
    simp only [LinearMap.comp_apply]
    change ((presentationFiberTransport X hg hr hsupport a
        (cycleFiberEquiv X hg hr hsupport a (boundaryAt X hg hr hsupport a z))).val = _)
    rw [show (presentationFiberTransport X hg hr hsupport a
        (cycleFiberEquiv X hg hr hsupport a (boundaryAt X hg hr hsupport a z))).val =
          ((cycleFiberEquiv X hg hr hsupport a (boundaryAt X hg hr hsupport a z))).val by rfl]
    exact hval
  calc
    _ = LinearMap.range ((presentationFiberTransport X hg hr hsupport a).toLinearMap.comp
        ((cycleFiberEquiv X hg hr hsupport a).toLinearMap.comp
          (boundaryAt X hg hr hsupport a))) :=
      (LinearMap.range_comp _ _).symm
    _ = _ := by rw [hcomp]; rfl

end Internal

end TDA.Persistence.Reduction.PresentationBarcode
