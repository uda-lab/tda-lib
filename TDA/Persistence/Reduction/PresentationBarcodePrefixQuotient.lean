import TDA.Persistence.Reduction.PresentationBarcodePrefixTransport
import TDA.Persistence.FinitePresentationComparison

set_option autoImplicit false

namespace TDA.Persistence.Reduction.PresentationBarcode

open TDA.Persistence.Morse.ReducerDiagram
open TDA.Persistence.Reduction
open CategoryTheory

variable {g r : ℕ}
variable {k : Type*} [Field k] [DecidableEq k]
variable {P : Type*} [Preorder P]

namespace Internal

/-- Given the support hypothesis, a square-zero block differential, `R = D * V`, a trace-change
certificate, degree lowering and distinct pivots, identify original degree-zero homology at the
event prefix with the regraded presentation fiber at `a`. -/
noncomputable def prefixFiberEquiv
    (X : MatrixPresentation k P g r) (hg : Fin g → ℚ) (hr : Fin r → ℚ)
    (hsupport : ∀ i j, X.coefficients i j ≠ 0 → hg j ≤ hr i) (a : ℝ)
    (R V W : Matrix (Fin (g + r)) (Fin (g + r)) k)
    (hD2 : blockDifferential X.coefficients hg hr *
        blockDifferential X.coefficients hg hr = 0)
    (hR : R = blockDifferential X.coefficients hg hr * V)
    (hcert : TraceChangeCertificate (eventDegree hg hr) V W)
    (hRdegree : LowersDegree (eventDegree hg hr) R)
    (hpiv : DistinctPivots R) :
    originalHomology (eventDegree hg hr) (blockDifferential X.coefficients hg hr)
      R V W hD2 hR hcert hRdegree hpiv 0 (eventStage hg hr a) ≃ₗ[k]
        (realPresentation X hg hr hsupport).toPresentation.presented.obj a := by
  let E := (realPresentation X hg hr hsupport).toPresentation.fiberIsoRangeQuotient a
  let q1 := Submodule.Quotient.equiv _ _ (cycleFiberEquiv X hg hr hsupport a)
    (mapKernel_eq_relationRange X hg hr hsupport a R V W hD2 hR hcert hRdegree hpiv)
  let eG := presentationFiberTransport X hg hr hsupport a
  let q2 :
      (((GradedFree.module (R := k) (realGeneratorFamily hg)).obj a) ⧸
        LinearMap.range ((cycleFiberEquiv X hg hr hsupport a).toLinearMap.comp
          (boundaryAt X hg hr hsupport a))) ≃ₗ[k]
      (((GradedFree.module (R := k)
          (realPresentation X hg hr hsupport).toPresentation.generators).obj a) ⧸
        LinearMap.range
          ((realPresentation X hg hr hsupport).toPresentation.relationMap.app a).hom) :=
    Submodule.Quotient.equiv _ _
    eG (boundaryRange_eq_relationRange X hg hr hsupport a)
  exact (q1.trans q2).trans E.symm.toLinearEquiv

/-- Under the support and reduction hypotheses of `prefixFiberEquiv`, a cycle class maps to the
cover image of its transported chain. -/
theorem prefixFiberEquiv_mk
    (X : MatrixPresentation k P g r) (hg : Fin g → ℚ) (hr : Fin r → ℚ)
    (hsupport : ∀ i j, X.coefficients i j ≠ 0 → hg j ≤ hr i) (a : ℝ)
    (R V W : Matrix (Fin (g + r)) (Fin (g + r)) k)
    (hD2 : blockDifferential X.coefficients hg hr *
        blockDifferential X.coefficients hg hr = 0)
    (hR : R = blockDifferential X.coefficients hg hr * V)
    (hcert : TraceChangeCertificate (eventDegree hg hr) V W)
    (hRdegree : LowersDegree (eventDegree hg hr) R)
    (hpiv : DistinctPivots R)
    (x : originalCycleSpace (eventDegree hg hr) (blockDifferential X.coefficients hg hr)
      0 (eventStage hg hr a)) :
    prefixFiberEquiv X hg hr hsupport a R V W hD2 hR hcert hRdegree hpiv
      (Submodule.Quotient.mk x) =
    ((realPresentation X hg hr hsupport).toPresentation.cover.app a).hom
      ((presentationFiberTransport X hg hr hsupport a)
        ((cycleFiberEquiv X hg hr hsupport a) x)) := by
  let Y := realPresentation X hg hr hsupport
  let E := Y.toPresentation.fiberIsoRangeQuotient a
  let q1 := Submodule.Quotient.equiv _ _ (cycleFiberEquiv X hg hr hsupport a)
    (mapKernel_eq_relationRange X hg hr hsupport a R V W hD2 hR hcert hRdegree hpiv)
  let eG := presentationFiberTransport X hg hr hsupport a
  let q2 :
      (((GradedFree.module (R := k) (realGeneratorFamily hg)).obj a) ⧸
        LinearMap.range ((cycleFiberEquiv X hg hr hsupport a).toLinearMap.comp
          (boundaryAt X hg hr hsupport a))) ≃ₗ[k]
      (((GradedFree.module (R := k) Y.toPresentation.generators).obj a) ⧸
        LinearMap.range ((Y.toPresentation.relationMap.app a).hom)) :=
    Submodule.Quotient.equiv _ _
    eG (boundaryRange_eq_relationRange X hg hr hsupport a)
  have hq1 : q1 (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk ((cycleFiberEquiv X hg hr hsupport a) x) := by
    simp [q1, Submodule.Quotient.equiv_apply]
  have hq2 : q2 (Submodule.Quotient.mk ((cycleFiberEquiv X hg hr hsupport a) x)) =
      Submodule.Quotient.mk (eG ((cycleFiberEquiv X hg hr hsupport a) x)) := by
    simp only [q2, Submodule.Quotient.equiv_apply, Submodule.mapQ_apply]
    rfl
  have hcover : E.toLinearEquiv ((Y.toPresentation.cover.app a).hom
      (eG ((cycleFiberEquiv X hg hr hsupport a) x))) =
      Submodule.Quotient.mk (eG ((cycleFiberEquiv X hg hr hsupport a) x)) := by
    have h := congrArg (fun f => f.hom (eG ((cycleFiberEquiv X hg hr hsupport a) x)))
      (Y.toPresentation.cover_fiberIsoRangeQuotient a)
    change E.toLinearEquiv ((Y.toPresentation.cover.app a).hom
        (eG ((cycleFiberEquiv X hg hr hsupport a) x))) =
      Submodule.Quotient.mk (eG ((cycleFiberEquiv X hg hr hsupport a) x)) at h
    exact h
  apply E.toLinearEquiv.injective
  change E.toLinearEquiv
      (E.symm.toLinearEquiv (q2 (q1 (Submodule.Quotient.mk x)))) =
    E.toLinearEquiv ((Y.toPresentation.cover.app a).hom
      (eG ((cycleFiberEquiv X hg hr hsupport a) x)))
  rw [← Iso.toLinearEquiv_symm, LinearEquiv.apply_symm_apply, hq1, hq2, hcover]

end Internal

end TDA.Persistence.Reduction.PresentationBarcode
