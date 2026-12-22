import TDA.Persistence.Reduction.PresentationBarcodePrefixQuotient

set_option autoImplicit false

namespace TDA.Persistence.Reduction.PresentationBarcode

open TDA.Persistence.Morse.ReducerDiagram
open TDA.Persistence.Reduction
open CategoryTheory
open TDA.Persistence.Reduction.PresentationBarcode.Internal

variable {m : ℕ} {k : Type*} [Field k] [DecidableEq k]

private def extendOriginalCycle (degree : Fin m → ℕ)
    (D : Matrix (Fin m) (Fin m) k) {p s t : ℕ} (hst : s ≤ t)
    (x : originalCycleSpace degree D p s) : originalCycleSpace degree D p t :=
  ⟨x.1, ⟨fun i hi => x.2.1 i (hst.trans hi), x.2.2.1, x.2.2.2⟩⟩

/-- The reducer transition sends an original cycle representative to the same chain
in the larger prefix. -/
theorem originalHomologyMap_mk_sameCycle (degree : Fin m → ℕ)
    (D R V W : Matrix (Fin m) (Fin m) k)
    (hD2 : D * D = 0) (hR : R = D * V)
    (hcert : TraceChangeCertificate degree V W)
    (hRdegree : LowersDegree degree R)
    (hpiv : DistinctPivots R) (p s t : ℕ) (hst : s ≤ t)
    (x : originalCycleSpace degree D p s) :
    originalHomologyMap degree D R V W hD2 hR hcert hRdegree hpiv p s t
      (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (extendOriginalCycle degree D hst x) := by
  apply (originalHomologyEquivAlive degree D R V W hD2 hR hcert hRdegree hpiv p t).injective
  rw [originalHomologyMap_mk degree D R V W hD2 hR hcert hRdegree hpiv p s t hst x]
  have hmk : originalHomologyEquivAlive degree D R V W hD2 hR hcert hRdegree hpiv p t
      (Submodule.Quotient.mk (extendOriginalCycle degree D hst x)) =
      originalLiveMap degree D R V W hD2 hR hcert hRdegree hpiv p t
        (extendOriginalCycle degree D hst x) :=
    LinearMap.quotKerEquivOfSurjective_apply_mk _ _ _
  rw [hmk]
  apply Subtype.ext
  rfl

variable {g r : ℕ} {k : Type*} [Field k] [DecidableEq k]
variable {P : Type*} [Preorder P]

/-- The prefix homology equivalences carry every transition map to the
structure map of the regraded presentation. -/
theorem prefixFiberEquiv_naturality
    (X : MatrixPresentation k P g r) (hg : Fin g → ℚ) (hr : Fin r → ℚ)
    (hsupport : ∀ i j, X.coefficients i j ≠ 0 → hg j ≤ hr i)
    {a b : ℝ} (hab : a ≤ b)
    (R V W : Matrix (Fin (g + r)) (Fin (g + r)) k)
    (hD2 : blockDifferential X.coefficients hg hr *
        blockDifferential X.coefficients hg hr = 0)
    (hR : R = blockDifferential X.coefficients hg hr * V)
    (hcert : TraceChangeCertificate (eventDegree hg hr) V W)
    (hRdegree : LowersDegree (eventDegree hg hr) R)
    (hpiv : DistinctPivots R) :
    (prefixFiberEquiv X hg hr hsupport b R V W hD2 hR hcert hRdegree hpiv).toLinearMap.comp
        (originalHomologyMap (eventDegree hg hr) (blockDifferential X.coefficients hg hr)
          R V W hD2 hR hcert hRdegree hpiv 0 (eventStage hg hr a) (eventStage hg hr b)) =
      (structureMapLinear (realPresentation X hg hr hsupport).toPresentation.presented hab).comp
        (prefixFiberEquiv X hg hr hsupport a R V W hD2 hR hcert hRdegree hpiv).toLinearMap := by
  let Y := realPresentation X hg hr hsupport
  let xStage := eventStage_mono hg hr hab
  ext x
  change prefixFiberEquiv X hg hr hsupport b R V W hD2 hR hcert hRdegree hpiv
      (originalHomologyMap (eventDegree hg hr) (blockDifferential X.coefficients hg hr)
        R V W hD2 hR hcert hRdegree hpiv 0 (eventStage hg hr a) (eventStage hg hr b)
        (Submodule.Quotient.mk x)) =
    structureMapLinear Y.toPresentation.presented hab
      (prefixFiberEquiv X hg hr hsupport a R V W hD2 hR hcert hRdegree hpiv
        (Submodule.Quotient.mk x))
  let xt := extendOriginalCycle (eventDegree hg hr)
    (blockDifferential X.coefficients hg hr) xStage x
  rw [originalHomologyMap_mk_sameCycle (eventDegree hg hr)
    (blockDifferential X.coefficients hg hr) R V W hD2 hR hcert hRdegree hpiv
    0 (eventStage hg hr a) (eventStage hg hr b) xStage x,
    prefixFiberEquiv_mk X hg hr hsupport b R V W hD2 hR hcert hRdegree hpiv xt,
    prefixFiberEquiv_mk X hg hr hsupport a R V W hD2 hR hcert hRdegree hpiv x]
  have hcoord :
      structureMapLinear (GradedFree.module (R := k) Y.toPresentation.generators) hab
        (presentationFiberTransport X hg hr hsupport a
          (cycleFiberEquiv X hg hr hsupport a x)) =
      presentationFiberTransport X hg hr hsupport b
        (cycleFiberEquiv X hg hr hsupport b xt) := by
    apply Subtype.ext
    rfl
  have hnat := (Y.toPresentation.cover.naturality (homOfLE hab)).symm
  have h := congrArg
    (fun f => f.hom (presentationFiberTransport X hg hr hsupport a
      (cycleFiberEquiv X hg hr hsupport a x))) hnat
  have hcover :
      structureMapLinear Y.toPresentation.presented hab
          ((Y.toPresentation.cover.app a).hom
            (presentationFiberTransport X hg hr hsupport a
              (cycleFiberEquiv X hg hr hsupport a x))) =
        (Y.toPresentation.cover.app b).hom
          (structureMapLinear (GradedFree.module (R := k) Y.toPresentation.generators) hab
            (presentationFiberTransport X hg hr hsupport a
              (cycleFiberEquiv X hg hr hsupport a x))) := by
    simpa only [structureMapLinear, structureMap, ModuleCat.hom_comp,
      LinearMap.comp_apply] using h
  rw [hcoord] at hcover
  exact hcover.symm

end TDA.Persistence.Reduction.PresentationBarcode
