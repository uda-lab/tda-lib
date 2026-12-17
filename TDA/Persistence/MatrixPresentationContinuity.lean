import TDA.Persistence.MatrixPresentationContinuityQuotient
import TDA.Persistence.MatrixPresentationReindex
import TDA.Persistence.RankSignedBarcodeOneDimensional

set_option autoImplicit false

universe u v

namespace TDA.Persistence

open scoped NNReal ENNReal

variable {k : Type u} [Field k] {P : Type v} [Preorder P] {g r : ℕ}

/-- Regrading a single matrix by labelwise radius `radius` gives an actual
interleaving and bounds the bottleneck distance of the resulting ordinary
barcode diagrams. -/
noncomputable def MatrixPresentation.regrade_continuity
    (X : MatrixPresentation k P g r) (h₁ h₂ : P →o ℝ) (radius : ℝ≥0)
    (hg : ∀ j, |h₁ (X.generatorGrade j) - h₂ (X.generatorGrade j)| ≤ (radius : ℝ))
    (hr : ∀ i, |h₁ (X.relationGrade i) - h₂ (X.relationGrade i)| ≤ (radius : ℝ)) :
    {_interleaving : RealInterleaving radius
        (X.regrade h₁ h₁.monotone).toPresentation.presented
        (X.regrade h₂ h₂.monotone).toPresentation.presented //
      bottleneck (X.regrade h₁ h₁.monotone).ordinaryBarcode
        (X.regrade h₂ h₂.monotone).ordinaryBarcode ≤ (radius : ℝ≥0∞)} := by
  refine ⟨X.regrade_interleaving h₁ h₂ radius hg hr, ?_⟩
  change bottleneck
    (finitelyPresentedOneDimensionalBarcodeDiagram
      (X.regrade h₁ h₁.monotone).toPresentation.presented
      (X.regrade h₁ h₁.monotone).finitelyPresented_fromReal)
    (finitelyPresentedOneDimensionalBarcodeDiagram
      (X.regrade h₂ h₂.monotone).toPresentation.presented
      (X.regrade h₂ h₂.monotone).finitelyPresented_fromReal) ≤ _
  rw [finitelyPresentedOneDimensionalBarcode_bottleneck_eq_distance
      (k := k)
      (X.regrade h₁ h₁.monotone).toPresentation.presented
      (X.regrade h₂ h₂.monotone).toPresentation.presented
      (X.regrade h₁ h₁.monotone).finitelyPresented_fromReal
      (X.regrade h₂ h₂.monotone).finitelyPresented_fromReal]
  exact (X.regrade_interleaving h₁ h₂ radius hg hr).distance_le

/-- Two positive affine lines whose heights differ by at most `radius` on
all matrix labels have interleaved regraded modules and slice barcodes at
bottleneck distance at most `radius`. -/
noncomputable def PositiveAffineLine.regrading_continuity
    (L K : PositiveAffineLine 2)
    (X : MatrixPresentation k (Fin 2 → ℝ) g r) (radius : ℝ≥0)
    (hg : ∀ j, |L.entrance (X.generatorGrade j) -
      K.entrance (X.generatorGrade j)| ≤ (radius : ℝ))
    (hr : ∀ i, |L.entrance (X.relationGrade i) -
      K.entrance (X.relationGrade i)| ≤ (radius : ℝ)) :
    {_interleaving : RealInterleaving radius
        (X.regrade L.entranceOrderHom L.entranceOrderHom.monotone).toPresentation.presented
        (X.regrade K.entranceOrderHom K.entranceOrderHom.monotone).toPresentation.presented //
      bottleneck
        (L.ordinarySliceBarcode X.toPresentation.presented X.finitelyPresented)
        (K.ordinarySliceBarcode X.toPresentation.presented X.finitelyPresented)
        ≤ (radius : ℝ≥0∞)} := by
  have h := X.regrade_continuity L.entranceOrderHom K.entranceOrderHom radius hg hr
  refine ⟨h.val, ?_⟩
  rw [L.ordinarySliceBarcode_eq_matrixRegradeBarcode,
    K.ordinarySliceBarcode_eq_matrixRegradeBarcode]
  exact h.property

end TDA.Persistence
