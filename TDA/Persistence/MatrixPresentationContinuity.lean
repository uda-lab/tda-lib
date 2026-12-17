import TDA.Persistence.MatrixPresentationContinuityQuotient
import TDA.Persistence.MatrixPresentationLabelRegrade
import TDA.Persistence.MatrixPresentationReindex
import TDA.Persistence.RankSignedBarcodeOneDimensional

set_option autoImplicit false

universe u v

namespace TDA.Persistence

open scoped NNReal ENNReal

variable {k : Type u} [Field k] {P : Type v} [Preorder P] {g r : ℕ}

/-- Two support-compatible assignments of real heights to the same matrix's
occurrence labels give an actual interleaving and bound the bottleneck distance
of the resulting ordinary barcode diagrams. -/
noncomputable def MatrixPresentation.regrade_continuity
    (X : MatrixPresentation k P g r)
    (generatorHeight₁ generatorHeight₂ : Fin g → ℝ)
    (relationHeight₁ relationHeight₂ : Fin r → ℝ)
    (hsupport₁ : ∀ i j, X.coefficients i j ≠ 0 →
      generatorHeight₁ j ≤ relationHeight₁ i)
    (hsupport₂ : ∀ i j, X.coefficients i j ≠ 0 →
      generatorHeight₂ j ≤ relationHeight₂ i)
    (radius : ℝ≥0)
    (hg : ∀ j, |generatorHeight₁ j - generatorHeight₂ j| ≤ (radius : ℝ))
    (hr : ∀ i, |relationHeight₁ i - relationHeight₂ i| ≤ (radius : ℝ)) :
    {_interleaving : RealInterleaving radius
        (X.regradeLabels generatorHeight₁ relationHeight₁ hsupport₁).toPresentation.presented
        (X.regradeLabels generatorHeight₂ relationHeight₂ hsupport₂).toPresentation.presented //
      bottleneck
        (X.regradeLabels generatorHeight₁ relationHeight₁ hsupport₁).ordinaryBarcode
        (X.regradeLabels generatorHeight₂ relationHeight₂ hsupport₂).ordinaryBarcode ≤
          (radius : ℝ≥0∞)} := by
  let Y := X.pairedLabelRegrade generatorHeight₁ generatorHeight₂
    relationHeight₁ relationHeight₂ hsupport₁ hsupport₂
  have hg' : ∀ j,
      |MatrixPresentation.firstRealProjection (Y.generatorGrade j) -
        MatrixPresentation.secondRealProjection (Y.generatorGrade j)| ≤ (radius : ℝ) := by
    change ∀ j, |generatorHeight₁ j - generatorHeight₂ j| ≤ (radius : ℝ)
    exact hg
  have hr' : ∀ i,
      |MatrixPresentation.firstRealProjection (Y.relationGrade i) -
        MatrixPresentation.secondRealProjection (Y.relationGrade i)| ≤ (radius : ℝ) := by
    change ∀ i, |relationHeight₁ i - relationHeight₂ i| ≤ (radius : ℝ)
    exact hr
  have hfirst := MatrixPresentation.pairedLabelRegrade_first X
    generatorHeight₁ generatorHeight₂ relationHeight₁ relationHeight₂ hsupport₁ hsupport₂
  have hsecond := MatrixPresentation.pairedLabelRegrade_second X
    generatorHeight₁ generatorHeight₂ relationHeight₁ relationHeight₂ hsupport₁ hsupport₂
  have hpair := Y.regrade_interleaving MatrixPresentation.firstRealProjection
    MatrixPresentation.secondRealProjection radius hg' hr'
  have hinterleaving : RealInterleaving radius
      (X.regradeLabels generatorHeight₁ relationHeight₁ hsupport₁).toPresentation.presented
      (X.regradeLabels generatorHeight₂ relationHeight₂ hsupport₂).toPresentation.presented := by
    simpa only [Y, hfirst, hsecond] using hpair
  refine ⟨hinterleaving, ?_⟩
  change bottleneck
    (finitelyPresentedOneDimensionalBarcodeDiagram
      (X.regradeLabels generatorHeight₁ relationHeight₁ hsupport₁).toPresentation.presented
      (X.regradeLabels generatorHeight₁ relationHeight₁ hsupport₁).finitelyPresented_fromReal)
    (finitelyPresentedOneDimensionalBarcodeDiagram
      (X.regradeLabels generatorHeight₂ relationHeight₂ hsupport₂).toPresentation.presented
      (X.regradeLabels generatorHeight₂ relationHeight₂ hsupport₂).finitelyPresented_fromReal) ≤ _
  rw [finitelyPresentedOneDimensionalBarcode_bottleneck_eq_distance
      (k := k)
      (X.regradeLabels generatorHeight₁ relationHeight₁ hsupport₁).toPresentation.presented
      (X.regradeLabels generatorHeight₂ relationHeight₂ hsupport₂).toPresentation.presented
      (X.regradeLabels generatorHeight₁ relationHeight₁ hsupport₁).finitelyPresented_fromReal
      (X.regradeLabels generatorHeight₂ relationHeight₂ hsupport₂).finitelyPresented_fromReal]
  exact hinterleaving.distance_le

/-- The monotone-map specialization of labelwise matrix continuity. -/
noncomputable def MatrixPresentation.monotone_regrade_continuity
    (X : MatrixPresentation k P g r) (h₁ h₂ : P →o ℝ) (radius : ℝ≥0)
    (hg : ∀ j, |h₁ (X.generatorGrade j) - h₂ (X.generatorGrade j)| ≤ (radius : ℝ))
    (hr : ∀ i, |h₁ (X.relationGrade i) - h₂ (X.relationGrade i)| ≤ (radius : ℝ)) :
    {_interleaving : RealInterleaving radius
        (X.regrade h₁ h₁.monotone).toPresentation.presented
        (X.regrade h₂ h₂.monotone).toPresentation.presented //
      bottleneck (X.regrade h₁ h₁.monotone).ordinaryBarcode
        (X.regrade h₂ h₂.monotone).ordinaryBarcode ≤ (radius : ℝ≥0∞)} := by
  have h := X.regrade_continuity
    (fun j => h₁ (X.generatorGrade j))
    (fun j => h₂ (X.generatorGrade j))
    (fun i => h₁ (X.relationGrade i))
    (fun i => h₂ (X.relationGrade i))
    (fun i j hij => h₁.monotone (X.support i j hij))
    (fun i j hij => h₂.monotone (X.support i j hij))
    radius (by simpa using hg) (by simpa using hr)
  have h₁eq := MatrixPresentation.regradeLabels_eq_regrade X h₁
  have h₂eq := MatrixPresentation.regradeLabels_eq_regrade X h₂
  refine ⟨?_, ?_⟩
  · simpa only [h₁eq, h₂eq] using h.val
  · simpa only [h₁eq, h₂eq] using h.property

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
  have h := X.regrade_continuity
    (fun j => L.entranceOrderHom (X.generatorGrade j))
    (fun j => K.entranceOrderHom (X.generatorGrade j))
    (fun i => L.entranceOrderHom (X.relationGrade i))
    (fun i => K.entranceOrderHom (X.relationGrade i))
    (fun i j hij => L.entranceOrderHom.monotone (X.support i j hij))
    (fun i j hij => K.entranceOrderHom.monotone (X.support i j hij))
    radius (by simpa [PositiveAffineLine.entranceOrderHom] using hg)
    (by simpa [PositiveAffineLine.entranceOrderHom] using hr)
  have hL := MatrixPresentation.regradeLabels_eq_regrade X L.entranceOrderHom
  have hK := MatrixPresentation.regradeLabels_eq_regrade X K.entranceOrderHom
  refine ⟨?_, ?_⟩
  · simpa only [hL, hK] using h.val
  rw [L.ordinarySliceBarcode_eq_matrixRegradeBarcode,
    K.ordinarySliceBarcode_eq_matrixRegradeBarcode]
  simpa only [hL, hK] using h.property

end TDA.Persistence
