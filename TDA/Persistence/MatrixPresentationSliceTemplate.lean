import TDA.Persistence.AffineLineSlopeInterceptEntrance
import TDA.Persistence.AffineSwitchPushOrder
import TDA.Persistence.MatrixPresentationEndpointSupport
import TDA.Persistence.MatrixPresentationLabelRegrade
import TDA.Persistence.MatrixPresentationReindex
import TDA.Persistence.MatrixPresentationSliceCellOrder
import TDA.Persistence.MatrixPresentationSliceTemplateBase
import TDA.Persistence.MatrixPresentationSliceTemplateConstruction
import TDA.Persistence.MatrixPresentationSliceTransport

set_option autoImplicit false

universe u

namespace TDA.Persistence.MatrixPresentation

open CategoryTheory

variable {k : Type u} [Field k] {g r : ℕ}

private noncomputable def lineMatrixRegrade
    (X : MatrixPresentation k (Fin 2 → ℝ) g r) (L : PositiveAffineLine 2) :
    MatrixPresentation k ℝ g r :=
  X.regradeLabels (fun j => L.entrance (X.generatorGrade j))
    (fun i => L.entrance (X.relationGrade i))
    (fun i j hij => L.entrance_monotone (X.support i j hij))

private theorem lineMatrixRegrade_eq_regrade
    (X : MatrixPresentation k (Fin 2 → ℝ) g r) (L : PositiveAffineLine 2) :
    lineMatrixRegrade X L =
      X.regrade L.entranceOrderHom L.entranceOrderHom.monotone := by
  simpa [lineMatrixRegrade, PositiveAffineLine.entranceOrderHom] using
    MatrixPresentation.regradeLabels_eq_regrade X L.entranceOrderHom

private theorem lineMatrixRegrade_regrade_eq
    (X : MatrixPresentation k (Fin 2 → ℝ) g r)
    (L K : PositiveAffineLine 2) (φ : ℝ ≃o ℝ)
    (hg : ∀ j, φ (L.entrance (X.generatorGrade j)) =
      K.entrance (X.generatorGrade j))
    (hr : ∀ i, φ (L.entrance (X.relationGrade i)) =
      K.entrance (X.relationGrade i)) :
    (lineMatrixRegrade X L).regrade φ.toOrderEmbedding.toOrderHom φ.monotone =
      lineMatrixRegrade X K := by
  cases X
  simp [lineMatrixRegrade, MatrixPresentation.regradeLabels,
    MatrixPresentation.regrade]
  constructor
  · funext j
    exact hg j
  · funext i
    exact hr i

/-- One label-pair token template describes the actual ordinary slice barcode
throughout the affine-switch cell containing the sample point. -/
theorem exists_sliceBarcodeTemplate_on_cell
    (X : MatrixPresentation k (Fin 2 → ℝ) g r)
    (p : ℝ × ℝ) (hp : 0 < p.1) :
    ∃ T : SliceBarcodeTemplate g r,
      ∀ q : ℝ × ℝ, (hq : 0 < q.1) →
        AffineSwitch.SameCell X.affineGradeSet p q →
        let L := (PositiveAffineLine.slopeIntercept q.1 q.2 hq).val
        (∀ e ∈ T.finiteTokens,
          L.entrance (X.generatorGrade e.1) <
            L.entrance (X.relationGrade e.2)) ∧
        L.ordinarySliceBarcode X.toPresentation.presented X.finitelyPresented =
          T.toDiagram X L := by
  let Lp := (PositiveAffineLine.slopeIntercept p.1 p.2 hp).val
  let Xp := lineMatrixRegrade X Lp
  let T := Internal.sliceTemplateOfOrdinaryBarcode Xp
  refine ⟨T, ?_⟩
  intro q hq hcell
  let Lq := (PositiveAffineLine.slopeIntercept q.1 q.2 hq).val
  change (∀ e ∈ T.finiteTokens,
      Lq.entrance (X.generatorGrade e.1) <
        Lq.entrance (X.relationGrade e.2)) ∧
    Lq.ordinarySliceBarcode X.toPresentation.presented X.finitelyPresented =
      T.toDiagram X Lq
  obtain ⟨φ, hφg, hφr⟩ :=
    Internal.exists_orderIso_affine_grade_heights X p q hp hq hcell
  have hDp : Xp.ordinaryBarcode.IsPositive :=
    finitelyPresentedOneDimensionalBarcodeDiagram_isPositive
      Xp.toPresentation.presented Xp.finitelyPresented_fromReal
  have hφg' : ∀ j,
      φ (Lp.entrance (X.generatorGrade j)) =
        Lq.entrance (X.generatorGrade j) := by
    simpa [Lp, Lq] using hφg
  have hφr' : ∀ i,
      φ (Lp.entrance (X.relationGrade i)) =
        Lq.entrance (X.relationGrade i) := by
    simpa [Lp, Lq] using hφr
  have hgen : ∀ j,
      Lq.entrance (X.generatorGrade j) = φ (Xp.generatorGrade j) := by
    intro j
    simpa [Xp, lineMatrixRegrade, MatrixPresentation.regradeLabels] using
      (hφg' j).symm
  have hrel : ∀ i,
      Lq.entrance (X.relationGrade i) = φ (Xp.relationGrade i) := by
    intro i
    simpa [Xp, lineMatrixRegrade, MatrixPresentation.regradeLabels] using
      (hφr' i).symm
  have hstrict : ∀ e ∈ T.finiteTokens,
      Lq.entrance (X.generatorGrade e.1) <
        Lq.entrance (X.relationGrade e.2) := by
    intro e he
    have hsource := Internal.sliceTemplateOfOrdinaryBarcode_finite_positive
      Xp hDp e he
    calc
      Lq.entrance (X.generatorGrade e.1) = φ (Xp.generatorGrade e.1) := hgen e.1
      _ < φ (Xp.relationGrade e.2) := φ.strictMono hsource
      _ = Lq.entrance (X.relationGrade e.2) := (hrel e.2).symm
  have hEq :
      Xp.regrade φ.toOrderEmbedding.toOrderHom φ.monotone = lineMatrixRegrade X Lq :=
    lineMatrixRegrade_regrade_eq X Lp Lq φ hφg' hφr'
  have hgc : GaloisConnection (φ : ℝ → ℝ) (φ.symm : ℝ → ℝ) :=
    fun a b => (φ.le_symm_apply).symm
  have ePres :
      (lineMatrixRegrade X Lq).toPresentation.presented ≅
        reindex φ.symm.toOrderEmbedding.toOrderHom Xp.toPresentation.presented := by
    exact (eqToIso (congrArg
      (fun Z : MatrixPresentation k ℝ g r => Z.toPresentation.presented) hEq)).symm ≪≫
        Xp.presented_regrade_iso φ.toOrderEmbedding.toOrderHom
          φ.symm.toOrderEmbedding.toOrderHom hgc
  have eSource : Xp.toPresentation.presented ≅
      RealBarcode.realize (k := k) Xp.ordinaryBarcode :=
    Xp.ordinaryBarcode_realizationIso
  have eTarget : (lineMatrixRegrade X Lq).toPresentation.presented ≅
      RealBarcode.realize (k := k) (lineMatrixRegrade X Lq).ordinaryBarcode :=
    (lineMatrixRegrade X Lq).ordinaryBarcode_realizationIso
  have eReal : reindex φ.symm.toOrderEmbedding.toOrderHom
      (RealBarcode.realize (k := k) Xp.ordinaryBarcode) ≅
        RealBarcode.realize (k := k) (lineMatrixRegrade X Lq).ordinaryBarcode :=
    Functor.isoWhiskerLeft φ.symm.toOrderEmbedding.toOrderHom.toFunctor eSource.symm ≪≫
      ePres.symm ≪≫ eTarget
  have hDq : (lineMatrixRegrade X Lq).ordinaryBarcode =
      Xp.ordinaryBarcode.map φ.toOrderEmbedding :=
    Internal.diagram_eq_map_of_realize_reindex_orderIso φ Xp.ordinaryBarcode
      (lineMatrixRegrade X Lq).ordinaryBarcode hDp
      (finitelyPresentedOneDimensionalBarcodeDiagram_isPositive
        (lineMatrixRegrade X Lq).toPresentation.presented
        (lineMatrixRegrade X Lq).finitelyPresented_fromReal) eReal
  have hTemplatePoints := Internal.sliceTemplateOfOrdinaryBarcode_points
    Xp φ X Lq hgen hrel hstrict
  have hTemplate : T.toDiagram X Lq =
      (lineMatrixRegrade X Lq).ordinaryBarcode := by
    apply Diagram.ext
    calc
      (T.toDiagram X Lq).points =
          (Xp.ordinaryBarcode.map φ.toOrderEmbedding).points := hTemplatePoints
      _ = (lineMatrixRegrade X Lq).ordinaryBarcode.points :=
        congrArg Diagram.points hDq.symm
  have hSlice :
      Lq.ordinarySliceBarcode X.toPresentation.presented X.finitelyPresented =
        (lineMatrixRegrade X Lq).ordinaryBarcode := by
    calc
      _ = (X.regrade Lq.entranceOrderHom
          Lq.entranceOrderHom.monotone).ordinaryBarcode :=
        Lq.ordinarySliceBarcode_eq_matrixRegradeBarcode X
      _ = (lineMatrixRegrade X Lq).ordinaryBarcode := by
        exact congrArg MatrixPresentation.ordinaryBarcode
          (lineMatrixRegrade_eq_regrade X Lq).symm
  exact ⟨hstrict, hSlice.trans hTemplate.symm⟩

end TDA.Persistence.MatrixPresentation
