import TDA.Persistence.MatrixPresentationReindex
import TDA.Persistence.MatrixPresentationSliceTemplate
import TDA.Persistence.CompactSliceCandidateSemantics
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

set_option autoImplicit false

namespace TDA.Persistence.SliceRegradingClientExamples

open TDA.Persistence

private def clientTiedPresentation : MatrixPresentation (ZMod 2) (Fin 2 → ℝ) 2 1 where
  generatorGrade := fun _ => fun _ => 0
  relationGrade := fun _ => fun _ => 1
  coefficients := fun _ j => if j = 0 then 1 else 0
  support := by
    intro i j h
    fin_cases j
    · intro a
      norm_num
    · simp at h

private noncomputable def clientLine (p : ℝ × ℝ) (hp : 0 < p.1) : PositiveAffineLine 2 :=
  (PositiveAffineLine.slopeIntercept p.1 p.2 hp).val

private def clientLeftPresentation : MatrixPresentation (ZMod 2) (Fin 2 → ℝ) 1 1 where
  generatorGrade := fun _ => fun _ => 0
  relationGrade := fun _ => fun _ => 1
  coefficients := fun _ _ => 1
  support := by
    intro i j hij a
    norm_num

private def clientRightPresentation : MatrixPresentation (ZMod 2) (Fin 2 → ℝ) 1 1 where
  generatorGrade := fun _ => fun _ => 0
  relationGrade := fun _ => fun _ => 2
  coefficients := fun _ _ => 1
  support := by
    intro i j hij a
    norm_num

private abbrev ClientFiniteLabel := Fin 1 × Fin 1

private def clientFiniteLabel {T : MatrixPresentation.SliceBarcodeTemplate 1 1}
    (i : T.finiteTokens) : ClientFiniteLabel := i.1

private theorem clientFiniteLabel_eq_zero
    {T : MatrixPresentation.SliceBarcodeTemplate 1 1} (i : T.finiteTokens) :
    clientFiniteLabel i = ((0 : Fin 1), (0 : Fin 1)) := by
  rcases clientFiniteLabel i with ⟨j, k⟩
  fin_cases j
  fin_cases k
  rfl

/-- One client matrix presentation has a tied pair of generator entrance heights
and one fixed label template for its actual barcode on a sign cell. -/
private theorem tied_client_regrades_and_uses_same_template
    (p q : ℝ × ℝ) (hp : 0 < p.1) (hq : 0 < q.1)
    (hcell : AffineSwitch.SameCell clientTiedPresentation.affineGradeSet p q) :
    let Lp := clientLine p hp
    let Lq := clientLine q hq
    Lp.ordinarySliceBarcode clientTiedPresentation.toPresentation.presented
        clientTiedPresentation.finitelyPresented =
      (clientTiedPresentation.regrade Lp.entranceOrderHom Lp.entranceOrderHom.monotone).ordinaryBarcode ∧
      ∃ T : MatrixPresentation.SliceBarcodeTemplate 2 1,
        Lp.ordinarySliceBarcode clientTiedPresentation.toPresentation.presented
            clientTiedPresentation.finitelyPresented = T.toDiagram clientTiedPresentation Lp ∧
        Lq.ordinarySliceBarcode clientTiedPresentation.toPresentation.presented
            clientTiedPresentation.finitelyPresented = T.toDiagram clientTiedPresentation Lq ∧
        Lp.entrance (clientTiedPresentation.generatorGrade 0) =
          Lp.entrance (clientTiedPresentation.generatorGrade 1) := by
  let Lp := clientLine p hp
  let Lq := clientLine q hq
  constructor
  · exact Lp.ordinarySliceBarcode_eq_matrixRegradeBarcode clientTiedPresentation
  · obtain ⟨T, hT⟩ :=
      MatrixPresentation.exists_sliceBarcodeTemplate_on_cell clientTiedPresentation p hp
    refine ⟨T, ?_⟩
    constructor
    · exact (hT p hp (AffineSwitch.SameCell.refl _ _)).2
    · constructor
      · exact (hT q hq hcell).2
      · rfl

/-- The returned templates describe both actual barcodes, and the same matching
preserves the client-owned finite-label values at both parameters. -/
private theorem active_client_matching_and_cost_at_two_lines
    (p q : ℝ × ℝ) (hp : 0 < p.1) (hq : 0 < q.1)
    (hcell : AffineSwitch.SameCell
      (clientLeftPresentation.affineGradeSet ∪ clientRightPresentation.affineGradeSet) p q) :
    ∃ TX : MatrixPresentation.SliceBarcodeTemplate 1 1,
    ∃ TY : MatrixPresentation.SliceBarcodeTemplate 1 1,
    ∃ M : OccurrenceMatching TX.finiteTokens TY.finiteTokens TX.essentialLabels TY.essentialLabels,
      (∀ q (hq : 0 < q.1)
        (_hqcell : AffineSwitch.SameCell
          (clientLeftPresentation.affineGradeSet ∪ clientRightPresentation.affineGradeSet) p q),
        let Lq := clientLine q hq
        Lq.ordinarySliceBarcode clientLeftPresentation.toPresentation.presented
            clientLeftPresentation.finitelyPresented =
          TX.toDiagram clientLeftPresentation Lq ∧
        Lq.ordinarySliceBarcode clientRightPresentation.toPresentation.presented
            clientRightPresentation.finitelyPresented =
          TY.toDiagram clientRightPresentation Lq) ∧
      (∀ i : TX.finiteTokens, ∀ j : TY.finiteTokens,
        M.finite i = some j → clientFiniteLabel i = clientFiniteLabel j) ∧
      (let Lp := clientLine p hp;
        M.cost
            (fun i : TX.finiteTokens =>
              (Lp.entrance (clientLeftPresentation.generatorGrade i.1.1),
                Lp.entrance (clientLeftPresentation.relationGrade i.1.2)))
            (fun j : TY.finiteTokens =>
              (Lp.entrance (clientRightPresentation.generatorGrade j.1.1),
                Lp.entrance (clientRightPresentation.relationGrade j.1.2)))
            (fun i : TX.essentialLabels =>
              Lp.entrance (clientLeftPresentation.generatorGrade i.1))
            (fun j : TY.essentialLabels =>
              Lp.entrance (clientRightPresentation.generatorGrade j.1)) =
          bottleneck
            (Lp.ordinarySliceBarcode clientLeftPresentation.toPresentation.presented
              clientLeftPresentation.finitelyPresented)
            (Lp.ordinarySliceBarcode clientRightPresentation.toPresentation.presented
              clientRightPresentation.finitelyPresented)) ∧
      (let Lq := clientLine q hq;
        M.cost
            (fun i : TX.finiteTokens =>
              (Lq.entrance (clientLeftPresentation.generatorGrade i.1.1),
                Lq.entrance (clientLeftPresentation.relationGrade i.1.2)))
            (fun j : TY.finiteTokens =>
              (Lq.entrance (clientRightPresentation.generatorGrade j.1.1),
                Lq.entrance (clientRightPresentation.relationGrade j.1.2)))
            (fun i : TX.essentialLabels =>
              Lq.entrance (clientLeftPresentation.generatorGrade i.1))
            (fun j : TY.essentialLabels =>
              Lq.entrance (clientRightPresentation.generatorGrade j.1)) =
          bottleneck
            (Lq.ordinarySliceBarcode clientLeftPresentation.toPresentation.presented
              clientLeftPresentation.finitelyPresented)
            (Lq.ordinarySliceBarcode clientRightPresentation.toPresentation.presented
              clientRightPresentation.finitelyPresented)) ∧
      ((clientLine p hp).weightedSliceBottleneck
          clientLeftPresentation.toPresentation.presented
          clientRightPresentation.toPresentation.presented
          clientLeftPresentation.finitelyPresented clientRightPresentation.finitelyPresented = 0 ∧
        (clientLine q hq).weightedSliceBottleneck
          clientLeftPresentation.toPresentation.presented
          clientRightPresentation.toPresentation.presented
          clientLeftPresentation.finitelyPresented clientRightPresentation.finitelyPresented = 0 ∨
       ∃ u v : {z : ℝ × ℝ // z ∈
          (clientLeftPresentation.affineGradeSet ∪ clientRightPresentation.affineGradeSet)},
        ∃ δ : ℝ, (δ = 1 ∨ δ = 2) ∧
          (clientLine p hp).weightedSliceBottleneck
            clientLeftPresentation.toPresentation.presented
            clientRightPresentation.toPresentation.presented
            clientLeftPresentation.finitelyPresented clientRightPresentation.finitelyPresented =
              ENNReal.ofReal (AffineSwitch.cost u v p δ) ∧
          (clientLine q hq).weightedSliceBottleneck
            clientLeftPresentation.toPresentation.presented
            clientRightPresentation.toPresentation.presented
            clientLeftPresentation.finitelyPresented clientRightPresentation.finitelyPresented =
              ENNReal.ofReal (AffineSwitch.cost u v q δ)) := by
  have hEss :
      Module.finrank (ZMod 2) clientLeftPresentation.coefficientCokernel =
        Module.finrank (ZMod 2) clientRightPresentation.coefficientCokernel := by
    rfl
  obtain ⟨TX, TY, M, hTemplates, hMatching, hActive⟩ :=
    MatrixPresentation.weightedSliceBottleneck_active_cost_on_cell
      clientLeftPresentation clientRightPresentation p hp hEss
  refine ⟨TX, TY, M, ?_⟩
  constructor
  · intro q hq hqcell
    have hT := hTemplates q hq hqcell
    exact ⟨hT.1.2, hT.2.2⟩
  · constructor
    · intro i j hmatched
      calc
        clientFiniteLabel i = ((0 : Fin 1), (0 : Fin 1)) := clientFiniteLabel_eq_zero i
        _ = clientFiniteLabel j := (clientFiniteLabel_eq_zero j).symm
    · constructor
      · exact hMatching p hp (AffineSwitch.SameCell.refl _ _)
      · constructor
        · exact hMatching q hq hcell
        · rcases hActive with hZero | ⟨u, v, δ, hδ, hCost, _hBranch⟩
          · exact Or.inl ⟨hZero p hp (AffineSwitch.SameCell.refl _ _), hZero q hq hcell⟩
          · exact Or.inr ⟨u, v, δ, hδ, hCost p hp (AffineSwitch.SameCell.refl _ _),
              hCost q hq hcell⟩

/-- The existing public compact chart interface supplies the affine-ratio
premises for fresh client data without a client copy of its endpoint-form proof. -/
private theorem compact_chart_candidate_dominates_for_client_data
    (x : AffineRatioArrangement.Point)
    (hx : x ∈ (compactSliceCandidateBox clientLeftPresentation
      clientRightPresentation).contains) :
    ∃ y, y ∈ (compactSliceCandidateBox clientLeftPresentation
      clientRightPresentation).candidatePoints
        (fun i : {f : AffineRatioArrangement.AffineForm //
          f ∈ compactSliceCandidateForms clientLeftPresentation clientRightPresentation} => i.1) ∧
      compactSliceCandidateRealValue clientLeftPresentation clientRightPresentation x ≤
        compactSliceCandidateRealValue clientLeftPresentation clientRightPresentation y := by
  have hEss :
      Module.finrank (ZMod 2) clientLeftPresentation.coefficientCokernel =
        Module.finrank (ZMod 2) clientRightPresentation.coefficientCokernel := by
    rfl
  exact AffineRatioArrangement.exists_candidate_dominating
    (compactSliceCandidateBox clientLeftPresentation clientRightPresentation)
    (fun i : {f : AffineRatioArrangement.AffineForm //
      f ∈ compactSliceCandidateForms clientLeftPresentation clientRightPresentation} => i.1)
    (compactSliceCandidateRealValue clientLeftPresentation clientRightPresentation)
    (compactSliceCandidateRealValue_continuousOn_box
      clientLeftPresentation clientRightPresentation hEss)
    (compactSliceCandidateRealValue_has_open_cell_formula
      clientLeftPresentation clientRightPresentation hEss)
    (compactSliceCandidateForms_hasSideForms
      clientLeftPresentation clientRightPresentation)
    hx

end TDA.Persistence.SliceRegradingClientExamples
