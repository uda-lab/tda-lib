import TDA.Persistence.AffineLineSlopeInterceptCost
import TDA.Persistence.AffineSwitchSameCellMonotone
import TDA.Persistence.MatrixPresentationSliceTemplate
import TDA.Persistence.MatrixPresentationEssentialCountSlice
import TDA.Persistence.TokenDiagramActiveCost
import Mathlib.Tactic.Ring

set_option autoImplicit false

universe u

namespace TDA.Persistence

open scoped ENNReal

private theorem filterMap_ite_eq_map {α β : Type*} (s : Multiset α)
    (p : α → Prop) [DecidablePred p] (f : α → β)
    (hp : ∀ x ∈ s, p x) :
    s.filterMap (fun x => if _h : p x then some (f x) else none) = s.map f := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons x s ih =>
      have hx : p x := hp x (by simp)
      have hs : ∀ y ∈ s, p y := fun y hy => hp y (by simp [hy])
      have hfx : (if h : p x then some (f x) else none) = some (f x) := by
        simp [hx]
      rw [Multiset.filterMap_cons_some
        (fun y => if h : p y then some (f y) else none) x s hfx]
      rw [Multiset.map_cons, ih hs]

namespace MatrixPresentation

private noncomputable def templateTokenData {k : Type u} [Field k] {g r : ℕ}
    (T : SliceBarcodeTemplate g r) (X : MatrixPresentation k (Fin 2 → ℝ) g r) :
    TokenDiagramData (ℝ × ℝ) (Fin g × Fin r) (Fin g) where
  finiteTokens := T.finiteTokens
  essentialTokens := T.essentialLabels
  birth := fun q e =>
    if h : 0 < q.1 then
      (PositiveAffineLine.slopeIntercept q.1 q.2 h).val.entrance (X.generatorGrade e.1)
    else 0
  death := fun q e =>
    if h : 0 < q.1 then
      (PositiveAffineLine.slopeIntercept q.1 q.2 h).val.entrance (X.relationGrade e.2)
    else 0
  essentialBirth := fun q j =>
    if h : 0 < q.1 then
      (PositiveAffineLine.slopeIntercept q.1 q.2 h).val.entrance (X.generatorGrade j)
    else 0

private noncomputable def templateWeight (q : ℝ × ℝ) : NNReal :=
  if h : 0 < q.1 then (PositiveAffineLine.slopeIntercept q.1 q.2 h).val.minSlope
  else 0

private theorem templateTokenData_strict {k : Type u} [Field k] {g r : ℕ}
    (T : SliceBarcodeTemplate g r) (X : MatrixPresentation k (Fin 2 → ℝ) g r)
    (q : ℝ × ℝ) (hq : 0 < q.1)
    (hstrict : ∀ e ∈ T.finiteTokens,
      (PositiveAffineLine.slopeIntercept q.1 q.2 hq).val.entrance
          (X.generatorGrade e.1) <
        (PositiveAffineLine.slopeIntercept q.1 q.2 hq).val.entrance
          (X.relationGrade e.2)) :
    (templateTokenData T X).strictAt q := by
  intro e he
  simpa [templateTokenData, hq] using hstrict e he

private theorem templateTokenData_toDiagram {k : Type u} [Field k] {g r : ℕ}
    (T : SliceBarcodeTemplate g r) (X : MatrixPresentation k (Fin 2 → ℝ) g r)
    (q : ℝ × ℝ) (hq : 0 < q.1)
    (hstrict : ∀ e ∈ T.finiteTokens,
      (PositiveAffineLine.slopeIntercept q.1 q.2 hq).val.entrance
          (X.generatorGrade e.1) <
        (PositiveAffineLine.slopeIntercept q.1 q.2 hq).val.entrance
          (X.relationGrade e.2)) :
    (templateTokenData T X).toDiagram q
        (templateTokenData_strict T X q hq hstrict) =
      T.toDiagram X (PositiveAffineLine.slopeIntercept q.1 q.2 hq).val := by
  let L := (PositiveAffineLine.slopeIntercept q.1 q.2 hq).val
  have hfilter : T.finiteTokens.filterMap (fun e =>
      if h : L.entrance (X.generatorGrade e.1) < L.entrance (X.relationGrade e.2)
      then some (L.entrance (X.generatorGrade e.1),
        (L.entrance (X.relationGrade e.2) : WithTop ℝ)) else none) =
    T.finiteTokens.map (fun e =>
      (L.entrance (X.generatorGrade e.1),
        (L.entrance (X.relationGrade e.2) : WithTop ℝ))) := by
    exact filterMap_ite_eq_map T.finiteTokens
      (fun e => L.entrance (X.generatorGrade e.1) <
        L.entrance (X.relationGrade e.2))
      (fun e => (L.entrance (X.generatorGrade e.1),
        (L.entrance (X.relationGrade e.2) : WithTop ℝ))) hstrict
  apply Diagram.ext
  change
    (T.finiteTokens.map (fun e =>
        ((templateTokenData T X).birth q e, (templateTokenData T X).death q e))).map
        (fun z => (z.1, (z.2 : WithTop ℝ))) +
      (T.essentialLabels.map
        (fun j => (templateTokenData T X).essentialBirth q j)).map
        (fun b => (b, ⊤)) =
    T.finiteTokens.filterMap (fun e =>
      if h : L.entrance (X.generatorGrade e.1) < L.entrance (X.relationGrade e.2)
      then some (L.entrance (X.generatorGrade e.1),
        (L.entrance (X.relationGrade e.2) : WithTop ℝ)) else none) +
      T.essentialLabels.map (fun j => (L.entrance (X.generatorGrade j), ⊤))
  rw [hfilter]
  simp [templateTokenData, L, hq]

private theorem templateTokenData_essential_card {k : Type u} [Field k] {g r : ℕ}
    (T : SliceBarcodeTemplate g r) (X : MatrixPresentation k (Fin 2 → ℝ) g r)
    (q : ℝ × ℝ) (hq : 0 < q.1)
    (hstrict : ∀ e ∈ T.finiteTokens,
      (PositiveAffineLine.slopeIntercept q.1 q.2 hq).val.entrance
          (X.generatorGrade e.1) <
        (PositiveAffineLine.slopeIntercept q.1 q.2 hq).val.entrance
          (X.relationGrade e.2)) :
    (essentialPart
      ((templateTokenData T X).toDiagram q
        (templateTokenData_strict T X q hq hstrict)).points).card =
      T.essentialLabels.card := by
  rw [TokenDiagramData.essentialPart_toDiagram]
  simp [templateTokenData]

private theorem affineCost_nonneg (u v p : ℝ × ℝ) (δ : ℝ) (hδ : 0 < δ) :
    0 ≤ AffineSwitch.cost u v p δ := by
  unfold AffineSwitch.cost
  exact div_nonneg (abs_nonneg _) (le_of_lt
    (mul_pos hδ (AffineSwitch.normalization_pos p)))

private theorem affineCost_eq_zero_iff_push_eq (u v p : ℝ × ℝ) (δ : ℝ)
    (hδ : 0 < δ) :
    AffineSwitch.cost u v p δ = 0 ↔
      AffineSwitch.push u p = AffineSwitch.push v p := by
  unfold AffineSwitch.cost
  have hden : δ * max 1 p.1 ≠ 0 :=
    (mul_pos hδ (AffineSwitch.normalization_pos p)).ne'
  constructor
  · intro h
    have hnum : |AffineSwitch.push u p - AffineSwitch.push v p| = 0 := by
      rcases (div_eq_zero_iff).mp h with h | h
      · exact h
      · exact (hden h).elim
    exact sub_eq_zero.mp (abs_eq_zero.mp hnum)
  · intro h
    simp [h]

private theorem enreal_nnreal_mul_ofReal (w : NNReal) (x : ℝ) (_hx : 0 ≤ x) :
    (w : ℝ≥0∞) * ENNReal.ofReal x = ENNReal.ofReal ((w : ℝ) * x) := by
  rw [← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_mul (NNReal.coe_nonneg w)]

private structure SliceActiveCostGrades (S : Finset (ℝ × ℝ)) where
  left : S
  right : S
  diagonal : Bool


/-- The actual weighted bottleneck of two matrix presentations has one active
endpoint or deletion cost on each positive affine sign cell when their essential
counts agree. The same occurrence matching attains the ordinary bottleneck
throughout the cell. -/
theorem weightedSliceBottleneck_active_cost_on_cell
    {k : Type u} [Field k] {g₁ r₁ g₂ r₂ : ℕ}
    (X : MatrixPresentation k (Fin 2 → ℝ) g₁ r₁)
    (Y : MatrixPresentation k (Fin 2 → ℝ) g₂ r₂)
    (p : ℝ × ℝ) (hp : 0 < p.1)
    (hEss : Module.finrank k X.coefficientCokernel =
      Module.finrank k Y.coefficientCokernel) :
    ∃ TX : SliceBarcodeTemplate g₁ r₁, ∃ TY : SliceBarcodeTemplate g₂ r₂,
    ∃ M : OccurrenceMatching TX.finiteTokens TY.finiteTokens
      TX.essentialLabels TY.essentialLabels,
      (∀ q (hq : 0 < q.1)
      (_hcell : AffineSwitch.SameCell
          (X.affineGradeSet ∪ Y.affineGradeSet) p q),
        let L := (PositiveAffineLine.slopeIntercept q.1 q.2 hq).val
        ((∀ e ∈ TX.finiteTokens,
            L.entrance (X.generatorGrade e.1) < L.entrance (X.relationGrade e.2)) ∧
          L.ordinarySliceBarcode X.toPresentation.presented X.finitelyPresented =
            TX.toDiagram X L) ∧
        ((∀ e ∈ TY.finiteTokens,
            L.entrance (Y.generatorGrade e.1) < L.entrance (Y.relationGrade e.2)) ∧
          L.ordinarySliceBarcode Y.toPresentation.presented Y.finitelyPresented =
            TY.toDiagram Y L)) ∧
      (∀ q (hq : 0 < q.1)
      (_hcell : AffineSwitch.SameCell
          (X.affineGradeSet ∪ Y.affineGradeSet) p q),
        let L := (PositiveAffineLine.slopeIntercept q.1 q.2 hq).val
        M.cost
          (fun i : TX.finiteTokens =>
            (L.entrance (X.generatorGrade i.1.1),
              L.entrance (X.relationGrade i.1.2)))
          (fun j : TY.finiteTokens =>
            (L.entrance (Y.generatorGrade j.1.1),
              L.entrance (Y.relationGrade j.1.2)))
          (fun i : TX.essentialLabels => L.entrance (X.generatorGrade i.1))
          (fun j : TY.essentialLabels => L.entrance (Y.generatorGrade j.1)) =
            bottleneck
              (L.ordinarySliceBarcode X.toPresentation.presented X.finitelyPresented)
              (L.ordinarySliceBarcode Y.toPresentation.presented Y.finitelyPresented)) ∧
      ((∀ q (hq : 0 < q.1)
          (_hcell : AffineSwitch.SameCell
            (X.affineGradeSet ∪ Y.affineGradeSet) p q),
          let L := (PositiveAffineLine.slopeIntercept q.1 q.2 hq).val
          L.weightedSliceBottleneck X.toPresentation.presented Y.toPresentation.presented
            X.finitelyPresented Y.finitelyPresented = 0) ∨
        ∃ u v : {z : ℝ × ℝ // z ∈ (X.affineGradeSet ∪ Y.affineGradeSet)}, ∃ δ : ℝ,
          (δ = 1 ∨ δ = 2) ∧
          (∀ q (hq : 0 < q.1)
            (_hcell : AffineSwitch.SameCell
              (X.affineGradeSet ∪ Y.affineGradeSet) p q),
            let L := (PositiveAffineLine.slopeIntercept q.1 q.2 hq).val
            L.weightedSliceBottleneck X.toPresentation.presented Y.toPresentation.presented
              X.finitelyPresented Y.finitelyPresented =
              ENNReal.ofReal (AffineSwitch.cost u v q δ)) ∧
          (∀ q (hq : 0 < q.1)
            (_hcell : AffineSwitch.SameCell
              (X.affineGradeSet ∪ Y.affineGradeSet) p q),
            let L := (PositiveAffineLine.slopeIntercept q.1 q.2 hq).val
            L.weightedSliceBottleneck X.toPresentation.presented Y.toPresentation.presented
              X.finitelyPresented Y.finitelyPresented =
              ENNReal.ofReal
                (|((AffineSwitch.branch u (AffineSwitch.active u p)).eval q) -
                    ((AffineSwitch.branch v (AffineSwitch.active v p)).eval q)| /
                  (δ * max 1 q.1)))) := by
  classical
  let S := X.affineGradeSet ∪ Y.affineGradeSet
  let C : Set (ℝ × ℝ) := {q | 0 < q.1 ∧ AffineSwitch.SameCell S p q}
  have hXS : X.affineGradeSet ⊆ S := fun _ hx => Finset.mem_union_left _ hx
  have hYS : Y.affineGradeSet ⊆ S := fun _ hy => Finset.mem_union_right _ hy
  obtain ⟨TX, hTX⟩ := X.exists_sliceBarcodeTemplate_on_cell p hp
  obtain ⟨TY, hTY⟩ := Y.exists_sliceBarcodeTemplate_on_cell p hp
  let A := templateTokenData TX X
  let B := templateTokenData TY Y
  have hA : ∀ q ∈ C, A.strictAt q := by
    intro q hq
    obtain ⟨hqpos, hcell⟩ := hq
    exact templateTokenData_strict TX X q hqpos
      (hTX q hqpos (AffineSwitch.SameCell.mono_of_subset hXS hcell)).1
  have hB : ∀ q ∈ C, B.strictAt q := by
    intro q hq
    obtain ⟨hqpos, hcell⟩ := hq
    exact templateTokenData_strict TY Y q hqpos
      (hTY q hqpos (AffineSwitch.SameCell.mono_of_subset hYS hcell)).1
  have hAactual (q : ℝ × ℝ) (hq : 0 < q.1)
      (hcell : AffineSwitch.SameCell S p q) :
      A.toDiagram q (hA q ⟨hq, hcell⟩) =
        (PositiveAffineLine.slopeIntercept q.1 q.2 hq).val.ordinarySliceBarcode
          X.toPresentation.presented X.finitelyPresented := by
    rw [templateTokenData_toDiagram TX X q hq
      (hTX q hq (AffineSwitch.SameCell.mono_of_subset hXS hcell)).1]
    exact (hTX q hq (AffineSwitch.SameCell.mono_of_subset hXS hcell)).2.symm
  have hBactual (q : ℝ × ℝ) (hq : 0 < q.1)
      (hcell : AffineSwitch.SameCell S p q) :
      B.toDiagram q (hB q ⟨hq, hcell⟩) =
        (PositiveAffineLine.slopeIntercept q.1 q.2 hq).val.ordinarySliceBarcode
          Y.toPresentation.presented Y.finitelyPresented := by
    rw [templateTokenData_toDiagram TY Y q hq
      (hTY q hq (AffineSwitch.SameCell.mono_of_subset hYS hcell)).1]
    exact (hTY q hq (AffineSwitch.SameCell.mono_of_subset hYS hcell)).2.symm
  let Lp := (PositiveAffineLine.slopeIntercept p.1 p.2 hp).val
  have hpCell : p ∈ C := ⟨hp, AffineSwitch.SameCell.refl S p⟩
  have hcardX : TX.essentialLabels.card = Module.finrank k X.coefficientCokernel := by
    calc
      TX.essentialLabels.card =
          (essentialPart (A.toDiagram p (hA p hpCell)).points).card := by
        symm
        exact templateTokenData_essential_card TX X p hp
          (hTX p hp (AffineSwitch.SameCell.refl X.affineGradeSet p)).1
      _ = (essentialPart
          (Lp.ordinarySliceBarcode X.toPresentation.presented X.finitelyPresented).points).card := by
        rw [hAactual p hp (AffineSwitch.SameCell.refl S p)]
      _ = Module.finrank k X.coefficientCokernel :=
        Lp.ordinarySliceBarcode_essential_count X
  have hcardY : TY.essentialLabels.card = Module.finrank k Y.coefficientCokernel := by
    calc
      TY.essentialLabels.card =
          (essentialPart (B.toDiagram p (hB p hpCell)).points).card := by
        symm
        exact templateTokenData_essential_card TY Y p hp
          (hTY p hp (AffineSwitch.SameCell.refl Y.affineGradeSet p)).1
      _ = (essentialPart
          (Lp.ordinarySliceBarcode Y.toPresentation.presented Y.finitelyPresented).points).card := by
        rw [hBactual p hp (AffineSwitch.SameCell.refl S p)]
      _ = Module.finrank k Y.coefficientCokernel :=
        Lp.ordinarySliceBarcode_essential_count Y
  have hcard : TX.essentialLabels.card = TY.essentialLabels.card :=
    hcardX.trans (hEss.trans hcardY.symm)
  have hw : ∀ q ∈ C, 0 < templateWeight q := by
    intro q hq
    rcases hq with ⟨hqpos, _⟩
    simpa [templateWeight, hqpos] using
      (PositiveAffineLine.slopeIntercept q.1 q.2 hqpos).val.minSlope_pos
  have memGenX (j : Fin g₁) :
      AffineSwitch.gradePair (X.generatorGrade j) ∈ X.affineGradeSet := by
    apply Finset.mem_union_left
    apply Finset.mem_image.mpr
    exact ⟨j, Finset.mem_univ _, by simp [AffineSwitch.gradePair]⟩
  have memRelX (i : Fin r₁) :
      AffineSwitch.gradePair (X.relationGrade i) ∈ X.affineGradeSet := by
    apply Finset.mem_union_right
    apply Finset.mem_image.mpr
    exact ⟨i, Finset.mem_univ _, by simp [AffineSwitch.gradePair]⟩
  have memGenY (j : Fin g₂) :
      AffineSwitch.gradePair (Y.generatorGrade j) ∈ Y.affineGradeSet := by
    apply Finset.mem_union_left
    apply Finset.mem_image.mpr
    exact ⟨j, Finset.mem_univ _, by simp [AffineSwitch.gradePair]⟩
  have memRelY (i : Fin r₂) :
      AffineSwitch.gradePair (Y.relationGrade i) ∈ Y.affineGradeSet := by
    apply Finset.mem_union_right
    apply Finset.mem_image.mpr
    exact ⟨i, Finset.mem_univ _, by simp [AffineSwitch.gradePair]⟩
  let genX : Fin g₁ → S := fun j =>
    ⟨AffineSwitch.gradePair (X.generatorGrade j), Finset.mem_union_left _ (memGenX j)⟩
  let relX : Fin r₁ → S := fun i =>
    ⟨AffineSwitch.gradePair (X.relationGrade i), Finset.mem_union_left _ (memRelX i)⟩
  let genY : Fin g₂ → S := fun j =>
    ⟨AffineSwitch.gradePair (Y.generatorGrade j), Finset.mem_union_right _ (memGenY j)⟩
  let relY : Fin r₂ → S := fun i =>
    ⟨AffineSwitch.gradePair (Y.relationGrade i), Finset.mem_union_right _ (memRelY i)⟩
  let gradeTerm : TokenCostTerm A B → SliceActiveCostGrades S
    | .finiteBirth i j => ⟨genX i.1.1, genY j.1.1, false⟩
    | .finiteDeath i j => ⟨relX i.1.2, relY j.1.2, false⟩
    | .deleteLeft i => ⟨genX i.1.1, relX i.1.2, true⟩
    | .deleteRight j => ⟨genY j.1.1, relY j.1.2, true⟩
    | .essentialBirth i j => ⟨genX i.1, genY j.1, false⟩
  have hterm (t : TokenCostTerm A B) (q : ℝ × ℝ) (hq : 0 < q.1) :
      TokenCostTerm.weightedValue A B templateWeight (some t) q =
        ENNReal.ofReal (AffineSwitch.cost (gradeTerm t).left (gradeTerm t).right q
          (AffineSwitch.denominator (gradeTerm t).diagonal)) := by
    let L := (PositiveAffineLine.slopeIntercept q.1 q.2 hq).val
    have hwq : templateWeight q = L.minSlope := by
      simp [templateWeight, L, hq]
    cases t with
    | finiteBirth i j =>
        have hX : A.finiteCoordinates q i =
            (L.entrance (X.generatorGrade i.1.1),
              L.entrance (X.relationGrade i.1.2)) := by
          simp [TokenDiagramData.finiteCoordinates, A, templateTokenData, L, hq]
        have hY : B.finiteCoordinates q j =
            (L.entrance (Y.generatorGrade j.1.1),
              L.entrance (Y.relationGrade j.1.2)) := by
          simp [TokenDiagramData.finiteCoordinates, B, templateTokenData, L, hq]
        change (templateWeight q : ℝ≥0∞) *
          ENNReal.ofReal |(A.finiteCoordinates q i).1 - (B.finiteCoordinates q j).1| = _
        rw [hX, hY, hwq, enreal_nnreal_mul_ofReal _ _ (abs_nonneg _)]
        congr 1
        simpa [gradeTerm, genX, genY, AffineSwitch.gradePair,
          AffineSwitch.denominator] using
          PositiveAffineLine.slopeIntercept_endpointCost q.1 q.2 hq
            (X.generatorGrade i.1.1) (Y.generatorGrade j.1.1)
    | finiteDeath i j =>
        have hX : A.finiteCoordinates q i =
            (L.entrance (X.generatorGrade i.1.1),
              L.entrance (X.relationGrade i.1.2)) := by
          simp [TokenDiagramData.finiteCoordinates, A, templateTokenData, L, hq]
        have hY : B.finiteCoordinates q j =
            (L.entrance (Y.generatorGrade j.1.1),
              L.entrance (Y.relationGrade j.1.2)) := by
          simp [TokenDiagramData.finiteCoordinates, B, templateTokenData, L, hq]
        change (templateWeight q : ℝ≥0∞) *
          ENNReal.ofReal |(A.finiteCoordinates q i).2 - (B.finiteCoordinates q j).2| = _
        rw [hX, hY, hwq, enreal_nnreal_mul_ofReal _ _ (abs_nonneg _)]
        congr 1
        simpa [gradeTerm, relX, relY, AffineSwitch.gradePair,
          AffineSwitch.denominator] using
          PositiveAffineLine.slopeIntercept_endpointCost q.1 q.2 hq
            (X.relationGrade i.1.2) (Y.relationGrade j.1.2)
    | deleteLeft i =>
        have hX : A.finiteCoordinates q i =
            (L.entrance (X.generatorGrade i.1.1),
              L.entrance (X.relationGrade i.1.2)) := by
          simp [TokenDiagramData.finiteCoordinates, A, templateTokenData, L, hq]
        change (templateWeight q : ℝ≥0∞) *
          diagonalCost (A.finiteCoordinates q i) = _
        rw [hX, hwq, diagonalCost,
          enreal_nnreal_mul_ofReal _ _ (div_nonneg (abs_nonneg _) (by norm_num))]
        congr 1
        have hdiag := PositiveAffineLine.slopeIntercept_diagonalCost q.1 q.2 hq
          (X.generatorGrade i.1.1) (X.relationGrade i.1.2)
        calc
          _ = ((L.minSlope : ℝ) *
              |L.entrance (X.generatorGrade i.1.1) -
                L.entrance (X.relationGrade i.1.2)|) / 2 := by
                  rw [abs_sub_comm]
                  ring
          _ = AffineSwitch.cost (AffineSwitch.gradePair (X.generatorGrade i.1.1))
                (AffineSwitch.gradePair (X.relationGrade i.1.2)) q 2 := by
            simpa [L, AffineSwitch.gradePair] using hdiag
          _ = AffineSwitch.cost (gradeTerm (.deleteLeft i)).left
                (gradeTerm (.deleteLeft i)).right q
                (AffineSwitch.denominator (gradeTerm (.deleteLeft i)).diagonal) := by
            simp [gradeTerm, genX, relX, AffineSwitch.denominator]
    | deleteRight j =>
        have hY : B.finiteCoordinates q j =
            (L.entrance (Y.generatorGrade j.1.1),
              L.entrance (Y.relationGrade j.1.2)) := by
          simp [TokenDiagramData.finiteCoordinates, B, templateTokenData, L, hq]
        change (templateWeight q : ℝ≥0∞) *
          diagonalCost (B.finiteCoordinates q j) = _
        rw [hY, hwq, diagonalCost,
          enreal_nnreal_mul_ofReal _ _ (div_nonneg (abs_nonneg _) (by norm_num))]
        congr 1
        have hdiag := PositiveAffineLine.slopeIntercept_diagonalCost q.1 q.2 hq
          (Y.generatorGrade j.1.1) (Y.relationGrade j.1.2)
        calc
          _ = ((L.minSlope : ℝ) *
              |L.entrance (Y.generatorGrade j.1.1) -
                L.entrance (Y.relationGrade j.1.2)|) / 2 := by
                  rw [abs_sub_comm]
                  ring
          _ = AffineSwitch.cost (AffineSwitch.gradePair (Y.generatorGrade j.1.1))
                (AffineSwitch.gradePair (Y.relationGrade j.1.2)) q 2 := by
            simpa [L, AffineSwitch.gradePair] using hdiag
          _ = AffineSwitch.cost (gradeTerm (.deleteRight j)).left
                (gradeTerm (.deleteRight j)).right q
                (AffineSwitch.denominator (gradeTerm (.deleteRight j)).diagonal) := by
            simp [gradeTerm, genY, relY, AffineSwitch.denominator]
    | essentialBirth i j =>
        have hX : A.essentialCoordinates q i =
            L.entrance (X.generatorGrade i.1) := by
          simp [TokenDiagramData.essentialCoordinates, A, templateTokenData, L, hq]
        have hY : B.essentialCoordinates q j =
            L.entrance (Y.generatorGrade j.1) := by
          simp [TokenDiagramData.essentialCoordinates, B, templateTokenData, L, hq]
        change (templateWeight q : ℝ≥0∞) *
          essentialPairCost (A.essentialCoordinates q i)
            (B.essentialCoordinates q j) = _
        rw [hX, hY, essentialPairCost, hwq,
          enreal_nnreal_mul_ofReal _ _ (abs_nonneg _)]
        congr 1
        simpa [gradeTerm, genX, genY, AffineSwitch.gradePair,
          AffineSwitch.denominator] using
          PositiveAffineLine.slopeIntercept_endpointCost q.1 q.2 hq
            (X.generatorGrade i.1) (Y.generatorGrade j.1)
  have hcostZero (t : TokenCostTerm A B) (x y : ℝ × ℝ)
      (hx : x ∈ C) (hy : y ∈ C) :
      AffineSwitch.cost (gradeTerm t).left (gradeTerm t).right x
          (AffineSwitch.denominator (gradeTerm t).diagonal) = 0 ↔
        AffineSwitch.cost (gradeTerm t).left (gradeTerm t).right y
          (AffineSwitch.denominator (gradeTerm t).diagonal) = 0 := by
    obtain ⟨hxpos, hxcell⟩ := hx
    obtain ⟨hypos, hycell⟩ := hy
    have hcell : AffineSwitch.SameCell S x y := hxcell.symm.trans hycell
    have hδ : 0 < AffineSwitch.denominator (gradeTerm t).diagonal :=
      AffineSwitch.denominator_pos _
    have hpush := AffineSwitch.SameCell.sign_push_sub_eq hcell
      (gradeTerm t).left (gradeTerm t).right
    rw [affineCost_eq_zero_iff_push_eq _ _ _ _ hδ,
      affineCost_eq_zero_iff_push_eq _ _ _ _ hδ]
    constructor <;> intro heq
    · have hz : SignType.sign
          (AffineSwitch.push (gradeTerm t).left x -
            AffineSwitch.push (gradeTerm t).right x) = 0 := by
        rw [heq]
        simp
      have hzy := hpush.symm.trans hz
      exact sub_eq_zero.mp (sign_eq_zero_iff.mp hzy)
    · have hz : SignType.sign
          (AffineSwitch.push (gradeTerm t).left y -
            AffineSwitch.push (gradeTerm t).right y) = 0 := by
        rw [heq]
        simp
      have hzx := hpush.trans hz
      exact sub_eq_zero.mp (sign_eq_zero_iff.mp hzx)
  have hlezero (x : ℝ) (hx : 0 ≤ x) :
      ENNReal.ofReal x ≤ 0 ↔ x = 0 := by
    constructor
    · intro h
      have hz : ENNReal.ofReal x = 0 := le_antisymm h bot_le
      exact le_antisymm (ENNReal.ofReal_eq_zero.mp hz) hx
    · rintro rfl
      simp
  have hvalueNone (x : ℝ × ℝ) :
      TokenCostTerm.weightedValue A B templateWeight none x = 0 := by
    simp [TokenCostTerm.weightedValue, TokenCostTerm.baseValue]
  have hcmp (t u : Option (TokenCostTerm A B)) (x y : ℝ × ℝ)
      (hx : x ∈ C) (hy : y ∈ C) :
      (TokenCostTerm.weightedValue A B templateWeight t x ≤
        TokenCostTerm.weightedValue A B templateWeight u x ↔
       TokenCostTerm.weightedValue A B templateWeight t y ≤
        TokenCostTerm.weightedValue A B templateWeight u y) := by
    obtain ⟨hxpos, hxcell⟩ := hx
    obtain ⟨hypos, hycell⟩ := hy
    have hcell : AffineSwitch.SameCell S x y := hxcell.symm.trans hycell
    cases t with
    | none =>
        cases u with
        | none => simp [hvalueNone]
        | some u =>
            rw [hvalueNone x, hvalueNone y, hterm u x hxpos, hterm u y hypos]
            constructor <;> intro _ <;> exact bot_le
    | some t =>
        cases u with
        | none =>
            rw [hterm t x hxpos, hterm t y hypos, hvalueNone x, hvalueNone y]
            have hnonnegX : 0 ≤ AffineSwitch.cost (gradeTerm t).left
                (gradeTerm t).right x (AffineSwitch.denominator (gradeTerm t).diagonal) :=
              affineCost_nonneg _ _ _ _ (AffineSwitch.denominator_pos _)
            have hnonnegY : 0 ≤ AffineSwitch.cost (gradeTerm t).left
                (gradeTerm t).right y (AffineSwitch.denominator (gradeTerm t).diagonal) :=
              affineCost_nonneg _ _ _ _ (AffineSwitch.denominator_pos _)
            constructor
            · intro h
              apply (hlezero _ hnonnegY).2
              exact (hcostZero t x y ⟨hxpos, hxcell⟩ ⟨hypos, hycell⟩).mp
                ((hlezero _ hnonnegX).mp h)
            · intro h
              apply (hlezero _ hnonnegX).2
              exact (hcostZero t x y ⟨hxpos, hxcell⟩ ⟨hypos, hycell⟩).mpr
                ((hlezero _ hnonnegY).mp h)
        | some u =>
            rw [hterm t x hxpos, hterm u x hxpos,
              hterm t y hypos, hterm u y hypos]
            have hnx : 0 ≤ AffineSwitch.cost (gradeTerm u).left
                (gradeTerm u).right x (AffineSwitch.denominator (gradeTerm u).diagonal) :=
              affineCost_nonneg _ _ _ _ (AffineSwitch.denominator_pos _)
            have hny : 0 ≤ AffineSwitch.cost (gradeTerm u).left
                (gradeTerm u).right y (AffineSwitch.denominator (gradeTerm u).diagonal) :=
              affineCost_nonneg _ _ _ _ (AffineSwitch.denominator_pos _)
            have hiffx : ENNReal.ofReal
                (AffineSwitch.cost (gradeTerm t).left (gradeTerm t).right x
                  (AffineSwitch.denominator (gradeTerm t).diagonal)) ≤
              ENNReal.ofReal
                (AffineSwitch.cost (gradeTerm u).left (gradeTerm u).right x
                  (AffineSwitch.denominator (gradeTerm u).diagonal)) ↔
                AffineSwitch.cost (gradeTerm t).left (gradeTerm t).right x
                    (AffineSwitch.denominator (gradeTerm t).diagonal) ≤
                  AffineSwitch.cost (gradeTerm u).left (gradeTerm u).right x
                    (AffineSwitch.denominator (gradeTerm u).diagonal) :=
              ENNReal.ofReal_le_ofReal_iff hnx
            have hiffy : ENNReal.ofReal
                (AffineSwitch.cost (gradeTerm t).left (gradeTerm t).right y
                  (AffineSwitch.denominator (gradeTerm t).diagonal)) ≤
              ENNReal.ofReal
                (AffineSwitch.cost (gradeTerm u).left (gradeTerm u).right y
                  (AffineSwitch.denominator (gradeTerm u).diagonal)) ↔
                AffineSwitch.cost (gradeTerm t).left (gradeTerm t).right y
                    (AffineSwitch.denominator (gradeTerm t).diagonal) ≤
                  AffineSwitch.cost (gradeTerm u).left (gradeTerm u).right y
                    (AffineSwitch.denominator (gradeTerm u).diagonal) :=
              ENNReal.ofReal_le_ofReal_iff hny
            constructor
            · intro h
              exact hiffy.mpr ((hcell.cost_le_iff (gradeTerm t).left
                (gradeTerm t).right (gradeTerm u).left (gradeTerm u).right
                (gradeTerm t).diagonal (gradeTerm u).diagonal).mp (hiffx.mp h))
            · intro h
              exact hiffx.mpr ((hcell.cost_le_iff (gradeTerm t).left
                (gradeTerm t).right (gradeTerm u).left (gradeTerm u).right
                (gradeTerm t).diagonal (gradeTerm u).diagonal).mpr (hiffy.mp h))
  obtain ⟨M, htokenMatch, hzeroOrActive⟩ :=
    TokenDiagramData.exists_fixed_cost_and_matching_on A B C templateWeight
      hA hB hw hcard (by
        intro t u x y hx hy
        exact hcmp t u x y hx hy)
  have hMactual (q : ℝ × ℝ) (hq : 0 < q.1)
      (hcell : AffineSwitch.SameCell S p q) :
      M.cost
          (fun i : TX.finiteTokens =>
            ((PositiveAffineLine.slopeIntercept q.1 q.2 hq).val.entrance
                (X.generatorGrade i.1.1),
              (PositiveAffineLine.slopeIntercept q.1 q.2 hq).val.entrance
                (X.relationGrade i.1.2)))
          (fun j : TY.finiteTokens =>
            ((PositiveAffineLine.slopeIntercept q.1 q.2 hq).val.entrance
                (Y.generatorGrade j.1.1),
              (PositiveAffineLine.slopeIntercept q.1 q.2 hq).val.entrance
                (Y.relationGrade j.1.2)))
          (fun i : TX.essentialLabels =>
            (PositiveAffineLine.slopeIntercept q.1 q.2 hq).val.entrance
              (X.generatorGrade i.1))
          (fun j : TY.essentialLabels =>
            (PositiveAffineLine.slopeIntercept q.1 q.2 hq).val.entrance
              (Y.generatorGrade j.1)) =
        bottleneck
          ((PositiveAffineLine.slopeIntercept q.1 q.2 hq).val.ordinarySliceBarcode
            X.toPresentation.presented X.finitelyPresented)
          ((PositiveAffineLine.slopeIntercept q.1 q.2 hq).val.ordinarySliceBarcode
            Y.toPresentation.presented Y.finitelyPresented) := by
    let L := (PositiveAffineLine.slopeIntercept q.1 q.2 hq).val
    have hXcoord :
        (fun i : TX.finiteTokens =>
          (L.entrance (X.generatorGrade i.1.1),
            L.entrance (X.relationGrade i.1.2))) = A.finiteCoordinates q := by
      funext i
      simp [TokenDiagramData.finiteCoordinates, A, templateTokenData, L, hq]
    have hYcoord :
        (fun j : TY.finiteTokens =>
          (L.entrance (Y.generatorGrade j.1.1),
            L.entrance (Y.relationGrade j.1.2))) = B.finiteCoordinates q := by
      funext j
      simp [TokenDiagramData.finiteCoordinates, B, templateTokenData, L, hq]
    have hXess : (fun i : TX.essentialLabels =>
        L.entrance (X.generatorGrade i.1)) = A.essentialCoordinates q := by
      funext i
      simp [TokenDiagramData.essentialCoordinates, A, templateTokenData, L, hq]
    have hYess : (fun j : TY.essentialLabels =>
        L.entrance (Y.generatorGrade j.1)) = B.essentialCoordinates q := by
      funext j
      simp [TokenDiagramData.essentialCoordinates, B, templateTokenData, L, hq]
    calc
      M.cost _ _ _ _ =
          M.cost (A.finiteCoordinates q) (B.finiteCoordinates q)
            (A.essentialCoordinates q) (B.essentialCoordinates q) := by
        rw [hXcoord, hYcoord, hXess, hYess]
      _ = bottleneck (A.toDiagram q (hA q ⟨hq, hcell⟩))
            (B.toDiagram q (hB q ⟨hq, hcell⟩)) := htokenMatch q ⟨hq, hcell⟩
      _ = bottleneck (L.ordinarySliceBarcode X.toPresentation.presented X.finitelyPresented)
            (L.ordinarySliceBarcode Y.toPresentation.presented Y.finitelyPresented) := by
        rw [hAactual q hq hcell, hBactual q hq hcell]
  refine ⟨TX, TY, M, ?_, ?_, ?_⟩
  · intro q hq hcell
    exact ⟨hTX q hq (AffineSwitch.SameCell.mono_of_subset hXS hcell),
      hTY q hq (AffineSwitch.SameCell.mono_of_subset hYS hcell)⟩
  · intro q hq hcell
    exact hMactual q hq hcell
  · cases hzeroOrActive with
    | inl hzero =>
        left
        intro q hq hcell
        let L := (PositiveAffineLine.slopeIntercept q.1 q.2 hq).val
        have hb := hzero q ⟨hq, hcell⟩
        have hbot : bottleneck
            (L.ordinarySliceBarcode X.toPresentation.presented X.finitelyPresented)
            (L.ordinarySliceBarcode Y.toPresentation.presented Y.finitelyPresented) = 0 := by
          rw [← hAactual q hq hcell, ← hBactual q hq hcell]
          exact hb
        change (L.minSlope : ℝ≥0∞) * bottleneck
            (L.ordinarySliceBarcode X.toPresentation.presented X.finitelyPresented)
            (L.ordinarySliceBarcode Y.toPresentation.presented Y.finitelyPresented) = 0
        rw [hbot]
        simp
    | inr hactive =>
        rcases hactive with ⟨t, htSelected, htBase, htWeighted⟩
        right
        refine ⟨(gradeTerm t).left, (gradeTerm t).right,
          AffineSwitch.denominator (gradeTerm t).diagonal,
          AffineSwitch.denominator_eq_one_or_two _, ?_, ?_⟩
        · intro q hq hcell
          let L := (PositiveAffineLine.slopeIntercept q.1 q.2 hq).val
          have hwq : templateWeight q = L.minSlope := by
            simp [templateWeight, L, hq]
          have hbot : bottleneck
              (L.ordinarySliceBarcode X.toPresentation.presented X.finitelyPresented)
              (L.ordinarySliceBarcode Y.toPresentation.presented Y.finitelyPresented) =
              bottleneck (A.toDiagram q (hA q ⟨hq, hcell⟩))
                (B.toDiagram q (hB q ⟨hq, hcell⟩)) := by
            rw [← hAactual q hq hcell, ← hBactual q hq hcell]
          change (L.minSlope : ℝ≥0∞) * bottleneck
              (L.ordinarySliceBarcode X.toPresentation.presented X.finitelyPresented)
              (L.ordinarySliceBarcode Y.toPresentation.presented Y.finitelyPresented) = _
          calc
            _ = (templateWeight q : ℝ≥0∞) *
                bottleneck (A.toDiagram q (hA q ⟨hq, hcell⟩))
                  (B.toDiagram q (hB q ⟨hq, hcell⟩)) := by rw [hwq, hbot]
            _ = TokenCostTerm.weightedValue A B templateWeight (some t) q :=
              htWeighted q ⟨hq, hcell⟩
            _ = ENNReal.ofReal (AffineSwitch.cost (gradeTerm t).left
                (gradeTerm t).right q
                (AffineSwitch.denominator (gradeTerm t).diagonal)) := hterm t q hq
        · intro q hq hcell
          let L := (PositiveAffineLine.slopeIntercept q.1 q.2 hq).val
          have hwq : templateWeight q = L.minSlope := by
            simp [templateWeight, L, hq]
          have hbot : bottleneck
              (L.ordinarySliceBarcode X.toPresentation.presented X.finitelyPresented)
              (L.ordinarySliceBarcode Y.toPresentation.presented Y.finitelyPresented) =
              bottleneck (A.toDiagram q (hA q ⟨hq, hcell⟩))
                (B.toDiagram q (hB q ⟨hq, hcell⟩)) := by
            rw [← hAactual q hq hcell, ← hBactual q hq hcell]
          have hcost :
              L.weightedSliceBottleneck X.toPresentation.presented
                  Y.toPresentation.presented X.finitelyPresented Y.finitelyPresented =
                ENNReal.ofReal (AffineSwitch.cost (gradeTerm t).left
                  (gradeTerm t).right q
                  (AffineSwitch.denominator (gradeTerm t).diagonal)) := by
            change (L.minSlope : ℝ≥0∞) * bottleneck
                (L.ordinarySliceBarcode X.toPresentation.presented X.finitelyPresented)
                (L.ordinarySliceBarcode Y.toPresentation.presented Y.finitelyPresented) = _
            calc
              _ = (templateWeight q : ℝ≥0∞) *
                  bottleneck (A.toDiagram q (hA q ⟨hq, hcell⟩))
                    (B.toDiagram q (hB q ⟨hq, hcell⟩)) := by rw [hwq, hbot]
              _ = TokenCostTerm.weightedValue A B templateWeight (some t) q :=
                htWeighted q ⟨hq, hcell⟩
              _ = ENNReal.ofReal (AffineSwitch.cost (gradeTerm t).left
                  (gradeTerm t).right q
                  (AffineSwitch.denominator (gradeTerm t).diagonal)) := hterm t q hq
          have hu : (AffineSwitch.branch (gradeTerm t).left
              (AffineSwitch.active (gradeTerm t).left p)).eval q =
              AffineSwitch.push (gradeTerm t).left q := by
            rw [hcell.active_eq (gradeTerm t).left.property]
            exact AffineSwitch.branch_active (gradeTerm t).left q
          have hv : (AffineSwitch.branch (gradeTerm t).right
              (AffineSwitch.active (gradeTerm t).right p)).eval q =
              AffineSwitch.push (gradeTerm t).right q := by
            rw [hcell.active_eq (gradeTerm t).right.property]
            exact AffineSwitch.branch_active (gradeTerm t).right q
          have hbranch :
              AffineSwitch.cost (gradeTerm t).left (gradeTerm t).right q
                  (AffineSwitch.denominator (gradeTerm t).diagonal) =
                |(AffineSwitch.branch (gradeTerm t).left
                    (AffineSwitch.active (gradeTerm t).left p)).eval q -
                  (AffineSwitch.branch (gradeTerm t).right
                    (AffineSwitch.active (gradeTerm t).right p)).eval q| /
                  (AffineSwitch.denominator (gradeTerm t).diagonal * max 1 q.1) := by
            unfold AffineSwitch.cost
            rw [← hu, ← hv]
          change L.weightedSliceBottleneck X.toPresentation.presented
              Y.toPresentation.presented X.finitelyPresented Y.finitelyPresented =
            ENNReal.ofReal
              (|(AffineSwitch.branch (gradeTerm t).left
                    (AffineSwitch.active (gradeTerm t).left p)).eval q -
                  (AffineSwitch.branch (gradeTerm t).right
                    (AffineSwitch.active (gradeTerm t).right p)).eval q| /
                (AffineSwitch.denominator (gradeTerm t).diagonal * max 1 q.1))
          exact hcost.trans (congrArg ENNReal.ofReal hbranch)

end MatrixPresentation

end TDA.Persistence
