import TDA.Persistence.MatrixPresentationSliceTemplateExamples

set_option autoImplicit false

namespace TDA.Persistence.MatrixPresentationSliceTemplateTokenExamples

open TDA.Persistence

variable {g r : ℕ}

private theorem multiset_eq_replicate_of_forall_eq {α : Type*}
    (s : Multiset α) (a : α) (h : ∀ x ∈ s, x = a) :
    s = Multiset.replicate s.card a := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons x s ih =>
      have hx : x = a := h x (by simp)
      have hs : ∀ y ∈ s, y = a := fun y hy => h y (by simp [hy])
      subst x
      calc
        a ::ₘ s = a ::ₘ Multiset.replicate s.card a :=
          congrArg (Multiset.cons a) (ih hs)
        _ = Multiset.replicate (s.card + 1) a := by
          rw [Multiset.replicate_succ]
        _ = Multiset.replicate (a ::ₘ s).card a := by simp

private theorem filterMap_ite_eq_map {α β : Type*} (s : Multiset α)
    (p : α → Prop) [DecidablePred p] (f : α → β)
    (hp : ∀ x ∈ s, p x) :
    s.filterMap (fun x => if _h : p x then some (f x) else none) = s.map f := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons x s ih =>
      have hx := hp x (by simp)
      have hs : ∀ y ∈ s, p y := fun y hy => hp y (by simp [hy])
      have hfx : (if _h : p x then some (f x) else none) = some (f x) := by
        simp [hx]
      rw [Multiset.filterMap_cons_some
        (fun y => if h : p y then some (f y) else none) x s hfx]
      rw [Multiset.map_cons, ih hs]

private noncomputable def finitePoint (X : MatrixPresentation ℚ (Fin 2 → ℝ) g r)
    (L : PositiveAffineLine 2) (e : Fin g × Fin r) : ℝ × WithTop ℝ :=
  (L.entrance (X.generatorGrade e.1),
    (L.entrance (X.relationGrade e.2) : WithTop ℝ))

private noncomputable def essentialPoint (X : MatrixPresentation ℚ (Fin 2 → ℝ) g r)
    (L : PositiveAffineLine 2) (j : Fin g) : ℝ × WithTop ℝ :=
  (L.entrance (X.generatorGrade j), ⊤)

private theorem template_points_eq_maps
    {g r : ℕ} (T : MatrixPresentation.SliceBarcodeTemplate g r)
    (X : MatrixPresentation ℚ (Fin 2 → ℝ) g r) (L : PositiveAffineLine 2)
    (hstrict : ∀ e ∈ T.finiteTokens,
      L.entrance (X.generatorGrade e.1) < L.entrance (X.relationGrade e.2)) :
    (T.toDiagram X L).points =
      T.finiteTokens.map (finitePoint X L) +
        T.essentialLabels.map (essentialPoint X L) := by
  change T.finiteTokens.filterMap (fun e =>
      if h : L.entrance (X.generatorGrade e.1) < L.entrance (X.relationGrade e.2)
      then some (finitePoint X L e) else none) +
    T.essentialLabels.map (essentialPoint X L) = _
  rw [filterMap_ite_eq_map T.finiteTokens
    (fun e => L.entrance (X.generatorGrade e.1) < L.entrance (X.relationGrade e.2))
    (finitePoint X L) hstrict]

private theorem template_points_card
    {g r : ℕ} (T : MatrixPresentation.SliceBarcodeTemplate g r)
    (X : MatrixPresentation ℚ (Fin 2 → ℝ) g r) (L : PositiveAffineLine 2)
    (hstrict : ∀ e ∈ T.finiteTokens,
      L.entrance (X.generatorGrade e.1) < L.entrance (X.relationGrade e.2)) :
    (T.toDiagram X L).points.card = T.finiteTokens.card + T.essentialLabels.card := by
  rw [template_points_eq_maps T X L hstrict]
  simp

private theorem essentialPart_add (s t : Multiset (ℝ × WithTop ℝ)) :
    essentialPart (s + t) = essentialPart s + essentialPart t := by
  unfold essentialPart
  exact Multiset.filterMap_add _ _ _

private theorem filterMap_none_zero {α β : Type*} (s : Multiset α) :
    s.filterMap (fun _ => (none : Option β)) = 0 := by
  induction s using Multiset.induction_on with
  | empty => rfl
  | @cons a s ih => simp [ih]

private theorem template_essential_card
    {g r : ℕ} (T : MatrixPresentation.SliceBarcodeTemplate g r)
    (X : MatrixPresentation ℚ (Fin 2 → ℝ) g r) (L : PositiveAffineLine 2)
    (hstrict : ∀ e ∈ T.finiteTokens,
      L.entrance (X.generatorGrade e.1) < L.entrance (X.relationGrade e.2)) :
    (essentialPart (T.toDiagram X L).points).card = T.essentialLabels.card := by
  calc
    _ = (essentialPart (T.finiteTokens.map (finitePoint X L))).card +
          (essentialPart (T.essentialLabels.map (essentialPoint X L))).card := by
      rw [template_points_eq_maps T X L hstrict, essentialPart_add, Multiset.card_add]
    _ = T.essentialLabels.card := by
      have hfinite : essentialPart (T.finiteTokens.map (finitePoint X L)) = 0 := by
        rw [essentialPart, Multiset.filterMap_map]
        simpa only [finitePoint, Function.comp_def] using
          (filterMap_none_zero T.finiteTokens)
      have hessential :
          essentialPart (T.essentialLabels.map (essentialPoint X L)) =
            T.essentialLabels.map (fun j => L.entrance (X.generatorGrade j)) := by
        rw [essentialPart, Multiset.filterMap_map]
        simpa only [essentialPoint, Function.comp_def] using
          congrFun (Multiset.filterMap_eq_map
            (fun j => L.entrance (X.generatorGrade j))) T.essentialLabels
      rw [hfinite, hessential]
      simp

private theorem multiset_eq_singleton_of_card_one {α : Type*}
    (s : Multiset α) (a : α) (hcard : s.card = 1)
    (hmem : ∀ x ∈ s, x = a) : s = {a} := by
  have hrep := multiset_eq_replicate_of_forall_eq s a hmem
  rw [hcard] at hrep
  simpa using hrep

private theorem intervalOneTwo_essentialPart_card_zero :
    (essentialPart ({(1, (2 : WithTop ℝ))} : Multiset (ℝ × WithTop ℝ))).card = 0 := by
  rw [essentialPart]
  rw [← Multiset.cons_zero]
  change (Multiset.filterMap (fun p : ℝ × WithTop ℝ =>
      match p.2 with
      | none => some p.1
      | some _ => none) ((1, (2 : WithTop ℝ)) ::ₘ 0)).card = 0
  rw [Multiset.filterMap_cons_none _ _ (by norm_num)]
  rfl

private theorem rightGenerator_height :
    MatrixPresentationSliceTemplateExamples.rightLine.entrance
      (MatrixPresentationSliceTemplateExamples.boundaryMatrix.generatorGrade 0) = 2 := by
  change (PositiveAffineLine.slopeIntercept 2 0 (by norm_num)).val.entrance
    (fun i : Fin 2 => if i = 0 then 1 else 0) = 2
  rw [PositiveAffineLine.slopeIntercept_entrance]
  norm_num [PositiveAffineLine.slopeInterceptConstant]

private theorem rightRelation_height :
    MatrixPresentationSliceTemplateExamples.rightLine.entrance
      (MatrixPresentationSliceTemplateExamples.boundaryMatrix.relationGrade 0) = 2 := by
  change (PositiveAffineLine.slopeIntercept 2 0 (by norm_num)).val.entrance
    (fun _ : Fin 2 => (1 : ℝ)) = 2
  rw [PositiveAffineLine.slopeIntercept_entrance]
  norm_num [PositiveAffineLine.slopeInterceptConstant]

/-- The strict-cell template for the one-generator, one-relation fixture has
exactly the generator-relation label token `(0,0)` and no essential labels. -/
theorem strictCell_template_token_data :
    ∃ T : MatrixPresentation.SliceBarcodeTemplate 1 1,
      T.finiteTokens = {(0, 0)} ∧ T.essentialLabels = 0 ∧
      ∀ q : ℝ × ℝ, (hq : 0 < q.1) →
        AffineSwitch.SameCell MatrixPresentationSliceTemplateExamples.boundaryMatrix.affineGradeSet
          ((1 / 2 : ℝ), 0) q →
        let L := (PositiveAffineLine.slopeIntercept q.1 q.2 hq).val
        (∀ e ∈ T.finiteTokens,
          L.entrance
              (MatrixPresentationSliceTemplateExamples.boundaryMatrix.generatorGrade e.1) <
            L.entrance
              (MatrixPresentationSliceTemplateExamples.boundaryMatrix.relationGrade e.2)) ∧
        L.ordinarySliceBarcode
            MatrixPresentationSliceTemplateExamples.boundaryMatrix.toPresentation.presented
            MatrixPresentationSliceTemplateExamples.boundaryMatrix.finitelyPresented =
          T.toDiagram MatrixPresentationSliceTemplateExamples.boundaryMatrix L := by
  obtain ⟨T, hT⟩ :=
    MatrixPresentationSliceTemplateExamples.strictCell_has_fixed_template
  have hsample := hT ((1 / 2 : ℝ), 0) (by norm_num)
    (AffineSwitch.SameCell.refl _ _)
  rcases hsample with ⟨hstrict, hbarcode⟩
  have hstrictLine : ∀ e ∈ T.finiteTokens,
      MatrixPresentationSliceTemplateExamples.strictLine.entrance
          (MatrixPresentationSliceTemplateExamples.boundaryMatrix.generatorGrade e.1) <
        MatrixPresentationSliceTemplateExamples.strictLine.entrance
          (MatrixPresentationSliceTemplateExamples.boundaryMatrix.relationGrade e.2) := by
    simpa [MatrixPresentationSliceTemplateExamples.strictLine] using hstrict
  have hbarcodeLine :
      MatrixPresentationSliceTemplateExamples.strictLine.ordinarySliceBarcode
          MatrixPresentationSliceTemplateExamples.boundaryMatrix.toPresentation.presented
          MatrixPresentationSliceTemplateExamples.boundaryMatrix.finitelyPresented =
        T.toDiagram MatrixPresentationSliceTemplateExamples.boundaryMatrix
          MatrixPresentationSliceTemplateExamples.strictLine := by
    simpa [MatrixPresentationSliceTemplateExamples.strictLine] using hbarcode
  have hactual : T.toDiagram MatrixPresentationSliceTemplateExamples.boundaryMatrix
      MatrixPresentationSliceTemplateExamples.strictLine =
        MatrixPresentationSliceTemplateExamples.intervalOneTwo :=
    hbarcodeLine.symm.trans
      MatrixPresentationSliceTemplateExamples.strictCell_actual_ordinaryDiagram
  have hEss : T.essentialLabels.card = 0 := by
    have hess := template_essential_card T
      MatrixPresentationSliceTemplateExamples.boundaryMatrix
      MatrixPresentationSliceTemplateExamples.strictLine hstrictLine
    have hactualEss :
        (essentialPart (T.toDiagram MatrixPresentationSliceTemplateExamples.boundaryMatrix
          MatrixPresentationSliceTemplateExamples.strictLine).points).card = 0 := by
      rw [hactual]
      simpa [MatrixPresentationSliceTemplateExamples.intervalOneTwo] using
        intervalOneTwo_essentialPart_card_zero
    exact hess.symm.trans hactualEss
  have hcardDiagram :
      (T.toDiagram MatrixPresentationSliceTemplateExamples.boundaryMatrix
        MatrixPresentationSliceTemplateExamples.strictLine).points.card = 1 := by
    rw [hactual]
    simp [MatrixPresentationSliceTemplateExamples.intervalOneTwo]
  have hcardPair := template_points_card T
    MatrixPresentationSliceTemplateExamples.boundaryMatrix
    MatrixPresentationSliceTemplateExamples.strictLine hstrictLine
  have hFin : T.finiteTokens.card = 1 := by
    rw [hcardPair, hEss] at hcardDiagram
    omega
  have hlabels : ∀ e ∈ T.finiteTokens, e = (0, 0) := by
    intro e he
    rcases e with ⟨j, i⟩
    fin_cases j
    fin_cases i
    rfl
  have hTokens := multiset_eq_singleton_of_card_one T.finiteTokens (0, 0) hFin hlabels
  have hlabelsEmpty : T.essentialLabels = 0 := Multiset.card_eq_zero.mp hEss
  exact ⟨T, hTokens, hlabelsEmpty, hT⟩

/-- The right-cell template for the one-generator, one-relation fixture is
empty: its generator and relation heights tie, so no finite token survives. -/
theorem rightCell_template_is_empty :
    ∃ T : MatrixPresentation.SliceBarcodeTemplate 1 1,
      T.finiteTokens = 0 ∧ T.essentialLabels = 0 ∧
      ∀ q : ℝ × ℝ, (hq : 0 < q.1) →
        AffineSwitch.SameCell MatrixPresentationSliceTemplateExamples.boundaryMatrix.affineGradeSet
          (2, 0) q →
        let L := (PositiveAffineLine.slopeIntercept q.1 q.2 hq).val
        (∀ e ∈ T.finiteTokens,
          L.entrance
              (MatrixPresentationSliceTemplateExamples.boundaryMatrix.generatorGrade e.1) <
            L.entrance
              (MatrixPresentationSliceTemplateExamples.boundaryMatrix.relationGrade e.2)) ∧
        L.ordinarySliceBarcode
            MatrixPresentationSliceTemplateExamples.boundaryMatrix.toPresentation.presented
            MatrixPresentationSliceTemplateExamples.boundaryMatrix.finitelyPresented =
          T.toDiagram MatrixPresentationSliceTemplateExamples.boundaryMatrix L := by
  obtain ⟨T, hT⟩ :=
    MatrixPresentationSliceTemplateExamples.rightCell_has_fixed_template
  have hsample := hT (2, 0) (by norm_num) (AffineSwitch.SameCell.refl _ _)
  rcases hsample with ⟨hstrict, hbarcode⟩
  have hstrictLine : ∀ e ∈ T.finiteTokens,
      MatrixPresentationSliceTemplateExamples.rightLine.entrance
          (MatrixPresentationSliceTemplateExamples.boundaryMatrix.generatorGrade e.1) <
        MatrixPresentationSliceTemplateExamples.rightLine.entrance
          (MatrixPresentationSliceTemplateExamples.boundaryMatrix.relationGrade e.2) := by
    simpa [MatrixPresentationSliceTemplateExamples.rightLine] using hstrict
  have hbarcodeLine :
      MatrixPresentationSliceTemplateExamples.rightLine.ordinarySliceBarcode
          MatrixPresentationSliceTemplateExamples.boundaryMatrix.toPresentation.presented
          MatrixPresentationSliceTemplateExamples.boundaryMatrix.finitelyPresented =
        T.toDiagram MatrixPresentationSliceTemplateExamples.boundaryMatrix
          MatrixPresentationSliceTemplateExamples.rightLine := by
    simpa [MatrixPresentationSliceTemplateExamples.rightLine] using hbarcode
  have hactual : T.toDiagram MatrixPresentationSliceTemplateExamples.boundaryMatrix
      MatrixPresentationSliceTemplateExamples.rightLine = Diagram.empty :=
    hbarcodeLine.symm.trans
      MatrixPresentationSliceTemplateExamples.rightCell_actual_ordinaryDiagram
  have hFin : T.finiteTokens = 0 := by
    apply Multiset.eq_zero_iff_forall_notMem.mpr
    intro e he
    have h := hstrictLine e he
    rcases e with ⟨j, i⟩
    fin_cases j
    fin_cases i
    rw [rightGenerator_height, rightRelation_height] at h
    exact (lt_irrefl 2) h
  have hcardDiagram :
      (T.toDiagram MatrixPresentationSliceTemplateExamples.boundaryMatrix
        MatrixPresentationSliceTemplateExamples.rightLine).points.card = 0 := by
    rw [hactual]
    simp [Diagram.empty, orderedQ]
  have hcardPair := template_points_card T
    MatrixPresentationSliceTemplateExamples.boundaryMatrix
    MatrixPresentationSliceTemplateExamples.rightLine hstrictLine
  have hEss : T.essentialLabels.card = 0 := by
    rw [hcardPair, hFin] at hcardDiagram
    omega
  have hlabelsEmpty : T.essentialLabels = 0 := Multiset.card_eq_zero.mp hEss
  exact ⟨T, hFin, hlabelsEmpty, hT⟩

end TDA.Persistence.MatrixPresentationSliceTemplateTokenExamples
