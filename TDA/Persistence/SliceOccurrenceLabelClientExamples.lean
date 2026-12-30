import TDA.Persistence.MatrixPresentationSliceActiveCost
import TDA.Persistence.MatrixPresentationSliceTemplateLabels
import TDA.Persistence.MatrixPresentationOrdinaryBarcodeTransport
import TDA.Persistence.MatrixPresentationIntervalExamples
import TDA.Persistence.AffineLineSlopeInterceptEntrance
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

set_option autoImplicit false

namespace TDA.Persistence.SliceOccurrenceLabelClientExamples

open TDA.Persistence

private def clientGeneratorGrade : Fin 2 → ℝ := fun _ => 0

private def clientLeftRelationGrade : Fin 2 → ℝ := fun i => if i = 0 then 1 else 3

private def clientRightRelationGrade : Fin 2 → ℝ := fun i => if i = 0 then 2 else 1

private def clientLeftPresentation : MatrixPresentation ℚ (Fin 2 → ℝ) 1 1 where
  generatorGrade := fun _ => clientGeneratorGrade
  relationGrade := fun _ => clientLeftRelationGrade
  coefficients := fun _ _ => 1
  support := by
    intro i j hij a
    fin_cases a <;> norm_num [clientGeneratorGrade, clientLeftRelationGrade]

private def clientRightPresentation : MatrixPresentation ℚ (Fin 2 → ℝ) 1 1 where
  generatorGrade := fun _ => clientGeneratorGrade
  relationGrade := fun _ => clientRightRelationGrade
  coefficients := fun _ _ => 1
  support := by
    intro i j hij a
    fin_cases a <;> norm_num [clientGeneratorGrade, clientRightRelationGrade]

private noncomputable def clientLine (p : ℝ × ℝ) (hp : 0 < p.1) : PositiveAffineLine 2 :=
  (PositiveAffineLine.slopeIntercept p.1 p.2 hp).val

/-- The client's generator-relation labels whose entrance heights are strictly
ordered on the line `L`. -/
private abbrev ActiveLabel (X : MatrixPresentation ℚ (Fin 2 → ℝ) 1 1)
    (L : PositiveAffineLine 2) :=
  {e : Fin 1 × Fin 1 //
    L.entrance (X.generatorGrade e.1) < L.entrance (X.relationGrade e.2)}

private theorem clientLine_entrance_lt (p : ℝ × ℝ) (hp : 0 < p.1)
    (z w : Fin 2 → ℝ) (h0 : z 0 < w 0) (h1 : z 1 < w 1) :
    (clientLine p hp).entrance z < (clientLine p hp).entrance w := by
  unfold clientLine
  rw [PositiveAffineLine.slopeIntercept_entrance, PositiveAffineLine.slopeIntercept_entrance]
  have hscale : 0 < max 1 p.1 / p.1 := div_pos (lt_max_of_lt_left one_pos) hp
  apply sub_lt_sub_right
  apply mul_lt_mul_of_pos_left _ hscale
  apply max_lt
  · exact lt_max_of_lt_left (mul_lt_mul_of_pos_left h0 hp)
  · exact lt_max_of_lt_right (by linarith)

private theorem left_active (p : ℝ × ℝ) (hp : 0 < p.1) (e : Fin 1 × Fin 1) :
    (clientLine p hp).entrance (clientLeftPresentation.generatorGrade e.1) <
      (clientLine p hp).entrance (clientLeftPresentation.relationGrade e.2) :=
  clientLine_entrance_lt p hp _ _
    (by norm_num [clientLeftPresentation, clientGeneratorGrade, clientLeftRelationGrade])
    (by norm_num [clientLeftPresentation, clientGeneratorGrade, clientLeftRelationGrade])

private theorem right_active (p : ℝ × ℝ) (hp : 0 < p.1) (e : Fin 1 × Fin 1) :
    (clientLine p hp).entrance (clientRightPresentation.generatorGrade e.1) <
      (clientLine p hp).entrance (clientRightPresentation.relationGrade e.2) :=
  clientLine_entrance_lt p hp _ _
    (by norm_num [clientRightPresentation, clientGeneratorGrade, clientRightRelationGrade])
    (by norm_num [clientRightPresentation, clientGeneratorGrade, clientRightRelationGrade])

private theorem activeLabel_univ (X : MatrixPresentation ℚ (Fin 2 → ℝ) 1 1)
    (L : PositiveAffineLine 2)
    (h : L.entrance (X.generatorGrade 0) < L.entrance (X.relationGrade 0)) :
    (Finset.univ : Finset (ActiveLabel X L)).val = {⟨(0, 0), h⟩} := by
  have hu : (Finset.univ : Finset (ActiveLabel X L)) = {⟨(0, 0), h⟩} :=
    Finset.eq_singleton_iff_unique_mem.mpr
      ⟨Finset.mem_univ _, fun x _ => Subtype.ext (Subsingleton.elim _ _)⟩
  rw [hu]
  rfl

private theorem activeLabel_card (X : MatrixPresentation ℚ (Fin 2 → ℝ) 1 1)
    (L : PositiveAffineLine 2)
    (h : L.entrance (X.generatorGrade 0) < L.entrance (X.relationGrade 0)) :
    Fintype.card (ActiveLabel X L) = 1 :=
  Fintype.card_eq_one_iff.mpr
    ⟨⟨(0, 0), h⟩, fun _ => Subtype.ext (Subsingleton.elim _ _)⟩

/-- On a line where its generator enters strictly before its relation, a
one-by-one presentation with unit coefficient has the single finite bar between
the two entrance heights. The proof regrades the public interval fixture. -/
private theorem unit_finitePart_sliceBarcode
    (X : MatrixPresentation ℚ (Fin 2 → ℝ) 1 1) (hX : X.coefficients = fun _ _ => 1)
    (L : PositiveAffineLine 2)
    (h : L.entrance (X.generatorGrade 0) < L.entrance (X.relationGrade 0)) :
    finitePart
        (L.ordinarySliceBarcode X.toPresentation.presented X.finitelyPresented).points =
      {(L.entrance (X.generatorGrade 0), L.entrance (X.relationGrade 0))} := by
  set a := L.entrance (X.generatorGrade 0) with ha
  set b := L.entrance (X.relationGrade 0) with hb
  let φ : ℝ ≃o ℝ := (OrderIso.mulLeft₀ (b - a) (sub_pos.mpr h)).trans (OrderIso.addRight a)
  have hφ0 : φ 0 = a := by simp [φ]
  have hφ1 : φ 1 = b := by simp [φ]
  have hreg : X.regrade L.entranceOrderHom L.entranceOrderHom.monotone =
      MatrixPresentationIntervalExamples.oneBarMatrix.regrade
        φ.toOrderEmbedding.toOrderHom φ.monotone := by
    rcases X with ⟨xg, xr, xc, xs⟩
    dsimp only at hX
    subst hX
    simp only [MatrixPresentation.regrade]
    congr 1
    · funext j
      fin_cases j
      exact hφ0.symm
    · funext i
      fin_cases i
      exact hφ1.symm
  rw [L.ordinarySliceBarcode_eq_matrixRegradeBarcode X, hreg,
    MatrixPresentation.ordinaryBarcode_regrade_orderIso,
    MatrixPresentationIntervalExamples.actual_interval_matrix_barcode, Diagram.map_points]
  have hdeath : WithTop.map φ.toOrderEmbedding (1 : WithTop ℝ) = (b : WithTop ℝ) := by
    rw [← WithTop.coe_one, WithTop.map_coe]
    exact congrArg _ hφ1
  simp only [MatrixPresentationIntervalExamples.finiteIntervalDiagram, Multiset.map_singleton,
    hdeath]
  rw [show φ.toOrderEmbedding 0 = a from hφ0]
  rfl

/-- The active labels of a client side list the returned template's finite
tokens, by the public label bridge. -/
private theorem activeLabels_eq_finiteTokens
    (X : MatrixPresentation ℚ (Fin 2 → ℝ) 1 1) (hX : X.coefficients = fun _ _ => 1)
    (T : MatrixPresentation.SliceBarcodeTemplate 1 1) (L : PositiveAffineLine 2)
    (hstrict : ∀ e ∈ T.finiteTokens,
      L.entrance (X.generatorGrade e.1) < L.entrance (X.relationGrade e.2))
    (hT : L.ordinarySliceBarcode X.toPresentation.presented X.finitelyPresented =
      T.toDiagram X L)
    (h : L.entrance (X.generatorGrade 0) < L.entrance (X.relationGrade 0)) :
    (Finset.univ : Finset (ActiveLabel X L)).val.map Subtype.val = T.finiteTokens := by
  apply T.finiteTokens_eq_of_finitePart X L hstrict Subtype.val (fun a => a.2)
    (fun x _ y _ _ => Subsingleton.elim x y)
  rw [← hT, unit_finitePart_sliceBarcode X hX L h, activeLabel_univ X L h]
  rfl

/-- The returned matching, reindexed to the client's own active generator-relation
labels at `p`, keeps its cost equal to the actual ordinary bottleneck at both
parameters of one joint sign cell. The same reindexing equivalences, which
preserve each label, serve at `q`, where the `p`-active labels remain active. -/
private theorem reindexed_active_matching_cost_at_two_lines
    (p q : ℝ × ℝ) (hp : 0 < p.1) (hq : 0 < q.1)
    (hcell : AffineSwitch.SameCell
      (clientLeftPresentation.affineGradeSet ∪ clientRightPresentation.affineGradeSet) p q) :
    ∃ TX : MatrixPresentation.SliceBarcodeTemplate 1 1,
    ∃ TY : MatrixPresentation.SliceBarcodeTemplate 1 1,
    ∃ M : OccurrenceMatching TX.finiteTokens TY.finiteTokens
      TX.essentialLabels TY.essentialLabels,
    ∃ eLeft : ActiveLabel clientLeftPresentation (clientLine p hp) ≃ TX.finiteTokens,
    ∃ eRight : ActiveLabel clientRightPresentation (clientLine p hp) ≃ TY.finiteTokens,
      Fintype.card (ActiveLabel clientLeftPresentation (clientLine p hp)) = 1 ∧
      Fintype.card (ActiveLabel clientRightPresentation (clientLine p hp)) = 1 ∧
      (∀ e, (eLeft e).1 = e.1) ∧ (∀ e, (eRight e).1 = e.1) ∧
      (∀ e : ActiveLabel clientLeftPresentation (clientLine p hp),
        (clientLine q hq).entrance (clientLeftPresentation.generatorGrade e.1.1) <
          (clientLine q hq).entrance (clientLeftPresentation.relationGrade e.1.2)) ∧
      (∀ e : ActiveLabel clientRightPresentation (clientLine p hp),
        (clientLine q hq).entrance (clientRightPresentation.generatorGrade e.1.1) <
          (clientLine q hq).entrance (clientRightPresentation.relationGrade e.1.2)) ∧
      (let M' := M.relabel eLeft eRight
          (Equiv.refl TX.essentialLabels) (Equiv.refl TY.essentialLabels);
        (let Lp := clientLine p hp;
          M'.cost
              (fun e : ActiveLabel clientLeftPresentation (clientLine p hp) =>
                (Lp.entrance (clientLeftPresentation.generatorGrade e.1.1),
                  Lp.entrance (clientLeftPresentation.relationGrade e.1.2)))
              (fun e : ActiveLabel clientRightPresentation (clientLine p hp) =>
                (Lp.entrance (clientRightPresentation.generatorGrade e.1.1),
                  Lp.entrance (clientRightPresentation.relationGrade e.1.2)))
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
          M'.cost
              (fun e : ActiveLabel clientLeftPresentation (clientLine p hp) =>
                (Lq.entrance (clientLeftPresentation.generatorGrade e.1.1),
                  Lq.entrance (clientLeftPresentation.relationGrade e.1.2)))
              (fun e : ActiveLabel clientRightPresentation (clientLine p hp) =>
                (Lq.entrance (clientRightPresentation.generatorGrade e.1.1),
                  Lq.entrance (clientRightPresentation.relationGrade e.1.2)))
              (fun i : TX.essentialLabels =>
                Lq.entrance (clientLeftPresentation.generatorGrade i.1))
              (fun j : TY.essentialLabels =>
                Lq.entrance (clientRightPresentation.generatorGrade j.1)) =
            bottleneck
              (Lq.ordinarySliceBarcode clientLeftPresentation.toPresentation.presented
                clientLeftPresentation.finitelyPresented)
              (Lq.ordinarySliceBarcode clientRightPresentation.toPresentation.presented
                clientRightPresentation.finitelyPresented))) := by
  have hEss :
      Module.finrank ℚ clientLeftPresentation.coefficientCokernel =
        Module.finrank ℚ clientRightPresentation.coefficientCokernel := by
    rfl
  obtain ⟨TX, TY, M, hTemplates, hMatching, -⟩ :=
    MatrixPresentation.weightedSliceBottleneck_active_cost_on_cell
      clientLeftPresentation clientRightPresentation p hp hEss
  have hTp := hTemplates p hp (AffineSwitch.SameCell.refl _ _)
  have hTq := hTemplates q hq hcell
  have hLeft := activeLabels_eq_finiteTokens clientLeftPresentation rfl TX
    (clientLine p hp) hTp.1.1 hTp.1.2 (left_active p hp (0, 0))
  have hRight := activeLabels_eq_finiteTokens clientRightPresentation rfl TY
    (clientLine p hp) hTp.2.1 hTp.2.2 (right_active p hp (0, 0))
  let eLeft := TX.finiteTokenEquiv Subtype.val hLeft
  let eRight := TY.finiteTokenEquiv Subtype.val hRight
  have hlabLeft : ∀ e, (eLeft e).1 = e.1 := TX.finiteTokenEquiv_label Subtype.val hLeft
  have hlabRight : ∀ e, (eRight e).1 = e.1 := TY.finiteTokenEquiv_label Subtype.val hRight
  refine ⟨TX, TY, M, eLeft, eRight,
    activeLabel_card _ _ (left_active p hp (0, 0)),
    activeLabel_card _ _ (right_active p hp (0, 0)), hlabLeft, hlabRight, ?_, ?_, ?_⟩
  · intro e
    have h := hTq.1.1 (eLeft e).1 (Multiset.coe_mem)
    rw [hlabLeft e] at h
    exact h
  · intro e
    have h := hTq.2.1 (eRight e).1 (Multiset.coe_mem)
    rw [hlabRight e] at h
    exact h
  · have hcost (q : ℝ × ℝ) (hq : 0 < q.1)
        (hqcell : AffineSwitch.SameCell
          (clientLeftPresentation.affineGradeSet ∪ clientRightPresentation.affineGradeSet) p q) :
        let L := clientLine q hq
        (M.relabel eLeft eRight
            (Equiv.refl TX.essentialLabels) (Equiv.refl TY.essentialLabels)).cost
            (fun e : ActiveLabel clientLeftPresentation (clientLine p hp) =>
              (L.entrance (clientLeftPresentation.generatorGrade e.1.1),
                L.entrance (clientLeftPresentation.relationGrade e.1.2)))
            (fun e : ActiveLabel clientRightPresentation (clientLine p hp) =>
              (L.entrance (clientRightPresentation.generatorGrade e.1.1),
                L.entrance (clientRightPresentation.relationGrade e.1.2)))
            (fun i : TX.essentialLabels =>
              L.entrance (clientLeftPresentation.generatorGrade i.1))
            (fun j : TY.essentialLabels =>
              L.entrance (clientRightPresentation.generatorGrade j.1)) =
          bottleneck
            (L.ordinarySliceBarcode clientLeftPresentation.toPresentation.presented
              clientLeftPresentation.finitelyPresented)
            (L.ordinarySliceBarcode clientRightPresentation.toPresentation.presented
              clientRightPresentation.finitelyPresented) := by
      intro L
      let x : TX.finiteTokens → ℝ × ℝ := fun i =>
        (L.entrance (clientLeftPresentation.generatorGrade i.1.1),
          L.entrance (clientLeftPresentation.relationGrade i.1.2))
      let y : TY.finiteTokens → ℝ × ℝ := fun j =>
        (L.entrance (clientRightPresentation.generatorGrade j.1.1),
          L.entrance (clientRightPresentation.relationGrade j.1.2))
      have hx : (fun e : ActiveLabel clientLeftPresentation (clientLine p hp) =>
          (L.entrance (clientLeftPresentation.generatorGrade e.1.1),
            L.entrance (clientLeftPresentation.relationGrade e.1.2))) = x ∘ eLeft := by
        funext e
        simp only [Function.comp_apply, x, hlabLeft e]
      have hy : (fun e : ActiveLabel clientRightPresentation (clientLine p hp) =>
          (L.entrance (clientRightPresentation.generatorGrade e.1.1),
            L.entrance (clientRightPresentation.relationGrade e.1.2))) = y ∘ eRight := by
        funext e
        simp only [Function.comp_apply, y, hlabRight e]
      rw [hx, hy]
      exact (OccurrenceMatching.cost_relabel eLeft eRight
        (Equiv.refl TX.essentialLabels) (Equiv.refl TY.essentialLabels) M x y
        (fun i : TX.essentialLabels => L.entrance (clientLeftPresentation.generatorGrade i.1))
        (fun j : TY.essentialLabels =>
          L.entrance (clientRightPresentation.generatorGrade j.1))).trans
        (hMatching q hq hqcell)
    exact ⟨hcost p hp (AffineSwitch.SameCell.refl _ _), hcost q hq hcell⟩

private def repeatedTokenTemplate : MatrixPresentation.SliceBarcodeTemplate 1 1 where
  finiteTokens := Multiset.replicate 2 ((0, 0) : Fin 1 × Fin 1)
  essentialLabels := 0

private def repeatedClientLabel (_ : Fin 2) : Fin 1 × Fin 1 := (0, 0)

example :
    ∃ hlabels : (Finset.univ : Finset (Fin 2)).val.map repeatedClientLabel =
      repeatedTokenTemplate.finiteTokens,
      ∀ i : Fin 2,
        (repeatedTokenTemplate.finiteTokenEquiv repeatedClientLabel hlabels i).1 =
          repeatedClientLabel i := by
  let hlabels : (Finset.univ : Finset (Fin 2)).val.map repeatedClientLabel =
      repeatedTokenTemplate.finiteTokens := by decide
  refine ⟨hlabels, ?_⟩
  intro i
  exact repeatedTokenTemplate.finiteTokenEquiv_label repeatedClientLabel hlabels i

end TDA.Persistence.SliceOccurrenceLabelClientExamples
