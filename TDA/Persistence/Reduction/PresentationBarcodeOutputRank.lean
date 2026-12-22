import TDA.Persistence.Reduction.PresentationBarcode
import TDA.Persistence.Reduction.PresentationBarcodePrefixMaps
import TDA.Persistence.Morse.ReducerDiagram

set_option autoImplicit false

namespace TDA.Persistence.Reduction.PresentationBarcode

open TDA.Persistence.Morse.ReducerDiagram
open TDA.Persistence.Reduction

variable {g r : ℕ} {k : Type*} [Field k] [DecidableEq k]

private theorem countP_finRange {m : ℕ} (f : Fin m → Bool) :
    (List.finRange m).countP f = (Finset.univ.filter fun j => f j = true).card := by
  rw [Finset.card_def, Finset.filter_val, Fin.univ_def, ← Multiset.countP_eq_card_filter]
  simp

/-- The executable diagram's slice count is the reducer's count of surviving
degree-zero pivot births and essential births. -/
theorem barcodeOutputDiagram_countP
    (A : Matrix (Fin r) (Fin g) k) (hg : Fin g → ℚ) (hr : Fin r → ℚ)
    {a b : ℝ} (hab : a ≤ b)
    (hD2 : blockDifferential A hg hr * blockDifferential A hg hr = 0)
    (hDstrict : StrictBoundary (blockDifferential A hg hr))
    (hDdegree : LowersDegree (eventDegree hg hr) (blockDifferential A hg hr)) :
    (barcodeOutputDiagram A hg hr).points.countP
      (fun q => q.1 ≤ a ∧ (b : WithTop ℝ) < q.2) =
      (deathSurvivorFinset (eventDegree hg hr)
        (reduced (blockDifferential A hg hr)) 0
        (eventStage hg hr a) (eventStage hg hr b)).card +
      (essentialSurvivorFinset (eventDegree hg hr)
        (reduced (blockDifferential A hg hr)) 0 (eventStage hg hr a)).card := by
  classical
  let D := blockDifferential A hg hr
  let R := reduced D
  have hinput := matrixReductionTrace_normalForm_input
    (eventDegree hg hr) D hD2 hDstrict hDdegree
  have hRdegree : LowersDegree (eventDegree hg hr) R := hinput.2.2.1
  have hlt : ∀ c p, eventRealGrade hg hr p ≤ c ↔ p.val < eventStage hg hr c :=
    fun c p => eventRealGrade_le_iff_lt_stage hg hr c p
  have hge : ∀ c (p : Fin (g + r)), c < eventRealGrade hg hr p ↔
      eventStage hg hr c ≤ p.val := fun c p => by
    rw [← not_le, hlt c p, not_lt]
  have hess := mem_essentialIndices D
  simp only [barcodeOutputDiagram, barcodeOutput_fst, barcodeOutput_snd,
    Multiset.map_coe, Multiset.coe_countP,
    Multiset.countP_add, List.countP_map]
  rw [finiteBars_eq_pivotPairs]
  rw [List.countP_filterMap]
  unfold pivotPairs
  rw [List.countP_filterMap, countP_finRange]
  rw [essentialBirths_eq_essentialIndices]
  rw [List.countP_filterMap]
  unfold essentialIndices at hess ⊢
  rw [List.countP_filter, countP_finRange]
  unfold deathSurvivorFinset essentialSurvivorFinset
  congr 1 <;> congr 1 <;> ext j <;>
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  · rcases h : columnPivot (R.col j) with _ | i
    · simp
    · have hPivot : R i j ≠ 0 := (columnPivot_some_iff (R.col j) i).mp h |>.1
      have hdeg := hRdegree i j hPivot
      generalize hi : (eventPositionEquiv hg hr).symm i = ei
      generalize hj : (eventPositionEquiv hg hr).symm j = ej
      cases ei with
      | inl birth =>
        cases ej with
        | inl rel => simp [eventDegree, hi, hj] at hdeg
        | inr rel =>
          have hgradeI : eventRealGrade hg hr i = (hg birth : ℝ) := by
            rw [eventRealGrade, hi]
            rfl
          have hgradeJ : eventRealGrade hg hr j = (hr rel : ℝ) := by
            rw [eventRealGrade, hj]
            rfl
          have hcutI : (hg birth : ℝ) ≤ a ↔ i.val < eventStage hg hr a := by
            rw [← hgradeI]
            exact hlt a i
          have hcutJ : b < (hr rel : ℝ) ↔ eventStage hg hr b ≤ j.val := by
            rw [← hgradeJ]
            exact hge b j
          have hcuts_strict :
              (i.val < eventStage hg hr a ∧ eventStage hg hr b ≤ j.val) →
                hg birth < hr rel := by
            rintro ⟨ha, hb⟩
            have hga : (hg birth : ℝ) ≤ a := hcutI.mpr ha
            have hgb : b < (hr rel : ℝ) := hcutJ.mpr hb
            exact_mod_cast (lt_of_le_of_lt (le_trans hga hab) hgb)
          by_cases hbar : hg birth < hr rel
          · simp [hbar, hi, hj, hcutI, hcutJ, eventDegree]
          · have hnotcuts : ¬ (i.val < eventStage hg hr a ∧
                eventStage hg hr b ≤ j.val) := fun hcuts => hbar (hcuts_strict hcuts)
            simp [hbar, hi, hj, hnotcuts, eventDegree]
      | inr rel =>
        cases ej <;> simp [eventDegree, hi, hj] at hdeg
  · have hessj := hess j
    simp only [List.mem_filter, List.mem_finRange, true_and] at hessj
    generalize hj : (eventPositionEquiv hg hr).symm j = ej
    cases ej with
    | inl birth =>
        have hjpos : j = eventPositionEquiv hg hr (Sum.inl birth) := by
          have h := congrArg (eventPositionEquiv hg hr) hj
          simpa using h
        have hgrade : eventRealGrade hg hr j = (hg birth : ℝ) := by
          rw [hjpos, eventRealGrade]
          simp [eventHeight]
        have hcut : (hg birth : ℝ) ≤ a ↔ j.val < eventStage hg hr a := by
          rw [← hgrade]
          exact hlt a j
        simp only [Function.comp, Option.map_some, Option.getD_some,
          Bool.and_eq_true, decide_eq_true_eq] at hessj ⊢
        have hessj' :
            ((columnPivot ((reduced (blockDifferential A hg hr)).col j)).isNone = true ∧
              (!(pivotPairs (blockDifferential A hg hr)).any fun q => q.1 == j) = true) ↔
              IsEssential (reduced (blockDifferential A hg hr)) j := by
          simpa [D] using hessj
        rw [hcut, hessj']
        simp [eventDegree, hj]
        constructor
        · rintro ⟨hstage, hbar⟩
          exact ⟨hbar, hstage⟩
        · rintro ⟨hbar, hstage⟩
          exact ⟨hstage, hbar⟩
    | inr rel =>
        simp [Option.map_none, Option.getD_none, eventDegree, hj]

end TDA.Persistence.Reduction.PresentationBarcode
