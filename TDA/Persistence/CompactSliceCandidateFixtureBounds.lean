import TDA.Persistence.CompactSliceCandidateSemantics
import TDA.Persistence.CompactSliceChartBoundaryValue
import TDA.Persistence.CompactSliceChartDegenerateValue
import TDA.Persistence.CompactSliceChartF2CenterValue
import TDA.Persistence.CompactSliceChartF2AxisValue
import Mathlib.Tactic.NormNum

set_option autoImplicit false

namespace TDA.Persistence

open scoped Classical ENNReal

private theorem compactSliceZeroPresentation_barcode_empty
    (X : MatrixPresentation (ZMod 2) (Fin 2 → ℝ) 0 0)
    (p : CompactSliceParameter) (q : ℝ) :
    (compactSliceRegrade X p q).ordinaryBarcode = Diagram.empty := by
  apply Diagram.ext
  apply Multiset.eq_zero_iff_forall_notMem.mpr
  intro z hz
  obtain ⟨⟨j, _⟩, _⟩ :=
    (compactSliceRegrade X p q).ordinaryBarcode_endpoint_labels z hz
  exact Fin.elim0 j

private theorem compactSliceFiniteOccurrence_mem_points
    (D : Diagram ℝ) (z : D.finiteOccurrences) :
    (z.1.1, (z.1.2 : WithTop ℝ)) ∈ D.points := by
  have hcount : 0 < (finitePart D.points).count z.1 :=
    Nat.lt_of_le_of_lt (Nat.zero_le _) z.2.isLt
  have hz : z.1 ∈ finitePart D.points := Multiset.count_pos.mp hcount
  rcases (Multiset.mem_filterMap _ _).mp hz with ⟨w, hw, hmap⟩
  cases hdeath : w.2 with
  | top => simp [finitePart, hdeath] at hmap
  | coe d =>
      have hpair : (w.1, d) = z.1 := by
        simpa [finitePart, hdeath] using hmap
      have hfirst : w.1 = z.1.1 := by
        exact congrArg Prod.fst hpair
      have hsecond : d = z.1.2 := by
        exact congrArg Prod.snd hpair
      rw [← hfirst, ← hsecond, ← hdeath]
      exact hw

private theorem compactSliceFiniteOccurrence_endpoint_labels
    {g r : ℕ} (X : MatrixPresentation (ZMod 2) ℝ g r)
    (z : X.ordinaryBarcode.finiteOccurrences) :
    ∃ j : Fin g, ∃ i : Fin r,
      z.1.1 = X.generatorGrade j ∧ z.1.2 = X.relationGrade i := by
  have hz := compactSliceFiniteOccurrence_mem_points X.ordinaryBarcode z
  obtain ⟨⟨j, hj⟩, hdeath⟩ :=
    X.ordinaryBarcode_endpoint_labels (z.1.1, (z.1.2 : WithTop ℝ)) hz
  rcases hdeath with htop | ⟨i, hi⟩
  · have htop' : (z.1.2 : WithTop ℝ) = ⊤ := htop
    simp at htop'
  · have hi' : (z.1.2 : WithTop ℝ) = (X.relationGrade i : WithTop ℝ) := by
      simpa using hi
    exact ⟨j, i, by simpa using hj, WithTop.coe_injective hi'⟩

private theorem abs_max_left_shift_le (a b s : ℝ) (hs : 0 ≤ s) :
    |max (a + s) b - max a b| ≤ s := by
  have hmono : max a b ≤ max (a + s) b :=
    max_le_max (by linarith) le_rfl
  have hupper : max (a + s) b ≤ max a b + s := by
    apply max_le
    · linarith [le_max_left a b]
    · linarith [le_max_right a b]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem abs_max_right_shift_le (a b s : ℝ) (hs : 0 ≤ s) :
    |max a (b + s) - max a b| ≤ s := by
  have hmono : max a b ≤ max a (b + s) :=
    max_le_max le_rfl (by linarith)
  have hupper : max a (b + s) ≤ max a b + s := by
    apply max_le
    · linarith [le_max_left a b]
    · linarith [le_max_right a b]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem f2SharedRelation_finiteOccurrence_gap
    (p : CompactSliceParameter) (q : ℝ)
    (z : (compactSliceRegrade f2SharedRelationPresentation p q).ordinaryBarcode.finiteOccurrences) :
    |z.1.2 - z.1.1| ≤ compactSliceNormalization p.1 := by
  obtain ⟨j, i, hb, hd⟩ := compactSliceFiniteOccurrence_endpoint_labels
    (compactSliceRegrade f2SharedRelationPresentation p q) z
  rw [hb, hd]
  fin_cases j
  fin_cases i
  · have hbound :
        |compactSliceHeight (f2SharedRelationPresentation.relationGrade 0) p.1 q -
          compactSliceHeight (f2SharedRelationPresentation.generatorGrade 0) p.1 q| ≤ p.1 := by
      simpa [f2SharedRelationPresentation, compactSliceHeight] using
        abs_max_left_shift_le 0 (-q) p.1 p.2.1
    have hA : p.1 ≤ compactSliceNormalization p.1 := le_max_left _ _
    simpa [compactSliceRegrade_generatorGrade, compactSliceRegrade_relationGrade] using
      hbound.trans hA
  · have hbound :
        |compactSliceHeight (f2SharedRelationPresentation.relationGrade 1) p.1 q -
          compactSliceHeight (f2SharedRelationPresentation.generatorGrade 0)
            p.1 q| ≤ 1 - p.1 := by
      have hrel : compactSliceHeight
          (f2SharedRelationPresentation.relationGrade 1) p.1 q =
          max 0 ((-q) + (1 - p.1)) := by
        simp [f2SharedRelationPresentation, compactSliceHeight]
        congr 1
        ring
      have hgen : compactSliceHeight
          (f2SharedRelationPresentation.generatorGrade 0) p.1 q = max 0 (-q) := by
        simp [f2SharedRelationPresentation, compactSliceHeight]
      rw [hrel, hgen]
      exact abs_max_right_shift_le 0 (-q) (1 - p.1)
        (sub_nonneg.mpr p.2.2)
    have hA : 1 - p.1 ≤ compactSliceNormalization p.1 := le_max_right _ _
    simpa [compactSliceRegrade_generatorGrade, compactSliceRegrade_relationGrade] using
      hbound.trans hA

private theorem boundaryDeletion_finiteOccurrence_gap
    (p : CompactSliceParameter) (q : ℝ)
    (z : (compactSliceRegrade boundaryDeletionPresentation p q).ordinaryBarcode.finiteOccurrences) :
    |z.1.2 - z.1.1| ≤ 2 * (1 - p.1) := by
  obtain ⟨j, i, hb, hd⟩ := compactSliceFiniteOccurrence_endpoint_labels
    (compactSliceRegrade boundaryDeletionPresentation p q) z
  rw [hb, hd]
  fin_cases j
  fin_cases i
  · convert (abs_max_right_shift_le 0 (-q) (2 * (1 - p.1))
      (mul_nonneg (by norm_num) (sub_nonneg.mpr p.2.2))) using 1
    simp [compactSliceRegrade_generatorGrade, compactSliceRegrade_relationGrade,
      boundaryDeletionPresentation, compactSliceHeight]
    ring_nf

private theorem boundaryDeletionSwapped_finiteOccurrence_gap
    (p : CompactSliceParameter) (q : ℝ)
    (z : (compactSliceRegrade boundaryDeletionSwappedPresentation
      p q).ordinaryBarcode.finiteOccurrences) :
    |z.1.2 - z.1.1| ≤ 2 * p.1 := by
  obtain ⟨j, i, hb, hd⟩ := compactSliceFiniteOccurrence_endpoint_labels
    (compactSliceRegrade boundaryDeletionSwappedPresentation p q) z
  rw [hb, hd]
  fin_cases j
  fin_cases i
  · convert (abs_max_left_shift_le 0 (-q) (2 * p.1)
      (mul_nonneg (by norm_num) p.2.1)) using 1
    simp [compactSliceRegrade_generatorGrade, compactSliceRegrade_relationGrade,
      boundaryDeletionSwappedPresentation, compactSliceHeight]
    ring_nf

private theorem compactSliceChartValue_le_of_gap
    {C : ℝ}
    {g r : ℕ} (X : MatrixPresentation (ZMod 2) (Fin 2 → ℝ) 0 0)
    (Y : MatrixPresentation (ZMod 2) (Fin 2 → ℝ) g r)
    (hgap : ∀ (p : CompactSliceParameter) (q : ℝ)
      (z : (compactSliceRegrade Y p q).ordinaryBarcode.finiteOccurrences),
        |z.1.2 - z.1.1| ≤ 2 * compactSliceNormalization p.1 * C)
    (hCoker : Module.finrank (ZMod 2) Y.coefficientCokernel = 0)
    : ∀ p q, compactSliceChartValue X Y p q ≤ ENNReal.ofReal C := by
  intro p q
  let Z := compactSliceRegrade Y p q
  have hzero : (compactSliceRegrade X p q).ordinaryBarcode = Diagram.empty :=
    compactSliceZeroPresentation_barcode_empty X p q
  have hcoker : Module.finrank (ZMod 2) Z.coefficientCokernel = 0 := by
    change Module.finrank (ZMod 2) Y.coefficientCokernel = 0
    exact hCoker
  have hess : essentialPart Z.ordinaryBarcode.points = 0 := by
    apply Multiset.card_eq_zero.mp
    rw [Z.ordinaryBarcode_essential_count]
    exact hcoker
  have hcost (z : Z.ordinaryBarcode.finiteOccurrences) :
      diagonalCost z.1 ≤ ENNReal.ofReal (compactSliceNormalization p.1 * C) := by
    unfold diagonalCost
    have hbound := hgap p q z
    have hdiv : |z.1.2 - z.1.1| / 2 ≤ compactSliceNormalization p.1 * C := by
      have := div_le_div_of_nonneg_right hbound (by norm_num : (0 : ℝ) ≤ 2)
      nlinarith
    exact ENNReal.ofReal_le_ofReal hdiv
  have hbottleneck : bottleneck Z.ordinaryBarcode Diagram.empty ≤
      ENNReal.ofReal (compactSliceNormalization p.1 * C) := by
    change bottleneck Z.ordinaryBarcode
      (orderedQ 0 0 ((Fin.elim0 : Fin 0 → ℝ × ℝ), (Fin.elim0 : Fin 0 → ℝ))) ≤ _
    rw [bottleneck_finite_only_empty Z.ordinaryBarcode hess]
    exact Finset.sup_le fun z _ => hcost z
  have hnorm : 0 < compactSliceNormalization p.1 :=
    lt_of_lt_of_le (by norm_num) (compactSliceNormalization_ge_half p)
  have hcancel : (ENNReal.ofReal (compactSliceNormalization p.1))⁻¹ *
      ENNReal.ofReal (compactSliceNormalization p.1 * C) = ENNReal.ofReal C := by
    rw [← ENNReal.ofReal_inv_of_pos hnorm,
      ← ENNReal.ofReal_mul (by positivity : 0 ≤ (compactSliceNormalization p.1)⁻¹)]
    congr 1
    field_simp [ne_of_gt hnorm]
  unfold compactSliceChartValue
  rw [hzero, bottleneck_comm]
  exact le_trans
    (mul_le_mul_of_nonneg_left hbottleneck (by
      change (⊥ : ℝ≥0∞) ≤ _
      exact bot_le)) (le_of_eq hcancel)

/-- The shared-relation F₂ chart value is uniformly bounded by one half. -/
theorem f2SharedRelation_chartValue_le_half
    (p : CompactSliceParameter) (q : ℝ) :
    compactSliceChartValue f2ZeroPresentation f2SharedRelationPresentation p q ≤
      ENNReal.ofReal (1 / 2 : ℝ) := by
  apply compactSliceChartValue_le_of_gap f2ZeroPresentation f2SharedRelationPresentation
      (C := 1 / 2) ?_ f2SharedRelation_coefficientCokernel_finrank
  intro p q z
  have hgap := f2SharedRelation_finiteOccurrence_gap p q z
  calc
    |z.1.2 - z.1.1| ≤ compactSliceNormalization p.1 := hgap
    _ ≤ 2 * compactSliceNormalization p.1 * (1 / 2 : ℝ) := by nlinarith

/-- The left boundary deletion chart is uniformly bounded by one. -/
theorem boundaryDeletion_chartValue_le_one
    (p : CompactSliceParameter) (q : ℝ) :
    compactSliceChartValue boundaryZeroPresentation boundaryDeletionPresentation p q ≤ 1 := by
  have h := compactSliceChartValue_le_of_gap boundaryZeroPresentation boundaryDeletionPresentation
      (C := 1) (by
        intro p q z
        have hgap := boundaryDeletion_finiteOccurrence_gap p q z
        calc
          |z.1.2 - z.1.1| ≤ 2 * (1 - p.1) := hgap
          _ ≤ 2 * compactSliceNormalization p.1 * (1 : ℝ) := by
            have hnorm : 1 - p.1 ≤ compactSliceNormalization p.1 := le_max_right _ _
            nlinarith) boundaryDeletion_coefficientCokernel_finrank p q
  simpa using h

/-- The coordinate-swapped right boundary deletion chart is uniformly bounded by one. -/
theorem boundaryDeletionSwapped_chartValue_le_one
    (p : CompactSliceParameter) (q : ℝ) :
    compactSliceChartValue boundaryZeroPresentation
      boundaryDeletionSwappedPresentation p q ≤ 1 := by
  have h := compactSliceChartValue_le_of_gap boundaryZeroPresentation
      boundaryDeletionSwappedPresentation (C := 1) (by
        intro p q z
        have hgap := boundaryDeletionSwapped_finiteOccurrence_gap p q z
        calc
          |z.1.2 - z.1.1| ≤ 2 * p.1 := hgap
          _ ≤ 2 * compactSliceNormalization p.1 * (1 : ℝ) := by
            have hnorm : p.1 ≤ compactSliceNormalization p.1 := le_max_left _ _
            nlinarith) boundaryDeletionSwapped_coefficientCokernel_finrank p q
  simpa using h

end TDA.Persistence
