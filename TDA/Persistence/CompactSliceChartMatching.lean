import TDA.Persistence.CompactSliceChart
import TDA.Persistence.AffineSliceMatching
import TDA.Persistence.AffineLineSlopeInterceptCost
import TDA.Persistence.MatrixPresentationOrdinaryBarcodeTransport
import TDA.Persistence.DiagramBottleneckScaling
import TDA.Persistence.LogScaleScaling
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false

universe u

namespace TDA.Persistence

open scoped ENNReal

/-- The order isomorphism for a common positive affine change of barcode time. -/
noncomputable def compactChartAffineOrderIso (a b : ℝ) (ha : 0 < a) : ℝ ≃o ℝ :=
  (OrderIso.mulLeft₀ a ha).trans (OrderIso.addRight b)

/-- Bottleneck distance scales by the positive factor under a common affine
map of both diagrams; its common translation does not change any cost. -/
theorem bottleneck_affine_map (D E : Diagram ℝ) (a b : ℝ) (ha : 0 < a) :
    bottleneck (D.map (compactChartAffineOrderIso a b ha).toOrderEmbedding)
        (E.map (compactChartAffineOrderIso a b ha).toOrderEmbedding) =
      ENNReal.ofReal a * bottleneck D E := by
  have hD :
      D.map (compactChartAffineOrderIso a b ha).toOrderEmbedding =
        translateDiagram (D.scale a ha) b := by
    rw [translateDiagram_eq_map, Diagram.scale, Diagram.map_map]
    rfl
  have hE :
      E.map (compactChartAffineOrderIso a b ha).toOrderEmbedding =
        translateDiagram (E.scale a ha) b := by
    rw [translateDiagram_eq_map, Diagram.scale, Diagram.map_map]
    rfl
  rw [hD, hE, bottleneck_translateDiagram, bottleneck_scale]

namespace NormalizedAffineLine

/-- Every normalized positive affine line in two coordinates admits a
slope-intercept representation with positive slope. -/
theorem exists_slopeIntercept (L : NormalizedAffineLine 2) :
    ∃ m c, ∃ hm : 0 < m, L = PositiveAffineLine.slopeIntercept m c hm := by
  let P := L.val
  let s₀ := P.slope 0
  let s₁ := P.slope 1
  have hs₀ : 0 < s₀ := P.slope_pos 0
  have hs₁ : 0 < s₁ := P.slope_pos 1
  have hsup : Finset.univ.sup' Finset.univ_nonempty P.slope = 1 := L.property.1
  have hs₀_le : s₀ ≤ 1 := by
    calc
      s₀ ≤ Finset.univ.sup' Finset.univ_nonempty P.slope :=
        Finset.le_sup' P.slope (Finset.mem_univ 0)
      _ = 1 := hsup
  have hs₁_le : s₁ ≤ 1 := by
    calc
      s₁ ≤ Finset.univ.sup' Finset.univ_nonempty P.slope :=
        Finset.le_sup' P.slope (Finset.mem_univ 1)
      _ = 1 := hsup
  have hsup_le : Finset.univ.sup' Finset.univ_nonempty P.slope ≤ max s₀ s₁ := by
    apply (Finset.sup'_le_iff _ _).2
    intro i hi
    fin_cases i
    · exact le_max_left _ _
    · exact le_max_right _ _
  have hmax : max s₀ s₁ = 1 := by
    apply le_antisymm
    · exact max_le hs₀_le hs₁_le
    · simpa [hsup] using hsup_le
  let m := s₁ / s₀
  let c := P.offset 1 * (1 + m)
  have hm : 0 < m := div_pos hs₁ hs₀
  have hoff : P.offset 0 + P.offset 1 = 0 := by
    simpa [Fin.sum_univ_succ] using L.property.2
  have hoff₀ : P.offset 0 = -P.offset 1 := by linarith
  have hden : 1 + m ≠ 0 := ne_of_gt (by linarith)
  refine ⟨m, c, hm, ?_⟩
  apply Subtype.ext
  change P = (PositiveAffineLine.slopeIntercept m c hm).val
  apply PositiveAffineLine.ext
  · intro i
    fin_cases i
    · change P.offset 0 = (PositiveAffineLine.slopeIntercept m c hm).val.offset 0
      rw [PositiveAffineLine.slopeIntercept_offset_zero]
      dsimp [c]
      field_simp [hden]
      exact hoff₀
    · change P.offset 1 = (PositiveAffineLine.slopeIntercept m c hm).val.offset 1
      rw [PositiveAffineLine.slopeIntercept_offset_one]
      dsimp [c]
      field_simp [hden]
  · intro i
    fin_cases i
    · change P.slope 0 = (PositiveAffineLine.slopeIntercept m c hm).val.slope 0
      rw [PositiveAffineLine.slopeIntercept_slope_zero]
      rcases le_total s₀ s₁ with h₀₁ | h₁₀
      · have hs₁_eq : s₁ = 1 := by simpa [max_eq_right h₀₁] using hmax
        have hm_ge : 1 ≤ m := by
          dsimp [m]
          exact (one_le_div₀ hs₀).2 h₀₁
        rw [max_eq_right hm_ge]
        dsimp [m]
        rw [hs₁_eq]
        field_simp [ne_of_gt hs₀]
        ring
      · have hs₀_eq : s₀ = 1 := by simpa [max_eq_left h₁₀] using hmax
        have hm_le : m ≤ 1 := by
          dsimp [m]
          exact (div_le_one₀ hs₀).2 h₁₀
        rw [max_eq_left hm_le]
        change s₀ = (1 : ℝ) / 1
        rw [hs₀_eq]
        norm_num
    · change P.slope 1 = (PositiveAffineLine.slopeIntercept m c hm).val.slope 1
      rw [PositiveAffineLine.slopeIntercept_slope_one]
      rcases le_total s₀ s₁ with h₀₁ | h₁₀
      · have hs₁_eq : s₁ = 1 := by simpa [max_eq_right h₀₁] using hmax
        have hm_ge : 1 ≤ m := by
          dsimp [m]
          exact (one_le_div₀ hs₀).2 h₀₁
        rw [max_eq_right hm_ge]
        exact hs₁_eq.trans (div_self (ne_of_gt hm)).symm
      · have hs₀_eq : s₀ = 1 := by simpa [max_eq_left h₁₀] using hmax
        have hm_le : m ≤ 1 := by
          dsimp [m]
          exact (div_le_one₀ hs₀).2 h₁₀
        rw [max_eq_left hm_le]
        change s₁ = m / 1
        dsimp [m]
        rw [hs₀_eq, div_one]
        simp

end NormalizedAffineLine

private theorem compactSliceHeight_rescale (m c : ℝ) (hm : 0 < m)
    (z : Fin 2 → ℝ) :
    (1 + m) * compactSliceHeight z (m / (1 + m)) (c / (1 + m)) =
      max (m * z 0) (z 1 - c) := by
  have hden : 0 < 1 + m := by linarith
  have hbranch :
      1 - m / (1 + m) = 1 / (1 + m) := by
    field_simp [ne_of_gt hden]
    ring
  rw [compactSliceHeight, hbranch, mul_max_of_nonneg _ _ hden.le]
  congr 1 <;> field_simp [ne_of_gt hden] <;> ring

private theorem compactSliceRegrade_affine_eq
    {k : Type u} [Field k] {g r : ℕ}
    (X : MatrixPresentation k (Fin 2 → ℝ) g r)
    (m c : ℝ) (hm : 0 < m) (p : CompactSliceParameter) (q : ℝ)
    (hp : p.1 = m / (1 + m)) (hq : q = c / (1 + m))
    (a b : ℝ) (ha : 0 < a)
    (hheight : ∀ z : Fin 2 → ℝ,
      (PositiveAffineLine.slopeIntercept m c hm).val.entrance z =
        a * compactSliceHeight z p q + b) :
    (compactSliceRegrade X p q).regrade
        (compactChartAffineOrderIso a b ha).toOrderEmbedding.toOrderHom
        (compactChartAffineOrderIso a b ha).monotone =
      X.regrade
        (PositiveAffineLine.slopeIntercept m c hm).val.entranceOrderHom
        (PositiveAffineLine.slopeIntercept m c hm).val.entranceOrderHom.monotone := by
  cases X
  simp [compactSliceRegrade, MatrixPresentation.regrade,
    PositiveAffineLine.entranceOrderHom, compactSliceHeightOrderHom,
    compactChartAffineOrderIso]
  constructor
  · funext j
    simp [Function.comp_apply, hheight]
  · funext i
    simp [Function.comp_apply, hheight]

private theorem compactSliceChart_affine_scale
    (p : Set.Ioo (0 : ℝ) 1) (q : ℝ) :
    let m := p.1 / (1 - p.1)
    let c := q / (1 - p.1)
    let hm : 0 < m := div_pos p.2.1 (sub_pos.mpr p.2.2)
    let a := max 1 m / m * (1 + m)
    let A := compactSliceNormalization p.1
    ((PositiveAffineLine.slopeIntercept m c hm).val.minSlope : ℝ≥0∞) *
        ENNReal.ofReal a = (ENNReal.ofReal A)⁻¹ := by
  dsimp
  let m := p.1 / (1 - p.1)
  let c := q / (1 - p.1)
  have hm : 0 < m := div_pos p.2.1 (sub_pos.mpr p.2.2)
  let L := (PositiveAffineLine.slopeIntercept m c hm).val
  let a := max 1 m / m * (1 + m)
  let A := compactSliceNormalization p.1
  have hden : 0 < 1 + m := by linarith
  have hp : p.1 = m / (1 + m) := by
    dsimp [m]
    field_simp [ne_of_gt (sub_pos.mpr p.2.2)]
    ring
  have hAp : A = max 1 m / (1 + m) := by
    dsimp [A, compactSliceNormalization]
    rw [hp, show 1 - m / (1 + m) = 1 / (1 + m) by
      field_simp [ne_of_gt hden]; ring]
    calc
      max (m / (1 + m)) (1 / (1 + m)) = max m 1 / (1 + m) :=
        max_div_div_right hden.le m 1
      _ = max 1 m / (1 + m) := by rw [max_comm]
  have hminEN : (L.minSlope : ℝ≥0∞) =
      ENNReal.ofReal (min 1 m / max 1 m) := by
    rw [← ENNReal.ofReal_coe_nnreal]
    congr 1
    simpa [L] using PositiveAffineLine.slopeIntercept_minSlope m c hm
  have hA : 0 < A := lt_of_lt_of_le (by norm_num)
    (compactSliceNormalization_ge_half (compactSliceParameterOfOpen p))
  have hreal : min 1 m / max 1 m * a = A⁻¹ := by
    rw [hAp]
    dsimp [a]
    rcases le_total m 1 with hm1 | h1m
    · rw [max_eq_left hm1, min_eq_right hm1]
      field_simp [ne_of_gt hm, ne_of_gt hden]
      <;> ring_nf
    · rw [max_eq_right h1m, min_eq_left h1m]
      field_simp [ne_of_gt hm, ne_of_gt hden]
      <;> ring_nf
  rw [hminEN, ← ENNReal.ofReal_mul (by positivity :
      0 ≤ min 1 m / max 1 m), ← ENNReal.ofReal_inv_of_pos hA, hreal]

/-- On the open slope interval, the closed-chart value is exactly the
minimum-slope-weighted bottleneck of the actual slice barcodes. -/
theorem compactSliceChartValue_eq_weightedSliceBottleneck
    {k : Type u} [Field k] {g r g' r' : ℕ}
    (X : MatrixPresentation k (Fin 2 → ℝ) g r)
    (Y : MatrixPresentation k (Fin 2 → ℝ) g' r')
    (p : Set.Ioo (0 : ℝ) 1) (q : ℝ) :
    compactSliceChartValue X Y (compactSliceParameterOfOpen p) q =
    (PositiveAffineLine.slopeIntercept (p.1 / (1 - p.1))
        (q / (1 - p.1)) (div_pos p.2.1 (sub_pos.mpr p.2.2))).val.weightedSliceBottleneck
        X.toPresentation.presented Y.toPresentation.presented
        X.finitelyPresented Y.finitelyPresented := by
  let m := p.1 / (1 - p.1)
  let c := q / (1 - p.1)
  have hm : 0 < m := div_pos p.2.1 (sub_pos.mpr p.2.2)
  let L := (PositiveAffineLine.slopeIntercept m c hm).val
  let a := max 1 m / m * (1 + m)
  let b := -PositiveAffineLine.slopeInterceptConstant m c
  have ha : 0 < a := mul_pos
    (div_pos (lt_of_lt_of_le zero_lt_one (le_max_left 1 m)) hm)
    (by linarith)
  have hp : p.1 = m / (1 + m) := by
    dsimp [m]
    field_simp [ne_of_gt (sub_pos.mpr p.2.2)]
    ring
  have hq : q = c / (1 + m) := by
    dsimp [m, c]
    field_simp [ne_of_gt (sub_pos.mpr p.2.2)]
    ring
  have hheight : ∀ z : Fin 2 → ℝ,
      L.entrance z = a * compactSliceHeight z p.1 q + b := by
    intro z
    rw [PositiveAffineLine.slopeIntercept_entrance]
    rw [hp, hq, ← compactSliceHeight_rescale m c hm z]
    dsimp [L, a, b]
    ring
  have hX :
      (compactSliceRegrade X (compactSliceParameterOfOpen p) q).ordinaryBarcode.map
          (compactChartAffineOrderIso a b ha).toOrderEmbedding =
        (L.ordinarySliceBarcode X.toPresentation.presented X.finitelyPresented) := by
    rw [L.ordinarySliceBarcode_eq_matrixRegradeBarcode X]
    have hmat := compactSliceRegrade_affine_eq X m c hm
      (compactSliceParameterOfOpen p) q hp hq a b ha hheight
    rw [← MatrixPresentation.ordinaryBarcode_regrade_orderIso]
    exact congrArg MatrixPresentation.ordinaryBarcode hmat
  have hY :
      (compactSliceRegrade Y (compactSliceParameterOfOpen p) q).ordinaryBarcode.map
          (compactChartAffineOrderIso a b ha).toOrderEmbedding =
        (L.ordinarySliceBarcode Y.toPresentation.presented Y.finitelyPresented) := by
    rw [L.ordinarySliceBarcode_eq_matrixRegradeBarcode Y]
    have hmat := compactSliceRegrade_affine_eq Y m c hm
      (compactSliceParameterOfOpen p) q hp hq a b ha hheight
    rw [← MatrixPresentation.ordinaryBarcode_regrade_orderIso]
    exact congrArg MatrixPresentation.ordinaryBarcode hmat
  unfold compactSliceChartValue PositiveAffineLine.weightedSliceBottleneck
  rw [← hX, ← hY, bottleneck_affine_map]
  have hscale := compactSliceChart_affine_scale p q
  have hscale' :
      (L.minSlope : ℝ≥0∞) * ENNReal.ofReal a =
        (ENNReal.ofReal (compactSliceNormalization p.1))⁻¹ := by
    simpa [m, c, L, a, compactSliceParameterOfOpen] using hscale
  rw [← mul_assoc, hscale']
  simp [compactSliceParameterOfOpen]

/-- The normalized-line supremum is the supremum over positive slopes and
intercepts. -/
theorem sliceMatchingDistance_eq_slopeIntercept_sup
    {k : Type u} [Field k] {g r g' r' : ℕ}
    (X : MatrixPresentation k (Fin 2 → ℝ) g r)
    (Y : MatrixPresentation k (Fin 2 → ℝ) g' r') :
    sliceMatchingDistance X.toPresentation.presented Y.toPresentation.presented
        X.finitelyPresented Y.finitelyPresented =
      ⨆ m : {m : ℝ // 0 < m}, ⨆ c : ℝ,
        (PositiveAffineLine.slopeIntercept m.1 c m.2).val.weightedSliceBottleneck
          X.toPresentation.presented Y.toPresentation.presented
          X.finitelyPresented Y.finitelyPresented := by
  unfold sliceMatchingDistance
  apply le_antisymm
  · apply iSup_le
    intro L
    obtain ⟨m, c, hm, hL⟩ := NormalizedAffineLine.exists_slopeIntercept L
    rw [hL]
    exact le_iSup_of_le ⟨m, hm⟩ (le_iSup_of_le c le_rfl)
  · apply iSup_le
    intro m
    apply iSup_le
    intro c
    exact le_iSup_of_le (PositiveAffineLine.slopeIntercept m.1 c m.2) le_rfl

/-- The actual matching distance is the supremum of the compact-chart values
over the open slope interval and all shears. -/
theorem sliceMatchingDistance_eq_compactChart_open_sup
    {k : Type u} [Field k] {g r g' r' : ℕ}
    (X : MatrixPresentation k (Fin 2 → ℝ) g r)
    (Y : MatrixPresentation k (Fin 2 → ℝ) g' r') :
    sliceMatchingDistance X.toPresentation.presented Y.toPresentation.presented
        X.finitelyPresented Y.finitelyPresented =
      ⨆ p : Set.Ioo (0 : ℝ) 1, ⨆ q : ℝ,
        compactSliceChartValue X Y (compactSliceParameterOfOpen p) q := by
  rw [sliceMatchingDistance_eq_slopeIntercept_sup X Y]
  apply le_antisymm
  · apply iSup_le
    intro m
    apply iSup_le
    intro c
    let x := compactChartToPlane m.1 c
    have hx : compactChartFromPlane x.1 x.2 = (m.1, c) := by
      simpa [x] using compactChartFromPlane_toPlane m.1 c m.2
    have hmpos : 0 < (m : ℝ) := m.2
    have hden : 0 < 1 + (m : ℝ) := by linarith
    have hx₁ : x.1 ∈ Set.Ioo (0 : ℝ) 1 := by
      dsimp [x, compactChartToPlane]
      constructor
      · exact div_pos hmpos hden
      · rw [div_lt_one hden]
        linarith
    let p : Set.Ioo (0 : ℝ) 1 := ⟨x.1, hx₁⟩
    have hm : x.1 / (1 - x.1) = m.1 := by
      have hh := congrArg Prod.fst hx
      simpa [compactChartFromPlane, x] using hh
    have hc : x.2 / (1 - x.1) = c := by
      have hh := congrArg Prod.snd hx
      simpa [compactChartFromPlane, x] using hh
    have hF := compactSliceChartValue_eq_weightedSliceBottleneck X Y p x.2
    have hF' : compactSliceChartValue X Y (compactSliceParameterOfOpen p) x.2 =
        (PositiveAffineLine.slopeIntercept m.1 c m.2).val.weightedSliceBottleneck
          X.toPresentation.presented Y.toPresentation.presented
          X.finitelyPresented Y.finitelyPresented := by
      simpa only [p, hm, hc] using hF
    calc
      (PositiveAffineLine.slopeIntercept m.1 c m.2).val.weightedSliceBottleneck
          X.toPresentation.presented Y.toPresentation.presented
          X.finitelyPresented Y.finitelyPresented =
        compactSliceChartValue X Y (compactSliceParameterOfOpen p) x.2 := hF'.symm
      _ ≤ ⨆ p : Set.Ioo (0 : ℝ) 1, ⨆ q : ℝ,
          compactSliceChartValue X Y (compactSliceParameterOfOpen p) q :=
        le_iSup_of_le p (le_iSup_of_le x.2 le_rfl)
  · apply iSup_le
    intro p
    apply iSup_le
    intro q
    let m : {m : ℝ // 0 < m} :=
      ⟨p.1 / (1 - p.1), div_pos p.2.1 (sub_pos.mpr p.2.2)⟩
    let c := q / (1 - p.1)
    calc
      compactSliceChartValue X Y (compactSliceParameterOfOpen p) q =
        (PositiveAffineLine.slopeIntercept m.1 c m.2).val.weightedSliceBottleneck
          X.toPresentation.presented Y.toPresentation.presented
          X.finitelyPresented Y.finitelyPresented :=
        compactSliceChartValue_eq_weightedSliceBottleneck X Y p q
      _ ≤ ⨆ m : {m : ℝ // 0 < m}, ⨆ c : ℝ,
          (PositiveAffineLine.slopeIntercept m.1 c m.2).val.weightedSliceBottleneck
            X.toPresentation.presented Y.toPresentation.presented
            X.finitelyPresented Y.finitelyPresented :=
        le_iSup_of_le m (le_iSup_of_le c le_rfl)

end TDA.Persistence
