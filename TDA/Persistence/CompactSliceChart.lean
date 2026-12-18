import TDA.Persistence.MatrixPresentationBarcode

set_option autoImplicit false

universe u

namespace TDA.Persistence

open scoped ENNReal

/-- The closed slope coordinate of the compact slice chart. -/
abbrev CompactSliceParameter := Set.Icc (0 : ℝ) 1

/-- Regard a strictly positive chart parameter as a point of the closed chart. -/
def compactSliceParameterOfOpen (p : Set.Ioo (0 : ℝ) 1) : CompactSliceParameter :=
  ⟨p.1, ⟨le_of_lt p.2.1, le_of_lt p.2.2⟩⟩

/-- The compact chart coordinates associated to the slope and intercept of a line. -/
noncomputable def compactChartToPlane (m c : ℝ) : ℝ × ℝ :=
  (m / (1 + m), c / (1 + m))

/-- The inverse chart coordinates on the open slope interval. -/
noncomputable def compactChartFromPlane (p q : ℝ) : ℝ × ℝ :=
  (p / (1 - p), q / (1 - p))

/-- Returning from the compact chart recovers every positive slope and intercept. -/
theorem compactChartFromPlane_toPlane (m c : ℝ) (hm : 0 < m) :
    compactChartFromPlane (compactChartToPlane m c).1
      (compactChartToPlane m c).2 = (m, c) := by
  apply Prod.ext
  · dsimp [compactChartFromPlane, compactChartToPlane]
    have h : 1 + m ≠ 0 := ne_of_gt (by linarith)
    field_simp [h]
    ring
  · dsimp [compactChartFromPlane, compactChartToPlane]
    have h : 1 + m ≠ 0 := ne_of_gt (by linarith)
    field_simp [h]
    ring

/-- Every point in the open compact chart comes from one slope and intercept. -/
theorem compactChartToPlane_fromPlane (p q : ℝ) (hp : 0 < p) (hp1 : p < 1) :
    compactChartToPlane (compactChartFromPlane p q).1
      (compactChartFromPlane p q).2 = (p, q) := by
  apply Prod.ext
  · dsimp [compactChartFromPlane, compactChartToPlane]
    have h : 1 - p ≠ 0 := ne_of_gt (sub_pos.mpr hp1)
    field_simp [h]
    ring
  · dsimp [compactChartFromPlane, compactChartToPlane]
    have h : 1 - p ≠ 0 := ne_of_gt (sub_pos.mpr hp1)
    field_simp [h]
    ring

/-- The regraded height in the compact slice chart. -/
def compactSliceHeight (z : Fin 2 → ℝ) (p q : ℝ) : ℝ :=
  max (p * z 0) ((1 - p) * z 1 - q)

/-- The chart normalization on the closed slope interval. -/
def compactSliceNormalization (p : ℝ) : ℝ := max p (1 - p)

/-- The normalization is bounded below by one half on the closed slope interval. -/
theorem compactSliceNormalization_ge_half (p : CompactSliceParameter) :
    (1 / 2 : ℝ) ≤ compactSliceNormalization p.1 := by
  unfold compactSliceNormalization
  rcases le_total p.1 (1 - p.1) with h | h
  · have hp : (1 / 2 : ℝ) ≤ 1 - p.1 := by linarith
    exact hp.trans (le_max_right _ _)
  · have hp : (1 / 2 : ℝ) ≤ p.1 := by linarith
    exact hp.trans (le_max_left _ _)

/-- The chart height is monotone in the grade on the closed slope interval. -/
theorem compactSliceHeight_monotone (p : CompactSliceParameter) (q : ℝ) :
    Monotone (fun z : Fin 2 → ℝ => compactSliceHeight z p.1 q) := by
  intro z w hzw
  have hp0 : 0 ≤ p.1 := p.2.1
  have hp1 : 0 ≤ 1 - p.1 := sub_nonneg.mpr p.2.2
  apply max_le_max
  · exact mul_le_mul_of_nonneg_left (hzw 0) hp0
  · exact sub_le_sub_right (mul_le_mul_of_nonneg_left (hzw 1) hp1) q

/-- The compact chart height as an order homomorphism on the grade plane. -/
def compactSliceHeightOrderHom (p : CompactSliceParameter) (q : ℝ) :
    (Fin 2 → ℝ) →o ℝ where
  toFun z := compactSliceHeight z p.1 q
  monotone' := compactSliceHeight_monotone p q

/-- Regrade a fixed matrix presentation by the compact chart height. -/
def compactSliceRegrade {k : Type u} [Field k] {g r : ℕ}
    (X : MatrixPresentation k (Fin 2 → ℝ) g r)
    (p : CompactSliceParameter) (q : ℝ) : MatrixPresentation k ℝ g r :=
  X.regrade (compactSliceHeightOrderHom p q)
    (compactSliceHeightOrderHom p q).monotone

/-- The normalized bottleneck value of the two fixed-matrix regradings on the
closed compact chart. The values at the axis faces are chart candidates, not slices. -/
noncomputable def compactSliceChartValue {k : Type u} [Field k]
    {g r g' r' : ℕ}
    (X : MatrixPresentation k (Fin 2 → ℝ) g r)
    (Y : MatrixPresentation k (Fin 2 → ℝ) g' r')
    (p : CompactSliceParameter) (q : ℝ) : ℝ≥0∞ :=
  (ENNReal.ofReal (compactSliceNormalization p.1))⁻¹ *
    bottleneck (compactSliceRegrade X p q).ordinaryBarcode
      (compactSliceRegrade Y p q).ordinaryBarcode

end TDA.Persistence
