import TDA.Persistence.AffineSliceMatching
import TDA.Persistence.AffineSwitchArrangement
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace TDA.Persistence

open scoped BigOperators

namespace PositiveAffineLine

private noncomputable def slopeInterceptBase (m c : ℝ) (hm : 0 < m) : PositiveAffineLine 2 where
  offset i := if i = 0 then -c / (1 + m) else c / (1 + m)
  slope i := if i = 0 then 1 / max 1 m else m / max 1 m
  slope_pos i := by
    have hM : 0 < max 1 m := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    fin_cases i <;> positivity

/-- The normalized line `y = m x + c`, written in coordinate grade space. -/
noncomputable def slopeIntercept (m c : ℝ) (hm : 0 < m) : NormalizedAffineLine 2 := by
  let L := slopeInterceptBase m c hm
  refine ⟨L, ?_⟩
  constructor
  · have hM : 0 < max 1 m := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have h1 : 1 ≤ max 1 m := le_max_left _ _
    have hmM : m ≤ max 1 m := le_max_right _ _
    apply le_antisymm
    · apply (Finset.sup'_le_iff _ _).2
      intro i hi
      fin_cases i
      · exact (div_le_one₀ hM).2 h1
      · exact (div_le_one₀ hM).2 hmM
    · rcases le_total m 1 with hm1 | h1m
      · have hmax : max 1 m = 1 := max_eq_left hm1
        have hs : L.slope 0 = 1 := by simp [L, slopeInterceptBase, hmax]
        rw [← hs]
        exact Finset.le_sup' _ (Finset.mem_univ 0)
      · have hmax : max 1 m = m := max_eq_right h1m
        have hs : L.slope 1 = 1 := by
          simp [L, slopeInterceptBase, hmax, ne_of_gt hm]
        rw [← hs]
        exact Finset.le_sup' _ (Finset.mem_univ 1)
  · simp [Fin.sum_univ_succ, L, slopeInterceptBase]
    ring

/-- The intercept-dependent normalization constant in the entrance formula. -/
noncomputable def slopeInterceptConstant (m c : ℝ) : ℝ := -(max 1 m * c) / (1 + m)

/-- The slope-intercept representative satisfies the matching-distance normalization. -/
theorem slopeIntercept_normalized (m c : ℝ) (hm : 0 < m) :
    (slopeIntercept m c hm).val.IsNormalized :=
  (slopeIntercept m c hm).property

/-- The first coordinate offset of the normalized slope-intercept line. -/
@[simp] theorem slopeIntercept_offset_zero (m c : ℝ) (hm : 0 < m) :
    (slopeIntercept m c hm).val.offset 0 = -c / (1 + m) := by
  simp [slopeIntercept, slopeInterceptBase]

/-- The second coordinate offset of the normalized slope-intercept line. -/
@[simp] theorem slopeIntercept_offset_one (m c : ℝ) (hm : 0 < m) :
    (slopeIntercept m c hm).val.offset 1 = c / (1 + m) := by
  simp [slopeIntercept, slopeInterceptBase]

/-- The first coordinate slope of the normalized slope-intercept line. -/
@[simp] theorem slopeIntercept_slope_zero (m c : ℝ) (hm : 0 < m) :
    (slopeIntercept m c hm).val.slope 0 = 1 / max 1 m := by
  simp [slopeIntercept, slopeInterceptBase]

/-- The second coordinate slope of the normalized slope-intercept line. -/
@[simp] theorem slopeIntercept_slope_one (m c : ℝ) (hm : 0 < m) :
    (slopeIntercept m c hm).val.slope 1 = m / max 1 m := by
  simp [slopeIntercept, slopeInterceptBase]

/-- The minimum normalized coordinate slope is `min(1,m)/max(1,m)`. -/
theorem slopeIntercept_minSlope (m c : ℝ) (hm : 0 < m) :
    (((slopeIntercept m c hm).val.minSlope : ℝ) = min 1 m / max 1 m) := by
  let L := (slopeIntercept m c hm).val
  change (L.minSlope : ℝ) = min 1 m / max 1 m
  rcases le_total m 1 with hm1 | h1m
  · have hmax : max 1 m = 1 := max_eq_left hm1
    have hmin : min 1 m = m := min_eq_right hm1
    rw [hmax, hmin, div_one]
    apply le_antisymm
    · simpa [L, slopeIntercept, slopeInterceptBase, hmax] using
        (L.minSlope_le_slope 1)
    · apply (L.le_minSlope_iff m).2
      intro i
      fin_cases i
      · simpa [L, slopeIntercept, slopeInterceptBase, hmax] using hm1
      · simp [L, slopeIntercept, slopeInterceptBase, hmax]
  · have hmax : max 1 m = m := max_eq_right h1m
    have hmin : min 1 m = 1 := min_eq_left h1m
    rw [hmax, hmin]
    apply le_antisymm
    · simpa [L, slopeIntercept, slopeInterceptBase, hmax] using
        (L.minSlope_le_slope 0)
    · apply (L.le_minSlope_iff (1 / m)).2
      intro i
      fin_cases i
      · simp [L, slopeIntercept, slopeInterceptBase, hmax]
      · simpa [L, slopeIntercept, slopeInterceptBase, hmax, ne_of_gt hm] using
          (div_le_one₀ hm).2 h1m

end PositiveAffineLine

end TDA.Persistence
