import TDA.Persistence.AffineLineSlopeInterceptEntrance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace TDA.Persistence

/-- The unique conversion from a coordinate grade to AffineSwitch's pair form. -/
def AffineSwitch.gradePair (z : Fin 2 → ℝ) : ℝ × ℝ := (z 0, z 1)

namespace PositiveAffineLine

/-- The normalized entrance difference is the slope-normalized AffineSwitch height difference. -/
theorem slopeIntercept_weightedHeightDifference (m c : ℝ) (hm : 0 < m)
    (u v : Fin 2 → ℝ) :
    (((slopeIntercept m c hm).val.minSlope : ℝ) *
      |(slopeIntercept m c hm).val.entrance u -
        (slopeIntercept m c hm).val.entrance v|) =
      |max (m * u 0) (u 1 - c) - max (m * v 0) (v 1 - c)| /
        max 1 m := by
  rw [slopeIntercept_minSlope m c hm,
    slopeIntercept_entrance m c hm u,
    slopeIntercept_entrance m c hm v]
  let M := max 1 m
  let A := M / m
  have hA : 0 < A := div_pos (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) hm
  have hratio : (min 1 m / M) * A = 1 / M := by
    rcases le_total m 1 with hm1 | h1m
    · have hM : M = 1 := max_eq_left hm1
      have hmin : min 1 m = m := min_eq_right hm1
      simp [A, M, hM, hmin]
      field_simp [ne_of_gt hm]
    · have hM : M = m := max_eq_right h1m
      have hmin : min 1 m = 1 := min_eq_left h1m
      simp [A, M, hM, hmin]
      field_simp [ne_of_gt hm]
  rw [show
      A * max (m * u 0) (u 1 - c) - slopeInterceptConstant m c -
        (A * max (m * v 0) (v 1 - c) - slopeInterceptConstant m c) =
        A * (max (m * u 0) (u 1 - c) - max (m * v 0) (v 1 - c)) by ring]
  rw [abs_mul, abs_of_pos hA, ← mul_assoc, hratio]
  dsimp [M]
  field_simp [ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_left 1 m))]

/-- Endpoint costs use denominator `1` in the slope-intercept coordinates. -/
theorem slopeIntercept_endpointCost (m c : ℝ) (hm : 0 < m)
    (u v : Fin 2 → ℝ) :
    (((slopeIntercept m c hm).val.minSlope : ℝ) *
      |(slopeIntercept m c hm).val.entrance u -
        (slopeIntercept m c hm).val.entrance v|) =
      AffineSwitch.cost (AffineSwitch.gradePair u) (AffineSwitch.gradePair v)
        (m, c) 1 := by
  rw [slopeIntercept_weightedHeightDifference m c hm]
  simp [AffineSwitch.cost, AffineSwitch.push, AffineSwitch.gradePair]

/-- Diagonal costs use denominator `2` in the slope-intercept coordinates. -/
theorem slopeIntercept_diagonalCost (m c : ℝ) (hm : 0 < m)
    (u v : Fin 2 → ℝ) :
    ((((slopeIntercept m c hm).val.minSlope : ℝ) *
      |(slopeIntercept m c hm).val.entrance u -
        (slopeIntercept m c hm).val.entrance v|) / 2) =
      AffineSwitch.cost (AffineSwitch.gradePair u) (AffineSwitch.gradePair v)
        (m, c) 2 := by
  rw [slopeIntercept_endpointCost m c hm]
  simp [AffineSwitch.cost, AffineSwitch.push, AffineSwitch.gradePair]
  field_simp [ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_left 1 m))]

end PositiveAffineLine

end TDA.Persistence
