import TDA.Persistence.AffineLineSlopeIntercept
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace TDA.Persistence

namespace PositiveAffineLine

private theorem slopeIntercept_entrance_sup (m c : ℝ) (hm : 0 < m)
    (z : Fin 2 → ℝ) :
    (slopeIntercept m c hm).val.entrance z =
      max ((z 0 - (slopeIntercept m c hm).val.offset 0) /
          (slopeIntercept m c hm).val.slope 0)
        ((z 1 - (slopeIntercept m c hm).val.offset 1) /
          (slopeIntercept m c hm).val.slope 1) := by
  unfold PositiveAffineLine.entrance
  apply le_antisymm
  · apply (Finset.sup'_le_iff _ _).2
    intro i hi
    fin_cases i
    · exact le_max_left _ _
    · exact le_max_right _ _
  · apply max_le
    · exact Finset.le_sup'
        (fun i : Fin 2 => (z i - (slopeIntercept m c hm).val.offset i) /
          (slopeIntercept m c hm).val.slope i) (Finset.mem_univ 0)
    · exact Finset.le_sup'
        (fun i : Fin 2 => (z i - (slopeIntercept m c hm).val.offset i) /
          (slopeIntercept m c hm).val.slope i) (Finset.mem_univ 1)

private theorem slopeIntercept_branch_zero (m c x : ℝ) (hm : 0 < m) :
    (x - -c / (1 + m)) / (1 / max 1 m) =
      max 1 m * x + max 1 m * c / (1 + m) := by
  have hM : 0 < max 1 m := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hden : 0 < 1 + m := by linarith
  field_simp [ne_of_gt hm, ne_of_gt hM, ne_of_gt hden]
  ring_nf

private theorem slopeIntercept_branch_one (m c y : ℝ) (hm : 0 < m) :
    (y - c / (1 + m)) / (m / max 1 m) =
      (max 1 m / m) * (y - c) + max 1 m * c / (1 + m) := by
  have hM : 0 < max 1 m := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hden : 0 < 1 + m := by linarith
  field_simp [ne_of_gt hm, ne_of_gt hM, ne_of_gt hden]
  ring_nf

/-- The entrance formula for a positive slope and intercept. -/
theorem slopeIntercept_entrance (m c : ℝ) (hm : 0 < m) (z : Fin 2 → ℝ) :
    (slopeIntercept m c hm).val.entrance z =
      (max 1 m / m) * max (m * z 0) (z 1 - c) -
        slopeInterceptConstant m c := by
  rw [slopeIntercept_entrance_sup, slopeIntercept_offset_zero,
    slopeIntercept_offset_one, slopeIntercept_slope_zero,
    slopeIntercept_slope_one]
  rw [slopeIntercept_branch_zero m c (z 0) hm,
    slopeIntercept_branch_one m c (z 1) hm]
  let A := max 1 m / m
  let B := max 1 m * c / (1 + m)
  have hA : 0 < A := div_pos
    (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) hm
  have hκ : slopeInterceptConstant m c = -B := by
    dsimp [slopeInterceptConstant, B]
    ring
  rw [hκ]
  simp only [sub_neg_eq_add]
  change max (max 1 m * z 0 + B)
      (A * (z 1 - c) + B) =
    A * max (m * z 0) (z 1 - c) + B
  have hbranch : max 1 m * z 0 = A * (m * z 0) := by
    dsimp [A, B]
    field_simp [ne_of_gt hm]
  calc
    _ = max (max 1 m * z 0) (A * (z 1 - c)) + B := by
      rw [max_add_add_right]
    _ = max (A * (m * z 0)) (A * (z 1 - c)) + B :=
      congrArg (fun x => x + B) (congrArg₂ max hbranch rfl)
    _ = A * max (m * z 0) (z 1 - c) + B := by
      rw [← mul_max_of_nonneg (m * z 0) (z 1 - c) hA.le]

end PositiveAffineLine

end TDA.Persistence
