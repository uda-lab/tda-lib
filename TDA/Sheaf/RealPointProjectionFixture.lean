import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fin.VecNotation
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Real projections of the complementary diagonals of the unit square

The covector `(u, v)` sends `(0,0), (1,1)` to `0, u + v` and sends
`(0,1), (1,0)` to `v, u`, in that order.
-/

namespace TDA.Sheaf.RealPointProjectionFixture

/-- The maximum absolute height gap along a bijection of the two projected occurrences. -/
noncomputable def pairCost (u v : ℝ) (e : Equiv.Perm (Fin 2)) : ℝ :=
  let x : Fin 2 → ℝ := ![0, u + v]
  let y : Fin 2 → ℝ := ![v, u]
  max |x 0 - y (e 0)| |x 1 - y (e 1)|

/-- The identity pairing has cost `|v|` and the swapped pairing has cost `|u|`. -/
theorem pair_costs (u v : ℝ) :
    pairCost u v (Equiv.refl _) = |v| ∧ pairCost u v (Equiv.swap 0 1) = |u| := by
  simp [pairCost, add_sub_cancel_left]

/-- The smaller squared pairing cost after rescaling the projected heights by the reciprocal
of the covector norm. Division is total on `ℝ`. -/
noncomputable def squaredDistance (u v : ℝ) : ℝ :=
  min ((pairCost u v (Equiv.refl _) / Real.sqrt (u ^ 2 + v ^ 2)) ^ 2)
    ((pairCost u v (Equiv.swap 0 1) / Real.sqrt (u ^ 2 + v ^ 2)) ^ 2)

private theorem perm_fin_two (e : Equiv.Perm (Fin 2)) :
    e = Equiv.refl _ ∨ e = Equiv.swap 0 1 := by
  obtain ⟨⟨i, p⟩, rfl⟩ := (Equiv.Perm.decomposeFin (n := 1)).symm.surjective e
  have hp : p = Equiv.refl _ := Subsingleton.elim _ _
  rw [hp, Equiv.Perm.decomposeFin_symm_of_refl]
  fin_cases i
  · exact Or.inl (Equiv.swap_self _)
  · exact Or.inr rfl

/-- The squared distance is attained and is minimal over all occurrence bijections. -/
theorem squaredDistance_isLeast (u v : ℝ) :
    IsLeast (Set.range fun e : Equiv.Perm (Fin 2) =>
      (pairCost u v e / Real.sqrt (u ^ 2 + v ^ 2)) ^ 2) (squaredDistance u v) := by
  unfold squaredDistance
  constructor
  · rcases min_choice
        ((pairCost u v (Equiv.refl _) / Real.sqrt (u ^ 2 + v ^ 2)) ^ 2)
        ((pairCost u v (Equiv.swap 0 1) / Real.sqrt (u ^ 2 + v ^ 2)) ^ 2) with h | h
    · exact ⟨Equiv.refl _, h.symm⟩
    · exact ⟨Equiv.swap 0 1, h.symm⟩
  · rintro _ ⟨e, rfl⟩
    rcases perm_fin_two e with rfl | rfl
    · exact min_le_left _ _
    · exact min_le_right _ _

private theorem sum_sq_pos {u v : ℝ} (h : (u, v) ≠ (0, 0)) : 0 < u ^ 2 + v ^ 2 := by
  by_cases hu : u = 0
  · have hv : v ≠ 0 := fun hv => h (by simp [hu, hv])
    exact add_pos_of_nonneg_of_pos (sq_nonneg u) (sq_pos_of_ne_zero hv)
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hu) (sq_nonneg v)

/-- In a nonzero real direction, the squared normalized minimum is the smaller squared
coordinate divided by the sum of both squared coordinates. -/
theorem squaredDistance_eq (u v : ℝ) (h : (u, v) ≠ (0, 0)) :
    squaredDistance u v = min (u ^ 2) (v ^ 2) / (u ^ 2 + v ^ 2) := by
  obtain ⟨hid, hswap⟩ := pair_costs u v
  have hq := (sum_sq_pos h).le
  rw [squaredDistance, hid, hswap, div_pow, div_pow, sq_abs, sq_abs, Real.sq_sqrt hq,
    min_div_div_right hq, min_comm]

/-- For any nonzero real covector, the squared normalized minimum is at most one half. -/
theorem squaredDistance_le_half (u v : ℝ) (h : (u, v) ≠ (0, 0)) :
    squaredDistance u v ≤ 1 / 2 := by
  rw [squaredDistance_eq u v h, div_le_iff₀ (sum_sq_pos h)]
  nlinarith [min_le_left (u ^ 2) (v ^ 2), min_le_right (u ^ 2) (v ^ 2)]

/-- For nonzero real covectors, the squared normalized minimum is one half exactly when
the two coordinates have the same absolute value. -/
theorem squaredDistance_half_iff (u v : ℝ) (h : (u, v) ≠ (0, 0)) :
    squaredDistance u v = 1 / 2 ↔ |u| = |v| := by
  rw [squaredDistance_eq u v h, div_eq_iff (ne_of_gt (sum_sq_pos h)),
    ← sq_eq_sq_iff_abs_eq_abs]
  constructor
  · intro he
    nlinarith [min_le_left (u ^ 2) (v ^ 2), min_le_right (u ^ 2) (v ^ 2)]
  · intro he
    rw [he, min_self]
    nlinarith

example : squaredDistance 1 0 = 0 ∧ squaredDistance 0 1 = 0 := by
  rw [squaredDistance_eq 1 0 (by simp), squaredDistance_eq 0 1 (by simp)]
  norm_num [min_def]

example : squaredDistance 1 1 = 1 / 2 :=
  (squaredDistance_half_iff 1 1 (by simp)).2 rfl

example :
    pairCost (-2) 1 (Equiv.refl _) = 1 ∧ pairCost (-2) 1 (Equiv.swap 0 1) = 2 ∧
      squaredDistance (-2) 1 = 1 / 5 := by
  have hc := pair_costs (-2) 1
  norm_num at hc
  refine ⟨hc.1, hc.2, ?_⟩
  rw [squaredDistance_eq (-2) 1 (by simp)]
  norm_num [min_def]

example : squaredDistance 1 (Real.sqrt 2) = 1 / 3 := by
  rw [squaredDistance_eq 1 (Real.sqrt 2) (by simp), Real.sq_sqrt (by norm_num)]
  norm_num [min_def]

end TDA.Sheaf.RealPointProjectionFixture
