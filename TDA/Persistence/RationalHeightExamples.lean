import TDA.Persistence.RationalHeight
import Mathlib.Tactic.NormNum

namespace TDA.Persistence.RationalHeightExamples

example : (1 : ℚ) / 2 + 1 / 3 = 5 / 6 := by norm_num

example :
    rationalHeight ((1 : ℚ) / 2 + 1 / 3) ≤
      2 * rationalHeight ((1 : ℚ) / 2) * rationalHeight ((1 : ℚ) / 3) :=
  rationalHeight_add_le ((1 : ℚ) / 2) ((1 : ℚ) / 3)

example : (2 : ℚ) / 3 * (3 / 4) = 1 / 2 := by norm_num

example :
    rationalHeight ((2 : ℚ) / 3 * (3 / 4)) ≤
      rationalHeight ((2 : ℚ) / 3) * rationalHeight ((3 : ℚ) / 4) :=
  rationalHeight_mul_le ((2 : ℚ) / 3) ((3 : ℚ) / 4)

example : (5 : ℚ) / 0 = 0 := by norm_num

example : (0 : ℚ)⁻¹ = 0 := by norm_num

example : rationalHeight ((0 : ℚ)⁻¹) = 1 := by
  rw [inv_zero, rationalHeight_zero]

example :
    rationalHeight ((5 : ℚ) / 0) ≤
      rationalHeight (5 : ℚ) * rationalHeight (0 : ℚ) :=
  rationalHeight_div_le 5 0

example : (-(3 : ℚ) / 2) = -3 / 2 := by norm_num

example : rationalHeight (-((3 : ℚ) / 2)) = rationalHeight ((3 : ℚ) / 2) :=
  rationalHeight_neg ((3 : ℚ) / 2)

example :
    rationalHeight ((1 : ℚ) + 1) >
      rationalHeight (1 : ℚ) * rationalHeight (1 : ℚ) := by
  rw [show (1 : ℚ) + 1 = 2 by norm_num]
  rw [show (2 : ℚ) = ((2 : ℕ) : ℚ) by norm_num]
  rw [rationalHeight_natCast (2 : ℕ), rationalHeight_one]
  norm_num

end TDA.Persistence.RationalHeightExamples
