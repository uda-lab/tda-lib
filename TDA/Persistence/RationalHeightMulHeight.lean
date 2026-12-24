import TDA.Persistence.RationalHeight
import Mathlib.NumberTheory.Height.NumberField

/-!
# The rational height and mathlib's multiplicative height

The computable `rationalHeight` agrees, after the cast to `ℝ`, with mathlib's multiplicative
height `Height.mulHeight₁` on `ℚ`.
-/

set_option autoImplicit false

namespace TDA.Persistence

/-- The rational height cast to `ℝ` is mathlib's multiplicative height of the rational. -/
theorem rationalHeight_cast_eq_mulHeight₁ (q : ℚ) :
    (rationalHeight q : ℝ) = Height.mulHeight₁ q := by
  rw [Rat.mulHeight₁_eq_max, rationalHeight, Nat.cast_max]

end TDA.Persistence
