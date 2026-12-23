import TDA.Stability.FlowTranslation

/-!
# Translation of the real line

`realTranslation` translates real indices in the positive evaluation direction. It is the
core translation used by real-indexed persistence modules and has no dependency on a TDA area.
-/

open scoped NNReal

namespace TDA.Stability

/-- Translation of real indices by a finite nonnegative parameter. -/
def realTranslation : Translation ℝ where
  toFun a :=
    { toFun := fun t => t + (a : ℝ)
      monotone' := fun _ _ h => add_le_add_left h (a : ℝ) }
  apply_le_apply {a b} h t := by
    change t + (a : ℝ) ≤ t + (b : ℝ)
    exact add_le_add_right (show (a : ℝ) ≤ b by exact_mod_cast h) t
  apply_zero_le t := by change t + (0 : ℝ) ≤ t; simp
  le_apply_zero t := by change t ≤ t + (0 : ℝ); simp
  apply_apply_le a b t := by
    change (t + (a : ℝ)) + (b : ℝ) ≤ t + ((a + b : ℝ≥0) : ℝ)
    simp [add_assoc]
  le_apply_apply a b t := by
    change t + ((a + b : ℝ≥0) : ℝ) ≤ (t + (a : ℝ)) + (b : ℝ)
    simp [add_assoc]

/-- The positive evaluation direction of real translation. -/
@[simp]
theorem realTranslation_apply (a : ℝ≥0) (t : ℝ) :
    realTranslation.toFun a t = t + (a : ℝ) := by
  change t + (a : ℝ) = t + (a : ℝ)
  rfl

end TDA.Stability
