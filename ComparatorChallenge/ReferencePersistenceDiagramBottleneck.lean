import Mathlib

namespace TDA.Persistence

open scoped ENNReal

-- Every-matching estimate, the half-persistence cost of each unmatched occurrence.
noncomputable def diagonalCost (p : ℝ × ℝ) : ℝ≥0∞ := ENNReal.ofReal (|p.2 - p.1| / 2)

-- Every-matching estimate, the maximum-norm cost of each matched pair.
def finitePairCost (p q : ℝ × ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (max |p.1 - q.1| |p.2 - q.2|)

-- Every-matching estimate, “any partial injection of their occurrence labels” (essential types are empty in the estimate).
structure OccurrenceMatching (F₁ F₂ E₁ E₂ : Type*) where
  finite : F₁ → Option F₂
  finite_injective : ∀ i i' j, finite i = some j → finite i' = some j → i = i'
  essential : E₁ ≃ E₂

end TDA.Persistence
