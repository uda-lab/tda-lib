import TDA.Persistence.LocallyFiniteMatchingCostBounds

/-!
# Pointwise upper bounds for locally finite matching costs
-/

set_option autoImplicit false

open scoped NNReal ENNReal

noncomputable section

namespace TDA.Persistence.LocallyFiniteDecoratedDiagram

local instance instMatchingCostBoundDecidablePred :
    DecidablePred (fun p : Prop => p) := fun _ => Classical.propDecidable _

/-- Uniform upper bounds on the source, target and essential terms bound the cost of the
same occurrence matching. -/
theorem matchingCost_le_of_pointwise_bounds
    {D E : LocallyFiniteDecoratedDiagram}
    (μ : OccurrenceMatching D.finiteOccurrences E.finiteOccurrences
      D.essentialOccurrences E.essentialOccurrences) (r : ℝ≥0∞)
    (hsource : ∀ i, (match μ.finite i with
      | some j => finitePairCost (D.finitePoint i) (E.finitePoint j)
      | none => diagonalCost (D.finitePoint i)) ≤ r)
    (htarget : ∀ j, (if ∃ i, μ.finite i = some j then 0
      else diagonalCost (E.finitePoint j)) ≤ r)
    (hessential : ∀ b, essentialPairCost (D.essentialBirth b)
      (E.essentialBirth (μ.essential b)) ≤ r) :
    matchingCost μ ≤ r := by
  classical
  unfold matchingCost
  exact max_le (iSup_le hsource) (max_le (iSup_le htarget) (iSup_le hessential))

end TDA.Persistence.LocallyFiniteDecoratedDiagram
