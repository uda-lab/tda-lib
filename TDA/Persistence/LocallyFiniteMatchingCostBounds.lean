import TDA.Persistence.LocallyFiniteDiagramBottleneck

set_option autoImplicit false

namespace TDA.Persistence.LocallyFiniteDecoratedDiagram

variable {D E : LocallyFiniteDecoratedDiagram}
variable (μ : OccurrenceMatching D.finiteOccurrences E.finiteOccurrences
  D.essentialOccurrences E.essentialOccurrences)

/-- The cost of a matched finite pair is bounded by the global matching cost. -/
theorem finitePairCost_le_matchingCost {i : D.finiteOccurrences}
    {j : E.finiteOccurrences} (h : μ.finite i = some j) :
    finitePairCost (D.finitePoint i) (E.finitePoint j) ≤ matchingCost μ := by
  classical
  unfold matchingCost
  refine le_max_of_le_left (le_iSup_of_le i ?_)
  simp only [h]
  exact le_rfl

/-- An unmatched finite source has diagonal cost bounded by the global matching cost. -/
theorem unmatchedSourceDiagonal_le_matchingCost
    {i : D.finiteOccurrences} (h : μ.finite i = none) :
    diagonalCost (D.finitePoint i) ≤ matchingCost μ := by
  classical
  unfold matchingCost
  refine le_max_of_le_left (le_iSup_of_le i ?_)
  simp only [h]
  exact le_rfl

/-- A finite target with no predecessor has diagonal cost bounded by the global matching cost. -/
theorem unmatchedTargetDiagonal_le_matchingCost {j : E.finiteOccurrences}
    (h : ∀ i, μ.finite i ≠ some j) :
    diagonalCost (E.finitePoint j) ≤ matchingCost μ := by
  classical
  unfold matchingCost
  refine le_max_of_le_right (le_max_of_le_left (le_iSup_of_le j ?_))
  rw [if_neg (by simpa using h)]

/-- The cost of the essential partner is bounded by the global matching cost. -/
theorem essentialPairCost_le_matchingCost (b : D.essentialOccurrences) :
    essentialPairCost (D.essentialBirth b) (E.essentialBirth (μ.essential b)) ≤
      matchingCost μ := by
  classical
  unfold matchingCost
  exact le_max_of_le_right (le_max_of_le_right (le_iSup_of_le b le_rfl))

end TDA.Persistence.LocallyFiniteDecoratedDiagram
