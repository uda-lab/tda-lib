import ComparatorChallenge.ReferencePersistenceDiagramBottleneck

namespace TDA.Persistence

open scoped BigOperators Classical

-- Fixed data and construction, “Use the birth–persistence transform T(b,d) = (b,d−b).”
def birthPersistence (p : ℝ × ℝ) : ℝ × ℝ := (p.1, p.2 - p.1)

-- Fixed data and construction, “The persistence image is the sum of F(p) over occurrence labels.”
noncomputable def finiteFeatureSum {I E : Type*} [Fintype I] [AddCommMonoid E]
    (F : ℝ × ℝ → E) (x : I → ℝ × ℝ) : E := ∑ i, F (x i)

namespace OccurrenceMatching

variable {I J : Type*} [Fintype I] [Fintype J]

-- Every-matching estimate, the sum of matched-pair costs and both unmatched costs.
noncomputable def totalFiniteCost (M : OccurrenceMatching I J PEmpty.{1} PEmpty.{1})
    (x : I → ℝ × ℝ) (y : J → ℝ × ℝ) : ℝ := by
  classical
  exact (∑ i, match M.finite i with
      | some j => (finitePairCost (x i) (y j)).toReal
      | none => (diagonalCost (x i)).toReal) +
    ∑ j, if ∃ i, M.finite i = some j then 0 else (diagonalCost (y j)).toReal

end OccurrenceMatching
end TDA.Persistence
