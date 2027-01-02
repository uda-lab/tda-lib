import TDAFrontier.Reeb.Complexity.Hardness

open Cslib.Complexity _root_.TDA.Reeb.Complexity

namespace ComparatorStatement.TDA.Reeb.Complexity

theorem reeb_fourHeightUnitRadius_npHard :
    NPHard encDecision {x : DecisionCode | x ∈ reebProblem ∧ fourHeightUnitRadius x} := by
  sorry

theorem merge_fourHeightUnitRadius_npHard :
    NPHard encDecision {x : DecisionCode | x ∈ mergeProblem ∧ fourHeightUnitRadius x} := by
  sorry

theorem reeb_npComplete : NPComplete encDecision reebProblem := by
  sorry

theorem merge_npComplete : NPComplete encDecision mergeProblem := by
  sorry

end ComparatorStatement.TDA.Reeb.Complexity
