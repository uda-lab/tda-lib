import TDAFrontier.Reeb.Complexity.Hardness

open Cslib.Complexity _root_.TDA.Reeb.Complexity

namespace ComparatorStatement.TDA.Reeb.Complexity

theorem reeb_fourHeightUnitRadius_npHard :
    NPHard encDecision {x : DecisionCode | x ∈ reebProblem ∧ fourHeightUnitRadius x} := by
  exact _root_.TDA.Reeb.Complexity.reeb_fourHeightUnitRadius_npHard

theorem merge_fourHeightUnitRadius_npHard :
    NPHard encDecision {x : DecisionCode | x ∈ mergeProblem ∧ fourHeightUnitRadius x} := by
  exact _root_.TDA.Reeb.Complexity.merge_fourHeightUnitRadius_npHard

theorem reeb_npComplete : NPComplete encDecision reebProblem := by
  exact _root_.TDA.Reeb.Complexity.reeb_npComplete

theorem merge_npComplete : NPComplete encDecision mergeProblem := by
  exact _root_.TDA.Reeb.Complexity.merge_npComplete

end ComparatorStatement.TDA.Reeb.Complexity
