import TDAFrontier.Reeb.Complexity.Membership

open Cslib.Complexity _root_.TDA.Reeb.Complexity

namespace ComparatorStatement.TDA.Reeb.Complexity

theorem reeb_mem_NP : reebProblem ∈ NP encDecision := by
  exact _root_.TDA.Reeb.Complexity.reeb_mem_NP

theorem merge_mem_NP : mergeProblem ∈ NP encDecision := by
  exact _root_.TDA.Reeb.Complexity.merge_mem_NP

end ComparatorStatement.TDA.Reeb.Complexity
