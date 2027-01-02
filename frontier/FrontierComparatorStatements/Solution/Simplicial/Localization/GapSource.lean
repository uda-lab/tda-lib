import TDAFrontier.Simplicial.Localization.GapSource

open Cslib.Complexity Turing.MultiTapeTM _root_.TDA.Simplicial.Localization

namespace ComparatorStatement.TDA.Simplicial.Localization

theorem residual_gap_hard (a d : ℕ) (hd : 0 < d) (ha : d ≤ a) :
    PromiseProblem.NPHard encEq (equationGap a d hd ha) := by
  exact _root_.TDA.Simplicial.Localization.residual_gap_hard a d hd ha

theorem cycle_gap_hard (a d : ℕ) (hd : 0 < d) (ha : d ≤ a) :
    PromiseProblem.NPHard encCycle (cycleGap a d hd ha) := by
  exact _root_.TDA.Simplicial.Localization.cycle_gap_hard a d hd ha

end ComparatorStatement.TDA.Simplicial.Localization
