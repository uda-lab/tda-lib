import TDAFrontier.Simplicial.Localization.ExactHardness

open Cslib.Complexity Turing.MultiTapeTM _root_.TDA.Simplicial.Localization

namespace ComparatorStatement.TDA.Simplicial.Localization

theorem unit_poly : ComputableInPolyTime emitUnit encEq encCycle := by
  sorry

theorem unit_hard : NPHard encCycle cycleYes := by
  sorry

end ComparatorStatement.TDA.Simplicial.Localization
