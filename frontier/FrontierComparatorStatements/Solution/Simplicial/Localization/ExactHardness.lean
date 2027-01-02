import TDAFrontier.Simplicial.Localization.ExactHardness

open Cslib.Complexity Turing.MultiTapeTM _root_.TDA.Simplicial.Localization

namespace ComparatorStatement.TDA.Simplicial.Localization

theorem unit_poly : ComputableInPolyTime emitUnit encEq encCycle := by
  exact _root_.TDA.Simplicial.Localization.unit_poly

theorem unit_hard : NPHard encCycle cycleYes := by
  exact _root_.TDA.Simplicial.Localization.unit_hard

end ComparatorStatement.TDA.Simplicial.Localization
