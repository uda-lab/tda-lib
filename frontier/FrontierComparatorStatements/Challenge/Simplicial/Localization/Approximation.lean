import TDAFrontier.Simplicial.Localization.Approximation

open Cslib.Complexity Turing.MultiTapeTM _root_.TDA.Simplicial.Localization

namespace ComparatorStatement.TDA.Simplicial.Localization

theorem approx_implies_P_eq_NP (a d : ℕ) (hd : 0 < d) (ha : d ≤ a)
    (v : CycleWire → ℕ) (hv : ComputableInPolyTime v encCycle encNat)
    (happrox : Approximates a d v) {α : Type} (enc : α ↪ List Bool) :
    Cslib.Complexity.P enc = Cslib.Complexity.NP enc := by
  sorry

theorem emitter_implies_P_eq_NP (a d : ℕ) (hd : 0 < d) (ha : d ≤ a)
    (emit : CycleWire → List Bool)
    (hemit : ComputableInPolyTime emit encCycle encBits)
    (happrox : EmitsFactorApproximation a d emit) {α : Type}
    (enc : α ↪ List Bool) :
    Cslib.Complexity.P enc = Cslib.Complexity.NP enc := by
  sorry

end ComparatorStatement.TDA.Simplicial.Localization
