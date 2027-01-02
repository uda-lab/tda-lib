import TDAFrontier.Simplicial.Localization.Approximation

open Cslib.Complexity Turing.MultiTapeTM _root_.TDA.Simplicial.Localization

namespace ComparatorStatement.TDA.Simplicial.Localization

theorem approx_implies_P_eq_NP (a d : ℕ) (hd : 0 < d) (ha : d ≤ a)
    (v : CycleWire → ℕ) (hv : ComputableInPolyTime v encCycle encNat)
    (happrox : Approximates a d v) {α : Type} (enc : α ↪ List Bool) :
    Cslib.Complexity.P enc = Cslib.Complexity.NP enc := by
  exact _root_.TDA.Simplicial.Localization.approx_implies_P_eq_NP a d hd ha v hv happrox enc

theorem emitter_implies_P_eq_NP (a d : ℕ) (hd : 0 < d) (ha : d ≤ a)
    (emit : CycleWire → List Bool)
    (hemit : ComputableInPolyTime emit encCycle encBits)
    (happrox : EmitsFactorApproximation a d emit) {α : Type}
    (enc : α ↪ List Bool) :
    Cslib.Complexity.P enc = Cslib.Complexity.NP enc := by
  exact _root_.TDA.Simplicial.Localization.emitter_implies_P_eq_NP a d hd ha emit hemit happrox enc

end ComparatorStatement.TDA.Simplicial.Localization
