import TDA.Simplicial.Localization.Wire
import TDA.Simplicial.Localization.Basic
import TDAFrontier.Simplicial.Localization.GapSource
import CslibFrontier.Computability.Complexity.Classes.Promise.Reduction
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimePrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeBinaryPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeNatFrontends
import CslibFrontier.Tactic.PolyTime

set_option autoImplicit false

namespace TDA.Simplicial.Localization

open Cslib.Complexity Turing.MultiTapeTM

/-- On every feasible wire, the estimate is feasible and within factor `a / d` of every
feasible replacement threshold, expressed by cross multiplication. -/
def Approximates (a d : ℕ) (v : CycleWire → ℕ) : Prop :=
  ∀ x : CycleWire, (∃ t, withCycleBound x t ∈ cycleYes) →
    withCycleBound x (v x) ∈ cycleYes ∧
    ∀ t, withCycleBound x t ∈ cycleYes → d * v x ≤ a * t

/-- The reference cycle of a NO wire is feasible at its own support. -/
theorem cycleNo_has_feasible (a d : ℕ) (x : CycleWire)
    (hx : x ∈ cycleNo a d) :
    ∃ t : ℕ, withCycleBound x t ∈ cycleYes :=
  ⟨x.2.1.count true, cycleHomologous_support_feasible x x (cycleHomologous_refl x hx.1)⟩

private theorem approximationSeparator_poly (a d : ℕ) (v : CycleWire → ℕ)
    (hv : ComputableInPolyTime v encCycle encNat) :
    ComputableInPolyTime (fun x => decide (d * v x ≤ a * x.2.2)) encCycle encBool := by
  have hbound : ComputableInPolyTime (fun x : CycleWire => x.2.2) encCycle encNat :=
    (ComputableInPolyTime.snd (encList encBool) encNat).comp
      (ComputableInPolyTime.snd (encList (encList encUnary)) (encProd (encList encBool) encNat))
  exact ComputableInPolyTime.binary_le'
    (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const d) hv)
    (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const a) hbound)

/-- A polynomial-time fixed-factor estimate of minimum unit support collapses `P` and `NP`
under every supplied Boolean-list encoding. -/
theorem approx_implies_P_eq_NP (a d : ℕ) (hd : 0 < d) (ha : d ≤ a)
    (v : CycleWire → ℕ) (hv : ComputableInPolyTime v encCycle encNat)
    (happrox : Approximates a d v) {α : Type} (enc : α ↪ List Bool) :
    Cslib.Complexity.P enc = Cslib.Complexity.NP enc := by
  apply (cycle_gap_hard a d hd ha).P_eq_NP_of_mem_PromiseP _ enc
  refine mem_PromiseP_iff.mpr
    ⟨fun x => decide (d * v x ≤ a * x.2.2), approximationSeparator_poly a d v hv, ?_⟩
  constructor
  · intro x hx
    have hk : withCycleBound x x.2.2 ∈ cycleYes := hx
    have hle := (happrox x ⟨x.2.2, hk⟩).2 x.2.2 hk
    simp [hle]
  · intro x hx
    have hfeasible := (happrox x (cycleNo_has_feasible a d x hx)).1
    have hno : x ∈ cycleNo a d := hx
    exact decide_eq_false_iff_not.mpr (not_le.mpr (hno.2 (v x) hfeasible))

/-- On every feasible wire, the emitted bits form a valid homologous cycle in wire edge
order, and the true-bit count satisfies the factor bound against every feasible threshold. -/
def EmitsFactorApproximation (a d : ℕ) (emit : CycleWire → List Bool) : Prop :=
  ∀ x : CycleWire, (∃ t, withCycleBound x t ∈ cycleYes) →
    cycleHomologous x (x.1, emit x, 0) ∧
    ∀ t, withCycleBound x t ∈ cycleYes → d * (emit x).count true ≤ a * t

/-- A polynomial-time emitter of fixed-factor homologous representatives collapses `P` and
`NP` under every supplied Boolean-list encoding. -/
theorem emitter_implies_P_eq_NP (a d : ℕ) (hd : 0 < d) (ha : d ≤ a)
    (emit : CycleWire → List Bool)
    (hemit : ComputableInPolyTime emit encCycle encBits)
    (happrox : EmitsFactorApproximation a d emit) {α : Type}
    (enc : α ↪ List Bool) :
    Cslib.Complexity.P enc = Cslib.Complexity.NP enc := by
  have hcount : ComputableInPolyTime (fun x => (emit x).count true) encCycle encNat :=
    ComputableInPolyTime.unary_to_binary.comp
      (ComputableInPolyTime.bitsCountWithInput hemit (ComputableInPolyTime.const true))
  refine approx_implies_P_eq_NP a d hd ha (fun x => (emit x).count true) hcount ?_ enc
  intro x hx
  obtain ⟨hhom, hfactor⟩ := happrox x hx
  exact ⟨cycleHomologous_support_feasible x (x.1, emit x, 0) hhom, hfactor⟩

end TDA.Simplicial.Localization
