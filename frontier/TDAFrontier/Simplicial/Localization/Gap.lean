import TDA.Simplicial.Localization.Wire
import TDA.Simplicial.Localization.Transfer.Threshold
import TDA.Simplicial.Localization.Transfer.Gap
import TDAFrontier.Simplicial.Localization.ExactHardness
import CslibFrontier.Computability.Complexity.Classes.Promise.Reduction

set_option autoImplicit false

namespace TDA.Simplicial.Localization

open Cslib.Complexity

/-- Replace the residual threshold of an equation wire, keeping its rows, columns and target
bits. -/
def withEqBound (s : EquationWire) (t : ℕ) : EquationWire :=
  (s.1, s.2.1, s.2.2.1, t)

/-- Replace the support threshold of a cycle wire, keeping its faces and reference bits. -/
def withCycleBound (w : CycleWire) (t : ℕ) : CycleWire :=
  (w.1, w.2.1, t)

/-- The NO instances of the equation gap with factor `a / d`: valid wires whose stored
threshold `k` satisfies `a * k < d * t` at every replacement threshold `t` that makes the wire
a member of `equationYes`. -/
def equationNo (a d : ℕ) : Set EquationWire :=
  {s | equationValid s ∧ ∀ t, withEqBound s t ∈ equationYes → a * s.2.2.2 < d * t}

/-- The NO instances of the cycle gap with factor `a / d`: valid wires whose stored threshold
`k` satisfies `a * k < d * t` at every replacement threshold `t` that makes the wire a member of
`cycleYes`. -/
def cycleNo (a d : ℕ) : Set CycleWire :=
  {w | cycleValid w ∧ ∀ t, withCycleBound w t ∈ cycleYes → a * w.2.2 < d * t}

/-- Replacing the threshold of an equation wire by its own threshold returns the wire. -/
private theorem withEqBound_self (s : EquationWire) : withEqBound s s.2.2.2 = s := rfl

/-- Replacing the threshold of a cycle wire by its own threshold returns the wire. -/
private theorem withCycleBound_self (w : CycleWire) : withCycleBound w w.2.2 = w := rfl

/-- A wire in `equationYes` is not in `equationNo a d` when `d ≤ a`: it is feasible at its own
threshold `k`, and `a * k < d * k` is impossible. -/
private theorem equationNo_disjoint (a d : ℕ) (ha : d ≤ a) :
    Disjoint equationYes (equationNo a d) := by
  refine Set.disjoint_left.mpr fun s hyes hno => ?_
  have h := hno.2 s.2.2.2 (by rw [withEqBound_self]; exact hyes)
  exact Nat.lt_irrefl _ (lt_of_lt_of_le h (Nat.mul_le_mul_right s.2.2.2 ha))

/-- A wire in `cycleYes` is not in `cycleNo a d` when `d ≤ a`. -/
private theorem cycleNo_disjoint (a d : ℕ) (ha : d ≤ a) :
    Disjoint cycleYes (cycleNo a d) := by
  refine Set.disjoint_left.mpr fun w hyes hno => ?_
  have h := hno.2 w.2.2 (by rw [withCycleBound_self]; exact hyes)
  exact Nat.lt_irrefl _ (lt_of_lt_of_le h (Nat.mul_le_mul_right w.2.2 ha))

/-- The binary equation gap with factor `a / d`, where `0 < d ≤ a`: YES instances are
`equationYes` and NO instances are `equationNo a d`. -/
def equationGap (a d : ℕ) (hd : 0 < d) (ha : d ≤ a) :
    PromiseProblem EquationWire :=
  have _hpositive := hd
  ⟨equationYes, equationNo a d, equationNo_disjoint a d ha⟩

/-- The unit-weight cycle gap with factor `a / d`, where `0 < d ≤ a`: YES instances are
`cycleYes` and NO instances are `cycleNo a d`. -/
def cycleGap (a d : ℕ) (hd : 0 < d) (ha : d ≤ a) :
    PromiseProblem CycleWire :=
  have _hpositive := hd
  ⟨cycleYes, cycleNo a d, cycleNo_disjoint a d ha⟩

/-- For a valid wire, membership in `equationYes` at a replacement threshold is the decoded
residual bound at that threshold. -/
private theorem withEqBound_mem_iff (s : EquationWire) (hs : equationValid s) (u : ℕ) :
    withEqBound s u ∈ equationYes ↔
      residualLE (decodePorts s hs) (decodeTarget s hs) u :=
  ⟨fun ⟨_, h⟩ => h, fun h => ⟨hs, h⟩⟩

/-- For a valid wire, membership of the emitted cycle wire in `cycleYes` at a replacement
threshold is unit-weight attainability of the subdivided reference class at that threshold. -/
private theorem withCycleBound_emitUnit_iff (s : EquationWire) (hs : equationValid s) (t : ℕ) :
    withCycleBound (emitUnit s) t ∈ cycleYes ↔
      unitLE (decodePorts s hs) (decodeTarget s hs) t :=
  (emitUnit_decode s hs).2.2 t

/-- At every replacement threshold `t`, the emitted cycle wire of a valid equation wire is a
`cycleYes` instance exactly when the equation wire is an `equationYes` instance at some
replacement threshold `u` with `3 * u ≤ t`. -/
theorem emitUnit_bound_iff (s : EquationWire) (hs : equationValid s) (t : ℕ) :
    withCycleBound (emitUnit s) t ∈ cycleYes ↔
      ∃ u : ℕ, withEqBound s u ∈ equationYes ∧ 3 * u ≤ t := by
  rw [withCycleBound_emitUnit_iff s hs, unit_iff]
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨_, ?_, hx⟩
    exact (withEqBound_mem_iff s hs _).mpr ⟨x, le_rfl⟩
  · rintro ⟨u, hu, hut⟩
    obtain ⟨x, hx⟩ := (withEqBound_mem_iff s hs u).mp hu
    exact ⟨x, le_trans (Nat.mul_le_mul_left 3 hx) hut⟩

/-- `emitUnit` reduces the equation gap with factor `a / d` to the cycle gap with the same
factor in polynomial time under `encEq` and `encCycle`. -/
theorem gap_reduction (a d : ℕ) (hd : 0 < d) (ha : d ≤ a) :
    PromiseProblem.PolyTimeReducible encEq encCycle
      (equationGap a d hd ha) (cycleGap a d hd ha) := by
  refine ⟨emitUnit, unit_poly, fun s hs => (emitUnit_iff s).mp hs, ?_⟩
  rintro s ⟨hs, hno⟩
  obtain ⟨hvalid, hk, -⟩ := emitUnit_decode s hs
  refine ⟨hvalid, fun t ht => ?_⟩
  rw [hk]
  by_contra hle
  have hdt : d * t ≤ a * (3 * s.2.2.2) := Nat.le_of_not_lt hle
  obtain ⟨x, hx⟩ := (gap_iff (decodePorts s hs) (decodeTarget s hs) a d s.2.2.2 hd).mp
    ⟨t, (withCycleBound_emitUnit_iff s hs t).mp ht, hdt⟩
  exact absurd hx (not_le.mpr (hno _ ((withEqBound_mem_iff s hs _).mpr ⟨x, le_rfl⟩)))

/-- NP-hardness of the equation gap with factor `a / d` transfers to the cycle gap with the
same factor. -/
theorem transfer_gap (a d : ℕ) (hd : 0 < d) (ha : d ≤ a)
    (h : PromiseProblem.NPHard encEq (equationGap a d hd ha)) :
    PromiseProblem.NPHard encCycle (cycleGap a d hd ha) :=
  PromiseProblem.NPHard.trans h (gap_reduction a d hd ha)

end TDA.Simplicial.Localization
