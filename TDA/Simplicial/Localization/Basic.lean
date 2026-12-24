import TDA.Simplicial.FiniteComplex
import TDA.Simplicial.FiniteHomology

/-!
# Minimum support in a fixed binary homology class

For a finite complex `C : FiniteComplex n`, a weight `w` on its edges and a binary 1-cycle `z`,
`attainable C w z k` states that some binary 1-cycle homologous to `z` has weighted support at
most `k`. The thresholds are closed. `attainable_iff_quotient` restates the predicate through
the quotient by the coordinate boundaries, and `attainable_iff_filling` through a direct filling
`z + ∂₂ x` by binary 2-chain coordinates `x`. For positive weights the threshold `0` is attained
exactly when `z` is a boundary (`attainable_zero_iff_mem_boundaries`), and unit weights count the
edges in the support (`cost_one`).
-/

open TDA.Simplicial
open scoped BigOperators Matrix

namespace TDA.Simplicial.Localization

variable {n : ℕ}

/-- The binary coefficient field. -/
abbrev F : Type := ZMod 2

/-- The degreewise face enumeration of a finite complex. The sum in `cost`, the boundaries in
`attainable` and the statements of this namespace that sum over faces use it. -/
noncomputable scoped instance faceFintype (C : FiniteComplex n) (d : ℕ) :
    Fintype (Face C.toPre d) :=
  faceFintypeOfTotalFinite C.toPre d

/-- The edges of a finite complex. -/
abbrev EdgeOf (C : FiniteComplex n) := Face C.toPre 1

/-- Binary edge coordinates. -/
abbrev Chain1 (C : FiniteComplex n) := EdgeOf C → F

/-- Binary 1-cycles in edge coordinates. -/
noncomputable abbrev Cycle1 (C : FiniteComplex n) := coordinateCycles C.toPre F 1

/-- Weighted support: the sum of the weights of the edges with a nonzero coefficient. -/
noncomputable def cost (C : FiniteComplex n) (w : EdgeOf C → ℕ)
    (z : Chain1 C) : ℕ := ∑ e, if z e = 0 then 0 else w e

/-- Some binary 1-cycle homologous to `z` has weighted support at most `k`. -/
def attainable (C : FiniteComplex n) (w : EdgeOf C → ℕ)
    (z : Cycle1 C) (k : ℕ) : Prop :=
  ∃ y : Cycle1 C, y - z ∈ coordinateBoundaries C.toPre F 1 ∧ cost C w y.val ≤ k

variable (C : FiniteComplex n) (w : EdgeOf C → ℕ)

/-- Attainability through equality of homology classes in the coordinate quotient. -/
theorem attainable_iff_quotient (z : Cycle1 C) (k : ℕ) :
    attainable C w z k ↔
      ∃ y : Cycle1 C, (coordinateBoundaries C.toPre F 1).mkQ y =
          (coordinateBoundaries C.toPre F 1).mkQ z ∧ cost C w y.val ≤ k := by
  unfold attainable
  constructor
  · rintro ⟨y, hy, hk⟩
    exact ⟨y, (Submodule.Quotient.eq _).mpr hy, hk⟩
  · rintro ⟨y, hy, hk⟩
    exact ⟨y, (Submodule.Quotient.eq _).mp hy, hk⟩

/-- Attainability through a direct filling by binary 2-chain coordinates. -/
theorem attainable_iff_filling (z : Cycle1 C) (k : ℕ) :
    attainable C w z k ↔
      ∃ x : Face C.toPre 2 → F,
        cost C w (z.val + boundaryMatrix C.toPre F 1 *ᵥ x) ≤ k := by
  constructor
  · rintro ⟨y, hy, hk⟩
    obtain ⟨x, hx⟩ := (mem_coordinateBoundaries_iff C.toPre F 1 (y - z)).mp hy
    refine ⟨x, ?_⟩
    have hyz : z.val + boundaryMatrix C.toPre F 1 *ᵥ x = y.val := by
      rw [hx, Submodule.coe_sub]
      abel
    rw [hyz]
    exact hk
  · rintro ⟨x, hk⟩
    refine ⟨z + coordinateBoundaryToCycles C.toPre F 1 x, ?_, ?_⟩
    · rw [add_sub_cancel_left]
      exact LinearMap.mem_range_self _ x
    · rw [Submodule.coe_add, coordinateBoundaryToCycles_coe]
      exact hk

/-- Weighted support vanishes for the zero chain. -/
theorem cost_zero : cost C w 0 = 0 := by
  simp [cost]

/-- With positive weights, weighted support vanishes exactly on the zero chain. -/
theorem cost_eq_zero_iff (hw : ∀ e, 0 < w e) (z : Chain1 C) :
    cost C w z = 0 ↔ z = 0 := by
  constructor
  · intro h
    funext e
    have he := (Finset.sum_eq_zero_iff.mp h) e (Finset.mem_univ e)
    by_contra hz
    have hz' : z e ≠ 0 := hz
    exact (hw e).ne' (by simpa [hz'] using he)
  · rintro rfl
    exact cost_zero C w

/-- Unit weights count the edges with a nonzero coefficient. -/
theorem cost_one (z : Chain1 C) :
    cost C (fun _ => 1) z = (Finset.univ.filter fun e => z e ≠ 0).card := by
  rw [cost, Finset.card_filter]
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases h : z e = 0 <;> simp [h]

/-- Every cycle attains its own weighted support. -/
theorem attainable_self (z : Cycle1 C) : attainable C w z (cost C w z.val) :=
  ⟨z, by rw [sub_self]; exact Submodule.zero_mem _, le_rfl⟩

/-- Attainability is monotone in the closed threshold. -/
theorem attainable_mono {z : Cycle1 C} {k k' : ℕ} (hk : k ≤ k')
    (h : attainable C w z k) : attainable C w z k' := by
  obtain ⟨y, hy, hc⟩ := h
  exact ⟨y, hy, hc.trans hk⟩

/-- With positive weights, the threshold `0` is attained exactly when the reference cycle is a
boundary. -/
theorem attainable_zero_iff_mem_boundaries (hw : ∀ e, 0 < w e) (z : Cycle1 C) :
    attainable C w z 0 ↔ z ∈ coordinateBoundaries C.toPre F 1 := by
  constructor
  · rintro ⟨y, hy, hk⟩
    have hy0 : y = 0 := by
      apply Subtype.ext
      exact (cost_eq_zero_iff C w hw y.val).mp (Nat.le_zero.mp hk)
    rw [hy0, zero_sub] at hy
    simpa using (coordinateBoundaries C.toPre F 1).neg_mem hy
  · intro hz
    refine ⟨0, ?_, ?_⟩
    · rw [zero_sub]
      exact (coordinateBoundaries C.toPre F 1).neg_mem hz
    · simp [cost_zero]

end TDA.Simplicial.Localization
