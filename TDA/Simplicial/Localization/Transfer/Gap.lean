import TDA.Simplicial.Localization.Weighted
import TDA.Simplicial.Localization.Transfer.Threshold
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false

open scoped Matrix

namespace TDA.Simplicial.Localization

variable {r c : ℕ}

/-- The exact support-threshold transfer preserves every rational multiplicative gap. -/
theorem gap_iff (P : Patch.Ports r c) (b : Fin r → F)
    (a d k : ℕ) (hd : 0 < d) :
    (∃ t : ℕ, unitLE P b t ∧ d * t ≤ a * (3 * k)) ↔
      ∃ x : Fin c → F, d * wt (b + Patch.mat P *ᵥ x) ≤ a * k := by
  have _hpositive := hd
  constructor
  · rintro ⟨t, ht, hdt⟩
    obtain ⟨x, hx⟩ := (unit_iff P b t).mp ht
    refine ⟨x, ?_⟩
    have hmul : 3 * (d * wt (b + Patch.mat P *ᵥ x)) ≤ 3 * (a * k) := by
      calc
        3 * (d * wt (b + Patch.mat P *ᵥ x)) =
            d * (3 * wt (b + Patch.mat P *ᵥ x)) := by ring
        _ ≤ d * t := Nat.mul_le_mul_left d hx
        _ ≤ a * (3 * k) := hdt
        _ = 3 * (a * k) := by ring
    nlinarith
  · rintro ⟨x, hx⟩
    refine ⟨3 * wt (b + Patch.mat P *ᵥ x), ?_, ?_⟩
    · exact (unit_iff P b _).mpr ⟨x, le_rfl⟩
    · calc
        d * (3 * wt (b + Patch.mat P *ᵥ x)) =
            3 * (d * wt (b + Patch.mat P *ᵥ x)) := by ring
        _ ≤ 3 * (a * k) := Nat.mul_le_mul_left 3 hx
        _ = a * (3 * k) := by ring

end TDA.Simplicial.Localization
