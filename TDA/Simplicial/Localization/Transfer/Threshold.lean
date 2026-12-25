import TDA.Simplicial.Localization.Weighted
import TDA.Simplicial.Localization.Rounding
import TDA.Simplicial.Localization.Transfer.Plan
import Mathlib.InformationTheory.Hamming

set_option autoImplicit false

open scoped Matrix

namespace TDA.Simplicial.Localization

variable {r c : ℕ}

/-- Unit support in the subdivided homology class of the lifted reference cycle. -/
def unitLE (P : Patch.Ports r c) (b : Fin r → F) (k : ℕ) : Prop :=
  attainable (mesh (plan P)) (fun _ => 1) (liftCycle (plan P) (reference P b)) k

/-- The unit subdivision has exactly three times the minimum residual support. -/
theorem unit_iff (P : Patch.Ports r c) (b : Fin r → F) (k : ℕ) :
    unitLE P b k ↔
      ∃ x : Fin c → F, 3 * wt (b + Patch.mat P *ᵥ x) ≤ k := by
  change attainable (mesh (plan P)) (fun _ => 1)
    (liftCycle (plan P) (reference P b)) k ↔ _
  by_cases hk : k < 3 * r + 1
  · have hk' : k < (plan P).depth := by simpa [plan] using hk
    calc
      attainable (mesh (plan P)) (fun _ => 1)
          (liftCycle (plan P) (reference P b)) k ↔
          attainable (plan P).base (plan P).weight (reference P b) k :=
        collar_iff (plan P) (reference P b) k hk'
      _ ↔ ∃ x : Fin c → F, 3 * wt (b + Patch.mat P *ᵥ x) ≤ k := by
        simpa [plan] using weighted_iff P b k
  · have hdepth : 3 * r + 1 ≤ k := Nat.le_of_not_gt hk
    have hwt : wt b ≤ r := by
      simpa [wt] using (hammingNorm_le_card_fintype (x := b))
    constructor
    · intro _
      refine ⟨0, ?_⟩
      simpa only [Matrix.mulVec_zero, add_zero] using
        (show 3 * wt b ≤ k by omega)
    · intro _
      have hcost : cost (mesh (plan P)) (fun _ => 1)
          (liftCycle (plan P) (reference P b)).val ≤ k := by
        calc
          cost (mesh (plan P)) (fun _ => 1)
              (liftCycle (plan P) (reference P b)).val =
            cost (plan P).base (plan P).weight (reference P b).val :=
              lift_cost (L := plan P) (reference P b)
          _ = 3 * wt b := by simpa [plan] using reference_cost P b
          _ ≤ k := by omega
      have hself := attainable_self (mesh (plan P)) (fun _ => 1)
        (liftCycle (plan P) (reference P b))
      exact attainable_mono (mesh (plan P)) (fun _ => 1) hcost hself

/-- Thresholds in the subdivided unit complex are exactly three times the residual
thresholds. -/
theorem threshold_iff (P : Patch.Ports r c) (b : Fin r → F) (k : ℕ) :
    unitLE P b (3 * k) ↔ residualLE P b k := by
  rw [unit_iff]
  change (∃ x : Fin c → F, 3 * wt (b + Patch.mat P *ᵥ x) ≤ 3 * k) ↔
    ∃ x : Fin c → F, wt (b + Patch.mat P *ᵥ x) ≤ k
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨x, by omega⟩
  · rintro ⟨x, hx⟩
    exact ⟨x, by omega⟩

end TDA.Simplicial.Localization
