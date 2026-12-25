import TDA.Persistence.InterleavingComplexity.Staircase.Kernel

set_option autoImplicit false

namespace TDA.Persistence.InterleavingComplexity

open TDA.Persistence.RationalPresentationInput
open scoped Matrix

variable {n s : ℕ}

/-- Two live columns have the same class exactly when their slot sums agree. -/
theorem cls_eq_iff_sumSlots_eq (L : Family n s) (p : Grade)
    (v v' : G (presentation L) → F)
    (hv : live (gen (presentation L)) p v)
    (hv' : live (gen (presentation L)) p v') :
    cls (presentation L) p v hv = cls (presentation L) p v' hv' ↔
      sumSlots L *ᵥ v = sumSlots L *ᵥ v' := by
  rw [cls_eq_iff (X := presentation L) (p := p) v v' hv hv']
  constructor
  · rintro ⟨w, hw, hDw⟩
    have hsum : sumSlots L *ᵥ (v + v') = 0 := by
      calc
        sumSlots L *ᵥ (v + v') = sumSlots L *ᵥ (D (presentation L) *ᵥ w) := by
          rw [hDw]
        _ = (sumSlots L * D (presentation L)) *ᵥ w := by
          rw [Matrix.mulVec_mulVec]
        _ = 0 := by rw [sumSlots_mul_D, Matrix.zero_mulVec]
    have hadd : sumSlots L *ᵥ v + sumSlots L *ᵥ v' = 0 := by
      rw [Matrix.mulVec_add] at hsum
      exact hsum
    ext i
    exact (CharTwo.add_eq_zero).mp (congrFun hadd i)
  · intro hslot
    have hsum : sumSlots L *ᵥ (v + v') = 0 := by
      rw [Matrix.mulVec_add, hslot]
      ext i
      exact CharTwo.add_self_eq_zero _
    obtain ⟨w, hw, hDw⟩ :=
      (live_kernel L p (v + v') (hv.add hv')).mp hsum
    exact ⟨w, hw, hDw⟩

end TDA.Persistence.InterleavingComplexity
