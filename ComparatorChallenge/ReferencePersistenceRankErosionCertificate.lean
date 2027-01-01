import ComparatorChallenge.ReferencePersistenceF2GridErosion

set_option autoImplicit false

universe u

namespace TDA.Persistence

open CategoryTheory
open scoped TDA.Persistence NNReal ENNReal

variable {k : Type u} [Field k] {n : ℕ}
variable {M N : PModule.{u,0,u} k (Fin n → ℝ)}

namespace F2GridRep

open RatGrid

variable {n : ℕ} (R S : F2GridRep n)

theorem runErosion_eq_pass_iff_rankErosionDistance_le (hR : R.Valid) (hS : S.Valid) {e : ℚ}
    (he : 0 ≤ e) :
    runErosion R S e = .pass ↔
      rankErosionDistance (R.grid.lan.obj (R.toModule hR)) (S.grid.lan.obj (S.toModule hS)) ≤
        ((radius e he : ℝ≥0) : ℝ≥0∞) := by
  sorry

end F2GridRep

end TDA.Persistence
