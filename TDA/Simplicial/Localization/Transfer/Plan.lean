import TDA.Simplicial.Localization.Weighted
import TDA.Simplicial.Localization.Subdivision
import TDA.Simplicial.Patch.Complex

set_option autoImplicit false

namespace TDA.Simplicial.Localization

variable {r c : ℕ}

/-- The subdivision plan for the port complex, with row edges weighted by one and collar
depth `3*r+1`. -/
noncomputable def plan (P : Patch.Ports r c) : Plan (Patch.size P) where
  base := Patch.complex P
  dim := by
    intro s hs
    exact Patch.card_le_three_of_mem P
      ((FiniteComplex.mem_toPre (Patch.complex P) s).mpr hs)
  weight := weights P
  positive := fun e => (weights_bounds P e).1
  depth := 3 * r + 1
  depth_pos := Nat.succ_pos _

end TDA.Simplicial.Localization
