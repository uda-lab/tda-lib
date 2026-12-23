import TDA.Stability.FlowSpaceTranslation
import TDA.Sheaf.RaySheaf

/-!
# Ray sheaves as fixed-zero translation flows

The ray translation fixes every open at zero. Its existing sheaf distance therefore inherits
the triangle inequality from the strong-flow distance.
-/

open CategoryTheory TopologicalSpace TopCat
open scoped NNReal ENNReal

universe u

namespace TDA.Stability

open TDA.Sheaf.RaySheaf

/-- The zero preimage map of the ray translation fixes every open. -/
theorem rayTranslation_zero_fixed (V : Opens raySpace) :
    (Opens.map (rayTranslation.T 0)).obj V = V := by
  change (Opens.map (rayTranslate 0)).obj V = V
  have h : rayTranslate 0 = 𝟙 raySpace := by
    ext x
    simp [rayTranslate]
  rw [h]
  rfl

variable {C : Type u} [Category.{0} C]

private def rayWitnessToSpace {ε : ℝ≥0} {F G : raySpace.Sheaf C}
    (i : RaySheafInterleaving ε F G) : rayTranslation.Interleaving ε F G :=
  ⟨i.φ, i.ψ, i.φ_ψ, i.ψ_φ⟩

private def rayWitnessFromSpace {ε : ℝ≥0} {F G : raySpace.Sheaf C}
    (i : rayTranslation.Interleaving ε F G) : RaySheafInterleaving ε F G :=
  ⟨i.φ, i.ψ, i.φ_ψ, i.ψ_φ⟩

private theorem raySheafInterleavingDistance_eq_space (F G : raySpace.Sheaf C) :
    raySheafInterleavingDistance F G = rayTranslation.interleavingDistance F G := by
  apply le_antisymm
  · exact le_iInf₂ fun ε ⟨i⟩ => iInf₂_le ε ⟨rayWitnessFromSpace i⟩
  · exact le_iInf₂ fun ε ⟨i⟩ => iInf₂_le ε ⟨rayWitnessToSpace i⟩

/-- The existing extended ray-sheaf interleaving distance satisfies the triangle inequality. -/
theorem raySheafInterleavingDistance_triangle (F G H : raySpace.Sheaf C) :
    raySheafInterleavingDistance F H ≤
      raySheafInterleavingDistance F G + raySheafInterleavingDistance G H := by
  rw [raySheafInterleavingDistance_eq_space F H, raySheafInterleavingDistance_eq_space F G,
    raySheafInterleavingDistance_eq_space G H]
  exact TDA.Sheaf.SpaceTranslation.interleavingDistance_triangle rayTranslation C
    rayTranslation_zero_fixed F G H

end TDA.Stability
