import TDA.Stability.FlowSpaceTranslation
import TDA.Sheaf.OrthantSheaf

/-!
# Orthant sheaves as fixed-zero translation flows

The diagonal orthant translation fixes every open at zero, so its sheaf interleaving distance
inherits the extended triangle inequality from the strong-flow distance.
-/

open CategoryTheory TopologicalSpace TopCat
open scoped NNReal ENNReal

universe u v

namespace TDA.Stability

open TDA.Sheaf.OrthantSheaf
open TDA.Sheaf.AlexandrovCoordinateTranslation

/-- The zero preimage map of each orthant translation fixes every open. -/
theorem orthantTranslation_zero_fixed (n : ℕ) (V : Opens (orthantSpace n)) :
    (Opens.map ((orthantTranslation n).T 0)).obj V = V := by
  change (Opens.map (orthantTranslate 0)).obj V = V
  have h : orthantTranslate 0 = 𝟙 (orthantSpace n) := by
    ext x
    simp [orthantTranslate, downTranslation]
  rw [h]
  rfl

/-- The extended sheaf interleaving distance on every orthant satisfies the triangle inequality. -/
theorem orthantTranslation_interleavingDistance_triangle {n : ℕ} {C : Type u}
    [Category.{v} C] (F G H : (orthantSpace n).Sheaf C) :
    (orthantTranslation n).interleavingDistance F H ≤
      (orthantTranslation n).interleavingDistance F G +
        (orthantTranslation n).interleavingDistance G H :=
  TDA.Sheaf.SpaceTranslation.interleavingDistance_triangle (orthantTranslation n) C
    (orthantTranslation_zero_fixed n) F G H

end TDA.Stability
