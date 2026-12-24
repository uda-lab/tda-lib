import TDA.Stability.FlowSpaceTranslationOrthant

/-!
# Orthant space translation fixtures

Apply the fixed-zero normalization and the triangle inequality to sheaves on every orthant.
-/

open CategoryTheory TopologicalSpace

universe u v

namespace TDA.Stability.Examples

open TDA.Sheaf.OrthantSheaf

example (n : ℕ) (V : Opens (orthantSpace n)) :
    (Opens.map ((orthantTranslation n).T 0)).obj V = V :=
  TDA.Stability.orthantTranslation_zero_fixed n V

example {n : ℕ} {C : Type u} [Category.{v} C] (F G H : (orthantSpace n).Sheaf C) :
    (orthantTranslation n).interleavingDistance F H ≤
      (orthantTranslation n).interleavingDistance F G +
        (orthantTranslation n).interleavingDistance G H :=
  TDA.Stability.orthantTranslation_interleavingDistance_triangle F G H

end TDA.Stability.Examples
