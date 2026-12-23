import TDA.Stability.FlowSpaceTranslationRay

/-!
# Ray space translation fixtures

Apply the fixed-zero normalization and the triangle inequality to ray sheaves with values in
any `C : Type u` and `[Category.{0} C]`.
-/

open CategoryTheory TopologicalSpace

universe u

namespace TDA.Stability.Examples

open TDA.Sheaf.RaySheaf

example (V : Opens raySpace) : (Opens.map (rayTranslation.T 0)).obj V = V :=
  TDA.Stability.rayTranslation_zero_fixed V

example {C : Type u} [Category.{0} C] (F G H : raySpace.Sheaf C) :
    raySheafInterleavingDistance F H ≤
      raySheafInterleavingDistance F G + raySheafInterleavingDistance G H :=
  TDA.Stability.raySheafInterleavingDistance_triangle F G H

end TDA.Stability.Examples
