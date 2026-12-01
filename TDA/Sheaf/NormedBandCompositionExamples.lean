import TDA.Sheaf.NormedBandComposition

/-! The composition isomorphism of the band functors on the plane. -/

set_option autoImplicit false

noncomputable section

open CategoryTheory
open TDA.Sheaf TDA.Sheaf.NormedBand

namespace TDA.Sheaf.NormedBandCompositionExamples

attribute [local instance] HasDerivedCategory.standard

variable (k : Type) [Ring k]

/-- On the plane, the band functors of radii `1` and `2` compose to the one of radius `1 + 2`. -/
example : T k (Fin 2 → ℝ) 1 ⋙ T k (Fin 2 → ℝ) 2 ≅ T k (Fin 2 → ℝ) (1 + 2) :=
  TComp k (Fin 2 → ℝ) zero_le_one zero_le_two

/-- The composition isomorphism at radii `0` and `0`. -/
example : T k (Fin 2 → ℝ) 0 ⋙ T k (Fin 2 → ℝ) 0 ≅ T k (Fin 2 → ℝ) (0 + 0) :=
  TComp k (Fin 2 → ℝ) le_rfl le_rfl

/-- The central square on the plane has invertible base change at radii `-1` and `1`. -/
example : IsIso (baseChange k (pr₁₂_q (Fin 2 → ℝ) (-1) 1)) :=
  isIso_baseChange_pr₁₂_q k (Fin 2 → ℝ) (-1) 1

end TDA.Sheaf.NormedBandCompositionExamples
