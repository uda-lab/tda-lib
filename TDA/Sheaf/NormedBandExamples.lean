import TDA.Sheaf.NormedBand

/-! Amplitude of the band functors on the plane and on the real line. -/

set_option autoImplicit false

noncomputable section

open CategoryTheory
open TDA.Sheaf TDA.Sheaf.NormedBand

namespace TDA.Sheaf.NormedBandExamples

attribute [local instance] HasDerivedCategory.standard

variable (k : Type) [Ring k]

/-- On the plane the band functors have amplitude `[0, 2]`, for every radius. -/
example (a : ℝ) (K : DerivedCategory.Plus (TopologicalSheaf (ModuleCat.{0} k) (space (Fin 2 → ℝ))))
    (m n : ℤ) [K.IsGE m] [K.IsLE n] :
    ((T k (Fin 2 → ℝ) a).obj K).IsGE m ∧ ((T k (Fin 2 → ℝ) a).obj K).IsLE (n + 2) := by
  have := isGE_isLE_T_obj k (Fin 2 → ℝ) a K m n
  simpa using this

/-- On the real line the bound is `n + 1`, as for `BandConvolution.isLE_T_obj`. -/
example (a : ℝ) (K : DerivedCategory.Plus (TopologicalSheaf (ModuleCat.{0} k) (space ℝ))) (n : ℤ)
    [K.IsLE n] : ((T k ℝ a).obj K).IsLE (n + 1) := by
  have := isLE_T_obj k ℝ a K n
  simpa using this

/-- The fibre of `q` over a point of the plane is the closed ball around it. -/
example (a : ℝ) (y : Fin 2 → ℝ) :
    Set.range (fibreEmb (Fin 2 → ℝ) a y) = q (Fin 2 → ℝ) a ⁻¹' {y} :=
  range_fibreEmb a y

end TDA.Sheaf.NormedBandExamples
