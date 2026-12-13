import TDA.Sheaf.NormedBandProjectionConvolution
import TDA.Sheaf.NormedBandConvolutionDistance

/-!
# Non-expansion of convolution distance under projection

Derived direct image along a 1-Lipschitz map to the real line preserves admissible radii.
Taking their extended infimum bounds the real-line band distance by the source convolution
distance.
-/

set_option autoImplicit false

noncomputable section

open CategoryTheory DerivedCategory
open scoped NNReal ENNReal

namespace TDA.Sheaf.NormedBand

variable (k : Type) [Field k] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  (ℓ : space E ⟶ realLine) (h : ∀ x y : E, dist (ℓ x) (ℓ y) ≤ dist x y)

variable [HasDerivedCategory ((space E).Sheaf (ModuleCat.{0} k))]
  [HasDerivedCategory ((TopCat.of (E × E)).Sheaf (ModuleCat.{0} k))]
  [∀ a : ℝ, HasDerivedCategory ((additionCylinder E a).Sheaf (ModuleCat.{0} k))]
  [∀ a b : ℝ, HasDerivedCategory ((AdditionChain.Space E a b).Sheaf (ModuleCat.{0} k))]
  [∀ a : ℝ, HasDerivedCategory ((D E a).Sheaf (ModuleCat.{0} k))]
  [∀ a b : ℝ, HasDerivedCategory ((Z E a b).Sheaf (ModuleCat.{0} k))]
  [HasDerivedCategory (pt.Sheaf (ModuleCat.{0} k))]
  [∀ a b : ℝ, HasDerivedCategory ((TopCat.of (Set.Icc a b)).Sheaf (ModuleCat.{0} k))]
  [HasDerivedCategory (realLine.Sheaf (ModuleCat.{0} k))]
  [∀ A : Set (ℝ × ℝ), HasDerivedCategory ((TopCat.of A).Sheaf (ModuleCat.{0} k))]
  [∀ A : Set (ℝ × ℝ × ℝ), HasDerivedCategory ((TopCat.of A).Sheaf (ModuleCat.{0} k))]

local notation "P" => pushforwardPlus k ℓ

include h in
/-- Every closed-ball convolution witness radius is a band witness radius for the
derived direct images along the 1-Lipschitz map to the real line. -/
theorem project_admissible (F G : Plus ((space E).Sheaf (ModuleCat.{0} k))) :
    {r : ℝ≥0 | Nonempty (ConvolutionWitness k E r.coe_nonneg F G)} ⊆
    {r : ℝ≥0 | Nonempty (BandConvolution.Witness k r.coe_nonneg ((P).obj F) ((P).obj G))} := by
  rintro r ⟨w⟩
  exact ⟨projectIntervalBand k ℓ h w⟩

include h in
/-- The band distance of the derived direct images along a 1-Lipschitz map to the real
line is at most the closed-ball convolution distance of the source objects. -/
theorem distance_project_le (F G : Plus ((space E).Sheaf (ModuleCat.{0} k))) :
    BandConvolution.distance ((P).obj F) ((P).obj G) ≤ convolutionDistance k E F G :=
  distance_le_convolutionDistance_of_transport k E F G ((P).obj F) ((P).obj G)
    (fun _ hw => project_admissible k ℓ h F G hw)

end TDA.Sheaf.NormedBand
