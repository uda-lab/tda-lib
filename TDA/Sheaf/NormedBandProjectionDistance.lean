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

variable [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (space E))]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (TopCat.of (E × E)))]
  [∀ a : ℝ, HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (additionCylinder E a))]
  [∀ a b : ℝ, HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (AdditionChain.Space E a b))]
  [∀ a : ℝ, HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (D E a))]
  [∀ a b : ℝ, HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (Z E a b))]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) pt)]
  [∀ a b : ℝ, HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (TopCat.of (Set.Icc a b)))]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) realLine)]
  [∀ A : Set (ℝ × ℝ), HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (TopCat.of A))]
  [∀ A : Set (ℝ × ℝ × ℝ), HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (TopCat.of A))]

local notation "P" => pushforwardPlus k ℓ

include h in
/-- Every closed-ball convolution witness radius is a band witness radius for the
derived direct images along the 1-Lipschitz map to the real line. -/
theorem project_admissible (F G : Plus (TopologicalSheaf (ModuleCat.{0} k) (space E))) :
    {r : ℝ≥0 | Nonempty (ConvolutionWitness k E r.coe_nonneg F G)} ⊆
    {r : ℝ≥0 | Nonempty (BandConvolution.Witness k r.coe_nonneg ((P).obj F) ((P).obj G))} := by
  rintro r ⟨w⟩
  exact ⟨projectIntervalBand k ℓ h w⟩

include h in
/-- The band distance of the derived direct images along a 1-Lipschitz map to the real
line is at most the closed-ball convolution distance of the source objects. -/
theorem distance_project_le (F G : Plus (TopologicalSheaf (ModuleCat.{0} k) (space E))) :
    BandConvolution.distance ((P).obj F) ((P).obj G) ≤ convolutionDistance k E F G :=
  distance_le_convolutionDistance_of_transport k E F G ((P).obj F) ((P).obj G)
    (fun _ hw => project_admissible k ℓ h F G hw)

end TDA.Sheaf.NormedBand
