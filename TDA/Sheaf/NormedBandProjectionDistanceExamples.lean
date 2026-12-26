import TDA.Sheaf.NormedBandProjectionDistance
import TDA.Sheaf.BandSkyscraperDistance

/-! Boundary cases and sharpness of non-expansion under projection to the real line. -/

set_option autoImplicit false

noncomputable section

open CategoryTheory DerivedCategory
open scoped NNReal ENNReal

namespace TDA.Sheaf.NormedBand

section Boundaries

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

example (F G : Plus (TopologicalSheaf (ModuleCat.{0} k) (space E)))
    (hempty : ∀ r : ℝ≥0, IsEmpty (ConvolutionWitness k E r.coe_nonneg F G)) :
    convolutionDistance k E F G = ⊤ ∧
      BandConvolution.distance ((P).obj F) ((P).obj G) ≤ convolutionDistance k E F G := by
  have ht := (convolutionDistance_eq_top_iff k E F G).mpr hempty
  exact ⟨ht, ht ▸ le_top⟩

include h in
example (F G : Plus (TopologicalSheaf (ModuleCat.{0} k) (space E)))
    (_ : IsEmpty (ConvolutionWitness k E (le_refl (0 : ℝ)) F G))
    (hzero : convolutionDistance k E F G = 0) :
    BandConvolution.distance ((P).obj F) ((P).obj G) = 0 := by
  have bound := distance_project_le k ℓ h F G
  rw [hzero] at bound
  exact nonpos_iff_eq_zero.mp bound

end Boundaries

attribute [local instance] HasDerivedCategory.standard

local notation "I" => 𝟙 (space ℝ)
local notation "Q" => pushforwardPlus ℚ (𝟙 (space ℝ))

example :
    let M := BandConvolution.constantCoefficients ℚ pt
    let X := (pushforwardPlus ℚ (ptOf (X := space ℝ) (0 : ℝ))).obj M
    let Y := (pushforwardPlus ℚ (ptOf (X := space ℝ) (1 : ℝ))).obj M
    BandConvolution.distance ((Q).obj X) ((Q).obj Y) = convolutionDistance ℚ ℝ X Y ∧
      convolutionDistance ℚ ℝ X Y = 1 := by
  intro M X Y
  have target : BandConvolution.distance ((Q).obj X) ((Q).obj Y) = 1 := by
    refine (BandConvolution.distance_congr
      (projectionPointIso (I) ℚ 0) (projectionPointIso (I) ℚ 1)).trans ?_
    change BandConvolution.distance (BandConvolution.skyscraper ℚ 0)
      (BandConvolution.skyscraper ℚ 1) = 1
    rw [BandConvolution.distance_skyscraper]
    norm_num
  have lower := distance_project_le ℚ (I) (fun _ _ => le_rfl) X Y
  have upper : convolutionDistance ℚ ℝ X Y ≤ 1 := by
    let r := (1 : ℝ≥0)
    let f := ptOf (X := space ℝ) (0 : ℝ)
    let g := ptOf (X := space ℝ) (1 : ℝ)
    have displacement (z : pt) : dist (f z) (g z) ≤ (r : ℝ) := by
      change dist (0 : ℝ) 1 ≤ (r : ℝ)
      rw [show (r : ℝ) = 1 from NNReal.coe_one]
      norm_num [Real.dist_eq]
    have w : ConvolutionWitness ℚ ℝ r.coe_nonneg X Y :=
      convolutionDirectImageWitness ℚ ℝ r.coe_nonneg f g displacement M
    calc
      convolutionDistance ℚ ℝ X Y ≤ (r : ℝ≥0∞) := iInf₂_le r (Nonempty.intro w)
      _ = 1 := ENNReal.coe_one
  have source := le_antisymm upper (target.ge.trans lower)
  exact ⟨target.trans source.symm, source⟩

end TDA.Sheaf.NormedBand
