import TDA.Sheaf.ClosedBoxAugmentation

/-! # Two-radius augmentation in dimension two -/

noncomputable section

open CategoryTheory TopCat DerivedCategory
open scoped NNReal

namespace TDA.Sheaf.ClosedBoxAugmentationExamples

open NormedBand

attribute [local instance] HasDerivedCategory.standard

variable (k : Type) [Field k]

/-- At radii one and two, the augmentations compose to the augmentation at radius three. -/
example (X : Plus ((space (Fin 2 → ℝ)).Sheaf (ModuleCat.{0} k))) :
    (TComp k (Fin 2 → ℝ) (NNReal.coe_nonneg 1) (NNReal.coe_nonneg 2)).inv.app X ≫
      (T k (Fin 2 → ℝ) 2).map ((aug k (Fin 2 → ℝ) (NNReal.coe_nonneg 1)).app X) ≫
      (aug k (Fin 2 → ℝ) (NNReal.coe_nonneg 2)).app X =
        (aug k (Fin 2 → ℝ)
          (add_nonneg (NNReal.coe_nonneg 1) (NNReal.coe_nonneg 2))).app X :=
  ClosedBoxConvolution.band_aug_composite 2 k 1 2 X

end TDA.Sheaf.ClosedBoxAugmentationExamples
