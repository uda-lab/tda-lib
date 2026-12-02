import TDA.Sheaf.NormedBandConvolutionProduct

/-! Closed-ball convolution composition on the plane. -/

noncomputable section

open CategoryTheory Metric
open TDA.Sheaf TDA.Sheaf.NormedBand

namespace TDA.Sheaf.NormedBandConvolutionProductExamples

attribute [local instance] HasDerivedCategory.standard

local notation "V" => (Fin 2 → ℝ)

example : convolutionPlus ℚ V 1 ⋙ convolutionPlus ℚ V 2 ≅ convolutionPlus ℚ V (1 + 2) :=
  convolutionCompPlus ℚ V zero_le_one zero_le_two

example : (TComp ℚ V zero_le_one zero_le_two).hom ≫
      (bandIsoConvolutionPlus ℚ V (1 + 2)).hom =
    ((bandIsoConvolutionPlus ℚ V 1).hom ◫ (bandIsoConvolutionPlus ℚ V 2).hom) ≫
      (convolutionCompPlus ℚ V zero_le_one zero_le_two).hom :=
  bandIsoConvolutionPlus_comp ℚ V zero_le_one zero_le_two

example (z : AdditionChain.Space V 1 2) :
    ((AdditionChain.total V 1 2 z).1 : V) = (z.1 : V) + (z.2.1 : V) := rfl

end TDA.Sheaf.NormedBandConvolutionProductExamples
