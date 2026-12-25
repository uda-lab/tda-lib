import TDA.Sheaf.NormedBandConvolutionSpecialization

/-! Closed-ball convolutions over the plane and the real line. -/

noncomputable section

open CategoryTheory
open TDA.Sheaf TDA.Sheaf.NormedBand

namespace TDA.Sheaf.NormedBandConvolutionExamples

attribute [local instance] HasDerivedCategory.standard

local notation "V" => Fin 2 → ℝ

example (F : DerivedCategory.Plus (TopologicalSheaf (ModuleCat.{0} ℚ) (space V))) :
    (T ℚ V 1).obj F ≅ (convolutionPlus ℚ V 1).obj F :=
  (bandIsoConvolutionPlus ℚ V 1).app F

example : (bandIsoConvolutionPlus ℚ V 1).hom ≫ convolutionAug ℚ V zero_le_one =
    aug ℚ V zero_le_one :=
  bandIsoConvolutionPlus_aug ℚ V zero_le_one

example (F : DerivedCategory.Plus (TopologicalSheaf (ModuleCat.{0} ℚ) (space V)))
    (m n : ℤ) [F.IsGE m] [F.IsLE n] :
    ((convolutionPlus ℚ V 1).obj F).IsGE m ∧ ((convolutionPlus ℚ V 1).obj F).IsLE (n + 2) := by
  simpa using isGE_isLE_convolutionPlus_obj ℚ V 1 F m n

example (a : ℝ) : convolutionPlus ℚ ℝ a = BandConvolution.convolutionPlus ℚ a :=
  convolutionPlus_real ℚ a

example : bandIsoConvolutionPlus ℚ V 1 ≪≫ eqToIso (convolutionPlus_eq_box 2 ℚ 1) =
    ClosedBoxConvolution.bandIsoConvolution 2 ℚ 1 :=
  bandIsoConvolutionPlus_eq_box 2 ℚ 1

end TDA.Sheaf.NormedBandConvolutionExamples
