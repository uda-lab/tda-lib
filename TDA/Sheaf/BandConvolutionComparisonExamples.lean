import TDA.Sheaf.BandConvolutionComparison

/-! Radius restriction and the zero unit on the degree-zero rational scalar sheaf. -/

set_option autoImplicit false

noncomputable section

open CategoryTheory
open TDA.Sheaf TDA.Sheaf.BandConvolution

namespace TDA.Sheaf.BandConvolutionComparisonExamples

attribute [local instance] HasDerivedCategory.standard

private def scalarComplex : DerivedCategory.Plus (realLine.Sheaf (ModuleCat.{0} ℚ)) :=
  (DerivedCategory.Plus.singleFunctor _ 0).obj (locallyConstantScalarSheaf ℚ realLine)

example :
    (T ℚ 1).obj scalarComplex ≅ (convolutionPlus ℚ 1).obj scalarComplex :=
  (bandIsoConvolutionPlus ℚ 1).app scalarComplex

-- Specialize the unit square at the degree-zero scalar sheaf.
example :=
  NatTrans.congr_app (bandIsoConvolutionPlus_unit ℚ) scalarComplex

private theorem zero_le_one_radius : (0 : ℝ) ≤ 1 := by norm_num

example :
    (restr ℚ zero_le_one_radius).app scalarComplex ≫
      (bandIsoConvolutionPlus ℚ 0).hom.app scalarComplex =
    (bandIsoConvolutionPlus ℚ 1).hom.app scalarComplex ≫
      (convolutionRestr ℚ zero_le_one_radius).app scalarComplex :=
  NatTrans.congr_app (bandIsoConvolutionPlus_restr ℚ zero_le_one_radius) scalarComplex

end TDA.Sheaf.BandConvolutionComparisonExamples
