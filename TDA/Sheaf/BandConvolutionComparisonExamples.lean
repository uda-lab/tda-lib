import TDA.Sheaf.BandConvolutionComparison

/-! Radius restriction and the zero unit on the degree-zero rational scalar sheaf. -/

set_option autoImplicit false

noncomputable section

open CategoryTheory
open TDA.Sheaf TDA.Sheaf.BandConvolution

namespace TDA.Sheaf.BandConvolutionComparisonExamples

attribute [local instance] HasDerivedCategory.standard

private def scalarComplex : DerivedCategory.Plus (TopologicalSheaf (ModuleCat.{0} ℚ) realLine) :=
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

private abbrev window : Set realLine := Set.Icc 1 3

private abbrev windowComplex : DerivedCategory.Plus (TopologicalSheaf (ModuleCat.{0} ℚ) realLine) :=
  (DerivedCategory.Plus.singleFunctor _ 0).obj
    (locallyClosedConstant ℚ window isClosed_Icc.isLocallyClosed)

/-- The stalk at `2` of the radius-one convolution of the closed-window sheaf is
derived sections of its restriction to `[1,3]`. -/
example :
    (pullbackPlus ℚ (ptAt 2)).obj ((convolutionPlus ℚ 1).obj windowComplex) ≅
      (pushforwardPlus ℚ (toPt (TopCat.of window))).obj
        ((pullbackPlus ℚ (subspaceInclusion window)).obj windowComplex) := by
  let sectionsOn (I : Set realLine) :=
    (pushforwardPlus ℚ (toPt (TopCat.of I))).obj
      ((pullbackPlus ℚ (subspaceInclusion I)).obj windowComplex)
  have h : Set.Icc (2 - 1 : ℝ) (2 + 1) = window := by norm_num [window]
  exact (convolutionPlusStalkIso ℚ 1 2).app windowComplex ≪≫ eqToIso (congrArg sectionsOn h)

end TDA.Sheaf.BandConvolutionComparisonExamples
