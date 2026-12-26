import TDA.Sheaf.BandAdditionComparison

/-!
# Addition-coordinate composition at an endpoint

At sum radius three, increments from the radii one and two cylinders have a
unique pair over the right endpoint. The comparison still uses the base-change
map when one radius is zero.
-/

set_option autoImplicit false

noncomputable section

open CategoryTheory Limits

namespace TDA.Sheaf.BandConvolution.AdditionChain

attribute [local instance] HasDerivedCategory.standard

private def endpoint : additionCylinder (1 + 2 : ℝ) :=
  (⟨3, by norm_num⟩, 0)

example : (intervalFibration 1 2).lo endpoint = 1 ∧
    (intervalFibration 1 2).hi endpoint = 1 := by
  change max (-1) ((3 : ℝ) - 2) = 1 ∧ min 1 ((3 : ℝ) + 2) = 1
  norm_num

example : (cylinderCompPlus ℚ (a := 0) (b := 2) (by norm_num) (by norm_num)).hom ≫
    totalRestr ℚ 0 2 = toChain ℚ 0 2 :=
  cylinderCompPlus_hom_totalRestr ℚ (by norm_num) (by norm_num)

private def scalarComplex : DerivedCategory.Plus (TopologicalSheaf (ModuleCat.{0} ℚ) realLine) :=
  (DerivedCategory.Plus.singleFunctor _ 0).obj (locallyConstantScalarSheaf ℚ realLine)

example :=
  NatTrans.congr_app
    (bandIsoConvolutionPlus_comp ℚ (a := 1) (b := 2) (by norm_num) (by norm_num)) scalarComplex

end TDA.Sheaf.BandConvolution.AdditionChain
