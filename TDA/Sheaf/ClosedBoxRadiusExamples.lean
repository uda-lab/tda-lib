import TDA.Sheaf.ClosedBoxRadius

/-! # Nested scalar restrictions and composition in dimension three -/

noncomputable section

open CategoryTheory TDA.Sheaf TDA.Sheaf.ClosedBoxConvolution
open scoped NNReal

namespace TDA.Sheaf.ClosedBoxRadiusExamples

attribute [local instance] HasDerivedCategory.standard

variable (k : Type) [Field k]

/-- From radius two to zero, restriction through the unit cube is the direct restriction. -/
example : convolutionRestr 3 k (show (1 : ℝ≥0) ≤ 2 by norm_num) ≫
    convolutionRestr 3 k (show (0 : ℝ≥0) ≤ 1 by norm_num) =
    convolutionRestr 3 k (show (0 : ℝ≥0) ≤ 2 by norm_num) :=
  convolutionRestr_trans 3 k (show (0 : ℝ≥0) ≤ 1 by norm_num) (by norm_num)

/-- The compositors agree on an input complex, including at zero radius. -/
example (s : ℝ≥0) (F : DerivedCategory.Plus (TopologicalSheaf (ModuleCat.{0} k) (TopCat.of (Fin 3 → ℝ)))) :
    ((NormedBand.TComp k (Fin 3 → ℝ) (NNReal.coe_nonneg 0) s.coe_nonneg).hom ≫
      (bandIsoConvolution 3 k (0 + s)).hom).app F =
      (((bandIsoConvolution 3 k 0).hom ◫ (bandIsoConvolution 3 k s).hom) ≫
        (convolutionComp 3 k 0 s).hom).app F :=
  NatTrans.congr_app (bandIsoConvolution_comp 3 k 0 s) F

end TDA.Sheaf.ClosedBoxRadiusExamples
