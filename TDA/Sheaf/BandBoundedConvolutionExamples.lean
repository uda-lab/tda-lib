import TDA.Sheaf.BandBoundedConvolutionProduct
import TDA.Sheaf.BandAmplitudeExamples

/-! Bounded closed-interval convolution on the rational scalar sheaf in degree zero. -/

set_option autoImplicit false

noncomputable section

open CategoryTheory
open TDA.Sheaf TDA.Sheaf.BandConvolution

namespace TDA.Sheaf.BandBoundedConvolutionExamples

attribute [local instance] HasDerivedCategory.standard

private abbrev scalar := BandAmplitudeExamples.kRb

example :
    ((convolutionPlus ℚ 1).obj ((boundedToPlus _).obj scalar)).IsGE 0 ∧
      ((convolutionPlus ℚ 1).obj ((boundedToPlus _).obj scalar)).IsLE 1 :=
  isGE_isLE_convolutionPlus_obj ℚ 1 BandAmplitudeExamples.kR 0 0

example :=
  NatTrans.congr_app (bandIsoConvolutionBounded_unit ℚ) scalar

example :=
  NatTrans.congr_app (bandIsoConvolutionBounded_restr ℚ (show (1 : ℝ) ≤ 2 by norm_num)) scalar

example :=
  NatTrans.congr_app
    (bandIsoConvolutionBounded_comp ℚ (a := 1) (b := 2) (by norm_num) (by norm_num))
    scalar

end TDA.Sheaf.BandBoundedConvolutionExamples
