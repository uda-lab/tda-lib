import TDA.Sheaf.NormedBandConvolutionDistance
import TDA.Sheaf.BandSkyscraperDistance

/-! An empty family of convolution witness radii on the real line. -/

set_option autoImplicit false

noncomputable section

open CategoryTheory
open scoped ENNReal ZeroObject

namespace TDA.Sheaf.NormedBand

attribute [local instance] HasDerivedCategory.standard

/-- The ℚ-coefficient skyscraper at the origin has infinite convolution distance from zero. -/
theorem convolutionDistance_real_skyscraper_zero :
    convolutionDistance ℚ ℝ (BandConvolution.skyscraper ℚ 0) 0 = ⊤ :=
  (convolutionDistance_real ℚ _ _).trans (BandConvolution.distance_skyscraper_zero ℚ 0)

end TDA.Sheaf.NormedBand
