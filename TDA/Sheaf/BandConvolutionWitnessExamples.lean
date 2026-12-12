import TDA.Sheaf.BandConvolutionWitness
import TDA.Sheaf.BandAmplitudeExamples
import TDA.Sheaf.BandSkyscraperDistance

/-! Finite and empty sets of witness radii for real-line convolution. -/

set_option autoImplicit false

noncomputable section

open CategoryTheory
open TDA.Sheaf TDA.Sheaf.BandConvolution
open scoped ENNReal ZeroObject

namespace TDA.Sheaf.BandConvolutionWitnessExamples

attribute [local instance] HasDerivedCategory.standard

example :
    Nonempty (ConvolutionWitness ℚ (show (0 : ℝ) ≤ 1 by norm_num)
      (skyscraper ℚ 0) (skyscraper ℚ 1)) :=
  convolutionWitnessEquiv.nonempty_congr.mp
    ((nonempty_witness_skyscraper_iff ℚ 0 1 _).2 (by norm_num))

example : convolutionDistance ℚ (skyscraper ℚ 0) (skyscraper ℚ 1) = 1 := by
  rw [convolutionDistance_eq, distance_skyscraper]
  norm_num

example : convolutionDistance ℚ (skyscraper ℚ 0) 0 = ⊤ :=
  (convolutionDistance_eq ℚ _ _).trans (distance_skyscraper_zero ℚ 0)

example :
    Nonempty (ConvolutionWitnessBounded ℚ (le_refl (0 : ℝ))
      BandAmplitudeExamples.kRb BandAmplitudeExamples.kRb) :=
  convolutionWitnessBoundedEquiv.nonempty_congr.mp
    (WitnessB.nonempty_zero_iff.mpr ⟨Iso.refl _⟩)

example :
    convolutionDistanceBounded ℚ BandAmplitudeExamples.kRb BandAmplitudeExamples.kRb = 0 := by
  rw [convolutionDistanceBounded_eq, distanceB_self]

end TDA.Sheaf.BandConvolutionWitnessExamples
