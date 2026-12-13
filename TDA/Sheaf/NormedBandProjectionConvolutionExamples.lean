import TDA.Sheaf.NormedBandProjectionConvolution
import TDA.Sheaf.BandSkyscraperDistance

/-! Identity projection of witnesses between skyscrapers at radii one and zero. -/

set_option autoImplicit false

noncomputable section

open CategoryTheory DerivedCategory
open scoped ENNReal

namespace TDA.Sheaf.NormedBand

attribute [local instance] HasDerivedCategory.standard

local notation "I" => 𝟙 (space ℝ)
local notation "Q" => pushforwardPlus ℚ (𝟙 (space ℝ))
local notation "S" => BandConvolution.skyscraper ℚ

private theorem id_nonexpanding (x y : ℝ) : dist (I x) (I y) ≤ dist x y := le_rfl

private theorem projectPointWitness (x y : ℝ) {r : ℝ} (hr : 0 ≤ r)
    (hxy : |x - y| ≤ r) :
    Nonempty (BandConvolution.ConvolutionWitness ℚ hr ((Q).obj (S x)) ((Q).obj (S y))) := by
  obtain ⟨v⟩ := (BandConvolution.nonempty_witness_skyscraper_iff ℚ x y hr).mpr hxy
  let b := (realBandWitnessEquiv ℚ hr (S x) (S y)).symm v
  let w := convolutionWitnessEquiv ℚ ℝ hr (S x) (S y) b
  exact ⟨projectConvolutionWitness ℚ I id_nonexpanding w⟩

example : BandConvolution.distance (S 0) (S 1) = 1 ∧
    Nonempty (BandConvolution.ConvolutionWitness ℚ zero_le_one ((Q).obj (S 0))
      ((Q).obj (S 1))) := by
  constructor
  · rw [BandConvolution.distance_skyscraper]
    norm_num
  · exact projectPointWitness 0 1 zero_le_one (by norm_num)

example :
    Nonempty (BandConvolution.ConvolutionWitness ℚ (le_refl (0 : ℝ)) ((Q).obj (S 0))
      ((Q).obj (S 0))) :=
  projectPointWitness 0 0 (le_refl 0) (by norm_num)

end TDA.Sheaf.NormedBand
