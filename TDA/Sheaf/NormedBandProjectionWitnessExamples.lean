import TDA.Sheaf.NormedBandProjectionWitness
import TDA.Sheaf.NormedBandConvolutionWitness
import TDA.Sheaf.BandSkyscraperDistance

/-! Radius and distance examples for projection of closed-band witnesses. -/

noncomputable section

open CategoryTheory DerivedCategory
open scoped NNReal ENNReal ZeroObject

namespace TDA.Sheaf.NormedBand

attribute [local instance] HasDerivedCategory.standard

local notation "S" => BandConvolution.skyscraper ℚ
local notation "Q" => pushforwardPlus ℚ (𝟙 (space ℝ))

example (A B : Plus (TopologicalSheaf (ModuleCat.{0} ℚ) realLine))
    (hd : BandConvolution.distance A B < ⊤) :
    ∃ r : ℝ≥0, Nonempty (Witness ℚ ℝ r.coe_nonneg ((Q).obj A) ((Q).obj B)) := by
  obtain ⟨r, _, ⟨w⟩⟩ := BandConvolution.distance_lt_iff.mp hd
  exact ⟨r, ⟨projectWitness ℚ (𝟙 (space ℝ)) (fun _ _ => le_rfl)
    ((realBandWitnessEquiv ℚ r.coe_nonneg A B).symm w)⟩⟩

example : BandConvolution.distance (S 0) (S 1) = 1 ∧
    Nonempty (Witness ℚ ℝ zero_le_one ((Q).obj (S 0)) ((Q).obj (S 1))) := by
  constructor
  · rw [BandConvolution.distance_skyscraper]
    norm_num
  obtain ⟨w⟩ := (BandConvolution.nonempty_witness_skyscraper_iff ℚ 0 1
    zero_le_one).mpr (by norm_num)
  exact ⟨projectWitness ℚ (𝟙 (space ℝ)) (fun _ _ => le_rfl)
    ((realBandWitnessEquiv ℚ zero_le_one (S 0) (S 1)).symm w)⟩

example (x : ℝ) :
    Nonempty (Witness ℚ ℝ (le_refl (0 : ℝ)) ((Q).obj (S x)) ((Q).obj (S x))) := by
  obtain ⟨w⟩ := (BandConvolution.nonempty_witness_skyscraper_iff ℚ x x
    (le_refl (0 : ℝ))).mpr (by simp)
  exact ⟨projectWitness ℚ (𝟙 (space ℝ)) (fun _ _ => le_rfl)
    ((realBandWitnessEquiv ℚ (le_refl 0) (S x) (S x)).symm w)⟩

example : BandConvolution.distance (S 0) 0 = ⊤ ∧
    ∀ r : ℝ≥0, IsEmpty (Witness ℚ ℝ r.coe_nonneg (S 0) 0) := by
  have ht := BandConvolution.distance_skyscraper_zero ℚ 0
  exact ⟨ht, fun r => ⟨fun w => (BandConvolution.distance_eq_top_iff.mp ht r).false
    (realBandWitnessEquiv ℚ r.coe_nonneg (S 0) 0 w)⟩⟩

end TDA.Sheaf.NormedBand
