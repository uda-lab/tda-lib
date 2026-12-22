import TDA.Reeb.FunctionalDistortionInterleaving
import TDA.Reeb.HeightMapPairFromGeometricInterleaving
import TDA.Reeb.FunctionalDistortionHeightMapPair

open CategoryTheory
open scoped NNReal ENNReal

namespace TDA.Reeb

namespace RGraph

private theorem dFD_le_three_mul_of_interleaving {A B : RGraphCat} {ε : ℝ≥0}
    (i : GeometricInterleaving ε A B) :
    dFD A B ≤ (3 : ℝ≥0∞) * (ε : ℝ≥0∞) := by
  refine ENNReal.le_of_forall_pos_le_add ?_
  intro delta hdelta _
  let sigma : ℝ≥0 := delta / 3
  have hσ : 0 < sigma := by
    dsimp [sigma]
    exact div_pos hdelta (by norm_num)
  obtain ⟨P⟩ := exists_heightMapPair_of_geometricInterleaving i sigma hσ
  let w := FunctionalDistortionWitness.ofHeightMapPair P
  have hmul : (3 : ℝ≥0) * sigma = delta := by
    dsimp [sigma]
    rw [mul_comm]
    exact div_mul_cancel₀ delta (by norm_num)
  have hrad : (3 : ℝ≥0) * (ε + sigma) = 3 * ε + delta := by
    rw [mul_add, hmul]
  have hrad' :
      ((3 : ℝ≥0) * (ε + sigma) : ℝ≥0∞) =
        (3 : ℝ≥0∞) * (ε : ℝ≥0∞) + (delta : ℝ≥0∞) := by
    exact_mod_cast hrad
  calc
    dFD A B ≤ (3 * (ε + sigma) : ℝ≥0) := dFD_le_of_witness w
    _ = (3 : ℝ≥0∞) * (ε : ℝ≥0∞) + delta := hrad'

/-- The functional-distortion distance is at most three times the geometric interleaving
distance on every pair of graph objects. -/
theorem dFD_le_three_mul_geometricInterleavingDistance (X Y : RGraphCat) :
    dFD X Y ≤ (3 : ℝ≥0∞) * geometricInterleavingDistance X Y := by
  rw [geometricInterleavingDistance]
  simp only [ENNReal.mul_iInf_of_ne (by norm_num : (3 : ℝ≥0∞) ≠ 0) ENNReal.coe_ne_top]
  exact le_iInf₂ fun ε ⟨i⟩ => dFD_le_three_mul_of_interleaving i

end RGraph

end TDA.Reeb
