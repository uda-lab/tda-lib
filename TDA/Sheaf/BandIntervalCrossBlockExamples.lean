import TDA.Sheaf.BandIntervalCrossBlock
import TDA.Sheaf.BandIntervalEndpointExt
import TDA.Sheaf.RealIntervalSectionsExamples

/-! The central block at the open-interval threshold in adjacent effective degrees. -/

noncomputable section

open CategoryTheory CategoryTheory.Abelian DerivedCategory
open TDA.Persistence TDA.Sheaf.RealStratification TDA.Sheaf.RealIntervalSetsExamples
open TDA.Sheaf.AlternatingDiagram TDA.Sheaf.RealConstructible
open TDA.Sheaf.RealIntervalSectionsExamples
open TDA.Sheaf.ClientExamples (q2 q2_strictMono Jc intervalSet_q2_Jc)
open scoped ZeroObject

namespace TDA.Sheaf.BandConvolution.Examples

attribute [local instance] HasDerivedCategory.standard hasExt_sheaf_realLine

private def closedEndpoints : IntervalEndpoints := .icc 0 1 zero_le_one
private def openEndpoints : IntervalEndpoints := .ioo 0 1 zero_lt_one

private def closedSingle : GradedInterval 2 := ⟨Jc, 1⟩
private def openSingle : GradedInterval 2 := ⟨Joo, 1⟩
private def closedDegreeZero : GradedInterval 2 := ⟨Jc, 0⟩

local notation "A" => GradedInterval.obj ℚ q2_strictMono closedSingle
local notation "B" => GradedInterval.obj ℚ q2_strictMono openSingle
local notation "A0" => GradedInterval.obj ℚ q2_strictMono closedDegreeZero

private theorem zeroRadius_nonneg : 0 ≤ (0 : ℝ) := le_rfl

private theorem closedDegreeZero_distance_eq_top : distance A0 0 = ⊤ := by
  exact distance_interval_Icc_zero ℚ q2_strictMono closedDegreeZero zero_le_one
    (by simpa [closedDegreeZero] using intervalSet_q2_Jc)

private theorem closedDegreeZeroAug_ne_zero :
    (aug ℚ (add_nonneg zeroRadius_nonneg zeroRadius_nonneg)).app A0 ≠ 0 := by
  intro hzero
  obtain ⟨w⟩ :=
    (nonempty_witness_zero_iff (k := ℚ) (hε := zeroRadius_nonneg)).mpr hzero
  exact (distance_eq_top_iff.mp closedDegreeZero_distance_eq_top
    ⟨0, zeroRadius_nonneg⟩).false w

example : closedEndpoints.extOneAllowed openEndpoints := by
  have h := finrank_intervalExtOne_add_card ℚ q2_strictMono Jc Joo
  have hv : Fintype.card (intervalCommonVertices (m := 2) Jc Joo) = 1 := by decide
  have ha : Fintype.card (intervalExtArrows (m := 2) Jc Joo) = 2 := by decide
  have hh := closedEndpoints.finrank_intervalSheaf_hom (k := ℚ) openEndpoints
    q2_strictMono q2_strictMono intervalSet_q2_Jc intervalSet_q2_Joo
  have hn : ¬ closedEndpoints.homAllowed openEndpoints := fun h => h.2.1
  rw [ite_eq_right hn] at hh
  have htest := closedEndpoints.finrank_intervalExtOne (k := ℚ) openEndpoints
    q2_strictMono q2_strictMono intervalSet_q2_Jc intervalSet_q2_Joo
  by_contra hno
  rw [ite_eq_right hno] at htest
  omega

example (f : (T ℚ (1 / 2)).obj A ⟶ B) (g : (T ℚ (1 / 2)).obj B ⟶ A) :
    (TComp ℚ (by norm_num : 0 ≤ (1 / 2 : ℝ))
      (by norm_num : 0 ≤ (1 / 2 : ℝ))).inv.app A ≫
      (T ℚ (1 / 2)).map f ≫ g = 0 := by
  refine bandComposite_eq_zero_of_ne_normalized_block q2_strictMono q2_strictMono
    q2_strictMono closedSingle openSingle closedSingle closedEndpoints openEndpoints
    closedEndpoints intervalSet_q2_Jc intervalSet_q2_Joo intervalSet_q2_Jc
    (s := 1) (by norm_num) zero_le_one ?_ ?_ ?_ rfl ?_ (Or.inl ?_) f g
  · norm_num [closedEndpoints, IntervalEndpoints.normalizationThreshold]
  · norm_num [openEndpoints, IntervalEndpoints.normalizationThreshold]
  · norm_num [closedEndpoints, IntervalEndpoints.normalizationThreshold]
  · rfl
  · norm_num [IntervalEndpoints.effectiveDegree, IntervalEndpoints.hasDegreeOneOutput,
      closedEndpoints, openEndpoints, closedSingle, openSingle]

/-- Radius-one convolution is injective on outer maps of a closed unit interval. -/
example (f g : (T ℚ (0 + 0)).obj A0 ⟶ A0)
    (hfg : (T ℚ 1).map f = (T ℚ 1).map g) : f = g := by
  exact map_T_injective_of_normalized_match
    q2_strictMono q2_strictMono closedDegreeZero closedDegreeZero
    closedEndpoints closedEndpoints
    (by simpa [closedDegreeZero, closedEndpoints, IntervalEndpoints.support]
      using intervalSet_q2_Jc)
    (by simpa [closedDegreeZero, closedEndpoints, IntervalEndpoints.support]
      using intervalSet_q2_Jc)
    (ε := 0) (s := 1) (by norm_num) (by norm_num)
    (by norm_num [closedEndpoints, IntervalEndpoints.normalizationThreshold])
    (by norm_num [closedEndpoints, IntervalEndpoints.normalizationThreshold])
    rfl
    rfl f g hfg

private theorem map_T_nonzero_of_closedInterval
    (f : (T ℚ (0 + 0)).obj A0 ⟶ A0) (hf : f ≠ 0) : (T ℚ 1).map f ≠ 0 := by
  intro hzero
  have hfg : (T ℚ 1).map f =
      (T ℚ 1).map (0 : (T ℚ (0 + 0)).obj A0 ⟶ A0) := by
    rw [hzero]
    simp
  have heq := map_T_injective_of_normalized_match
    q2_strictMono q2_strictMono closedDegreeZero closedDegreeZero
    closedEndpoints closedEndpoints
    (by simpa [closedDegreeZero, closedEndpoints, IntervalEndpoints.support]
      using intervalSet_q2_Jc)
    (by simpa [closedDegreeZero, closedEndpoints, IntervalEndpoints.support]
      using intervalSet_q2_Jc)
    (ε := 0) (s := 1) (by norm_num) (by norm_num)
    (by norm_num [closedEndpoints, IntervalEndpoints.normalizationThreshold])
    (by norm_num [closedEndpoints, IntervalEndpoints.normalizationThreshold])
    rfl
    rfl f 0 hfg
  exact hf heq

/-- Radius-one convolution preserves a concrete nonzero closed-interval outer map. -/
example : (T ℚ 1).map
    ((aug ℚ (add_nonneg zeroRadius_nonneg zeroRadius_nonneg)).app A0) ≠ 0 :=
  map_T_nonzero_of_closedInterval
    ((aug ℚ (add_nonneg zeroRadius_nonneg zeroRadius_nonneg)).app A0)
    closedDegreeZeroAug_ne_zero

end TDA.Sheaf.BandConvolution.Examples
