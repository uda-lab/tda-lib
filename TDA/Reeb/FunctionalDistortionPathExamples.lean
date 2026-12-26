import TDA.Reeb.FunctionalDistortion
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.Order.IntermediateValue

/-!
# Functional-distortion path fixtures

The peak fixture separates endpoint height difference from path oscillation. The disconnected
fixture keeps path-distance infinity as part of the ENNReal definition and uses it to rule out
every finite-radius map-pair witness.
-/

open Set
open scoped NNReal ENNReal

namespace TDA.Reeb
namespace FunctionalDistortionExamples

/-- The tent height has equal low endpoints and a unit peak along a path from `-1` to `1`. -/
def peakHeight : C(ℝ, ℝ) := ⟨fun x => 1 - |x|, continuous_const.sub continuous_abs⟩

private theorem peakHeight_apply (x : ℝ) : peakHeight x = 1 - |x| :=
  rfl

/-- The line path from `-1` to `1`. -/
def peakPath : Path (-1 : ℝ) 1 :=
  Path.ofLine (f := fun t : ℝ => 2 * t - 1) (by fun_prop) (by norm_num) (by norm_num)

theorem peak_endpoint_height_difference :
    |peakHeight (-1) - peakHeight 1| = 0 := by
  norm_num [peakHeight_apply]

private theorem peakPath_height_mem_Icc (t : unitInterval) :
    peakHeight (peakPath t) ∈ Set.Icc (0 : ℝ) 1 := by
  change 0 ≤ 1 - |2 * (t : ℝ) - 1| ∧ 1 - |2 * (t : ℝ) - 1| ≤ 1
  have habs : |2 * (t : ℝ) - 1| ≤ 1 := by
    rw [abs_le]
    have ht := t.property
    constructor <;> nlinarith [ht.1, ht.2]
  constructor
  · linarith
  · have hnonneg : 0 ≤ |2 * (t : ℝ) - 1| := abs_nonneg _
    linarith

theorem peakPath_heightPathOscillation :
    heightPathOscillation peakHeight peakPath = 1 := by
  let S := heightPathRange peakHeight peakPath
  have hne : S.Nonempty := ⟨peakHeight (peakPath 0), ⟨0, rfl⟩⟩
  have hupper : ∀ z ∈ S, z ≤ 1 := by
    rintro z ⟨t, rfl⟩
    exact (peakPath_height_mem_Icc t).2
  have hlower : ∀ z ∈ S, 0 ≤ z := by
    rintro z ⟨t, rfl⟩
    exact (peakPath_height_mem_Icc t).1
  have hsup : sSup S ≤ 1 := csSup_le hne hupper
  have hinf : 0 ≤ sInf S := le_csInf hne hlower
  let t : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩
  have hmid : peakPath t = 0 := by
    norm_num [peakPath, Path.ofLine, t]
  have hosc_lower : 1 ≤ heightPathOscillation peakHeight peakPath := by
    have h := heightPathOscillation_abs_sub_le peakHeight peakPath t
    simpa [peakHeight_apply, hmid] using h
  apply le_antisymm
  · unfold heightPathOscillation
    linarith
  · exact hosc_lower

private theorem exists_zero_of_path_peak_endpoints (γ : Path (-1 : ℝ) 1) :
    ∃ t, γ t = 0 := by
  have hIV := intermediate_value_Icc (a := (0 : unitInterval)) (b := 1)
    (by norm_num : (0 : unitInterval) ≤ 1) γ.continuous.continuousOn
  have hzero : (0 : ℝ) ∈ Set.Icc (γ 0) (γ 1) := by
    rw [γ.source, γ.target]
    norm_num
  obtain ⟨t, _, hγt⟩ := hIV hzero
  exact ⟨t, hγt⟩

theorem heightPathDistance_peakEndpoints :
    heightPathDistance peakHeight (-1) 1 = 1 := by
  apply le_antisymm
  · calc
      heightPathDistance peakHeight (-1) 1 ≤
          ENNReal.ofReal (heightPathOscillation peakHeight peakPath) := iInf_le _ peakPath
      _ = 1 := by rw [peakPath_heightPathOscillation]; norm_num
  · rw [heightPathDistance]
    rw [← ENNReal.ofReal_one]
    refine le_iInf fun γ => ?_
    obtain ⟨t, hγt⟩ := exists_zero_of_path_peak_endpoints γ
    have h := heightPathOscillation_abs_sub_le peakHeight γ t
    have hosc : 1 ≤ heightPathOscillation peakHeight γ := by
      simpa [peakHeight_apply, hγt] using h
    exact ENNReal.ofReal_le_ofReal hosc

/-- A two-point discrete space used to exhibit an absent path. -/
inductive TwoPoint where
  | left
  | right
  deriving DecidableEq

instance : TopologicalSpace TwoPoint := ⊥

instance : DiscreteTopology TwoPoint := discreteTopology_bot _

/-- Constant height on the disconnected two-point space. -/
def disconnectedHeight : C(TwoPoint, ℝ) := ⟨fun _ => 0, continuous_const⟩

/-- Constant height on a one-point space. -/
def pointHeight : C(Unit, ℝ) := ⟨fun _ => 0, continuous_const⟩

private theorem noPath_twoPoint : IsEmpty (Path TwoPoint.left TwoPoint.right) := by
  refine ⟨fun γ => ?_⟩
  have hEnds : γ.extend 0 = γ.extend 1 :=
    PreconnectedSpace.constant (α := ℝ) (inferInstance : PreconnectedSpace ℝ)
      γ.extend.continuous
  rw [Path.extend_zero, Path.extend_one] at hEnds
  cases hEnds

theorem heightPathDistance_disconnected_pair :
    heightPathDistance disconnectedHeight TwoPoint.left TwoPoint.right = ⊤ := by
  exact heightPathDistance_eq_top_of_noPath disconnectedHeight noPath_twoPoint

theorem heightPathDistance_point_pair :
    heightPathDistance pointHeight () () = 0 :=
  heightPathDistance_self pointHeight ()

theorem no_disconnected_functionalDistortionWitness (r : ℝ≥0) :
    IsEmpty (FunctionalDistortionWitness disconnectedHeight pointHeight r) := by
  refine ⟨fun w => ?_⟩
  let p : TwoPoint × Unit := (TwoPoint.left, w.φ TwoPoint.left)
  let q : TwoPoint × Unit := (TwoPoint.right, w.φ TwoPoint.right)
  have hp : p ∈ functionalDistortionCorrespondence w.φ w.ψ := Or.inl ⟨_, rfl⟩
  have hq : q ∈ functionalDistortionCorrespondence w.φ w.ψ := Or.inl ⟨_, rfl⟩
  have hUnit : p.2 = q.2 := Subsingleton.elim _ _
  have h := w.distortion.1 p q hp hq
  have htop : (⊤ : ℝ≥0∞) ≤ ((r + r : ℝ≥0) : ℝ≥0∞) := by
    simpa [p, q, hUnit, heightPathDistance_disconnected_pair,
      heightPathDistance_self] using h
  have hr : ((r + r : ℝ≥0) : ℝ≥0∞) ≠ ⊤ := ENNReal.coe_ne_top
  exact hr (top_le_iff.mp htop)

end FunctionalDistortionExamples
end TDA.Reeb
