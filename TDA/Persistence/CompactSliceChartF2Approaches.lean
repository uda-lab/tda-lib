import TDA.Persistence.CompactSliceChartContinuity
import TDA.Persistence.CompactSliceChartF2AxisValue
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Constructions

set_option autoImplicit false

open Filter
open scoped Topology

namespace TDA.Persistence

private noncomputable def f2LeftOpenParameter (n : ℕ) : Set.Ioo (0 : ℝ) 1 :=
  ⟨1 / ((n : ℝ) + 2), by
    constructor
    · positivity
    · have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      have hden : 1 < (n : ℝ) + 2 := by linarith
      simpa [one_div] using
        (inv_lt_one₀ (by positivity : (0 : ℝ) < (n : ℝ) + 2)).2 hden⟩

private noncomputable def f2RightOpenParameter (n : ℕ) : Set.Ioo (0 : ℝ) 1 :=
  ⟨1 - 1 / ((n : ℝ) + 2), by
    constructor
    · have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      have hden : 1 < (n : ℝ) + 2 := by linarith
      have hfrac : 1 / ((n : ℝ) + 2) < 1 := by
        simpa [one_div] using
          (inv_lt_one₀ (by positivity : (0 : ℝ) < (n : ℝ) + 2)).2 hden
      linarith
    · have hfrac : 0 < 1 / ((n : ℝ) + 2) := by positivity
      linarith⟩

private theorem f2Approach_inverse_tendsto :
    Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) atTop (𝓝 0) := by
  have hden : Tendsto (fun n : ℕ => (n : ℝ) + 2) atTop atTop :=
    Filter.tendsto_atTop_mono
      (fun n => le_add_of_nonneg_right (by norm_num : (0 : ℝ) ≤ 2))
      tendsto_natCast_atTop_atTop
  simpa [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hden

private theorem f2LeftParameter_tendsto :
    Tendsto (fun n : ℕ => compactSliceParameterOfOpen (f2LeftOpenParameter n))
      atTop (𝓝 (⟨0, by norm_num⟩ : CompactSliceParameter)) := by
  apply tendsto_subtype_rng.mpr
  simpa [compactSliceParameterOfOpen, f2LeftOpenParameter] using
    f2Approach_inverse_tendsto

private theorem f2RightParameter_tendsto :
    Tendsto (fun n : ℕ => compactSliceParameterOfOpen (f2RightOpenParameter n))
      atTop (𝓝 (⟨1, by norm_num⟩ : CompactSliceParameter)) := by
  apply tendsto_subtype_rng.mpr
  have hright : Tendsto (fun n : ℕ => 1 - 1 / ((n : ℝ) + 2)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds.sub f2Approach_inverse_tendsto)
  simpa [compactSliceParameterOfOpen, f2RightOpenParameter] using hright

private theorem f2EqualCokernelFinrank :
    Module.finrank (ZMod 2) f2ZeroPresentation.coefficientCokernel =
      Module.finrank (ZMod 2) f2SharedRelationPresentation.coefficientCokernel := by
  rw [f2SharedRelation_coefficientCokernel_finrank]
  exact Module.finrank_eq_zero_of_subsingleton (ZMod 2) _

private theorem f2ChartValue_tendsto_of_parameter_tendsto
    {ι : Type*} {l : Filter ι} (seq : ι → CompactSliceParameter × ℝ)
    (lim : CompactSliceParameter × ℝ)
    (hseq : Tendsto seq l (𝓝 lim)) :
    Tendsto (fun n => compactSliceChartValue f2ZeroPresentation
      f2SharedRelationPresentation (seq n).1 (seq n).2) l
      (𝓝 (compactSliceChartValue f2ZeroPresentation f2SharedRelationPresentation
        lim.1 lim.2)) := by
  have hcont := compactSliceChartValue_continuous_of_cokernel_finrank_eq
    f2ZeroPresentation f2SharedRelationPresentation f2EqualCokernelFinrank
  simpa [Function.comp_def] using hcont.continuousAt.tendsto.comp hseq

private theorem tendsto_const_zero_parameter :
    Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0) := tendsto_const_nhds

/-- The F₂ fixture values tend to zero as the slope approaches the left axis. -/
theorem f2SharedRelation_leftBoundaryApproach :
    Tendsto (fun n : ℕ => compactSliceChartValue f2ZeroPresentation
      f2SharedRelationPresentation (compactSliceParameterOfOpen
        ⟨1 / ((n : ℝ) + 2), by
          constructor
          · positivity
          · have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
            have hden : 1 < (n : ℝ) + 2 := by linarith
            simpa [one_div] using
              (inv_lt_one₀ (by positivity : (0 : ℝ) < (n : ℝ) + 2)).2 hden⟩) 0)
      atTop (𝓝 0) := by
  have hseq : Tendsto (fun n : ℕ =>
      (compactSliceParameterOfOpen (f2LeftOpenParameter n), (0 : ℝ))) atTop
      (𝓝 ((⟨0, by norm_num⟩ : CompactSliceParameter), 0)) := by
    rw [nhds_prod_eq]
    exact f2LeftParameter_tendsto.prodMk tendsto_const_zero_parameter
  have h := f2ChartValue_tendsto_of_parameter_tendsto
    (fun n : ℕ => (compactSliceParameterOfOpen (f2LeftOpenParameter n), (0 : ℝ)))
    ((⟨0, by norm_num⟩ : CompactSliceParameter), 0) hseq
  rw [f2SharedRelation_leftAxisValue] at h
  simpa [f2LeftOpenParameter] using h

/-- The F₂ fixture values tend to zero as the slope approaches the right axis. -/
theorem f2SharedRelation_rightBoundaryApproach :
    Tendsto (fun n : ℕ => compactSliceChartValue f2ZeroPresentation
      f2SharedRelationPresentation (compactSliceParameterOfOpen
        ⟨1 - 1 / ((n : ℝ) + 2), by
          constructor
          · have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
            have hden : 1 < (n : ℝ) + 2 := by linarith
            have hfrac : 1 / ((n : ℝ) + 2) < 1 := by
              simpa [one_div] using
                (inv_lt_one₀ (by positivity : (0 : ℝ) < (n : ℝ) + 2)).2 hden
            linarith
          · have hfrac : 0 < 1 / ((n : ℝ) + 2) := by positivity
            linarith⟩) 0)
      atTop (𝓝 0) := by
  have hseq : Tendsto (fun n : ℕ =>
      (compactSliceParameterOfOpen (f2RightOpenParameter n), (0 : ℝ))) atTop
      (𝓝 ((⟨1, by norm_num⟩ : CompactSliceParameter), 0)) := by
    rw [nhds_prod_eq]
    exact f2RightParameter_tendsto.prodMk tendsto_const_zero_parameter
  have h := f2ChartValue_tendsto_of_parameter_tendsto
    (fun n : ℕ => (compactSliceParameterOfOpen (f2RightOpenParameter n), (0 : ℝ)))
    ((⟨1, by norm_num⟩ : CompactSliceParameter), 0) hseq
  rw [f2SharedRelation_rightAxisValue] at h
  simpa [f2RightOpenParameter] using h

end TDA.Persistence
