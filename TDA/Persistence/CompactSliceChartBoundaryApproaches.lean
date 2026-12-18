import TDA.Persistence.CompactSliceChartBoundaryValue
import TDA.Persistence.CompactSliceChartContinuity
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Constructions

set_option autoImplicit false

open Filter
open scoped Topology

namespace TDA.Persistence

private noncomputable def boundaryLeftOpenParameter (n : ℕ) : Set.Ioo (0 : ℝ) 1 :=
  ⟨1 / ((n : ℝ) + 2), by
    constructor
    · positivity
    · have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      have hden : 1 < (n : ℝ) + 2 := by linarith
      simpa [one_div] using
        (inv_lt_one₀ (by positivity : (0 : ℝ) < (n : ℝ) + 2)).2 hden⟩

private noncomputable def boundaryRightOpenParameter (n : ℕ) : Set.Ioo (0 : ℝ) 1 :=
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

private theorem boundaryApproach_inverse_tendsto :
    Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) atTop (𝓝 0) := by
  have hden : Tendsto (fun n : ℕ => (n : ℝ) + 2) atTop atTop :=
    Filter.tendsto_atTop_mono
      (fun n => le_add_of_nonneg_right (by norm_num : (0 : ℝ) ≤ 2))
      tendsto_natCast_atTop_atTop
  simpa [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hden

private theorem boundaryLeftParameter_tendsto :
    Tendsto (fun n : ℕ => compactSliceParameterOfOpen (boundaryLeftOpenParameter n))
      atTop (𝓝 (⟨0, by norm_num⟩ : CompactSliceParameter)) := by
  apply tendsto_subtype_rng.mpr
  simpa [compactSliceParameterOfOpen, boundaryLeftOpenParameter] using
    boundaryApproach_inverse_tendsto

private theorem boundaryRightParameter_tendsto :
    Tendsto (fun n : ℕ => compactSliceParameterOfOpen (boundaryRightOpenParameter n))
      atTop (𝓝 (⟨1, by norm_num⟩ : CompactSliceParameter)) := by
  apply tendsto_subtype_rng.mpr
  have hright : Tendsto (fun n : ℕ => 1 - 1 / ((n : ℝ) + 2)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds.sub boundaryApproach_inverse_tendsto)
  simpa [compactSliceParameterOfOpen, boundaryRightOpenParameter] using hright

private theorem boundaryEqualCokernelFinrank :
    Module.finrank (ZMod 2) boundaryZeroPresentation.coefficientCokernel =
      Module.finrank (ZMod 2) boundaryDeletionPresentation.coefficientCokernel := by
  rw [boundaryDeletion_coefficientCokernel_finrank,
    boundaryZero_coefficientCokernel_finrank]

private theorem boundaryChartValue_tendsto_of_parameter_tendsto
    {ι : Type*} {l : Filter ι}
    (X : MatrixPresentation (ZMod 2) (Fin 2 → ℝ) 0 0)
    (Y : MatrixPresentation (ZMod 2) (Fin 2 → ℝ) 1 1)
    (h : Module.finrank (ZMod 2) X.coefficientCokernel =
      Module.finrank (ZMod 2) Y.coefficientCokernel)
    (seq : ι → CompactSliceParameter × ℝ) (lim : CompactSliceParameter × ℝ)
    (hseq : Tendsto seq l (𝓝 lim)) :
    Tendsto (fun n => compactSliceChartValue X Y (seq n).1 (seq n).2) l
      (𝓝 (compactSliceChartValue X Y lim.1 lim.2)) := by
  have hcont := compactSliceChartValue_continuous_of_cokernel_finrank_eq X Y h
  simpa [Function.comp_def] using hcont.continuousAt.tendsto.comp hseq

private theorem boundaryTendstoConstZero :
    Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0) := tendsto_const_nhds

/-- The boundary deletion value one is approached by positive slopes at the left axis. -/
theorem boundaryDeletion_leftBoundaryApproach :
    Tendsto (fun n : ℕ => compactSliceChartValue boundaryZeroPresentation
      boundaryDeletionPresentation (compactSliceParameterOfOpen
        ⟨1 / ((n : ℝ) + 2), by
          constructor
          · positivity
          · have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
            have hden : 1 < (n : ℝ) + 2 := by linarith
            simpa [one_div] using
              (inv_lt_one₀ (by positivity : (0 : ℝ) < (n : ℝ) + 2)).2 hden⟩) 0)
      atTop (𝓝 1) := by
  have hseq : Tendsto (fun n : ℕ =>
      (compactSliceParameterOfOpen (boundaryLeftOpenParameter n), (0 : ℝ))) atTop
      (𝓝 ((⟨0, by norm_num⟩ : CompactSliceParameter), 0)) := by
    rw [nhds_prod_eq]
    exact boundaryLeftParameter_tendsto.prodMk boundaryTendstoConstZero
  have h := boundaryChartValue_tendsto_of_parameter_tendsto
    boundaryZeroPresentation boundaryDeletionPresentation boundaryEqualCokernelFinrank
    (fun n : ℕ =>
      (compactSliceParameterOfOpen (boundaryLeftOpenParameter n), (0 : ℝ)))
    ((⟨0, by norm_num⟩ : CompactSliceParameter), 0) hseq
  rw [boundaryDeletion_leftAxisValue] at h
  simpa [boundaryLeftOpenParameter] using h

/-- The swapped boundary deletion value one is approached by positive slopes at the right axis. -/
theorem boundaryDeletion_rightBoundaryApproach :
    Tendsto (fun n : ℕ => compactSliceChartValue boundaryZeroPresentation
      boundaryDeletionSwappedPresentation (compactSliceParameterOfOpen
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
      atTop (𝓝 1) := by
  have hseq : Tendsto (fun n : ℕ =>
      (compactSliceParameterOfOpen (boundaryRightOpenParameter n), (0 : ℝ))) atTop
      (𝓝 ((⟨1, by norm_num⟩ : CompactSliceParameter), 0)) := by
    rw [nhds_prod_eq]
    exact boundaryRightParameter_tendsto.prodMk boundaryTendstoConstZero
  have h := boundaryChartValue_tendsto_of_parameter_tendsto
    boundaryZeroPresentation boundaryDeletionSwappedPresentation
    (by rw [boundaryDeletionSwapped_coefficientCokernel_finrank,
      boundaryZero_coefficientCokernel_finrank])
    (fun n : ℕ =>
      (compactSliceParameterOfOpen (boundaryRightOpenParameter n), (0 : ℝ)))
    ((⟨1, by norm_num⟩ : CompactSliceParameter), 0) hseq
  rw [boundaryDeletion_rightAxisValue] at h
  simpa [boundaryRightOpenParameter] using h

end TDA.Persistence
