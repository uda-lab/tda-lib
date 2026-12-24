import TDA.Persistence.CompactSliceCandidateCellFormula
import TDA.Persistence.CompactSliceChartBox
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Basic

set_option autoImplicit false

universe u

noncomputable section

open scoped Topology

namespace TDA.Persistence

open AffineRatioArrangement
open Filter
open scoped ENNReal

variable {k : Type u} [Field k] {g r g' r' : ℕ}

private theorem compactSliceCandidateRealValue_ofReal
    (X : MatrixPresentation k (Fin 2 → ℝ) g r)
    (Y : MatrixPresentation k (Fin 2 → ℝ) g' r')
    (hEss : Module.finrank k X.coefficientCokernel =
      Module.finrank k Y.coefficientCokernel) (x : Point) :
    ENNReal.ofReal (compactSliceCandidateRealValue X Y x) =
      compactSliceCandidateValue X Y x := by
  unfold compactSliceCandidateRealValue
  exact ENNReal.ofReal_toReal
    (compactSliceChartValue_ne_top_of_cokernel_finrank_eq X Y hEss
      (compactSliceCandidateParameter x.1) x.2)

/-- In the equal-essential-count case the actual matching distance is the
maximum of the real chart evaluator on the finite arrangement candidates. -/
theorem sliceMatchingDistance_eq_compactSliceCandidateSup
    (X : MatrixPresentation k (Fin 2 → ℝ) g r)
    (Y : MatrixPresentation k (Fin 2 → ℝ) g' r')
    (hEss : Module.finrank k X.coefficientCokernel =
      Module.finrank k Y.coefficientCokernel) :
    sliceMatchingDistance X.toPresentation.presented Y.toPresentation.presented
        X.finitelyPresented Y.finitelyPresented =
      (compactSliceCandidatePoints X Y).sup'
        (compactSliceCandidatePoints_nonempty X Y) (compactSliceCandidateValue X Y) := by
  classical
  rw [sliceMatchingDistance_eq_compactBox_sup X Y hEss]
  apply le_antisymm
  · apply iSup_le
    intro p
    apply iSup_le
    intro q
    let x : Point := (p.1, q.1)
    have hx : x ∈ (compactSliceCandidateBox X Y).contains :=
      (compactSliceCandidateBox_contains_iff X Y x).mpr ⟨p.2.1, p.2.2, q.2.1, q.2.2⟩
    obtain ⟨c, hc, hdom⟩ := exists_candidate_dominating
      (compactSliceCandidateBox X Y)
      (fun i : {f : AffineForm // f ∈ compactSliceCandidateForms X Y} => i.1)
      (compactSliceCandidateRealValue X Y)
      (compactSliceCandidateRealValue_continuousOn_box X Y hEss)
      (compactSliceCandidateRealValue_has_open_cell_formula X Y hEss)
      (compactSliceCandidateForms_hasSideForms X Y) hx
    have hcbox := (compactSliceCandidateBox_contains_iff X Y c).mp
      ((mem_compactSliceCandidatePoints_iff X Y c).mp hc).1
    have hchartX : compactSliceCandidateValue X Y x =
        compactSliceChartValue X Y p q.1 := by
      simpa [x] using
        compactSliceCandidateValue_eq_chartValue_of_mem_Icc X Y p.2
    have hchartC : compactSliceCandidateValue X Y c =
        compactSliceChartValue X Y
          ⟨c.1, ⟨hcbox.1, hcbox.2.1⟩⟩ c.2 := by
      exact compactSliceCandidateValue_eq_chartValue_of_mem_Icc X Y
        ⟨hcbox.1, hcbox.2.1⟩
    calc
      compactSliceChartValue X Y p q.1 = compactSliceCandidateValue X Y x := hchartX.symm
      _ = ENNReal.ofReal (compactSliceCandidateRealValue X Y x) :=
        (compactSliceCandidateRealValue_ofReal X Y hEss x).symm
      _ ≤ ENNReal.ofReal (compactSliceCandidateRealValue X Y c) :=
        ENNReal.ofReal_le_ofReal hdom
      _ = compactSliceCandidateValue X Y c :=
        compactSliceCandidateRealValue_ofReal X Y hEss c
      _ ≤ (compactSliceCandidatePoints X Y).sup'
          (compactSliceCandidatePoints_nonempty X Y) (compactSliceCandidateValue X Y) :=
        Finset.le_sup' (f := compactSliceCandidateValue X Y) hc
  · apply Finset.sup'_le (compactSliceCandidatePoints_nonempty X Y)
    intro c hc
    have hcbox := (compactSliceCandidateBox_contains_iff X Y c).mp
      ((mem_compactSliceCandidatePoints_iff X Y c).mp hc).1
    let pc : CompactSliceParameter := ⟨c.1, ⟨hcbox.1, hcbox.2.1⟩⟩
    let qc : Set.Icc (-compactSliceShearBound X Y)
        (compactSliceShearBound X Y) := ⟨c.2, ⟨hcbox.2.2.1, hcbox.2.2.2⟩⟩
    have hchartC : compactSliceCandidateValue X Y c =
        compactSliceChartValue X Y pc qc.1 := by
      simpa [pc, qc] using
        compactSliceCandidateValue_eq_chartValue_of_mem_Icc X Y
          (p := c.1) (q := c.2) ⟨hcbox.1, hcbox.2.1⟩
    calc
      compactSliceCandidateValue X Y c = compactSliceChartValue X Y pc qc.1 := hchartC
      _ ≤ ⨆ q : Set.Icc (-compactSliceShearBound X Y)
          (compactSliceShearBound X Y), compactSliceChartValue X Y pc q.1 :=
        le_iSup_of_le qc le_rfl
      _ ≤ ⨆ p : CompactSliceParameter, ⨆ q : Set.Icc
          (-compactSliceShearBound X Y) (compactSliceShearBound X Y),
            compactSliceChartValue X Y p q.1 :=
        le_iSup (fun p : CompactSliceParameter => ⨆ q : Set.Icc
          (-compactSliceShearBound X Y) (compactSliceShearBound X Y),
            compactSliceChartValue X Y p q.1) pc

/-- Different essential counts give infinite slice matching distance. -/
theorem sliceMatchingDistance_eq_top_of_coefficientCokernel_finrank_ne
    (X : MatrixPresentation k (Fin 2 → ℝ) g r)
    (Y : MatrixPresentation k (Fin 2 → ℝ) g' r')
    (hNe : Module.finrank k X.coefficientCokernel ≠
      Module.finrank k Y.coefficientCokernel) :
    sliceMatchingDistance X.toPresentation.presented Y.toPresentation.presented
      X.finitelyPresented Y.finitelyPresented = ⊤ := by
  rw [sliceMatchingDistance_eq_slopeIntercept_sup X Y]
  apply le_antisymm le_top
  let L := PositiveAffineLine.slopeIntercept 1 0 (by norm_num : 0 < (1 : ℝ))
  have hline := PositiveAffineLine.weightedSliceBottleneck_eq_top_of_coefficientCokernel_finrank_ne
    L.val X Y hNe
  exact le_iSup_of_le ⟨1, by norm_num⟩ (le_iSup_of_le 0 (by simpa [L] using hline))

/-- The matching distance is the maximum of the chart evaluator on the finite arrangement
candidates for all finite matrix presentations; for unequal essential counts both sides are
`⊤`. -/
theorem sliceMatchingDistance_eq_compactSliceCandidateSup'
    (X : MatrixPresentation k (Fin 2 → ℝ) g r)
    (Y : MatrixPresentation k (Fin 2 → ℝ) g' r') :
    sliceMatchingDistance X.toPresentation.presented Y.toPresentation.presented
        X.finitelyPresented Y.finitelyPresented =
      (compactSliceCandidatePoints X Y).sup'
        (compactSliceCandidatePoints_nonempty X Y) (compactSliceCandidateValue X Y) := by
  by_cases hEss : Module.finrank k X.coefficientCokernel =
      Module.finrank k Y.coefficientCokernel
  · exact sliceMatchingDistance_eq_compactSliceCandidateSup X Y hEss
  · rw [sliceMatchingDistance_eq_top_of_coefficientCokernel_finrank_ne X Y hEss]
    obtain ⟨c, hc⟩ := compactSliceCandidatePoints_nonempty X Y
    refine (top_unique ?_).symm
    calc
      (⊤ : ℝ≥0∞) = compactSliceCandidateValue X Y c :=
        (compactSliceChartValue_eq_top_of_cokernel_finrank_ne_closed X Y hEss _ _).symm
      _ ≤ _ := Finset.le_sup' (f := compactSliceCandidateValue X Y) hc

/-- The left chart edge is a limit of values at positive chart parameters. -/
theorem compactSliceCandidateValue_leftAxis_is_limit
    (X : MatrixPresentation k (Fin 2 → ℝ) g r)
    (Y : MatrixPresentation k (Fin 2 → ℝ) g' r')
    (hEss : Module.finrank k X.coefficientCokernel =
      Module.finrank k Y.coefficientCokernel) (q : ℝ) :
    Tendsto (fun n : ℕ => compactSliceCandidateValue X Y
      (1 / ((n : ℝ) + 2), q)) atTop
      (nhds (compactSliceCandidateValue X Y (0, q))) := by
  have hden : Tendsto (fun n : ℕ => (n : ℝ) + 2) atTop atTop :=
    tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop
  have hinv : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) atTop (nhds 0) :=
    (tendsto_inv_atTop_zero.comp hden).congr fun n => by simp
  have hpair : Tendsto (fun n : ℕ => (1 / ((n : ℝ) + 2), q)) atTop (nhds (0, q)) := by
    simpa only [nhds_prod_eq] using hinv.prodMk tendsto_const_nhds
  exact (compactSliceCandidateValue_continuous X Y hEss).continuousAt.tendsto.comp hpair

/-- The right chart edge is a limit of values at positive chart parameters. -/
theorem compactSliceCandidateValue_rightAxis_is_limit
    (X : MatrixPresentation k (Fin 2 → ℝ) g r)
    (Y : MatrixPresentation k (Fin 2 → ℝ) g' r')
    (hEss : Module.finrank k X.coefficientCokernel =
      Module.finrank k Y.coefficientCokernel) (q : ℝ) :
    Tendsto (fun n : ℕ => compactSliceCandidateValue X Y
      (1 - 1 / ((n : ℝ) + 2), q)) atTop
      (nhds (compactSliceCandidateValue X Y (1, q))) := by
  have hden : Tendsto (fun n : ℕ => (n : ℝ) + 2) atTop atTop :=
    tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop
  have hinv : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) atTop (nhds 0) :=
    (tendsto_inv_atTop_zero.comp hden).congr fun n => by simp
  have hp : Tendsto (fun n : ℕ => 1 - 1 / ((n : ℝ) + 2)) atTop (nhds 1) := by
    simpa using tendsto_const_nhds.sub hinv
  have hpair : Tendsto (fun n : ℕ => (1 - 1 / ((n : ℝ) + 2), q)) atTop
      (nhds (1, q)) := by
    simpa only [nhds_prod_eq] using hp.prodMk tendsto_const_nhds
  exact (compactSliceCandidateValue_continuous X Y hEss).continuousAt.tendsto.comp hpair

/-- The chart parameter `1 / (n + 2)` in `(0, 1)`, approaching the left axis `p = 0`. -/
def compactSliceCandidateLeftApproachParameter (n : ℕ) : Set.Ioo (0 : ℝ) 1 :=
  ⟨1 / ((n : ℝ) + 2), by
    constructor
    · positivity
    · have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      have hden : 1 < (n : ℝ) + 2 := by linarith
      simpa [one_div] using
        (inv_lt_one₀ (by positivity : (0 : ℝ) < (n : ℝ) + 2)).2 hden⟩

/-- The positive line with slope `p / (1 - p)` and intercept `q / (1 - p)` at
`p = compactSliceCandidateLeftApproachParameter n`; its chart point is `(p, q)`. -/
def compactSliceCandidateLeftApproachLine (n : ℕ) (q : ℝ) :
    NormalizedAffineLine 2 :=
  PositiveAffineLine.slopeIntercept
    ((compactSliceCandidateLeftApproachParameter n).1 /
      (1 - (compactSliceCandidateLeftApproachParameter n).1))
    (q / (1 - (compactSliceCandidateLeftApproachParameter n).1))
    (div_pos (compactSliceCandidateLeftApproachParameter n).2.1
      (sub_pos.mpr (compactSliceCandidateLeftApproachParameter n).2.2))

/-- The chart parameter `1 - 1 / (n + 2)` in `(0, 1)`, approaching the right axis `p = 1`. -/
def compactSliceCandidateRightApproachParameter (n : ℕ) : Set.Ioo (0 : ℝ) 1 :=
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

/-- The positive line with slope `p / (1 - p)` and intercept `q / (1 - p)` at
`p = compactSliceCandidateRightApproachParameter n`; its chart point is `(p, q)`. -/
def compactSliceCandidateRightApproachLine (n : ℕ) (q : ℝ) :
    NormalizedAffineLine 2 :=
  PositiveAffineLine.slopeIntercept
    ((compactSliceCandidateRightApproachParameter n).1 /
      (1 - (compactSliceCandidateRightApproachParameter n).1))
    (q / (1 - (compactSliceCandidateRightApproachParameter n).1))
    (div_pos (compactSliceCandidateRightApproachParameter n).2.1
      (sub_pos.mpr (compactSliceCandidateRightApproachParameter n).2.2))

/-- The left approach parameters tend to `0`. -/
theorem compactSliceCandidateLeftApproachParameter_tendsto :
    Tendsto (fun n : ℕ => (compactSliceCandidateLeftApproachParameter n : ℝ)) atTop
      (nhds 0) := by
  have hden : Tendsto (fun n : ℕ => (n : ℝ) + 2) atTop atTop :=
    tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop
  exact (tendsto_inv_atTop_zero.comp hden).congr fun n => by
    simp [compactSliceCandidateLeftApproachParameter]

/-- The right approach parameters tend to `1`. -/
theorem compactSliceCandidateRightApproachParameter_tendsto :
    Tendsto (fun n : ℕ => (compactSliceCandidateRightApproachParameter n : ℝ)) atTop
      (nhds 1) := by
  have hden : Tendsto (fun n : ℕ => (n : ℝ) + 2) atTop atTop :=
    tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop
  have h := (tendsto_inv_atTop_zero.comp hden).const_sub (1 : ℝ)
  rw [sub_zero] at h
  exact h.congr fun n => by simp [compactSliceCandidateRightApproachParameter]

/-- Along the explicit positive lines `compactSliceCandidateLeftApproachLine n q`, whose chart
parameters tend to `0` (`compactSliceCandidateLeftApproachParameter_tendsto`), the weighted
slice bottlenecks tend to the left-axis candidate value at `(0, q)`. -/
theorem compactSliceCandidateValue_leftAxis_tendsto_approachLine
    (X : MatrixPresentation k (Fin 2 → ℝ) g r)
    (Y : MatrixPresentation k (Fin 2 → ℝ) g' r')
    (hEss : Module.finrank k X.coefficientCokernel =
      Module.finrank k Y.coefficientCokernel) (q : ℝ) :
    Tendsto (fun n : ℕ =>
      (compactSliceCandidateLeftApproachLine n q).val.weightedSliceBottleneck
        X.toPresentation.presented Y.toPresentation.presented
        X.finitelyPresented Y.finitelyPresented)
      atTop (nhds (compactSliceCandidateValue X Y (0, q))) := by
  have hfun :
      (fun n : ℕ =>
        (compactSliceCandidateLeftApproachLine n q).val.weightedSliceBottleneck
          X.toPresentation.presented Y.toPresentation.presented
          X.finitelyPresented Y.finitelyPresented) =
        (fun n : ℕ => compactSliceCandidateValue X Y
          ((compactSliceCandidateLeftApproachParameter n).1, q)) := by
    funext n
    exact (compactSliceCandidateValue_eq_weightedSliceBottleneck X Y
      (compactSliceCandidateLeftApproachParameter n) q).symm
  rw [hfun]
  simpa [compactSliceCandidateLeftApproachParameter] using
    compactSliceCandidateValue_leftAxis_is_limit X Y hEss q

/-- The left-axis candidate limit is also a limit of values on actual positive lines. -/
theorem compactSliceCandidateValue_leftAxis_is_limit_of_weightedSliceBottleneck
    (X : MatrixPresentation k (Fin 2 → ℝ) g r)
    (Y : MatrixPresentation k (Fin 2 → ℝ) g' r')
    (hEss : Module.finrank k X.coefficientCokernel =
      Module.finrank k Y.coefficientCokernel) (q : ℝ) :
    ∃ L : ℕ → NormalizedAffineLine 2,
      Tendsto (fun n : ℕ =>
        (L n).val.weightedSliceBottleneck X.toPresentation.presented
          Y.toPresentation.presented X.finitelyPresented Y.finitelyPresented)
        atTop (nhds (compactSliceCandidateValue X Y (0, q))) := by
  exact ⟨fun n => compactSliceCandidateLeftApproachLine n q,
    compactSliceCandidateValue_leftAxis_tendsto_approachLine X Y hEss q⟩

/-- Along the explicit positive lines `compactSliceCandidateRightApproachLine n q`, whose chart
parameters tend to `1` (`compactSliceCandidateRightApproachParameter_tendsto`), the weighted
slice bottlenecks tend to the right-axis candidate value at `(1, q)`. -/
theorem compactSliceCandidateValue_rightAxis_tendsto_approachLine
    (X : MatrixPresentation k (Fin 2 → ℝ) g r)
    (Y : MatrixPresentation k (Fin 2 → ℝ) g' r')
    (hEss : Module.finrank k X.coefficientCokernel =
      Module.finrank k Y.coefficientCokernel) (q : ℝ) :
    Tendsto (fun n : ℕ =>
      (compactSliceCandidateRightApproachLine n q).val.weightedSliceBottleneck
        X.toPresentation.presented Y.toPresentation.presented
        X.finitelyPresented Y.finitelyPresented)
      atTop (nhds (compactSliceCandidateValue X Y (1, q))) := by
  have hfun :
      (fun n : ℕ =>
        (compactSliceCandidateRightApproachLine n q).val.weightedSliceBottleneck
          X.toPresentation.presented Y.toPresentation.presented
          X.finitelyPresented Y.finitelyPresented) =
        (fun n : ℕ => compactSliceCandidateValue X Y
          ((compactSliceCandidateRightApproachParameter n).1, q)) := by
    funext n
    exact (compactSliceCandidateValue_eq_weightedSliceBottleneck X Y
      (compactSliceCandidateRightApproachParameter n) q).symm
  rw [hfun]
  simpa [compactSliceCandidateRightApproachParameter] using
    compactSliceCandidateValue_rightAxis_is_limit X Y hEss q

/-- The right-axis candidate limit is also a limit of values on actual positive lines. -/
theorem compactSliceCandidateValue_rightAxis_is_limit_of_weightedSliceBottleneck
    (X : MatrixPresentation k (Fin 2 → ℝ) g r)
    (Y : MatrixPresentation k (Fin 2 → ℝ) g' r')
    (hEss : Module.finrank k X.coefficientCokernel =
      Module.finrank k Y.coefficientCokernel) (q : ℝ) :
    ∃ L : ℕ → NormalizedAffineLine 2,
      Tendsto (fun n : ℕ =>
        (L n).val.weightedSliceBottleneck X.toPresentation.presented
          Y.toPresentation.presented X.finitelyPresented Y.finitelyPresented)
        atTop (nhds (compactSliceCandidateValue X Y (1, q))) := by
  exact ⟨fun n => compactSliceCandidateRightApproachLine n q,
    compactSliceCandidateValue_rightAxis_tendsto_approachLine X Y hEss q⟩

end TDA.Persistence
