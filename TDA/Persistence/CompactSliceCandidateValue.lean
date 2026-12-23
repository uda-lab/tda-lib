import TDA.Persistence.CompactSliceCandidateArrangement
import TDA.Persistence.CompactSliceChartContinuity
import Mathlib.Topology.Instances.ENNReal.Lemmas

set_option autoImplicit false

universe u

noncomputable section

namespace TDA.Persistence

open AffineRatioArrangement
open scoped ENNReal

variable {k : Type u} [Field k] {g r g' r' : ℕ}

/-- Clamp a real slope coordinate to the closed compact chart interval. -/
def compactSliceCandidateParameter (p : ℝ) : CompactSliceParameter :=
  ⟨max 0 (min 1 p), ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩⟩

/-- Regrading assigns each generator its compact chart label height. -/
@[simp] theorem compactSliceRegrade_generatorGrade
    (X : MatrixPresentation k (Fin 2 → ℝ) g r)
    (p : CompactSliceParameter) (q : ℝ) (i : Fin g) :
    (compactSliceRegrade X p q).generatorGrade i =
      compactSliceHeight (X.generatorGrade i) p.1 q := rfl

/-- Regrading assigns each relation its compact chart label height. -/
@[simp] theorem compactSliceRegrade_relationGrade
    (X : MatrixPresentation k (Fin 2 → ℝ) g r)
    (p : CompactSliceParameter) (q : ℝ) (i : Fin r) :
    (compactSliceRegrade X p q).relationGrade i =
      compactSliceHeight (X.relationGrade i) p.1 q := rfl

/-- The candidate evaluator is the normalized bottleneck of the two regraded
ordinary barcodes; on the candidate box its slope coordinate is unchanged. -/
def compactSliceCandidateValue
    (X : MatrixPresentation k (Fin 2 → ℝ) g r)
    (Y : MatrixPresentation k (Fin 2 → ℝ) g' r')
    (x : Point) : ℝ≥0∞ :=
  compactSliceChartValue X Y (compactSliceCandidateParameter x.1) x.2

/-- Inside the closed slope interval, the clamped evaluator is the chart value. -/
theorem compactSliceCandidateValue_eq_chartValue_of_mem_Icc
    (X : MatrixPresentation k (Fin 2 → ℝ) g r)
    (Y : MatrixPresentation k (Fin 2 → ℝ) g' r')
    {p q : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    compactSliceCandidateValue X Y (p, q) =
      compactSliceChartValue X Y ⟨p, hp⟩ q := by
  unfold compactSliceCandidateValue
  congr 1
  apply Subtype.ext
  simp [compactSliceCandidateParameter, max_eq_right hp.1, min_eq_right hp.2]

/-- At a positive compact coordinate, candidate evaluation is the weighted
matching distance of the corresponding actual positive line. -/
theorem compactSliceCandidateValue_eq_weightedSliceBottleneck
    (X : MatrixPresentation k (Fin 2 → ℝ) g r)
    (Y : MatrixPresentation k (Fin 2 → ℝ) g' r')
    (p : Set.Ioo (0 : ℝ) 1) (q : ℝ) :
    compactSliceCandidateValue X Y (p.1, q) =
      (PositiveAffineLine.slopeIntercept (p.1 / (1 - p.1))
        (q / (1 - p.1)) (div_pos p.2.1 (sub_pos.mpr p.2.2))).val.weightedSliceBottleneck
        X.toPresentation.presented Y.toPresentation.presented
        X.finitelyPresented Y.finitelyPresented := by
  rw [compactSliceCandidateValue_eq_chartValue_of_mem_Icc X Y
    ⟨le_of_lt p.2.1, le_of_lt p.2.2⟩]
  simpa [compactSliceParameterOfOpen] using
    compactSliceChartValue_eq_weightedSliceBottleneck X Y p q

/-- Expanded form of the candidate evaluator for downstream rational evaluators. -/
theorem compactSliceCandidateValue_eq_regradedBarcodes
    (X : MatrixPresentation k (Fin 2 → ℝ) g r)
    (Y : MatrixPresentation k (Fin 2 → ℝ) g' r') (x : Point) :
    compactSliceCandidateValue X Y x =
      (ENNReal.ofReal (compactSliceNormalization
        (compactSliceCandidateParameter x.1).1))⁻¹ *
        bottleneck
          (compactSliceRegrade X (compactSliceCandidateParameter x.1) x.2).ordinaryBarcode
          (compactSliceRegrade Y (compactSliceCandidateParameter x.1) x.2).ordinaryBarcode := rfl

/-- The real-valued form used by the affine-ratio arrangement theorem. -/
def compactSliceCandidateRealValue
    (X : MatrixPresentation k (Fin 2 → ℝ) g r)
    (Y : MatrixPresentation k (Fin 2 → ℝ) g' r')
    (x : Point) : ℝ := (compactSliceCandidateValue X Y x).toReal

/-- On the closed candidate box, the clamped evaluator is the closed-chart value. -/
theorem compactSliceCandidateValue_eq_chartValue_of_mem_box
    (X : MatrixPresentation k (Fin 2 → ℝ) g r)
    (Y : MatrixPresentation k (Fin 2 → ℝ) g' r') {x : Point}
    (hx : x ∈ (compactSliceCandidateBox X Y).contains) :
    compactSliceCandidateValue X Y x =
      compactSliceChartValue X Y ⟨x.1, ⟨hx.1, hx.2.1⟩⟩ x.2 := by
  change 0 ≤ x.1 ∧ x.1 ≤ 1 ∧
    -(compactSliceShearBound X Y) ≤ x.2 ∧
      x.2 ≤ compactSliceShearBound X Y at hx
  unfold compactSliceCandidateValue
  congr 1
  apply Subtype.ext
  simp [compactSliceCandidateParameter, max_eq_right hx.1, min_eq_right hx.2.1]

/-- Equal cokernel dimensions make the compact candidate evaluator continuous. -/
theorem compactSliceCandidateValue_continuous
    (X : MatrixPresentation k (Fin 2 → ℝ) g r)
    (Y : MatrixPresentation k (Fin 2 → ℝ) g' r')
    (hEss : Module.finrank k X.coefficientCokernel =
      Module.finrank k Y.coefficientCokernel) :
    Continuous (compactSliceCandidateValue X Y) := by
  have hmap : Continuous (fun x : Point => (compactSliceCandidateParameter x.1, x.2)) := by
    fun_prop [compactSliceCandidateParameter]
  have hchart := compactSliceChartValue_continuous_of_cokernel_finrank_eq X Y hEss
  change Continuous
    ((fun x : CompactSliceParameter × ℝ => compactSliceChartValue X Y x.1 x.2) ∘
      fun x : Point => (compactSliceCandidateParameter x.1, x.2))
  exact hchart.comp hmap

/-- Equal cokernel dimensions make the real candidate evaluator continuous on the
entire shear-bounded rectangle. -/
theorem compactSliceCandidateRealValue_continuousOn_box
    (X : MatrixPresentation k (Fin 2 → ℝ) g r)
    (Y : MatrixPresentation k (Fin 2 → ℝ) g' r')
    (hEss : Module.finrank k X.coefficientCokernel =
      Module.finrank k Y.coefficientCokernel) :
    ContinuousOn (compactSliceCandidateRealValue X Y)
      (compactSliceCandidateBox X Y).contains := by
  have hfinite (x : Point) : compactSliceCandidateValue X Y x ≠ ⊤ := by
    exact compactSliceChartValue_ne_top_of_cokernel_finrank_eq X Y hEss
      (compactSliceCandidateParameter x.1) x.2
  have hreal : Continuous (compactSliceCandidateRealValue X Y) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    exact (ENNReal.continuousAt_toReal (hfinite x)).comp
      (compactSliceCandidateValue_continuous X Y hEss).continuousAt
  exact hreal.continuousOn.mono (Set.subset_univ _)

end TDA.Persistence
