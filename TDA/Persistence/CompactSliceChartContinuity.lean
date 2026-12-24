import TDA.Persistence.CompactSliceChartLimits
import TDA.Persistence.MatrixPresentationContinuity
import TDA.Persistence.MatrixPresentationEssentialCountDiagram
import TDA.Persistence.MatrixPresentationEssentialCountSlice
import TDA.Persistence.DiagramBottleneckTopology
import Mathlib.Basic.NNReal.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false

universe u

namespace TDA.Persistence

open scoped ENNReal

variable {k : Type u} [Field k] {g r g' r' : ℕ}

private theorem compactSliceHeight_dist_bound
    (p p' : CompactSliceParameter) (q q' : ℝ) (R : ℝ)
    (z : Fin 2 → ℝ) (h0 : |z 0| ≤ R) (h1 : |z 1| ≤ R)
    (hR : 0 ≤ R) :
    |compactSliceHeight z p.1 q - compactSliceHeight z p'.1 q'| ≤
      (R + 1) * dist (p, q) (p', q') := by
  have hd : 0 ≤ dist (p, q) (p', q') := dist_nonneg
  have hp : |(p.1 : ℝ) - p'.1| ≤ dist (p, q) (p', q') := by
    simpa only [Real.dist_eq, Subtype.dist_eq, Prod.dist_eq] using
      (le_max_left (dist p p') (dist q q'))
  have hq : |q - q'| ≤ dist (p, q) (p', q') := by
    simpa only [Real.dist_eq, Subtype.dist_eq, Prod.dist_eq] using
      (le_max_right (dist p p') (dist q q'))
  have hfirst : |p.1 * z 0 - p'.1 * z 0| ≤ (R + 1) * dist (p, q) (p', q') := by
    have heq : p.1 * z 0 - p'.1 * z 0 = (p.1 - p'.1) * z 0 := by ring
    rw [heq, abs_mul]
    calc
      |p.1 - p'.1| * |z 0| ≤ dist (p, q) (p', q') * R :=
        mul_le_mul hp h0 (abs_nonneg _) hd
      _ ≤ (R + 1) * dist (p, q) (p', q') := by nlinarith [mul_nonneg hR hd]
  have hsecond :
      |((1 - p.1) * z 1 - q) - ((1 - p'.1) * z 1 - q')| ≤
        (R + 1) * dist (p, q) (p', q') := by
    have heq :
        ((1 - p.1) * z 1 - q) - ((1 - p'.1) * z 1 - q') =
          (p'.1 - p.1) * z 1 + (q' - q) := by ring
    rw [heq]
    calc
      |(p'.1 - p.1) * z 1 + (q' - q)| ≤
          |(p'.1 - p.1) * z 1| + |q' - q| := abs_add_le _ _
      _ = |p'.1 - p.1| * |z 1| + |q' - q| := by rw [abs_mul]
      _ ≤ dist (p, q) (p', q') * R + dist (p, q) (p', q') := by
        have hp' : |p'.1 - p.1| ≤ dist (p, q) (p', q') := by
          simpa [abs_sub_comm] using hp
        have hq' : |q' - q| ≤ dist (p, q) (p', q') := by
          simpa [abs_sub_comm] using hq
        have hprod : |p'.1 - p.1| * |z 1| ≤
            dist (p, q) (p', q') * R := by
          calc
          |p'.1 - p.1| * |z 1| ≤ dist (p, q) (p', q') * |z 1| :=
            mul_le_mul_of_nonneg_right hp' (abs_nonneg _)
          _ ≤ dist (p, q) (p', q') * R :=
            mul_le_mul_of_nonneg_left h1 hd
        exact add_le_add hprod hq'
      _ ≤ (R + 1) * dist (p, q) (p', q') := by
        nlinarith [mul_nonneg hR hd]
  calc
    |compactSliceHeight z p.1 q - compactSliceHeight z p'.1 q'| ≤
        max |p.1 * z 0 - p'.1 * z 0|
          |((1 - p.1) * z 1 - q) - ((1 - p'.1) * z 1 - q')| :=
      abs_max_sub_max_le_max _ _ _ _
    _ ≤ (R + 1) * dist (p, q) (p', q') := max_le hfirst hsecond

private theorem compactSlicePresentationGradeRadius_generator_bound
    (Z : MatrixPresentation k (Fin 2 → ℝ) g r) (j : Fin g) (i : Fin 2) :
    |Z.generatorGrade j i| ≤ compactSlicePresentationGradeRadius Z := by
  unfold compactSlicePresentationGradeRadius
  have h0 : |Z.generatorGrade j 0| ≤
      Finset.univ.fold max 0 (fun j : Fin g =>
        max |Z.generatorGrade j 0| |Z.generatorGrade j 1|) := by
    apply (Finset.le_fold_max _).2
    exact Or.inr ⟨j, Finset.mem_univ _, le_max_left _ _⟩
  have h1 : |Z.generatorGrade j 1| ≤
      Finset.univ.fold max 0 (fun j : Fin g =>
        max |Z.generatorGrade j 0| |Z.generatorGrade j 1|) := by
    apply (Finset.le_fold_max _).2
    exact Or.inr ⟨j, Finset.mem_univ _, le_max_right _ _⟩
  have hmax := max_le h0 h1
  have hi : |Z.generatorGrade j i| ≤
      max |Z.generatorGrade j 0| |Z.generatorGrade j 1| := by
    fin_cases i <;> simp [le_max_left, le_max_right]
  exact hi.trans (hmax.trans (le_max_left _ _))

private theorem compactSlicePresentationGradeRadius_relation_bound
    (Z : MatrixPresentation k (Fin 2 → ℝ) g r) (i : Fin r) (j : Fin 2) :
    |Z.relationGrade i j| ≤ compactSlicePresentationGradeRadius Z := by
  unfold compactSlicePresentationGradeRadius
  have h0 : |Z.relationGrade i 0| ≤
      Finset.univ.fold max 0 (fun i : Fin r =>
        max |Z.relationGrade i 0| |Z.relationGrade i 1|) := by
    apply (Finset.le_fold_max _).2
    exact Or.inr ⟨i, Finset.mem_univ _, le_max_left _ _⟩
  have h1 : |Z.relationGrade i 1| ≤
      Finset.univ.fold max 0 (fun i : Fin r =>
        max |Z.relationGrade i 0| |Z.relationGrade i 1|) := by
    apply (Finset.le_fold_max _).2
    exact Or.inr ⟨i, Finset.mem_univ _, le_max_right _ _⟩
  have hmax := max_le h0 h1
  have hi : |Z.relationGrade i j| ≤
      max |Z.relationGrade i 0| |Z.relationGrade i 1| := by
    fin_cases j <;> simp [le_max_left, le_max_right]
  exact hi.trans (hmax.trans (le_max_right _ _))

private theorem compactSliceRegrade_barcode_lipschitz_of_grade_bounds
    (Z : MatrixPresentation k (Fin 2 → ℝ) g r) (R : ℝ) (hR : 0 ≤ R)
    (hg : ∀ j i, |Z.generatorGrade j i| ≤ R)
    (hr : ∀ j i, |Z.relationGrade j i| ≤ R) :
    LipschitzWith ⟨R + 1, add_nonneg hR (by norm_num)⟩
      (fun x : CompactSliceParameter × ℝ =>
        (compactSliceRegrade Z x.1 x.2).ordinaryBarcode) := by
  let K : NNReal := ⟨R + 1, add_nonneg hR (by norm_num)⟩
  intro x y
  let radius : NNReal := ⟨(K : ℝ) * dist x y,
    mul_nonneg K.2 dist_nonneg⟩
  have hgen : ∀ j,
      |compactSliceHeight (Z.generatorGrade j) x.1.1 x.2 -
        compactSliceHeight (Z.generatorGrade j) y.1.1 y.2| ≤ (radius : ℝ) := by
    intro j
    change |compactSliceHeight (Z.generatorGrade j) x.1.1 x.2 -
      compactSliceHeight (Z.generatorGrade j) y.1.1 y.2| ≤ (R + 1) * dist x y
    exact compactSliceHeight_dist_bound x.1 y.1 x.2 y.2 R
      (Z.generatorGrade j) (hg j 0) (hg j 1) hR
  have hrel : ∀ j,
      |compactSliceHeight (Z.relationGrade j) x.1.1 x.2 -
        compactSliceHeight (Z.relationGrade j) y.1.1 y.2| ≤ (radius : ℝ) := by
    intro j
    change |compactSliceHeight (Z.relationGrade j) x.1.1 x.2 -
      compactSliceHeight (Z.relationGrade j) y.1.1 y.2| ≤ (R + 1) * dist x y
    exact compactSliceHeight_dist_bound x.1 y.1 x.2 y.2 R
      (Z.relationGrade j) (hr j 0) (hr j 1) hR
  have hstable := Z.monotone_regrade_continuity
    (compactSliceHeightOrderHom x.1 x.2)
    (compactSliceHeightOrderHom y.1 y.2) radius hgen hrel
  have hrad : (radius : ℝ≥0∞) = (K : ℝ≥0∞) * edist x y := by
    calc
      (radius : ℝ≥0∞) = ENNReal.ofReal ((K : ℝ) * dist x y) := by
        rw [ENNReal.coe_nnreal_eq radius]
        congr 1
      _ = ENNReal.ofReal (K : ℝ) * ENNReal.ofReal (dist x y) :=
        ENNReal.ofReal_mul K.2
      _ = (K : ℝ≥0∞) * edist x y := by
        rw [← ENNReal.coe_nnreal_eq K, ← edist_dist]
  change bottleneck ((compactSliceRegrade Z x.1 x.2).ordinaryBarcode)
      ((compactSliceRegrade Z y.1 y.2).ordinaryBarcode) ≤
        (K : ℝ≥0∞) * edist x y
  calc
    bottleneck ((compactSliceRegrade Z x.1 x.2).ordinaryBarcode)
        ((compactSliceRegrade Z y.1 y.2).ordinaryBarcode) ≤ (radius : ℝ≥0∞) := by
      simpa [compactSliceRegrade] using hstable.property
    _ = (K : ℝ≥0∞) * edist x y := hrad

private theorem compactSliceChartValue_bottleneck_ne_top
    (X : MatrixPresentation k (Fin 2 → ℝ) g r)
    (Y : MatrixPresentation k (Fin 2 → ℝ) g' r')
    (h : Module.finrank k X.coefficientCokernel =
      Module.finrank k Y.coefficientCokernel)
    (p : CompactSliceParameter) (q : ℝ) :
    bottleneck (compactSliceRegrade X p q).ordinaryBarcode
      (compactSliceRegrade Y p q).ordinaryBarcode ≠ ⊤ := by
  apply (lt_top_iff_ne_top).mp
  rw [bottleneck_lt_top_iff]
  rw [MatrixPresentation.ordinaryBarcode_essential_count,
    MatrixPresentation.ordinaryBarcode_essential_count]
  exact h

/-- Equal coefficient-cokernel dimensions make every closed-chart value finite. -/
theorem compactSliceChartValue_ne_top_of_cokernel_finrank_eq
    (X : MatrixPresentation k (Fin 2 → ℝ) g r)
    (Y : MatrixPresentation k (Fin 2 → ℝ) g' r')
    (h : Module.finrank k X.coefficientCokernel =
      Module.finrank k Y.coefficientCokernel)
    (p : CompactSliceParameter) (q : ℝ) :
    compactSliceChartValue X Y p q ≠ ⊤ := by
  unfold compactSliceChartValue
  exact ENNReal.mul_ne_top
    (ENNReal.inv_ne_top.2 (ENNReal.ofReal_ne_zero_iff.mpr
      (lt_of_lt_of_le (by norm_num) (compactSliceNormalization_ge_half p))))
    (compactSliceChartValue_bottleneck_ne_top X Y h p q)

/-- With equal essential counts, the normalized bottleneck varies continuously
on the entire closed compact chart. -/
theorem compactSliceChartValue_continuous_of_cokernel_finrank_eq
    (X : MatrixPresentation k (Fin 2 → ℝ) g r)
    (Y : MatrixPresentation k (Fin 2 → ℝ) g' r')
    (h : Module.finrank k X.coefficientCokernel =
      Module.finrank k Y.coefficientCokernel) :
    Continuous (fun x : CompactSliceParameter × ℝ =>
      compactSliceChartValue X Y x.1 x.2) := by
  let R := compactSliceGradeRadius X Y
  have hR : 0 ≤ R := compactSliceGradeRadius_nonneg X Y
  have hRX : compactSlicePresentationGradeRadius X ≤ R := le_max_left _ _
  have hRY : compactSlicePresentationGradeRadius Y ≤ R := le_max_right _ _
  have hDX := compactSliceRegrade_barcode_lipschitz_of_grade_bounds X R hR
    (fun j i => (compactSlicePresentationGradeRadius_generator_bound X j i).trans hRX)
    (fun j i => (compactSlicePresentationGradeRadius_relation_bound X j i).trans hRX)
  have hDY := compactSliceRegrade_barcode_lipschitz_of_grade_bounds Y R hR
    (fun j i => (compactSlicePresentationGradeRadius_generator_bound Y j i).trans hRY)
    (fun j i => (compactSlicePresentationGradeRadius_relation_bound Y j i).trans hRY)
  let D := fun x : CompactSliceParameter × ℝ =>
    (compactSliceRegrade X x.1 x.2).ordinaryBarcode
  let E := fun x : CompactSliceParameter × ℝ =>
    (compactSliceRegrade Y x.1 x.2).ordinaryBarcode
  have hD : Continuous D := hDX.continuous
  have hE : Continuous E := hDY.continuous
  have hbot : Continuous (fun x : CompactSliceParameter × ℝ => bottleneck (D x) (E x)) :=
    continuous_edist.comp (hD.prodMk hE)
  have hscale : Continuous (fun x : CompactSliceParameter × ℝ =>
      (ENNReal.ofReal (compactSliceNormalization x.1.1))⁻¹) := by
    have hnorm : Continuous (fun x : CompactSliceParameter × ℝ =>
        compactSliceNormalization x.1.1) := by
      fun_prop [compactSliceNormalization]
    exact continuous_inv.comp (ENNReal.continuous_ofReal.comp hnorm)
  have h1 : ∀ x, (ENNReal.ofReal (compactSliceNormalization x.1.1))⁻¹ ≠ 0 ∨
      bottleneck (D x) (E x) ≠ ⊤ := by
    intro x
    exact Or.inr (compactSliceChartValue_bottleneck_ne_top X Y h x.1 x.2)
  have h2 : ∀ x, bottleneck (D x) (E x) ≠ 0 ∨
      (ENNReal.ofReal (compactSliceNormalization x.1.1))⁻¹ ≠ ⊤ := by
    intro x
    apply Or.inr
    exact ENNReal.inv_ne_top.2 (ENNReal.ofReal_ne_zero_iff.mpr
      (lt_of_lt_of_le (by norm_num)
        (compactSliceNormalization_ge_half x.1)))
  have hmul := Continuous.ennreal_mul hscale hbot h1 h2
  simpa [compactSliceChartValue, D, E] using hmul

/-- Unequal coefficient-cokernel dimensions give infinite chart value at every
interior slope. -/
theorem compactSliceChartValue_eq_top_of_cokernel_finrank_ne
    (X : MatrixPresentation k (Fin 2 → ℝ) g r)
    (Y : MatrixPresentation k (Fin 2 → ℝ) g' r')
    (h : Module.finrank k X.coefficientCokernel ≠
      Module.finrank k Y.coefficientCokernel)
    (p : Set.Ioo (0 : ℝ) 1) (q : ℝ) :
    compactSliceChartValue X Y (compactSliceParameterOfOpen p) q = ⊤ := by
  rw [compactSliceChartValue_eq_weightedSliceBottleneck X Y p q]
  exact PositiveAffineLine.weightedSliceBottleneck_eq_top_of_coefficientCokernel_finrank_ne
    (PositiveAffineLine.slopeIntercept (p.1 / (1 - p.1))
      (q / (1 - p.1)) (div_pos p.2.1 (sub_pos.mpr p.2.2))).val X Y h

/-- Unequal coefficient-cokernel dimensions give infinite chart value on the whole closed chart,
including the two axis faces `p = 0` and `p = 1`. -/
theorem compactSliceChartValue_eq_top_of_cokernel_finrank_ne_closed
    (X : MatrixPresentation k (Fin 2 → ℝ) g r)
    (Y : MatrixPresentation k (Fin 2 → ℝ) g' r')
    (h : Module.finrank k X.coefficientCokernel ≠
      Module.finrank k Y.coefficientCokernel)
    (p : CompactSliceParameter) (q : ℝ) :
    compactSliceChartValue X Y p q = ⊤ := by
  have hb : bottleneck (compactSliceRegrade X p q).ordinaryBarcode
      (compactSliceRegrade Y p q).ordinaryBarcode = ⊤ := by
    by_contra hne
    have hlt := (bottleneck_lt_top_iff _ _).mp (lt_top_iff_ne_top.mpr hne)
    rw [MatrixPresentation.ordinaryBarcode_essential_count,
      MatrixPresentation.ordinaryBarcode_essential_count] at hlt
    exact h hlt
  unfold compactSliceChartValue
  rw [hb]
  exact ENNReal.mul_top (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top)

end TDA.Persistence
