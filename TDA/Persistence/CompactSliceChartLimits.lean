import TDA.Persistence.CompactSliceChartMatching
import Mathlib.Tactic.Linarith

set_option autoImplicit false

universe u

namespace TDA.Persistence

open scoped ENNReal

variable {k : Type u} [Field k] {g r g' r' : ℕ}

/-- The largest absolute coordinate among the generator and relation grades
of one finite matrix presentation. The empty presentation has radius zero. -/
noncomputable def compactSlicePresentationGradeRadius
    (X : MatrixPresentation k (Fin 2 → ℝ) g r) : ℝ :=
  max (Finset.univ.fold max 0 (fun j : Fin g =>
      max |X.generatorGrade j 0| |X.generatorGrade j 1|))
    (Finset.univ.fold max 0 (fun i : Fin r =>
      max |X.relationGrade i 0| |X.relationGrade i 1|))

/-- The largest absolute coordinate among all grades in the two presentations. -/
noncomputable def compactSliceGradeRadius
    (X : MatrixPresentation k (Fin 2 → ℝ) g r)
    (Y : MatrixPresentation k (Fin 2 → ℝ) g' r') : ℝ :=
  max (compactSlicePresentationGradeRadius X)
    (compactSlicePresentationGradeRadius Y)

/-- The shear cutoff for the two finite presentations. -/
noncomputable def compactSliceShearBound
    (X : MatrixPresentation k (Fin 2 → ℝ) g r)
    (Y : MatrixPresentation k (Fin 2 → ℝ) g' r') : ℝ :=
  1 + compactSliceGradeRadius X Y

/-- Clamp a shear to the prescribed compact interval. -/
noncomputable def compactSliceClamp
    (X : MatrixPresentation k (Fin 2 → ℝ) g r)
    (Y : MatrixPresentation k (Fin 2 → ℝ) g' r') (q : ℝ) : ℝ :=
  max (-compactSliceShearBound X Y)
    (min (compactSliceShearBound X Y) q)

/-- The grade radius of one presentation is nonnegative. -/
theorem compactSlicePresentationGradeRadius_nonneg
    (X : MatrixPresentation k (Fin 2 → ℝ) g r) :
    0 ≤ compactSlicePresentationGradeRadius X := by
  unfold compactSlicePresentationGradeRadius
  have hg : 0 ≤ Finset.univ.fold max 0 (fun j : Fin g =>
      max |X.generatorGrade j 0| |X.generatorGrade j 1|) :=
    (Finset.le_fold_max 0).mpr (Or.inl le_rfl)
  have hr : 0 ≤ Finset.univ.fold max 0 (fun i : Fin r =>
      max |X.relationGrade i 0| |X.relationGrade i 1|) :=
    (Finset.le_fold_max 0).mpr (Or.inl le_rfl)
  exact le_trans hg (le_max_left _ _)

/-- The common grade radius of two presentations is nonnegative. -/
theorem compactSliceGradeRadius_nonneg
    (X : MatrixPresentation k (Fin 2 → ℝ) g r)
    (Y : MatrixPresentation k (Fin 2 → ℝ) g' r') :
    0 ≤ compactSliceGradeRadius X Y :=
  le_trans (compactSlicePresentationGradeRadius_nonneg X) (le_max_left _ _)

/-- The shear bound `1 + compactSliceGradeRadius X Y` is positive. -/
theorem compactSliceShearBound_pos
    (X : MatrixPresentation k (Fin 2 → ℝ) g r)
    (Y : MatrixPresentation k (Fin 2 → ℝ) g' r') :
    0 < compactSliceShearBound X Y := by
  unfold compactSliceShearBound
  linarith [compactSliceGradeRadius_nonneg X Y]

private theorem compactSliceGradeRadius_generator
    (X : MatrixPresentation k (Fin 2 → ℝ) g r)
    (Y : MatrixPresentation k (Fin 2 → ℝ) g' r') (j : Fin g) (i : Fin 2) :
    |X.generatorGrade j i| ≤ compactSliceGradeRadius X Y := by
  unfold compactSliceGradeRadius compactSlicePresentationGradeRadius
  have hfold0 : |X.generatorGrade j 0| ≤
      Finset.univ.fold max 0 (fun j : Fin g =>
        max |X.generatorGrade j 0| |X.generatorGrade j 1|) := by
    apply (Finset.le_fold_max _).2
    exact Or.inr ⟨j, Finset.mem_univ _, le_max_left _ _⟩
  have hfold1 : |X.generatorGrade j 1| ≤
      Finset.univ.fold max 0 (fun j : Fin g =>
        max |X.generatorGrade j 0| |X.generatorGrade j 1|) := by
    apply (Finset.le_fold_max _).2
    exact Or.inr ⟨j, Finset.mem_univ _, le_max_right _ _⟩
  have hfold := max_le hfold0 hfold1
  have hentry : |X.generatorGrade j i| ≤
      max |X.generatorGrade j 0| |X.generatorGrade j 1| := by
    fin_cases i <;> simp [le_max_left, le_max_right]
  exact hentry.trans (hfold.trans (le_trans (le_max_left _ _) (le_max_left _ _)))

private theorem compactSliceGradeRadius_relation
    (X : MatrixPresentation k (Fin 2 → ℝ) g r)
    (Y : MatrixPresentation k (Fin 2 → ℝ) g' r') (i : Fin r) (j : Fin 2) :
    |X.relationGrade i j| ≤ compactSliceGradeRadius X Y := by
  unfold compactSliceGradeRadius compactSlicePresentationGradeRadius
  have hfold0 : |X.relationGrade i 0| ≤
      Finset.univ.fold max 0 (fun i : Fin r =>
        max |X.relationGrade i 0| |X.relationGrade i 1|) := by
    apply (Finset.le_fold_max _).2
    exact Or.inr ⟨i, Finset.mem_univ _, le_max_left _ _⟩
  have hfold1 : |X.relationGrade i 1| ≤
      Finset.univ.fold max 0 (fun i : Fin r =>
        max |X.relationGrade i 0| |X.relationGrade i 1|) := by
    apply (Finset.le_fold_max _).2
    exact Or.inr ⟨i, Finset.mem_univ _, le_max_right _ _⟩
  have hfold := max_le hfold0 hfold1
  have hentry : |X.relationGrade i j| ≤
      max |X.relationGrade i 0| |X.relationGrade i 1| := by
    fin_cases j <;> simp [le_max_left, le_max_right]
  exact hentry.trans (hfold.trans (le_trans (le_max_right _ _) (le_max_left _ _)))

private theorem compactSliceGradeRadius_generator_right
    (X : MatrixPresentation k (Fin 2 → ℝ) g r)
    (Y : MatrixPresentation k (Fin 2 → ℝ) g' r') (j : Fin g') (i : Fin 2) :
    |Y.generatorGrade j i| ≤ compactSliceGradeRadius X Y := by
  unfold compactSliceGradeRadius compactSlicePresentationGradeRadius
  have hfold0 : |Y.generatorGrade j 0| ≤
      Finset.univ.fold max 0 (fun j : Fin g' =>
        max |Y.generatorGrade j 0| |Y.generatorGrade j 1|) := by
    apply (Finset.le_fold_max _).2
    exact Or.inr ⟨j, Finset.mem_univ _, le_max_left _ _⟩
  have hfold1 : |Y.generatorGrade j 1| ≤
      Finset.univ.fold max 0 (fun j : Fin g' =>
        max |Y.generatorGrade j 0| |Y.generatorGrade j 1|) := by
    apply (Finset.le_fold_max _).2
    exact Or.inr ⟨j, Finset.mem_univ _, le_max_right _ _⟩
  have hfold := max_le hfold0 hfold1
  have hentry : |Y.generatorGrade j i| ≤
      max |Y.generatorGrade j 0| |Y.generatorGrade j 1| := by
    fin_cases i <;> simp [le_max_left, le_max_right]
  exact hentry.trans (hfold.trans (le_trans (le_max_left _ _) (le_max_right _ _)))

private theorem compactSliceGradeRadius_relation_right
    (X : MatrixPresentation k (Fin 2 → ℝ) g r)
    (Y : MatrixPresentation k (Fin 2 → ℝ) g' r') (i : Fin r') (j : Fin 2) :
    |Y.relationGrade i j| ≤ compactSliceGradeRadius X Y := by
  unfold compactSliceGradeRadius compactSlicePresentationGradeRadius
  have hfold0 : |Y.relationGrade i 0| ≤
      Finset.univ.fold max 0 (fun i : Fin r' =>
        max |Y.relationGrade i 0| |Y.relationGrade i 1|) := by
    apply (Finset.le_fold_max _).2
    exact Or.inr ⟨i, Finset.mem_univ _, le_max_left _ _⟩
  have hfold1 : |Y.relationGrade i 1| ≤
      Finset.univ.fold max 0 (fun i : Fin r' =>
        max |Y.relationGrade i 0| |Y.relationGrade i 1|) := by
    apply (Finset.le_fold_max _).2
    exact Or.inr ⟨i, Finset.mem_univ _, le_max_right _ _⟩
  have hfold := max_le hfold0 hfold1
  have hentry : |Y.relationGrade i j| ≤
      max |Y.relationGrade i 0| |Y.relationGrade i 1| := by
    fin_cases j <;> simp [le_max_left, le_max_right]
  exact hentry.trans (hfold.trans (le_trans (le_max_right _ _) (le_max_right _ _)))

private theorem compactSliceHeight_eq_first_of_shear_ge
    (p : CompactSliceParameter) (z : Fin 2 → ℝ) (R q : ℝ)
    (h0 : |z 0| ≤ R) (h1 : |z 1| ≤ R) (hR : 0 ≤ R) (hq : R ≤ q) :
    compactSliceHeight z p.1 q = p.1 * z 0 := by
  unfold compactSliceHeight
  apply max_eq_left
  have hz0 : -R ≤ z 0 := (abs_le.mp h0).1
  have hz1 : z 1 ≤ R := (abs_le.mp h1).2
  have hp : 0 ≤ p.1 := p.2.1
  have hp' : 0 ≤ 1 - p.1 := sub_nonneg.mpr p.2.2
  have hterm : (1 - p.1) * z 1 - q ≤ -p.1 * R := by
    have hmul := mul_le_mul_of_nonneg_left hz1 hp'
    nlinarith
  have hfirst : -p.1 * R ≤ p.1 * z 0 := by
    have hmul := mul_le_mul_of_nonneg_left hz0 hp
    nlinarith
  exact hterm.trans hfirst

private theorem compactSliceHeight_eq_second_of_shear_le
    (p : CompactSliceParameter) (z : Fin 2 → ℝ) (R q : ℝ)
    (h0 : |z 0| ≤ R) (h1 : |z 1| ≤ R) (hR : 0 ≤ R) (hq : q ≤ -R) :
    compactSliceHeight z p.1 q = (1 - p.1) * z 1 - q := by
  unfold compactSliceHeight
  apply max_eq_right
  have hz0 : z 0 ≤ R := (abs_le.mp h0).2
  have hz1 : -R ≤ z 1 := (abs_le.mp h1).1
  have hp : 0 ≤ p.1 := p.2.1
  have hp' : 0 ≤ 1 - p.1 := sub_nonneg.mpr p.2.2
  have hterm : p.1 * z 0 ≤ p.1 * R := by
    exact mul_le_mul_of_nonneg_left hz0 hp
  have hsecond : p.1 * R ≤ (1 - p.1) * z 1 - q := by
    have hmul := mul_le_mul_of_nonneg_left hz1 hp'
    nlinarith
  exact hterm.trans hsecond

private theorem compactSliceRegrade_eq_of_heights
    (X : MatrixPresentation k (Fin 2 → ℝ) g r) (p : CompactSliceParameter)
    (q q' : ℝ)
    (hg : ∀ j, compactSliceHeight (X.generatorGrade j) p.1 q =
      compactSliceHeight (X.generatorGrade j) p.1 q')
    (hr : ∀ i, compactSliceHeight (X.relationGrade i) p.1 q =
      compactSliceHeight (X.relationGrade i) p.1 q') :
    compactSliceRegrade X p q = compactSliceRegrade X p q' := by
  cases X
  simp [compactSliceRegrade, MatrixPresentation.regrade,
    compactSliceHeightOrderHom]
  constructor
  · funext j
    exact hg j
  · funext i
    exact hr i

private theorem compactSliceRegrade_eq_of_heights_translate
    (X : MatrixPresentation k (Fin 2 → ℝ) g r) (p : CompactSliceParameter)
    (q q' d : ℝ)
    (hg : ∀ j, compactSliceHeight (X.generatorGrade j) p.1 q =
      compactSliceHeight (X.generatorGrade j) p.1 q' + d)
    (hr : ∀ i, compactSliceHeight (X.relationGrade i) p.1 q =
      compactSliceHeight (X.relationGrade i) p.1 q' + d) :
    (compactSliceRegrade X p q').regrade
        (compactChartAffineOrderIso 1 d zero_lt_one).toOrderEmbedding.toOrderHom
        (compactChartAffineOrderIso 1 d zero_lt_one).monotone =
      compactSliceRegrade X p q := by
  cases X
  simp [compactSliceRegrade, MatrixPresentation.regrade,
    compactSliceHeightOrderHom, compactChartAffineOrderIso]
  constructor
  · funext j
    simpa [Function.comp_apply, compactChartAffineOrderIso] using (hg j).symm
  · funext i
    simpa [Function.comp_apply, compactChartAffineOrderIso] using (hr i).symm

private theorem compactSliceChartValue_eq_of_equalRegrades
    (X : MatrixPresentation k (Fin 2 → ℝ) g r)
    (Y : MatrixPresentation k (Fin 2 → ℝ) g' r') (p : CompactSliceParameter)
    (q q' : ℝ)
    (hX : compactSliceRegrade X p q = compactSliceRegrade X p q')
    (hY : compactSliceRegrade Y p q = compactSliceRegrade Y p q') :
    compactSliceChartValue X Y p q = compactSliceChartValue X Y p q' := by
  simp [compactSliceChartValue, hX, hY]

private theorem compactSliceChartValue_eq_of_commonTranslation
    (X : MatrixPresentation k (Fin 2 → ℝ) g r)
    (Y : MatrixPresentation k (Fin 2 → ℝ) g' r') (p : CompactSliceParameter)
    (q q' d : ℝ)
    (hX : (compactSliceRegrade X p q').regrade
        (compactChartAffineOrderIso 1 d zero_lt_one).toOrderEmbedding.toOrderHom
        (compactChartAffineOrderIso 1 d zero_lt_one).monotone =
      compactSliceRegrade X p q)
    (hY : (compactSliceRegrade Y p q').regrade
        (compactChartAffineOrderIso 1 d zero_lt_one).toOrderEmbedding.toOrderHom
        (compactChartAffineOrderIso 1 d zero_lt_one).monotone =
      compactSliceRegrade Y p q) :
    compactSliceChartValue X Y p q = compactSliceChartValue X Y p q' := by
  have hbX : (compactSliceRegrade X p q').ordinaryBarcode.map
      (compactChartAffineOrderIso 1 d zero_lt_one).toOrderEmbedding =
      (compactSliceRegrade X p q).ordinaryBarcode := by
    rw [← MatrixPresentation.ordinaryBarcode_regrade_orderIso]
    exact congrArg MatrixPresentation.ordinaryBarcode hX
  have hbY : (compactSliceRegrade Y p q').ordinaryBarcode.map
      (compactChartAffineOrderIso 1 d zero_lt_one).toOrderEmbedding =
      (compactSliceRegrade Y p q).ordinaryBarcode := by
    rw [← MatrixPresentation.ordinaryBarcode_regrade_orderIso]
    exact congrArg MatrixPresentation.ordinaryBarcode hY
  unfold compactSliceChartValue
  rw [← hbX, ← hbY, bottleneck_affine_map]
  simp

/-- Moving the shear beyond the grade radius leaves every chart height on the
first branch. -/
theorem compactSliceChartValue_eq_of_upper_shear
    (X : MatrixPresentation k (Fin 2 → ℝ) g r)
    (Y : MatrixPresentation k (Fin 2 → ℝ) g' r')
    (p : CompactSliceParameter) (q q' : ℝ)
    (hq : compactSliceGradeRadius X Y ≤ q)
    (hq' : compactSliceGradeRadius X Y ≤ q') :
    compactSliceChartValue X Y p q = compactSliceChartValue X Y p q' := by
  apply compactSliceChartValue_eq_of_equalRegrades
  · apply compactSliceRegrade_eq_of_heights
    · intro j
      rw [compactSliceHeight_eq_first_of_shear_ge p _ _ _
        (compactSliceGradeRadius_generator X Y j 0)
        (compactSliceGradeRadius_generator X Y j 1)
        (compactSliceGradeRadius_nonneg X Y) hq]
      rw [compactSliceHeight_eq_first_of_shear_ge p _ _ _
        (compactSliceGradeRadius_generator X Y j 0)
        (compactSliceGradeRadius_generator X Y j 1)
        (compactSliceGradeRadius_nonneg X Y) hq']
    · intro i
      rw [compactSliceHeight_eq_first_of_shear_ge p _ _ _
        (compactSliceGradeRadius_relation X Y i 0)
        (compactSliceGradeRadius_relation X Y i 1)
        (compactSliceGradeRadius_nonneg X Y) hq]
      rw [compactSliceHeight_eq_first_of_shear_ge p _ _ _
        (compactSliceGradeRadius_relation X Y i 0)
        (compactSliceGradeRadius_relation X Y i 1)
        (compactSliceGradeRadius_nonneg X Y) hq']
  · apply compactSliceRegrade_eq_of_heights
    · intro j
      rw [compactSliceHeight_eq_first_of_shear_ge p _ _ _
        (compactSliceGradeRadius_generator_right X Y j 0)
        (compactSliceGradeRadius_generator_right X Y j 1)
        (compactSliceGradeRadius_nonneg X Y) hq]
      rw [compactSliceHeight_eq_first_of_shear_ge p _ _ _
        (compactSliceGradeRadius_generator_right X Y j 0)
        (compactSliceGradeRadius_generator_right X Y j 1)
        (compactSliceGradeRadius_nonneg X Y) hq']
    · intro i
      rw [compactSliceHeight_eq_first_of_shear_ge p _ _ _
        (compactSliceGradeRadius_relation_right X Y i 0)
        (compactSliceGradeRadius_relation_right X Y i 1)
        (compactSliceGradeRadius_nonneg X Y) hq]
      rw [compactSliceHeight_eq_first_of_shear_ge p _ _ _
        (compactSliceGradeRadius_relation_right X Y i 0)
        (compactSliceGradeRadius_relation_right X Y i 1)
        (compactSliceGradeRadius_nonneg X Y) hq']

/-- Moving the shear beyond the negative grade radius translates every chart
height by the same amount. -/
theorem compactSliceChartValue_eq_of_lower_shear
    (X : MatrixPresentation k (Fin 2 → ℝ) g r)
    (Y : MatrixPresentation k (Fin 2 → ℝ) g' r')
    (p : CompactSliceParameter) (q q' : ℝ)
    (hq : q ≤ -compactSliceGradeRadius X Y)
    (hq' : q' ≤ -compactSliceGradeRadius X Y) :
    compactSliceChartValue X Y p q = compactSliceChartValue X Y p q' := by
  apply compactSliceChartValue_eq_of_commonTranslation X Y p q q' (q' - q)
  · apply compactSliceRegrade_eq_of_heights_translate
    · intro j
      rw [compactSliceHeight_eq_second_of_shear_le p _ _ _
        (compactSliceGradeRadius_generator X Y j 0)
        (compactSliceGradeRadius_generator X Y j 1)
        (compactSliceGradeRadius_nonneg X Y) hq]
      rw [compactSliceHeight_eq_second_of_shear_le p _ _ _
        (compactSliceGradeRadius_generator X Y j 0)
        (compactSliceGradeRadius_generator X Y j 1)
        (compactSliceGradeRadius_nonneg X Y) hq']
      ring
    · intro i
      rw [compactSliceHeight_eq_second_of_shear_le p _ _ _
        (compactSliceGradeRadius_relation X Y i 0)
        (compactSliceGradeRadius_relation X Y i 1)
        (compactSliceGradeRadius_nonneg X Y) hq]
      rw [compactSliceHeight_eq_second_of_shear_le p _ _ _
        (compactSliceGradeRadius_relation X Y i 0)
        (compactSliceGradeRadius_relation X Y i 1)
        (compactSliceGradeRadius_nonneg X Y) hq']
      ring
  · apply compactSliceRegrade_eq_of_heights_translate
    · intro j
      rw [compactSliceHeight_eq_second_of_shear_le p _ _ _
        (compactSliceGradeRadius_generator_right X Y j 0)
        (compactSliceGradeRadius_generator_right X Y j 1)
        (compactSliceGradeRadius_nonneg X Y) hq]
      rw [compactSliceHeight_eq_second_of_shear_le p _ _ _
        (compactSliceGradeRadius_generator_right X Y j 0)
        (compactSliceGradeRadius_generator_right X Y j 1)
        (compactSliceGradeRadius_nonneg X Y) hq']
      ring
    · intro i
      rw [compactSliceHeight_eq_second_of_shear_le p _ _ _
        (compactSliceGradeRadius_relation_right X Y i 0)
        (compactSliceGradeRadius_relation_right X Y i 1)
        (compactSliceGradeRadius_nonneg X Y) hq]
      rw [compactSliceHeight_eq_second_of_shear_le p _ _ _
        (compactSliceGradeRadius_relation_right X Y i 0)
        (compactSliceGradeRadius_relation_right X Y i 1)
        (compactSliceGradeRadius_nonneg X Y) hq']
      ring

/-- The chart value is unchanged by clamping the shear to its finite cutoff. -/
theorem compactSliceChartValue_shear_clamp
    (X : MatrixPresentation k (Fin 2 → ℝ) g r)
    (Y : MatrixPresentation k (Fin 2 → ℝ) g' r')
    (p : CompactSliceParameter) (q : ℝ) :
    compactSliceChartValue X Y p q =
      compactSliceChartValue X Y p (compactSliceClamp X Y q) := by
  let B := compactSliceShearBound X Y
  let R := compactSliceGradeRadius X Y
  by_cases hq : B ≤ q
  · have hqR : R ≤ q := by dsimp [B, compactSliceShearBound] at hq; linarith
    have hclamp : compactSliceClamp X Y q = B := by
      have hB : 0 ≤ B := by
        dsimp [B, compactSliceShearBound]
        linarith [compactSliceGradeRadius_nonneg X Y]
      simp only [compactSliceClamp]
      rw [min_eq_left hq, max_eq_right (by linarith)]
    rw [hclamp]
    exact compactSliceChartValue_eq_of_upper_shear X Y p q B hqR (by
      dsimp [B, compactSliceShearBound]
      linarith [compactSliceGradeRadius_nonneg X Y])
  · by_cases hq' : q ≤ -B
    · have hqR : q ≤ -R := by dsimp [B, compactSliceShearBound] at hq'; linarith
      have hclamp : compactSliceClamp X Y q = -B := by
        have hB : 0 ≤ B := by
          dsimp [B, compactSliceShearBound]
          linarith [compactSliceGradeRadius_nonneg X Y]
        have hqB : q ≤ B := le_trans hq' (by linarith)
        simp only [compactSliceClamp]
        rw [min_eq_right hqB, max_eq_left hq']
      rw [hclamp]
      apply compactSliceChartValue_eq_of_lower_shear X Y p q (-B) hqR
      dsimp [B, compactSliceShearBound]
      linarith [compactSliceGradeRadius_nonneg X Y]
    · have hmid₁ : q < B := lt_of_not_ge hq
      have hmid₂ : -B < q := lt_of_not_ge hq'
      have hclamp : compactSliceClamp X Y q = q := by
        simp only [compactSliceClamp]
        rw [min_eq_right (le_of_lt hmid₁), max_eq_right (le_of_lt hmid₂)]
      rw [hclamp]

/-- Empty generator and relation carriers give grade radius zero, hence shear bound one. -/
theorem compactSliceShearBound_eq_one_of_no_grades
    (X : MatrixPresentation k (Fin 2 → ℝ) 0 0)
    (Y : MatrixPresentation k (Fin 2 → ℝ) 0 0) :
    compactSliceShearBound X Y = 1 := by
  simp [compactSliceShearBound, compactSliceGradeRadius,
    compactSlicePresentationGradeRadius]

end TDA.Persistence
