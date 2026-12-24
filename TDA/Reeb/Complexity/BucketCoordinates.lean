import TDA.Reeb.Complexity.BucketData

open CategoryTheory

namespace TDA.Reeb.Complexity

/-! ### Strict stages of `levels0345` -/

/-- The strict stage index counts the heights strictly below the time. -/
theorem levels0345_stage_val (u : ℝ) :
    (stage levels0345 .strict u).val =
      (if 0 < u then 1 else 0) + (if 3 < u then 1 else 0) + (if 4 < u then 1 else 0) +
        (if 5 < u then 1 else 0) := by
  rw [stage_strict_val, Finset.card_filter, Fin.sum_univ_four]
  norm_num [levels0345]

/-- No height counts at or below 0. -/
theorem stage_levels0345_of_le_zero {u : ℝ} (hu : u ≤ 0) : stage levels0345 .strict u = 0 := by
  apply Fin.ext
  simp [levels0345_stage_val, not_lt.mpr hu, show ¬ 3 < u by linarith,
    show ¬ 4 < u by linarith, show ¬ 5 < u by linarith]

/-- Only height 0 counts on `(0, 3]`. -/
theorem stage_levels0345_atoms {u : ℝ} (h₀ : 0 < u) (h₃ : u ≤ 3) :
    stage levels0345 .strict u = 1 := by
  apply Fin.ext
  simp [levels0345_stage_val, h₀, not_lt.mpr h₃,
    show ¬ 4 < u by linarith, show ¬ 5 < u by linarith]

/-- Heights 0 and 3 count on `(3, 4]`. -/
theorem stage_levels0345_three_four {u : ℝ} (h₃ : 3 < u) (h₄ : u ≤ 4) :
    stage levels0345 .strict u = 2 := by
  apply Fin.ext
  simp [levels0345_stage_val, show 0 < u by linarith, h₃, not_lt.mpr h₄,
    show ¬ 5 < u by linarith]

/-- Heights 0, 3, and 4 count on `(4, 5]`. -/
theorem stage_levels0345_four_five {u : ℝ} (h₄ : 4 < u) (h₅ : u ≤ 5) :
    stage levels0345 .strict u = 3 := by
  apply Fin.ext
  simp [levels0345_stage_val, show 0 < u by linarith, show 3 < u by linarith, h₄,
    not_lt.mpr h₅]

/-- All four heights count above 5. -/
theorem stage_levels0345_of_five_lt {u : ℝ} (h₅ : 5 < u) :
    stage levels0345 .strict u = 4 := by
  apply Fin.ext
  simp [levels0345_stage_val, show 0 < u by linarith, show 3 < u by linarith,
    show 4 < u by linarith, h₅]

/-! ### Fibres of the strict trees -/

/-- At or below the first height the strict fibre has no labels. -/
noncomputable def emptyEquiv (X : Merge 3) {u : ℝ} (hu : u ≤ 0) :
    (tree levels0345 X .strict).obj u ≃ Fin 0 :=
  finCongr (congrArg (width X) (stage_levels0345_of_le_zero hu))

/-- Above the last height the strict fibres are the single top label. -/
noncomputable def rootEquiv (X : Merge 3) {u : ℝ} (h₅ : 5 < u) :
    (tree levels0345 X .strict).obj u ≃ Fin 1 :=
  finCongr ((congrArg (width X) (stage_levels0345_of_five_lt h₅)).trans X.root)

private theorem early_width_groups (A : Buckets) {u : ℝ} (h₃ : 3 < u) (h₅ : u ≤ 5) :
    width (early A) (stage levels0345 .strict u) = A.groups := by
  rcases le_or_gt u 4 with h₄ | h₄
  · exact congrArg (width (early A)) (stage_levels0345_three_four h₃ h₄)
  · exact congrArg (width (early A)) (stage_levels0345_four_five h₄ h₅)

private theorem late_width_atoms (B : Buckets) {u : ℝ} (h₀ : 0 < u) (h₄ : u ≤ 4) :
    width (late B) (stage levels0345 .strict u) = B.atoms := by
  rcases le_or_gt u 3 with h₃ | h₃
  · exact congrArg (width (late B)) (stage_levels0345_atoms h₀ h₃)
  · exact congrArg (width (late B)) (stage_levels0345_three_four h₃ h₄)

/-- For `0 < u ≤ 3` the strict fibre of `early A` is the atom positions. -/
noncomputable def earlyAtoms (A : Buckets) {u : ℝ} (h₀ : 0 < u) (h₃ : u ≤ 3) :
    (tree levels0345 (early A) .strict).obj u ≃ Fin A.atoms :=
  finCongr (congrArg (width (early A)) (stage_levels0345_atoms h₀ h₃))

/-- For `3 < u ≤ 5` the strict fibre of `early A` is the group positions. -/
noncomputable def earlyGroups (A : Buckets) {u : ℝ} (h₃ : 3 < u) (h₅ : u ≤ 5) :
    (tree levels0345 (early A) .strict).obj u ≃ Fin A.groups :=
  finCongr (early_width_groups A h₃ h₅)

/-- For `0 < u ≤ 4` the strict fibre of `late B` is the atom positions. -/
noncomputable def lateAtoms (B : Buckets) {u : ℝ} (h₀ : 0 < u) (h₄ : u ≤ 4) :
    (tree levels0345 (late B) .strict).obj u ≃ Fin B.atoms :=
  finCongr (late_width_atoms B h₀ h₄)

/-- For `4 < u ≤ 5` the strict fibre of `late B` is the group positions. -/
noncomputable def lateGroups (B : Buckets) {u : ℝ} (h₄ : 4 < u) (h₅ : u ≤ 5) :
    (tree levels0345 (late B) .strict).obj u ≃ Fin B.groups :=
  finCongr (congrArg (width (late B)) (stage_levels0345_four_five h₄ h₅))

/-! ### The maps of the strict trees in these coordinates -/

private theorem map_val (X : Merge 3) {s t : ℝ} (h : s ≤ t) {i j : Fin 5}
    (hs : stage levels0345 .strict s = i) (ht : stage levels0345 .strict t = j) (hij : i ≤ j)
    (x : (tree levels0345 X .strict).obj s) :
    Fin.val ((tree levels0345 X .strict).map (homOfLE h) x) =
      (advance X hij (Fin.cast (congrArg (width X) hs) x)).val :=
  congrArg Fin.val (tree_map_cast levels0345 X .strict h hs ht hij x)

/-- A structure map within the early atom region preserves atom positions. -/
theorem earlyAtoms_map (A : Buckets) {s t : ℝ} (h : s ≤ t) (hs₀ : 0 < s) (hs₃ : s ≤ 3)
    (ht₀ : 0 < t) (ht₃ : t ≤ 3) (x : (tree levels0345 (early A) .strict).obj s) :
    earlyAtoms A ht₀ ht₃ ((tree levels0345 (early A) .strict).map (homOfLE h) x) =
      earlyAtoms A hs₀ hs₃ x := by
  apply Fin.ext
  exact (map_val (early A) h (stage_levels0345_atoms hs₀ hs₃)
    (stage_levels0345_atoms ht₀ ht₃) le_rfl x).trans (congrArg Fin.val (advance_refl _ _))

/-- A structure map from early atoms to early groups is the group assignment. -/
theorem earlyGroups_map_earlyAtoms (A : Buckets) {s t : ℝ} (h : s ≤ t) (hs₀ : 0 < s)
    (hs₃ : s ≤ 3) (ht₃ : 3 < t) (ht₅ : t ≤ 5)
    (x : (tree levels0345 (early A) .strict).obj s) :
    earlyGroups A ht₃ ht₅ ((tree levels0345 (early A) .strict).map (homOfLE h) x) =
      A.group (earlyAtoms A hs₀ hs₃ x) := by
  apply Fin.ext
  rcases le_or_gt t 4 with ht₄ | ht₄
  · exact map_val (early A) h (stage_levels0345_atoms hs₀ hs₃)
      (stage_levels0345_three_four ht₃ ht₄) (by decide) x
  · exact map_val (early A) h (stage_levels0345_atoms hs₀ hs₃)
      (stage_levels0345_four_five ht₄ ht₅) (by decide) x

/-- A structure map within the early group region preserves group positions. -/
theorem earlyGroups_map (A : Buckets) {s t : ℝ} (h : s ≤ t) (hs₃ : 3 < s) (hs₅ : s ≤ 5)
    (ht₃ : 3 < t) (ht₅ : t ≤ 5)
    (x : (tree levels0345 (early A) .strict).obj s) :
    earlyGroups A ht₃ ht₅ ((tree levels0345 (early A) .strict).map (homOfLE h) x) =
      earlyGroups A hs₃ hs₅ x := by
  apply Fin.ext
  rcases le_or_gt s 4 with hs₄ | hs₄ <;> rcases le_or_gt t 4 with ht₄ | ht₄
  · exact map_val (early A) h (stage_levels0345_three_four hs₃ hs₄)
      (stage_levels0345_three_four ht₃ ht₄) (by decide) x
  · exact map_val (early A) h (stage_levels0345_three_four hs₃ hs₄)
      (stage_levels0345_four_five ht₄ ht₅) (by decide) x
  · exfalso; linarith
  · exact map_val (early A) h (stage_levels0345_four_five hs₄ hs₅)
      (stage_levels0345_four_five ht₄ ht₅) (by decide) x

/-- A structure map within the late atom region preserves atom positions. -/
theorem lateAtoms_map (B : Buckets) {s t : ℝ} (h : s ≤ t) (hs₀ : 0 < s) (hs₄ : s ≤ 4)
    (ht₀ : 0 < t) (ht₄ : t ≤ 4) (x : (tree levels0345 (late B) .strict).obj s) :
    lateAtoms B ht₀ ht₄ ((tree levels0345 (late B) .strict).map (homOfLE h) x) =
      lateAtoms B hs₀ hs₄ x := by
  apply Fin.ext
  rcases le_or_gt s 3 with hs₃ | hs₃ <;> rcases le_or_gt t 3 with ht₃ | ht₃
  · exact map_val (late B) h (stage_levels0345_atoms hs₀ hs₃)
      (stage_levels0345_atoms ht₀ ht₃) (by decide) x
  · exact map_val (late B) h (stage_levels0345_atoms hs₀ hs₃)
      (stage_levels0345_three_four ht₃ ht₄) (by decide) x
  · exfalso; linarith
  · exact map_val (late B) h (stage_levels0345_three_four hs₃ hs₄)
      (stage_levels0345_three_four ht₃ ht₄) (by decide) x

/-- A structure map from late atoms to late groups is the group assignment. -/
theorem lateGroups_map_lateAtoms (B : Buckets) {s t : ℝ} (h : s ≤ t) (hs₀ : 0 < s)
    (hs₄ : s ≤ 4) (ht₄ : 4 < t) (ht₅ : t ≤ 5)
    (x : (tree levels0345 (late B) .strict).obj s) :
    lateGroups B ht₄ ht₅ ((tree levels0345 (late B) .strict).map (homOfLE h) x) =
      B.group (lateAtoms B hs₀ hs₄ x) := by
  apply Fin.ext
  rcases le_or_gt s 3 with hs₃ | hs₃
  · exact map_val (late B) h (stage_levels0345_atoms hs₀ hs₃)
      (stage_levels0345_four_five ht₄ ht₅) (by decide) x
  · exact map_val (late B) h (stage_levels0345_three_four hs₃ hs₄)
      (stage_levels0345_four_five ht₄ ht₅) (by decide) x

/-- A structure map within the late group region preserves group positions. -/
theorem lateGroups_map (B : Buckets) {s t : ℝ} (h : s ≤ t) (hs₄ : 4 < s) (hs₅ : s ≤ 5)
    (ht₄ : 4 < t) (ht₅ : t ≤ 5)
    (x : (tree levels0345 (late B) .strict).obj s) :
    lateGroups B ht₄ ht₅ ((tree levels0345 (late B) .strict).map (homOfLE h) x) =
      lateGroups B hs₄ hs₅ x := by
  apply Fin.ext
  exact map_val (late B) h (stage_levels0345_four_five hs₄ hs₅)
    (stage_levels0345_four_five ht₄ ht₅) (by decide) x

/-- A structure map from a time at or below 0 is empty elimination. -/
theorem empty_map (X : Merge 3) {s t : ℝ} (h : s ≤ t) (hs : s ≤ 0)
    (x : (tree levels0345 X .strict).obj s) :
    (tree levels0345 X .strict).map (homOfLE h) x = Fin.elim0 (emptyEquiv X hs x) := by
  rw [tree_map]
  exact Fin.elim0 (emptyEquiv X hs x)

/-- A structure map to a time above the last height sends every label to the root. -/
theorem root_map (X : Merge 3) {s t : ℝ} (h : s ≤ t) (ht : 5 < t)
    (x : (tree levels0345 X .strict).obj s) :
    rootEquiv X ht ((tree levels0345 X .strict).map (homOfLE h) x) = 0 := by
  rw [tree_map]
  exact Subsingleton.elim _ _

end TDA.Reeb.Complexity
