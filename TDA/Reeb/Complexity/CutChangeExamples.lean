import TDA.Reeb.Complexity.CutChange
import TDA.Reeb.Complexity.MergeExamples

open CategoryTheory
open scoped NNReal

namespace TDA.Reeb.Complexity.Examples

noncomputable section

/-- On the heights `0, 1` with `t = 0` and radius `1`, the samples `0` and `1` are the two grid
heights and `2` lies on the terminal ray; a window perturbation gives the strict counts `1, 2, 2`
just right of `0, 1, 2` and the closed counts `0, 1, 2` just left of them. -/
theorem window_at_levels : ∃ d : ℝ, 0 < d ∧
    (stage (heightGrid 1) .strict (0 + d)).val = 1 ∧
    (stage (heightGrid 1) .strict (1 + d)).val = 2 ∧
    (stage (heightGrid 1) .strict (2 + d)).val = 2 ∧
    (stage (heightGrid 1) .closed (0 - d)).val = 0 ∧
    (stage (heightGrid 1) .closed (1 - d)).val = 1 ∧
    (stage (heightGrid 1) .closed (2 - d)).val = 2 := by
  obtain ⟨δ, hδ, hw⟩ := stage_window (heightGrid 1) 0 1
  have h₀ := hw δ hδ le_rfl 0 (by simp)
  have h₁ := hw δ hδ le_rfl (0 + ((1 : ℝ≥0) : ℝ)) (by simp)
  have h₂ := hw δ hδ le_rfl (0 + ((1 : ℝ≥0) : ℝ) + ((1 : ℝ≥0) : ℝ)) (by simp)
  norm_num at h₁ h₂
  refine ⟨δ, hδ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← h₀.1, heightGrid1_stage_val]; norm_num
  · rw [← h₁.1, heightGrid1_stage_val]; norm_num
  · rw [← h₂.1, heightGrid1_stage_val]; norm_num
  · rw [← h₀.2, heightGrid1_stage_val]; norm_num
  · rw [← h₁.2, heightGrid1_stage_val]; norm_num
  · rw [← h₂.2, heightGrid1_stage_val]; norm_num

/-- A time `1 - η` below the level `1`, at any distance `η < 1 / 2`, keeps the count `1` under
the window perturbation for radius `0`. -/
theorem window_near_level (η : ℝ) (h₀ : 0 < η) (h₁ : η < 1 / 2) : ∃ d : ℝ, 0 < d ∧
    (stage (heightGrid 1) .strict (1 - η + d)).val = 1 ∧
    (stage (heightGrid 1) .closed (1 - η - d)).val = 1 := by
  obtain ⟨δ, hδ, hw⟩ := stage_window (heightGrid 1) (1 - η) 0
  have h := hw δ hδ le_rfl (1 - η) (by simp)
  refine ⟨δ, hδ, ?_, ?_⟩
  · rw [← h.1, heightGrid1_stage_val]
    rw [ite_eq_left (by simp; linarith), ite_eq_right (by simp; linarith)]
  · rw [← h.2, heightGrid1_stage_val]
    rw [ite_eq_left (by simp; linarith), ite_eq_right (by simp; linarith)]

/-- On the terminal ray `1 < t` both perturbed counts are `2`. -/
theorem window_terminal (t : ℝ) (ht : 1 < t) (ε : ℝ≥0) : ∃ d : ℝ, 0 < d ∧
    (stage (heightGrid 1) .strict (t + d)).val = 2 ∧
    (stage (heightGrid 1) .closed (t - d)).val = 2 := by
  obtain ⟨δ, hδ, hw⟩ := stage_window (heightGrid 1) t ε
  have h := hw δ hδ le_rfl t (by simp)
  refine ⟨δ, hδ, ?_, ?_⟩
  · rw [← h.1, heightGrid1_stage_val]
    rw [ite_eq_left (by simp; linarith), ite_eq_left (by simp; linarith)]
  · rw [← h.2, heightGrid1_stage_val]
    rw [ite_eq_left (by simp; linarith), ite_eq_left (by simp; linarith)]

/-- The single point is zero-interleaved with itself for both cuts, each witness obtained from
the other one by `treeAt_cut_iff`. -/
theorem point_treeAt_zero_cuts :
    TreeAt (heightGrid 0) pointMerge pointMerge .closed 0 ∧
      TreeAt (heightGrid 0) pointMerge pointMerge .strict 0 :=
  ⟨(treeAt_cut_iff _ _ _ _).mp ⟨TDA.Stability.Flow.Interleaving.ofIso (Iso.refl _)⟩,
    (treeAt_cut_iff _ _ _ _).mpr ⟨TDA.Stability.Flow.Interleaving.ofIso (Iso.refl _)⟩⟩

/-- The radius-one interleaving of the trees with sizes `1, 1` and `0, 1` exists for the closed
cut by moving the strict witness, and for the strict cut by moving the closed witness. -/
theorem stay_bornLate_cuts :
    TreeAt (heightGrid 1) stayMerge bornLateMerge .closed 1 ∧
      TreeAt (heightGrid 1) stayMerge bornLateMerge .strict 1 :=
  ⟨(treeAt_cut_iff _ _ _ _).mp (stay_bornLate_treeAt .strict).1,
    (treeAt_cut_iff _ _ _ _).mpr (stay_bornLate_treeAt .closed).1⟩

/-! ### A lower birth and an upper merge tied after shifting -/

private theorem fin_eq_of_le_one {m : ℕ} (h : m ≤ 1) (a a' : Fin m) : a = a' :=
  Fin.ext (by have := a.isLt; have := a'.isLt; omega)

private theorem width_stay_le (i : Fin 3) : width stayMerge i ≤ 1 := by
  revert i
  decide

private theorem Cut.Below.shift {b : Cut} {x y t c : ℝ} (hx : b.Below x t) (hy : y ≤ x + c) :
    b.Below y (t + c) := by
  cases b
  · exact lt_of_le_of_lt hy (by simpa using hx)
  · exact hy.trans (by simpa using hx)

/-- Once a level of `heightGrid 1` counts at `t`, both levels count at `t + 1`. -/
private theorem stage_shift_eq_two {b : Cut} {t : ℝ} (h : stage (heightGrid 1) b t ≠ 0) :
    stage (heightGrid 1) b (t + ((1 : ℝ≥0) : ℝ)) = 2 := by
  have hv : (stage (heightGrid 1) b t).val ≠ 0 := fun h' => h (Fin.ext h')
  rw [heightGrid1_stage_val] at hv
  have h0 : b.Below 0 t := by
    by_contra h0
    rw [ite_eq_right h0] at hv
    split_ifs at hv with h1
    · exact h0 (by cases b <;> simp at h1 ⊢ <;> linarith)
    · exact hv rfl
  apply Fin.ext
  rw [heightGrid1_stage_val, ite_eq_left (Cut.Below.shift h0 (by norm_num)),
    ite_eq_left (Cut.Below.shift h0 (by norm_num))]
  rfl

private theorem stage_ne_zero {X : Merge 1} {i : Fin 3} (x : Fin (width X i)) : i ≠ 0 := by
  rintro rfl
  exact Fin.elim0 x

private theorem stage_eq_two_of_le {b : Cut} {s t : ℝ} (hs : stage (heightGrid 1) b s = 2)
    (h : s ≤ t) : stage (heightGrid 1) b t = 2 := by
  have := stage_mono (heightGrid 1) b h
  rw [hs] at this
  exact le_antisymm (Fin.le_last _) this

/-- The width of `pairMerge` is `1` at a stage that equals `2`. -/
private theorem pair_eq {b : Cut} {t : ℝ} (h : stage (heightGrid 1) b t = 2)
    (a a' : (tree (heightGrid 1) pairMerge b).obj t) : a = a' :=
  fin_eq_of_le_one (by rw [h]; decide) a a'

/-- The label of `stayMerge` at `t` maps to the merged label of `pairMerge` at `t + 1`. -/
def stayToPair (b : Cut) (t : ℝ) :
    (tree (heightGrid 1) stayMerge b).obj t →
      (tree (heightGrid 1) pairMerge b).obj (t + ((1 : ℝ≥0) : ℝ)) :=
  fun x => ⟨0, by rw [stage_shift_eq_two (stage_ne_zero (X := stayMerge) x)]; exact Nat.one_pos⟩

/-- The labels of `pairMerge` at `t` map to the label of `stayMerge` at `t + 1`. -/
def pairToStay (b : Cut) (t : ℝ) :
    (tree (heightGrid 1) pairMerge b).obj t →
      (tree (heightGrid 1) stayMerge b).obj (t + ((1 : ℝ≥0) : ℝ)) :=
  fun y => ⟨0, by rw [stage_shift_eq_two (stage_ne_zero (X := pairMerge) y)]; exact Nat.one_pos⟩

/-- The radius-one interleaving, for either cut, of `stayMerge`, whose branch is born at the lower
height `0`, and `pairMerge`, whose two branches merge at the upper height `1`: the birth and the
merge are tied after the shift by `1`. -/
def stayPair (b : Cut) :
    SetInterleaving 1 (tree (heightGrid 1) stayMerge b) (tree (heightGrid 1) pairMerge b) :=
  SetInterleaving.ofPointwise (stayToPair b) (pairToStay b)
    (fun {s t} h x => pair_eq (stage_eq_two_of_le
      (stage_shift_eq_two (stage_ne_zero (X := stayMerge) x)) (by linarith)) _ _)
    (fun _ _ => fin_eq_of_le_one (width_stay_le _) _ _)
    (fun _ _ => fin_eq_of_le_one (width_stay_le _) _ _)
    (fun t y => pair_eq (stage_eq_two_of_le
      (stage_shift_eq_two (stage_ne_zero (X := pairMerge) y))
      (by simp only [NNReal.coe_one]; linarith)) _ _)

/-- The interleaving of the trees with sizes `1, 1` and `2, 1`, whose lower birth and upper merge
are tied after the shift, exists for the closed cut by moving the strict witness, and for the
strict cut by moving the closed witness. -/
theorem stay_pair_cuts :
    TreeAt (heightGrid 1) stayMerge pairMerge .closed 1 ∧
      TreeAt (heightGrid 1) stayMerge pairMerge .strict 1 :=
  ⟨(treeAt_cut_iff _ _ _ _).mp ⟨stayPair .strict⟩,
    (treeAt_cut_iff _ _ _ _).mpr ⟨stayPair .closed⟩⟩

end

end TDA.Reeb.Complexity.Examples
