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

private def stayLabel {X : Merge 1} {i : Fin 3} (x : Fin (width X i)) : Fin (width stayMerge i) := by
  refine ⟨0, ?_⟩
  cases i using Fin.cases with
  | zero => exact Fin.elim0 x
  | succ i => exact Nat.one_pos

private theorem bornLate_stage {i : Fin 3} (x : Fin (width bornLateMerge i)) : i = 2 := by
  fin_cases i
  · exact Fin.elim0 x
  · exact Fin.elim0 x
  · rfl

private theorem stay_eq {i : Fin 3} (a a' : Fin (width stayMerge i)) : a = a' := by
  cases i using Fin.cases with
  | zero => exact Fin.elim0 a
  | succ i => exact Fin.subsingleton_one.elim a a'

private theorem pair_eq {i : Fin 3} (x : Fin (width bornLateMerge i))
    (a a' : Fin (width pairMerge i)) : a = a' := by
  revert a a'
  rw [bornLate_stage x]
  exact Fin.subsingleton_one.elim

/-- The label of `stayMerge` at `t` maps to the merged label of `pairMerge` at `t + 1`. -/
def stayToPair (b : Cut) (t : ℝ) :
    (tree (heightGrid 1) stayMerge b).obj t →
      (tree (heightGrid 1) pairMerge b).obj (t + ((1 : ℝ≥0) : ℝ)) :=
  fun x => ⟨0, by rw [bornLate_stage (stayToBornLate b t x)]; exact Nat.one_pos⟩

/-- The labels of `pairMerge` at `t` map to the label of `stayMerge` at `t + 1`. -/
def pairToStay (b : Cut) (t : ℝ) :
    (tree (heightGrid 1) pairMerge b).obj t →
      (tree (heightGrid 1) stayMerge b).obj (t + ((1 : ℝ≥0) : ℝ)) :=
  fun y => stayLabel ((tree (heightGrid 1) pairMerge b).map (homOfLE (by simp)) y)

/-- The radius-one interleaving, for either cut, of `stayMerge`, whose branch is born at the lower
height `0`, and `pairMerge`, whose two branches merge at the upper height `1`: the birth and the
merge are tied after the shift by `1`. -/
def stayPair (b : Cut) :
    SetInterleaving 1 (tree (heightGrid 1) stayMerge b) (tree (heightGrid 1) pairMerge b) :=
  SetInterleaving.ofPointwise (stayToPair b) (pairToStay b)
    (fun {_s t} h x => pair_eq (stayToBornLate b t ((tree (heightGrid 1) stayMerge b).map
      (homOfLE h) x)) _ _)
    (fun _ _ => stay_eq _ _)
    (fun _ _ => stay_eq _ _)
    (fun t y => pair_eq (stayToBornLate b _ (pairToStay b t y)) _ _)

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
