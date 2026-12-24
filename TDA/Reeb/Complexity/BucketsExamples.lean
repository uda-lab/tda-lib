import TDA.Reeb.Complexity.Buckets

open CategoryTheory
open scoped NNReal

namespace TDA.Reeb.Complexity.Examples

noncomputable section

example :
    (stage levels0345 .strict 0).val = 0 ∧ (stage levels0345 .strict 1).val = 1 ∧
      (stage levels0345 .strict 2).val = 1 ∧ (stage levels0345 .strict 3).val = 1 ∧
      (stage levels0345 .strict (7 / 2)).val = 2 ∧ (stage levels0345 .strict 4).val = 2 ∧
      (stage levels0345 .strict (9 / 2)).val = 3 ∧ (stage levels0345 .strict 5).val = 3 ∧
      (stage levels0345 .strict 6).val = 4 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [levels0345_stage_val] <;> norm_num

example (A : Buckets) :
    width (early A) (stage levels0345 .strict 0) = 0 ∧
      width (early A) (stage levels0345 .strict 1) = A.atoms ∧
      width (early A) (stage levels0345 .strict 2) = A.atoms ∧
      width (early A) (stage levels0345 .strict 3) = A.atoms ∧
      width (early A) (stage levels0345 .strict (7 / 2)) = A.groups ∧
      width (early A) (stage levels0345 .strict 4) = A.groups ∧
      width (early A) (stage levels0345 .strict (9 / 2)) = A.groups ∧
      width (early A) (stage levels0345 .strict 5) = A.groups ∧
      width (early A) (stage levels0345 .strict 6) = 1 := by
  rw [stage_levels0345_of_le_zero le_rfl, stage_levels0345_atoms one_pos (by norm_num),
    stage_levels0345_atoms (by norm_num : (0 : ℝ) < 2) (by norm_num),
    stage_levels0345_atoms (by norm_num) le_rfl, stage_levels0345_three_four (by norm_num)
      (by norm_num), stage_levels0345_three_four (by norm_num) le_rfl,
    stage_levels0345_four_five (by norm_num) (by norm_num),
    stage_levels0345_four_five (by norm_num) le_rfl, stage_levels0345_of_five_lt (by norm_num)]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

example (B : Buckets) :
    width (late B) (stage levels0345 .strict 0) = 0 ∧
      width (late B) (stage levels0345 .strict 1) = B.atoms ∧
      width (late B) (stage levels0345 .strict 2) = B.atoms ∧
      width (late B) (stage levels0345 .strict 3) = B.atoms ∧
      width (late B) (stage levels0345 .strict (7 / 2)) = B.atoms ∧
      width (late B) (stage levels0345 .strict 4) = B.atoms ∧
      width (late B) (stage levels0345 .strict (9 / 2)) = B.groups ∧
      width (late B) (stage levels0345 .strict 5) = B.groups ∧
      width (late B) (stage levels0345 .strict 6) = 1 := by
  rw [stage_levels0345_of_le_zero le_rfl, stage_levels0345_atoms one_pos (by norm_num),
    stage_levels0345_atoms (by norm_num : (0 : ℝ) < 2) (by norm_num),
    stage_levels0345_atoms (by norm_num) le_rfl, stage_levels0345_three_four (by norm_num)
      (by norm_num), stage_levels0345_three_four (by norm_num) le_rfl,
    stage_levels0345_four_five (by norm_num) (by norm_num),
    stage_levels0345_four_five (by norm_num) le_rfl, stage_levels0345_of_five_lt (by norm_num)]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private def pairOneGroup : Buckets := ⟨2, 1, fun _ => 0⟩

private def singleAtom : Buckets := ⟨1, 1, fun _ => 0⟩

private def pairTwoGroups : Buckets := ⟨2, 2, id⟩

private def emptyOneGroup : Buckets := ⟨0, 1, Fin.elim0⟩

private def emptyBuckets : Buckets := ⟨0, 0, Fin.elim0⟩

example (A : Buckets) :
    (tree levels0345 (early A) .strict).obj 0 ≃ Fin 0 :=
  emptyEquiv (early A) le_rfl

example (B : Buckets) :
    (tree levels0345 (late B) .strict).obj 0 ≃ Fin 0 :=
  emptyEquiv (late B) le_rfl

example (X : Merge 3) (x : (tree levels0345 X .strict).obj 0) :
    (tree levels0345 X .strict).map (homOfLE (by norm_num : (0 : ℝ) ≤ 1)) x =
      Fin.elim0 (emptyEquiv X le_rfl x) :=
  empty_map X (by norm_num) le_rfl x

example (A : Buckets) (x : (tree levels0345 (early A) .strict).obj (7 / 2)) :
    earlyGroups A (by norm_num : (3 : ℝ) < 9 / 2) (by norm_num)
        ((tree levels0345 (early A) .strict).map (homOfLE (by norm_num)) x) =
      earlyGroups A (by norm_num) (by norm_num) x :=
  earlyGroups_map A (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) x

example (B : Buckets) (x : (tree levels0345 (late B) .strict).obj 2) :
    lateAtoms B (by norm_num : (0 : ℝ) < 4) le_rfl
        ((tree levels0345 (late B) .strict).map (homOfLE (by norm_num)) x) =
      lateAtoms B (by norm_num) (by norm_num) x :=
  lateAtoms_map B (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl x

example (B : Buckets) (x : (tree levels0345 (late B) .strict).obj 2) :
    lateGroups B (by norm_num : (4 : ℝ) < 9 / 2) (by norm_num)
        ((tree levels0345 (late B) .strict).map (homOfLE (by norm_num)) x) =
      B.group (lateAtoms B (by norm_num) (by norm_num) x) :=
  lateGroups_map_lateAtoms B (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) x

example (A : Buckets) (x : (tree levels0345 (early A) .strict).obj 1) :
    earlyGroups A (by norm_num : (3 : ℝ) < 9 / 2) (by norm_num)
        ((tree levels0345 (early A) .strict).map (homOfLE (by norm_num)) x) =
      A.group (earlyAtoms A (by norm_num) (by norm_num) x) :=
  earlyGroups_map_earlyAtoms A (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) x

example (A : Buckets) (x : (tree levels0345 (early A) .strict).obj 5) :
    rootEquiv (early A) (by norm_num : (5 : ℝ) < 6)
        ((tree levels0345 (early A) .strict).map (homOfLE (by norm_num)) x) = 0 :=
  root_map (early A) (by norm_num) (by norm_num) x

example (B : Buckets) (x : (tree levels0345 (late B) .strict).obj 5) :
    rootEquiv (late B) (by norm_num : (5 : ℝ) < 6)
        ((tree levels0345 (late B) .strict).map (homOfLE (by norm_num)) x) = 0 :=
  root_map (late B) (by norm_num) (by norm_num) x

example :
    ¬ TreeAt levels0345 (early pairOneGroup) (late singleAtom) .strict 1 := by
  intro h
  obtain ⟨p, -, -⟩ := fits_of_treeAt h
  have hc : Fintype.card (Fin 2) = Fintype.card (Fin 1) := Fintype.card_congr p
  have : (2 : ℕ) = 1 := by simpa only [Fintype.card_fin] using hc
  exact (by decide : (2 : ℕ) ≠ 1) this

example :
    ¬ TreeAt levels0345 (early pairOneGroup) (late pairTwoGroups) .strict 1 := by
  intro h
  obtain ⟨p, f, hf⟩ := fits_of_treeAt h
  have h₀ := hf (0 : Fin 2)
  have h₁ := hf (1 : Fin 2)
  have hp : p (0 : Fin 2) = p (1 : Fin 2) := by
    change pairTwoGroups.group (p (0 : Fin 2)) = pairTwoGroups.group (p (1 : Fin 2))
    exact h₀.trans h₁.symm
  exact (by decide : (0 : Fin 2) ≠ 1) (p.injective hp)

example :
    ¬ TreeAt levels0345 (early emptyOneGroup) (late emptyBuckets) .strict 1 := by
  intro h
  obtain ⟨-, f, -⟩ := fits_of_treeAt h
  exact Fin.elim0 (f (0 : Fin 1))

private theorem fin_eq_of_le_one {m : ℕ} (h : m ≤ 1) (a a' : Fin m) : a = a' :=
  @Subsingleton.elim _ (Fin.subsingleton_iff_le_one.mpr h) a a'

private theorem early_empty_width_le (k : Fin 5) : width (early emptyBuckets) k ≤ 1 := by
  revert k
  decide

private theorem late_empty_width_le (k : Fin 5) : width (late emptyBuckets) k ≤ 1 := by
  revert k
  decide

private theorem early_empty_eq_last {k : Fin 5} (h : 0 < width (early emptyBuckets) k) :
    k = 4 := by
  revert k
  decide

private theorem late_empty_eq_last {k : Fin 5} (h : 0 < width (late emptyBuckets) k) :
    k = 4 := by
  revert k
  decide

private theorem stage_shift_eq_last {t : ℝ} (h : stage levels0345 .strict t = 4) :
    stage levels0345 .strict (t + ((1 : ℝ≥0) : ℝ)) = 4 := by
  have := stage_mono levels0345 .strict (show t ≤ t + ((1 : ℝ≥0) : ℝ) by simp)
  rw [h] at this
  exact le_antisymm (Fin.le_last _) this

private def emptyWitness :
    SetInterleaving 1 (tree levels0345 (early emptyBuckets) .strict)
      (tree levels0345 (late emptyBuckets) .strict) :=
  SetInterleaving.ofPointwise
    (fun _ x => ⟨0, by
      rw [stage_shift_eq_last (early_empty_eq_last (Fin.pos x))]
      exact Nat.one_pos⟩)
    (fun _ y => ⟨0, by
      rw [stage_shift_eq_last (late_empty_eq_last (Fin.pos y))]
      exact Nat.one_pos⟩)
    (fun _ _ => fin_eq_of_le_one (late_empty_width_le _) _ _)
    (fun _ _ => fin_eq_of_le_one (early_empty_width_le _) _ _)
    (fun _ _ => fin_eq_of_le_one (early_empty_width_le _) _ _)
    (fun _ _ => fin_eq_of_le_one (late_empty_width_le _) _ _)

example : Fits emptyBuckets emptyBuckets :=
  fits_of_treeAt ⟨emptyWitness⟩

end

end TDA.Reeb.Complexity.Examples
