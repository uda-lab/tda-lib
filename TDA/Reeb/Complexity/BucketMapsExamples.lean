import TDA.Reeb.Complexity.BucketMaps

open scoped NNReal

namespace TDA.Reeb.Complexity.Examples

private def labels112 : Fin 4 → Fin 3 := ![0, 1, 2, 2]

private def labels22 : Fin 4 → Fin 2 := ![0, 1, 0, 1]

private abbrev blocks112 : Buckets := ⟨4, 3, labels112⟩

private abbrev blocks22 : Buckets := ⟨4, 2, labels22⟩

private abbrev blocks31 : Buckets := ⟨4, 2, ![0, 0, 0, 1]⟩

private theorem filled112 : Filled blocks112 :=
  ⟨by decide, by unfold Function.Surjective; decide⟩

private theorem filled22 : Filled blocks22 :=
  ⟨by decide, by unfold Function.Surjective; decide⟩

private theorem filled31 : Filled blocks31 :=
  ⟨by decide, by unfold Function.Surjective; decide⟩

private def swapMiddle : Fin 4 ≃ Fin 4 := Equiv.swap 1 2

private def groups001 : Fin 3 → Fin 2 := ![0, 0, 1]

private theorem swapMiddle_commutes (i : Fin 4) :
    blocks22.group (swapMiddle i) = groups001 (blocks112.group i) := by
  change labels22 (swapMiddle i) = groups001 (labels112 i)
  fin_cases i <;> decide

private noncomputable def witness :
    SetInterleaving 1 (tree levels0345 (early blocks112) .strict)
      (tree levels0345 (late blocks22) .strict) :=
  ofFits filled112 filled22 swapMiddle groups001 swapMiddle_commutes

example : TreeAt levels0345 (early blocks112) (late blocks22) .strict 1 :=
  (bucket_iff filled112 filled22).mpr ⟨swapMiddle, groups001, swapMiddle_commutes⟩

example : ¬ Function.Injective groups001 := by
  intro h
  exact (by decide : (0 : Fin 3) ≠ 1) (h (by decide : groups001 0 = groups001 1))

example : ¬ ∃ h : Fin 3 → Fin 2, ∀ i : Fin 4,
    blocks22.group i = h (blocks112.group i) := by
  rintro ⟨h, hc⟩
  exact (by decide : labels22 2 ≠ labels22 3) ((hc 2).trans (hc 3).symm)

example : ¬ TreeAt levels0345 (early blocks31) (late blocks22) .strict 1 := by
  rw [bucket_iff filled31 filled22]
  rintro ⟨p, h, hc⟩
  have twoPerGroup (a b c : Fin 4) : a ≠ b → b ≠ c → a ≠ c →
      labels22 a = labels22 b → labels22 b = labels22 c → False := by
    fin_cases a <;> fin_cases b <;> fin_cases c <;> decide
  exact twoPerGroup (p 0) (p 1) (p 2) (p.injective.ne (by decide)) (p.injective.ne (by decide))
    (p.injective.ne (by decide)) ((hc 0).trans (hc 1).symm) ((hc 1).trans (hc 2).symm)

example : ¬ Filled (⟨0, 0, Fin.elim0⟩ : Buckets) :=
  fun h => (by decide : ¬ 0 < (0 : ℕ)) h.1

example : ¬ Filled (⟨1, 2, fun _ => 0⟩ : Buckets) := by
  intro h
  obtain ⟨i, hi⟩ := h.2 (1 : Fin 2)
  exact (by decide : (0 : Fin 2) ≠ 1) hi

example :
    IsEmpty ((tree levels0345 (early blocks112) .strict).obj 0) ∧
      IsEmpty ((tree levels0345 (late blocks22) .strict).obj 0) :=
  ⟨⟨fun x => Fin.elim0 (emptyEquiv (early blocks112) le_rfl x)⟩,
    ⟨fun y => Fin.elim0 (emptyEquiv (late blocks22) le_rfl y)⟩⟩

example (i : Fin 4) :
    lateGroups blocks22 (by rw [NNReal.coe_one]; norm_num) (by rw [NNReal.coe_one]; norm_num)
        (witness.toFun (7 / 2) (earlyEval blocks112 (by norm_num) i)) =
      groups001 (blocks112.group i) := by
  rw [witness, ofFits_toFun,
    lateEval_groups (u := (7 / 2 : ℝ) + ((1 : ℝ≥0) : ℝ)) _
      (by rw [NNReal.coe_one]; norm_num) (by rw [NNReal.coe_one]; norm_num),
    Equiv.apply_symm_apply, swapMiddle_commutes]

-- The two composites from time 3 are the group assignments.
example (i : Fin 4) :
    earlyGroups blocks112 (by rw [NNReal.coe_one]; norm_num) (by rw [NNReal.coe_one]; norm_num)
        (witness.invFun (3 + ((1 : ℝ≥0) : ℝ))
          (witness.toFun 3 ((earlyAtoms blocks112 (by norm_num) le_rfl).symm i))) =
      blocks112.group i ∧
    lateGroups blocks22 (by rw [NNReal.coe_one]; norm_num) (by rw [NNReal.coe_one]; norm_num)
        (witness.toFun (3 + ((1 : ℝ≥0) : ℝ))
          (witness.invFun 3 ((lateAtoms blocks22 (by norm_num) (by norm_num)).symm i))) =
      blocks22.group i := by
  constructor
  · rw [SetInterleaving.invFun_toFun, earlyGroups_map_earlyAtoms blocks112 _ (by norm_num) le_rfl,
      Equiv.apply_symm_apply]
  · rw [SetInterleaving.toFun_invFun, lateGroups_map_lateAtoms blocks22 _ (by norm_num)
      (by norm_num), Equiv.apply_symm_apply]

-- The double shifts from time 4 have the single top label.
example (x : (tree levels0345 (early blocks112) .strict).obj 4)
    (y : (tree levels0345 (late blocks22) .strict).obj 4) :
    rootEquiv (early blocks112) (by rw [NNReal.coe_one]; norm_num)
        (witness.invFun (4 + ((1 : ℝ≥0) : ℝ)) (witness.toFun 4 x)) = 0 ∧
      rootEquiv (late blocks22) (by rw [NNReal.coe_one]; norm_num)
        (witness.toFun (4 + ((1 : ℝ≥0) : ℝ)) (witness.invFun 4 y)) = 0 := by
  constructor
  · rw [SetInterleaving.invFun_toFun, root_map]
  · rw [SetInterleaving.toFun_invFun, root_map]

-- Each single shift from the group stage at time 5 also has the top label.
example (g : Fin blocks112.groups) (k : Fin blocks22.groups) :
    rootEquiv (late blocks22) (by rw [NNReal.coe_one]; norm_num)
        (witness.toFun 5 ((earlyGroups blocks112 (by norm_num) le_rfl).symm g)) = 0 ∧
      rootEquiv (early blocks112) (by rw [NNReal.coe_one]; norm_num)
        (witness.invFun 5 ((lateGroups blocks22 (by norm_num) le_rfl).symm k)) = 0 := by
  obtain ⟨i, rfl⟩ := filled112.2 g
  obtain ⟨j, rfl⟩ := filled22.2 k
  constructor
  · rw [← earlyEval_groups (A := blocks112) (u := 5) (by norm_num) (by norm_num) le_rfl,
      witness, ofFits_toFun,
      lateEval_root (u := (5 : ℝ) + ((1 : ℝ≥0) : ℝ)) _ (by rw [NNReal.coe_one]; norm_num),
      Equiv.apply_symm_apply]
  · rw [← lateEval_groups (B := blocks22) (u := 5) (by norm_num) (by norm_num) le_rfl,
      witness, ofFits_invFun,
      earlyEval_root (u := (5 : ℝ) + ((1 : ℝ≥0) : ℝ)) _ (by rw [NNReal.coe_one]; norm_num),
      Equiv.apply_symm_apply]

end TDA.Reeb.Complexity.Examples
