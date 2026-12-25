import TDA.Reeb.Complexity.MergeBridge

open TDA.Reeb OpenInterval CategoryTheory
open scoped NNReal

namespace TDA.Reeb.Complexity.Examples

private def bridgeGrid : Grid 2 where
  q i := (i.val : ℚ)
  increasing _ _ hab := Nat.cast_lt.mpr hab

private def bridgeX : Merge 2 where
  size := ![0, 2, 1]
  step
    | ⟨0, _⟩ => Fin.elim0
    | ⟨1, _⟩ => fun _ => ⟨0, by simp⟩
  root := rfl

private def bridgeY : Merge 2 where
  size := ![0, 1, 1]
  step
    | ⟨0, _⟩ => Fin.elim0
    | ⟨1, _⟩ => fun _ => ⟨0, by simp⟩
  root := rfl

private theorem bridge_stage_val (t : ℝ) :
    (stage bridgeGrid .strict t).val =
      (if 0 < t then 1 else 0) + (if 1 < t then 1 else 0) + (if 2 < t then 1 else 0) := by
  rw [stage_strict_val, Finset.card_filter, Fin.sum_univ_three]
  simp [bridgeGrid]

private theorem bridge_stage_after_one {t : ℝ} (ht : 1 < t) :
    stage bridgeGrid .strict t = 2 ∨ stage bridgeGrid .strict t = 3 := by
  by_cases h2 : 2 < t
  · right
    apply Fin.ext
    rw [bridge_stage_val]
    have h0 : 0 < t := by linarith
    simp [h0, ht, h2]
  · left
    apply Fin.ext
    rw [bridge_stage_val]
    have h0 : 0 < t := by linarith
    simp [h0, ht, h2]

private theorem bridgeX_time_gt_one {t : ℝ} (x : (tree bridgeGrid bridgeX .strict).obj t) : 1 < t := by
  by_contra hnot
  have ht : t ≤ 1 := le_of_not_gt hnot
  have hv : (stage bridgeGrid .strict t).val ≤ 1 := by
    rw [bridge_stage_val]
    by_cases h0 : 0 < t
    · have h1 : ¬ 1 < t := by omega
      have h2 : ¬ 2 < t := by linarith
      simp [h0, h1, h2]
    · have h1 : ¬ 1 < t := by omega
      have h2 : ¬ 2 < t := by have ht0 : t ≤ 0 := le_of_not_gt h0; linarith
      simp [h0, h1, h2]
  have hs : stage bridgeGrid .strict t = 0 ∨ stage bridgeGrid .strict t = 1 := by
    have hv' : (stage bridgeGrid .strict t).val = 0 ∨ (stage bridgeGrid .strict t).val = 1 := by omega
    rcases hv' with h | h
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Fin.ext h)
  rcases hs with hs | hs
  · rw [tree_obj, hs, width_zero] at x
    exact Fin.elim0 x
  · have hw : width bridgeX (stage bridgeGrid .strict t) = 0 := by
      rw [hs]
      rfl
    rw [tree_obj, hw] at x
    exact Fin.elim0 x

private theorem bridgeY_time_gt_one {t : ℝ} (y : (tree bridgeGrid bridgeY .strict).obj t) : 1 < t := by
  by_contra hnot
  have ht : t ≤ 1 := le_of_not_gt hnot
  have hv : (stage bridgeGrid .strict t).val ≤ 1 := by
    rw [bridge_stage_val]
    by_cases h0 : 0 < t
    · have h1 : ¬ 1 < t := by omega
      have h2 : ¬ 2 < t := by linarith
      simp [h0, h1, h2]
    · have h1 : ¬ 1 < t := by omega
      have h2 : ¬ 2 < t := by have ht0 : t ≤ 0 := le_of_not_gt h0; linarith
      simp [h0, h1, h2]
  have hs : stage bridgeGrid .strict t = 0 ∨ stage bridgeGrid .strict t = 1 := by
    have hv' : (stage bridgeGrid .strict t).val = 0 ∨ (stage bridgeGrid .strict t).val = 1 := by omega
    rcases hv' with h | h
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Fin.ext h)
  rcases hs with hs | hs
  · rw [tree_obj, hs, width_zero] at y
    exact Fin.elim0 y
  · have hw : width bridgeY (stage bridgeGrid .strict t) = 0 := by
      rw [hs]
      rfl
    rw [tree_obj, hw] at y
    exact Fin.elim0 y

private theorem one_lt_add_half {t : ℝ} (ht : 1 < t) :
    1 < t + (1 / 2 : ℝ≥0) := by
  have hhalf : 0 < ((1 / 2 : ℝ≥0) : ℝ) := by norm_num
  exact lt_of_lt_of_le ht (by linarith)

private noncomputable def bridgeZeroX (t : ℝ) (ht : 1 < t) :
    (tree bridgeGrid bridgeX .strict).obj t := by
  by_cases h2 : stage bridgeGrid .strict t = 2
  · exact Fin.cast (congrArg (width bridgeX) h2).symm ⟨0, by decide⟩
  · have h3 : stage bridgeGrid .strict t = 3 := by
      rcases bridge_stage_after_one ht with h | h
      · exact (h2 h).elim
      · exact h
    exact Fin.cast (congrArg (width bridgeX) h3).symm ⟨0, by decide⟩

private noncomputable def bridgeZeroY (t : ℝ) (ht : 1 < t) :
    (tree bridgeGrid bridgeY .strict).obj t := by
  by_cases h2 : stage bridgeGrid .strict t = 2
  · exact Fin.cast (congrArg (width bridgeY) h2).symm ⟨0, by decide⟩
  · have h3 : stage bridgeGrid .strict t = 3 := by
      rcases bridge_stage_after_one ht with h | h
      · exact (h2 h).elim
      · exact h
    exact Fin.cast (congrArg (width bridgeY) h3).symm ⟨0, by decide⟩

private noncomputable def bridgeForward (t : ℝ) :
    (tree bridgeGrid bridgeX .strict).obj t →
      (tree bridgeGrid bridgeY .strict).obj (t + (1 / 2 : ℝ≥0)) :=
  fun x => bridgeZeroY (t + (1 / 2 : ℝ≥0)) (one_lt_add_half (bridgeX_time_gt_one x))

private noncomputable def bridgeBackward (t : ℝ) :
    (tree bridgeGrid bridgeY .strict).obj t →
      (tree bridgeGrid bridgeX .strict).obj (t + (1 / 2 : ℝ≥0)) :=
  fun y => bridgeZeroX (t + (1 / 2 : ℝ≥0)) (one_lt_add_half (bridgeY_time_gt_one y))

private theorem bridgeZeroX_map {s t : ℝ} (h : s ≤ t) (hs : 1 < s) :
    (tree bridgeGrid bridgeX .strict).map
      (homOfLE (add_le_add_left h (1 / 2 : ℝ≥0)))
      (bridgeZeroX (s + (1 / 2 : ℝ≥0)) (one_lt_add_half hs)) =
    bridgeZeroX (t + (1 / 2 : ℝ≥0)) (one_lt_add_half (lt_of_lt_of_le hs h)) := by
  let u := s + (1 / 2 : ℝ≥0)
  let v := t + (1 / 2 : ℝ≥0)
  have hhalf : 0 < ((1 / 2 : ℝ≥0) : ℝ) := by norm_num
  have hu : 1 < u := one_lt_add_half hs
  have hv : 1 < v := one_lt_add_half (lt_of_lt_of_le hs h)
  rcases bridge_stage_after_one hu with hu2 | hu3
  · rcases bridge_stage_after_one hv with hv2 | hv3
    · rw [tree_map]
      let hx : Fin (width bridgeX (stage bridgeGrid .strict u)) := bridgeZeroX u hu
      let hy : Fin (width bridgeX (stage bridgeGrid .strict v)) := bridgeZeroX v hv
      change advance bridgeX (stage_mono bridgeGrid .strict
        (add_le_add_left h (1 / 2 : ℝ≥0))) hx = hy
      have heq : stage bridgeGrid .strict u = stage bridgeGrid .strict v := hu2.trans hv2.symm
      have hproof : stage_mono bridgeGrid .strict (add_le_add_left h (1 / 2 : ℝ≥0)) = heq.le :=
        Subsingleton.elim _ _
      rw [hproof, advance_of_eq bridgeX heq]
      apply Fin.ext
      simp_all [hx, hy, bridgeZeroX, u, v, Fin.cast]
    · rw [tree_map]
      change advance bridgeX (stage_mono bridgeGrid .strict
        (add_le_add_left h (1 / 2 : ℝ≥0))) (bridgeZeroX u hu) = bridgeZeroX v hv
      have hwidth : width bridgeX (stage bridgeGrid .strict v) = 1 := by rw [hv3]; rfl
      have hsub : Subsingleton (Fin (width bridgeX (stage bridgeGrid .strict v))) := by
        rw [hwidth]
        infer_instance
      exact hsub.elim _ _
  · rcases bridge_stage_after_one hv with hv2 | hv3
    · have hm := (stage_mono bridgeGrid .strict) (add_le_add_left h (1 / 2 : ℝ≥0))
      rw [hu3, hv2] at hm
      exact False.elim ((by decide : ¬ ((3 : Fin 4) ≤ 2)) hm)
    · rw [tree_map]
      change advance bridgeX (stage_mono bridgeGrid .strict
        (add_le_add_left h (1 / 2 : ℝ≥0))) (bridgeZeroX u hu) = bridgeZeroX v hv
      have hwidth : width bridgeX (stage bridgeGrid .strict v) = 1 := by rw [hv3]; rfl
      have hsub : Subsingleton (Fin (width bridgeX (stage bridgeGrid .strict v))) := by
        rw [hwidth]
        infer_instance
      exact hsub.elim _ _

private def rootGrid : Grid 0 where
  q _ := 0
  increasing i j hij := by omega

private def rootMerge : Merge 0 where
  size _ := 1
  step e := Fin.elim0 e
  root := rfl

private theorem root_treeAt_zero : TreeAt rootGrid rootMerge rootMerge .strict 0 := by
  change Nonempty (SetInterleaving 0 (tree rootGrid rootMerge .strict) (tree rootGrid rootMerge .strict))
  exact ⟨TDA.Stability.Flow.Interleaving.ofIso (T := setFlow) (Iso.refl _)⟩

private theorem root_rebAt_zero : ReebAt rootGrid rootMerge.layers rootMerge.layers 0 :=
  (treeAt_iff rootGrid rootMerge rootMerge .strict 0).1 root_treeAt_zero

private theorem root_treeAt_zero_of_rebAt
    (h : ReebAt rootGrid rootMerge.layers rootMerge.layers 0) :
    TreeAt rootGrid rootMerge rootMerge .strict 0 :=
  (treeAt_iff rootGrid rootMerge rootMerge .strict 0).2 h

private theorem bridge_stage_one : stage bridgeGrid .strict 1 = 1 := by
  apply Fin.ext
  rw [bridge_stage_val]
  norm_num

private theorem bridge_stage_two : stage bridgeGrid .strict 2 = 2 := by
  apply Fin.ext
  rw [bridge_stage_val]
  norm_num

private theorem bridge_stage_three {t : ℝ} (ht : 2 < t) :
    stage bridgeGrid .strict t = 3 := by
  apply Fin.ext
  rw [bridge_stage_val]
  have h0 : 0 < t := by linarith
  have h1 : 1 < t := by linarith
  simp [h0, h1, ht]

private theorem bridgeY_width_le_one (i : Fin 4) : width bridgeY i ≤ 1 := by
  fin_cases i <;> decide

private theorem fin_subsingleton_of_le_one {m : ℕ} (h : m ≤ 1) : Subsingleton (Fin m) := by
  refine ⟨fun a b => Fin.ext ?_⟩
  have ha := a.isLt
  have hb := b.isLt
  omega

private theorem bridgeX_subsingleton_after_two {t : ℝ} (ht : 2 < t) :
    Subsingleton ((tree bridgeGrid bridgeX .strict).obj t) := by
  rw [tree_obj, bridge_stage_three ht]
  have hw : width bridgeX (3 : Fin 4) = 1 := by decide
  rw [hw]
  infer_instance

private theorem bridgeY_subsingleton_after_two {t : ℝ} (ht : 2 < t) :
    Subsingleton ((tree bridgeGrid bridgeY .strict).obj t) := by
  rw [tree_obj, bridge_stage_three ht]
  have hw : width bridgeY (3 : Fin 4) = 1 := by decide
  rw [hw]
  infer_instance

private theorem bridge_roots_after_cap :
    Nonempty ((tree bridgeGrid bridgeX .strict).obj 3) ∧
      Nonempty ((tree bridgeGrid bridgeY .strict).obj 3) := by
  have hstage := bridge_stage_three (by norm_num : (2 : ℝ) < 3)
  constructor
  · rw [tree_obj, hstage]
    change Nonempty (Fin 1)
    exact ⟨0⟩
  · rw [tree_obj, hstage]
    change Nonempty (Fin 1)
    exact ⟨0⟩

private noncomputable def bridgePairHalf :
    SetInterleaving (1 / 2 : ℝ≥0) (tree bridgeGrid bridgeX .strict)
      (tree bridgeGrid bridgeY .strict) :=
  SetInterleaving.ofPointwise bridgeForward bridgeBackward
    (fun {s t} h x => by
      have hw := bridgeY_width_le_one (stage bridgeGrid .strict
        (t + (1 / 2 : ℝ≥0)))
      exact (fin_subsingleton_of_le_one hw).elim _ _)
    (fun h y => (bridgeZeroX_map h (bridgeY_time_gt_one y)).symm)
    (fun t x => by
      have hfirst := bridgeX_time_gt_one x
      have hhalf : ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 := by norm_num
      have hlarge : 2 < t + (1 / 2 : ℝ≥0) + (1 / 2 : ℝ≥0) := by
        rw [hhalf]
        nlinarith [hfirst]
      exact (bridgeX_subsingleton_after_two hlarge).elim _ _)
    (fun t y => by
      have hfirst := bridgeY_time_gt_one y
      have hhalf : ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 := by norm_num
      have hlarge : 2 < t + (1 / 2 : ℝ≥0) + (1 / 2 : ℝ≥0) := by
        rw [hhalf]
        nlinarith [hfirst]
      exact (bridgeY_subsingleton_after_two hlarge).elim _ _)

private theorem bridgePair_treeAt_half :
    TreeAt bridgeGrid bridgeX bridgeY .strict (1 / 2 : ℝ≥0) := ⟨bridgePairHalf⟩

private theorem bridgePair_rebAt_half :
    ReebAt bridgeGrid bridgeX.layers bridgeY.layers (1 / 2 : ℝ≥0) :=
  (treeAt_strict_iff bridgeGrid bridgeX bridgeY (1 / 2 : ℝ≥0)).1 bridgePair_treeAt_half

private theorem bridgePair_treeAt_half_of_rebAt
    (h : ReebAt bridgeGrid bridgeX.layers bridgeY.layers (1 / 2 : ℝ≥0)) :
    TreeAt bridgeGrid bridgeX bridgeY .strict (1 / 2 : ℝ≥0) :=
  (treeAt_strict_iff bridgeGrid bridgeX bridgeY (1 / 2 : ℝ≥0)).2 h

private theorem bridgePair_closed_treeAt_half :
    TreeAt bridgeGrid bridgeX bridgeY .closed (1 / 2 : ℝ≥0) :=
  (treeAt_iff bridgeGrid bridgeX bridgeY .closed (1 / 2 : ℝ≥0)).2 bridgePair_rebAt_half

private theorem bridgePair_rebAt_half_of_closed_treeAt
    (h : TreeAt bridgeGrid bridgeX bridgeY .closed (1 / 2 : ℝ≥0)) :
    ReebAt bridgeGrid bridgeX.layers bridgeY.layers (1 / 2 : ℝ≥0) :=
  (treeAt_iff bridgeGrid bridgeX bridgeY .closed (1 / 2 : ℝ≥0)).1 h

private theorem bridgePair_geometric_half :
    Nonempty (RGraph.GeometricInterleaving (1 / 2 : ℝ≥0)
      ((RGraph.toRGraph bridgeGrid.real).obj bridgeX.layers.data)
      ((RGraph.toRGraph bridgeGrid.real).obj bridgeY.layers.data)) :=
  (treeAt_geometric_iff bridgeGrid bridgeX bridgeY .strict (1 / 2 : ℝ≥0)).1
    bridgePair_treeAt_half

private theorem bridgePair_treeAt_half_of_geometric
    (h : Nonempty (RGraph.GeometricInterleaving (1 / 2 : ℝ≥0)
      ((RGraph.toRGraph bridgeGrid.real).obj bridgeX.layers.data)
      ((RGraph.toRGraph bridgeGrid.real).obj bridgeY.layers.data))) :
    TreeAt bridgeGrid bridgeX bridgeY .strict (1 / 2 : ℝ≥0) :=
  (treeAt_geometric_iff bridgeGrid bridgeX bridgeY .strict (1 / 2 : ℝ≥0)).2 h

private theorem bridge_stage_sevenFourths :
    stage bridgeGrid .strict (7 / 4) = 2 := by
  apply Fin.ext
  rw [bridge_stage_val]
  norm_num

private theorem bridgePair_not_treeAt_zero :
    ¬ TreeAt bridgeGrid bridgeX bridgeY .strict 0 := by
  classical
  rintro ⟨i⟩
  let e := i.toIso
  have hb : Function.Bijective (e.hom.app (7 / 4)) :=
    (isIso_iff_bijective _).1 (by infer_instance)
  have hcard := Nat.card_eq_of_bijective (e.hom.app (7 / 4)) hb
  have hX : width bridgeX (stage bridgeGrid .strict (7 / 4)) = 2 := by
    rw [bridge_stage_sevenFourths]
    decide
  have hY : width bridgeY (stage bridgeGrid .strict (7 / 4)) = 1 := by
    rw [bridge_stage_sevenFourths]
    decide
  norm_num [tree_obj, hX, hY] at hcard

private theorem bridgePair_not_rebAt_zero :
    ¬ ReebAt bridgeGrid bridgeX.layers bridgeY.layers 0 := by
  intro h
  exact bridgePair_not_treeAt_zero ((treeAt_strict_iff bridgeGrid bridgeX bridgeY 0).2 h)

private theorem bridge_ioo_upper {a b : ℝ} (hab : a < b) :
    (ioo a b).upper = (b : EReal) := by
  rw [OpenInterval.upper, coe_ioo, EReal.image_coe_Ioo]
  exact csSup_Ioo (EReal.coe_lt_coe_iff.2 hab)

private noncomputable def bridgeIntervalEquiv (X : Merge 2) {a b : ℝ} (hab : a < b)
    (hI : Live bridgeGrid (ioo a b)) :
    (X.layers.data.toCosheaf bridgeGrid.real).obj (ioo a b) ≃
      Fin (width X (stage bridgeGrid .strict b)) :=
  (Equiv.ofBijective _ (live_ray_bijective bridgeGrid X hI (bridge_ioo_upper hab)
      (le_iio_of_upper_eq (bridge_ioo_upper hab)))).trans (ray bridgeGrid X b)

private theorem bridgeInterval_natCard (X : Merge 2) {a b : ℝ} (hab : a < b)
    (hI : Live bridgeGrid (ioo a b)) :
    Nat.card ((X.layers.data.toCosheaf bridgeGrid.real).obj (ioo a b)) =
      width X (stage bridgeGrid .strict b) := by
  rw [Nat.card_congr (bridgeIntervalEquiv X hab hI)]
  simp

private theorem bridge_early_live : Live bridgeGrid (ioo 0 1) := by
  refine ⟨1 / 2, by norm_num [mem_ioo], ?_, ?_⟩ <;> norm_num [bridgeGrid, Grid.real]

private theorem bridge_before_cap_live : Live bridgeGrid (ioo (7 / 4) 2) := by
  refine ⟨15 / 8, by norm_num [mem_ioo], ?_, ?_⟩ <;> norm_num [bridgeGrid, Grid.real]

private theorem bridge_after_cap_live : Live bridgeGrid (ioo (5 / 4) (5 / 2)) := by
  refine ⟨7 / 4, by norm_num [mem_ioo], ?_, ?_⟩ <;> norm_num [bridgeGrid, Grid.real]

private theorem bridge_above_cap_not_live : ¬ Live bridgeGrid (ioo (9 / 4) (5 / 2)) := by
  rintro ⟨x, hx, -, hxcap⟩
  have hlow : (9 / 4 : ℝ) < x := (mem_ioo.mp hx).1
  have hcap : x ≤ 2 := by simpa [bridgeGrid, Grid.real] using hxcap
  linarith

private theorem bridge_thicken_before_cap :
    thicken (1 / 2 : ℝ≥0) (ioo (7 / 4) 2) = ioo (5 / 4) (5 / 2) := by
  rw [thicken_ioo (by norm_num)]
  norm_num

private theorem bridge_thicken_above_cap :
    thicken (1 / 2 : ℝ≥0) (ioo (9 / 4) (5 / 2)) = ioo (7 / 4) 3 := by
  rw [thicken_ioo (by norm_num)]
  norm_num

private theorem bridge_early_counts :
    Nat.card ((bridgeX.layers.data.toCosheaf bridgeGrid.real).obj (ioo 0 1)) = 0 ∧
      Nat.card ((bridgeY.layers.data.toCosheaf bridgeGrid.real).obj (ioo 0 1)) = 0 := by
  constructor
  · rw [bridgeInterval_natCard bridgeX (by norm_num) bridge_early_live]
    rw [bridge_stage_one]
    rfl
  · rw [bridgeInterval_natCard bridgeY (by norm_num) bridge_early_live]
    rw [bridge_stage_one]
    rfl

private theorem bridge_before_cap_counts :
    Nat.card ((bridgeX.layers.data.toCosheaf bridgeGrid.real).obj (ioo (7 / 4) 2)) = 2 ∧
      Nat.card ((bridgeY.layers.data.toCosheaf bridgeGrid.real).obj (ioo (7 / 4) 2)) = 1 := by
  constructor
  · rw [bridgeInterval_natCard bridgeX (by norm_num) bridge_before_cap_live, bridge_stage_two]
    rfl
  · rw [bridgeInterval_natCard bridgeY (by norm_num) bridge_before_cap_live, bridge_stage_two]
    rfl

private theorem bridge_after_cap_counts :
    Nat.card ((bridgeX.layers.data.toCosheaf bridgeGrid.real).obj (ioo (5 / 4) (5 / 2))) = 1 ∧
      Nat.card ((bridgeY.layers.data.toCosheaf bridgeGrid.real).obj (ioo (5 / 4) (5 / 2))) = 1 := by
  constructor
  · rw [bridgeInterval_natCard bridgeX (by norm_num) bridge_after_cap_live]
    rw [bridge_stage_three (by norm_num)]
    rfl
  · rw [bridgeInterval_natCard bridgeY (by norm_num) bridge_after_cap_live]
    rw [bridge_stage_three (by norm_num)]
    rfl

private theorem bridge_above_cap_counts :
    Nat.card ((bridgeX.layers.data.toCosheaf bridgeGrid.real).obj (ioo (9 / 4) (5 / 2))) = 0 ∧
      Nat.card ((bridgeY.layers.data.toCosheaf bridgeGrid.real).obj (ioo (9 / 4) (5 / 2))) = 0 := by
  constructor
  · exact @Nat.card_of_isEmpty _
      (dead_empty bridgeGrid bridgeX bridge_above_cap_not_live)
  · exact @Nat.card_of_isEmpty _
      (dead_empty bridgeGrid bridgeY bridge_above_cap_not_live)

private theorem bridge_above_cap_thickened_counts :
    Nat.card ((bridgeX.layers.data.toCosheaf bridgeGrid.real).obj (ioo (7 / 4) 3)) = 1 ∧
      Nat.card ((bridgeY.layers.data.toCosheaf bridgeGrid.real).obj (ioo (7 / 4) 3)) = 1 := by
  have hlive : Live bridgeGrid (ioo (7 / 4) 3) := by
    refine ⟨2, by norm_num [mem_ioo], ?_, ?_⟩ <;> norm_num [bridgeGrid, Grid.real]
  constructor
  · rw [bridgeInterval_natCard bridgeX (by norm_num) hlive]
    rw [bridge_stage_three (by norm_num)]
    rfl
  · rw [bridgeInterval_natCard bridgeY (by norm_num) hlive]
    rw [bridge_stage_three (by norm_num)]
    rfl

end TDA.Reeb.Complexity.Examples
