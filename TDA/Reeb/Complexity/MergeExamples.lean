import TDA.Reeb.Complexity.Merge

open CategoryTheory
open scoped NNReal

namespace TDA.Reeb.Complexity.Examples

noncomputable section

variable {n : ℕ}

/-- The rational grid with the heights `0, 1, …, n`. -/
def heightGrid (n : ℕ) : Grid n where
  q i := (i.val : ℚ)
  increasing a b h := by
    show (a.val : ℚ) < (b.val : ℚ)
    exact Nat.cast_lt.mpr h

/-- The heights of `heightGrid n` as reals. -/
theorem heightGrid_q (n : ℕ) (i : Fin (n + 1)) : ((heightGrid n).q i : ℝ) = i.val := by
  simp [heightGrid]

/-- The stage counts of the one-level grid at height `0`. -/
theorem heightGrid0_stage_val (b : Cut) (t : ℝ) :
    (stage (heightGrid 0) b t).val = if b.Below 0 t then 1 else 0 := by
  rw [stage_val, Finset.card_filter, Fin.sum_univ_one, heightGrid_q]
  simp

/-- The stage counts of the two-level grid at heights `0, 1`. -/
theorem heightGrid1_stage_val (b : Cut) (t : ℝ) :
    (stage (heightGrid 1) b t).val =
      (if b.Below 0 t then 1 else 0) + (if b.Below 1 t then 1 else 0) := by
  rw [stage_val, Finset.card_filter, Fin.sum_univ_two, heightGrid_q, heightGrid_q]
  simp

/-! ### A single point -/

/-- The one-level merge tree with one label. -/
def pointMerge : Merge 0 where
  size _ := 1
  step e := Fin.elim0 e
  root := rfl

/-- At the height `0` of a single point, no label is present for the strict cut and the one
label is present for the closed cut. -/
theorem point_width_at_zero :
    width pointMerge (stage (heightGrid 0) .strict 0) = 0 ∧
      width pointMerge (stage (heightGrid 0) .closed 0) = 1 := by
  have hs : stage (heightGrid 0) .strict 0 = 0 := Fin.ext (by simp [heightGrid0_stage_val])
  have hc : stage (heightGrid 0) .closed 0 = 1 := Fin.ext (by simp [heightGrid0_stage_val])
  rw [hs, hc]
  exact ⟨rfl, rfl⟩

/-! ### An empty first level and a branch born later -/

/-- The two-level merge tree with no label at height `0` and one label at height `1`. -/
def bornLateMerge : Merge 1 where
  size i := i.val
  step e x := ⟨x.val, by
    have h : x.val < e.val := x.isLt
    show x.val < e.val + 1
    omega⟩
  root := rfl

/-- Between the two heights both cuts give the empty fibre. -/
theorem bornLate_empty_at_half (b : Cut) :
    IsEmpty ((tree (heightGrid 1) bornLateMerge b).obj (1 / 2)) := by
  have h : stage (heightGrid 1) b (1 / 2) = 1 := by
    apply Fin.ext
    rw [heightGrid1_stage_val]
    cases b <;> norm_num
  rw [tree_obj, h]
  exact Fin.isEmpty'

/-- At the birth height `1` the new branch is absent for the strict cut and present for the
closed cut. -/
theorem bornLate_width_at_one :
    width bornLateMerge (stage (heightGrid 1) .strict 1) = 0 ∧
      width bornLateMerge (stage (heightGrid 1) .closed 1) = 1 := by
  have hs : stage (heightGrid 1) .strict 1 = 1 := Fin.ext (by rw [heightGrid1_stage_val]; norm_num)
  have hc : stage (heightGrid 1) .closed 1 = 2 := Fin.ext (by rw [heightGrid1_stage_val]; norm_num)
  rw [hs, hc]
  exact ⟨rfl, rfl⟩

/-! ### Two branches merging at an exact endpoint -/

/-- The two-level merge tree with two labels at height `0` that both map to the one label at
height `1`. -/
def pairMerge : Merge 1 where
  size i := 2 - i.val
  step e _ := ⟨0, by
    have := e.isLt
    show 0 < 2 - (e.val + 1)
    omega⟩
  root := rfl

/-- At the merge height `1` both branches are present for the strict cut, and only the merged
label is present for the closed cut. -/
theorem pair_width_at_one :
    width pairMerge (stage (heightGrid 1) .strict 1) = 2 ∧
      width pairMerge (stage (heightGrid 1) .closed 1) = 1 := by
  have hs : stage (heightGrid 1) .strict 1 = 1 := Fin.ext (by rw [heightGrid1_stage_val]; norm_num)
  have hc : stage (heightGrid 1) .closed 1 = 2 := Fin.ext (by rw [heightGrid1_stage_val]; norm_num)
  rw [hs, hc]
  exact ⟨rfl, rfl⟩

/-- For both cuts, the fibre at `1 / 2` has two labels and the map to `3 / 2` sends both of
them to the label `0`. -/
theorem pair_map_half_threeHalves (b : Cut) :
    width pairMerge (stage (heightGrid 1) b (1 / 2)) = 2 ∧
      ∀ x : (tree (heightGrid 1) pairMerge b).obj (1 / 2),
        ((tree (heightGrid 1) pairMerge b).map (homOfLE (by norm_num : (1 / 2 : ℝ) ≤ 3 / 2))
          x).val = 0 := by
  have h₀ : stage (heightGrid 1) b (1 / 2) = 1 := by
    apply Fin.ext
    rw [heightGrid1_stage_val]
    cases b <;> norm_num
  have h₁ : stage (heightGrid 1) b (3 / 2) = 2 := by
    apply Fin.ext
    rw [heightGrid1_stage_val]
    cases b <;> norm_num
  refine ⟨by rw [h₀]; rfl, fun x => ?_⟩
  have hlt := Fin.isLt ((tree (heightGrid 1) pairMerge b).map
    (homOfLE (by norm_num : (1 / 2 : ℝ) ≤ 3 / 2)) x)
  have hw : width pairMerge (stage (heightGrid 1) b (3 / 2)) = 1 := by rw [h₁]; rfl
  omega

/-! ### A composite of two hops -/

/-- The four-level merge tree with sizes `1, 2, 2, 1`: the label at height `0` goes to label `1`,
the two labels at height `1` are exchanged, and both go to the top label. -/
def swapMerge : Merge 3 where
  size := ![1, 2, 2, 1]
  step
    | ⟨0, _⟩ => fun _ => ⟨1, by show 1 < 2; omega⟩
    | ⟨1, _⟩ => fun x => ⟨1 - x.val, by have := x.isLt; show 1 - x.val < 2; omega⟩
    | ⟨2, _⟩ => fun _ => ⟨0, by show 0 < 1; omega⟩
    | ⟨_ + 3, h⟩ => absurd h (by omega)
  root := rfl

private theorem heightGrid3_stage_val (b : Cut) (t : ℝ) :
    (stage (heightGrid 3) b t).val =
      (if b.Below 0 t then 1 else 0) + (if b.Below 1 t then 1 else 0) +
        (if b.Below 2 t then 1 else 0) + (if b.Below 3 t then 1 else 0) := by
  rw [stage_val, Finset.card_filter, Fin.sum_univ_four, heightGrid_q, heightGrid_q, heightGrid_q,
    heightGrid_q]
  simp

/-- For both cuts, the map of `swapMerge` from `1 / 2` to `5 / 2` passes two hops into a fibre with
two labels and sends the label at `1 / 2` to the label `0`. -/
theorem swap_map_half_fiveHalves (b : Cut) (x : (tree (heightGrid 3) swapMerge b).obj (1 / 2)) :
    width swapMerge (stage (heightGrid 3) b (5 / 2)) = 2 ∧
      Fin.val ((tree (heightGrid 3) swapMerge b).map
        (homOfLE (by norm_num : (1 / 2 : ℝ) ≤ 5 / 2)) x) = 0 := by
  have h₀ : stage (heightGrid 3) b (1 / 2) = 1 := by
    apply Fin.ext
    rw [heightGrid3_stage_val]
    cases b <;> norm_num
  have h₁ : stage (heightGrid 3) b (5 / 2) = 3 := by
    apply Fin.ext
    rw [heightGrid3_stage_val]
    cases b <;> norm_num
  refine ⟨by rw [h₁]; rfl, ?_⟩
  have e := congrArg Fin.val (tree_map_cast (heightGrid 3) swapMerge b
    (by norm_num : (1 / 2 : ℝ) ≤ 5 / 2) h₀ h₁ (by decide) x)
  refine (show Fin.val ((tree (heightGrid 3) swapMerge b).map
    (homOfLE (by norm_num : (1 / 2 : ℝ) ≤ 5 / 2)) x) = _ from e).trans ?_
  generalize Fin.cast (congrArg (width swapMerge) h₀) x = y
  obtain ⟨k, hk⟩ := y
  obtain rfl : k = 0 := by
    have : k < 1 := hk
    omega
  rfl

/-! ### The flow laws on tree witnesses -/

private theorem map_homOfLE_eq_cast (F : ℝ ⥤ Type) {s t : ℝ} (h : s = t) (hle : s ≤ t)
    (x : F.obj s) : F.map (homOfLE hle) x = cast (congrArg F.obj h) x := by
  subst h
  simp

/-- At radius zero, the forward components of the interleaving of the identity isomorphism of
`F` are the transport of fibres along `t = t + ↑(0 : ℝ≥0)`. -/
theorem ofIso_refl_toFun (F : ℝ ⥤ Type) (t : ℝ) (x : F.obj t) :
    SetInterleaving.toFun (TDA.Stability.Flow.Interleaving.ofIso (T := setFlow) (Iso.refl F)) t
        x = cast (congrArg F.obj (by simp : t = t + ((0 : ℝ≥0) : ℝ))) x := by
  change ((setFlow.unit 0).app F).app t x = _
  rw [TDA.Stability.Flow.ofTranslation_unit_app_app]
  exact map_homOfLE_eq_cast F (by simp) _ x

/-- At radius zero, the backward components of the interleaving of the identity isomorphism of
`F` are the transport of fibres along `t = t + ↑(0 : ℝ≥0)`. -/
theorem ofIso_refl_invFun (F : ℝ ⥤ Type) (t : ℝ) (x : F.obj t) :
    SetInterleaving.invFun (TDA.Stability.Flow.Interleaving.ofIso (T := setFlow) (Iso.refl F)) t
        x = cast (congrArg F.obj (by simp : t = t + ((0 : ℝ≥0) : ℝ))) x := by
  change ((setFlow.unit 0).app F).app t x = _
  rw [TDA.Stability.Flow.ofTranslation_unit_app_app]
  exact map_homOfLE_eq_cast F (by simp) _ x

/-- Zero-radius tree interleavings are isomorphisms of the trees. -/
theorem treeAt_zero_iff (g : Grid n) (X Y : Merge n) (b : Cut) :
    TreeAt g X Y b 0 ↔ Nonempty (tree g X b ≅ tree g Y b) :=
  TDA.Stability.Flow.Interleaving.nonempty_zero_iff

/-- Tree interleavings are symmetric. -/
theorem treeAt_symm {g : Grid n} {X Y : Merge n} {b : Cut} {ε : ℝ≥0} (h : TreeAt g X Y b ε) :
    TreeAt g Y X b ε :=
  h.map TDA.Stability.Flow.Interleaving.symm

/-- Tree interleavings compose with added radii. -/
theorem treeAt_trans {g : Grid n} {X Y Z : Merge n} {b : Cut} {ε δ : ℝ≥0}
    (h : TreeAt g X Y b ε) (h' : TreeAt g Y Z b δ) : TreeAt g X Z b (ε + δ) :=
  let ⟨i⟩ := h
  let ⟨j⟩ := h'
  ⟨i.trans j⟩

/-! ### A pointwise interleaving of distinct trees -/

/-- The two-level merge tree with one label at each height. -/
def stayMerge : Merge 1 where
  size _ := 1
  step _ x := x
  root := rfl

private theorem fin_eq_of_le_one {m : ℕ} (h : m ≤ 1) (a a' : Fin m) : a = a' :=
  Fin.ext (by have := a.isLt; have := a'.isLt; omega)

private theorem width_stay_le (i : Fin 3) : width stayMerge i ≤ 1 := by
  revert i
  decide

private theorem width_bornLate_le (i : Fin 3) : width bornLateMerge i ≤ 1 := by
  revert i
  decide

private theorem Cut.Below.shift {b : Cut} {x y t c : ℝ} (hx : b.Below x t) (hy : y ≤ x + c) :
    b.Below y (t + c) := by
  cases b
  · exact lt_of_le_of_lt hy (by simpa using hx)
  · exact hy.trans (by simpa using hx)

/-- A level is present at `t` for `stayMerge` only after the first height, and then both
heights count at `t + 1`. -/
private theorem stage_succ_eq_two {b : Cut} {t : ℝ} (h : stage (heightGrid 1) b t ≠ 0) :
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

private theorem width_pos_stage_ne_zero {X : Merge 1} {i : Fin 3} (x : Fin (width X i)) :
    i ≠ 0 := by
  rintro rfl
  exact Fin.elim0 x

/-- The labels of `stayMerge` at `t` map to the label of `bornLateMerge` at `t + 1`. -/
def stayToBornLate (b : Cut) (t : ℝ) :
    (tree (heightGrid 1) stayMerge b).obj t →
      (tree (heightGrid 1) bornLateMerge b).obj (t + ((1 : ℝ≥0) : ℝ)) :=
  fun x => ⟨0, by
    rw [stage_succ_eq_two (width_pos_stage_ne_zero (X := stayMerge) x)]
    exact Nat.one_pos⟩

/-- The labels of `bornLateMerge` at `t` map to the label of `stayMerge` at `t + 1`. -/
def bornLateToStay (b : Cut) (t : ℝ) :
    (tree (heightGrid 1) bornLateMerge b).obj t →
      (tree (heightGrid 1) stayMerge b).obj (t + ((1 : ℝ≥0) : ℝ)) :=
  fun x => ⟨0, by
    rw [stage_succ_eq_two (width_pos_stage_ne_zero (X := bornLateMerge) x)]
    exact Nat.one_pos⟩

/-- The radius-one interleaving of `stayMerge` and `bornLateMerge` built from pointwise maps. -/
def stayBornLate (b : Cut) :
    SetInterleaving 1 (tree (heightGrid 1) stayMerge b) (tree (heightGrid 1) bornLateMerge b) :=
  SetInterleaving.ofPointwise (stayToBornLate b) (bornLateToStay b)
    (fun _ _ => fin_eq_of_le_one (width_bornLate_le _) _ _)
    (fun _ _ => fin_eq_of_le_one (width_stay_le _) _ _)
    (fun _ _ => fin_eq_of_le_one (width_stay_le _) _ _)
    (fun _ _ => fin_eq_of_le_one (width_bornLate_le _) _ _)

/-- The first components of the pointwise interleaving are the given maps. -/
theorem stayBornLate_toFun (b : Cut) : (stayBornLate b).toFun = stayToBornLate b := by
  unfold stayBornLate
  apply SetInterleaving.ofPointwise_toFun
  · exact fun _ _ => fin_eq_of_le_one (width_bornLate_le _) _ _
  · exact fun _ _ => fin_eq_of_le_one (width_stay_le _) _ _

/-- The second components of the pointwise interleaving are the given maps. -/
theorem stayBornLate_invFun (b : Cut) : (stayBornLate b).invFun = bornLateToStay b := by
  unfold stayBornLate
  apply SetInterleaving.ofPointwise_invFun
  · exact fun _ _ => fin_eq_of_le_one (width_bornLate_le _) _ _
  · exact fun _ _ => fin_eq_of_le_one (width_stay_le _) _ _

/-- The two distinct trees are interleaved at radius one in both orders. -/
theorem stay_bornLate_treeAt (b : Cut) :
    TreeAt (heightGrid 1) stayMerge bornLateMerge b 1 ∧
      TreeAt (heightGrid 1) bornLateMerge stayMerge b 1 :=
  ⟨⟨stayBornLate b⟩, treeAt_symm ⟨stayBornLate b⟩⟩

end

end TDA.Reeb.Complexity.Examples
