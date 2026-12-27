import TDA.Reeb.Complexity.Packing

namespace TDA.Reeb.Complexity

private def sixItems : List ℕ := [2, 2, 2, 2, 2, 2]

private theorem sixItems_pos : ∀ s ∈ sixItems, 0 < s := by
  intro s hs
  simp [sixItems] at hs
  omega

private theorem sixItems_total : sixItems.sum = 2 * 6 := by
  rfl

private theorem sixItems_packs : Packs sixItems 2 6 := by
  let f : Fin 6 → Fin 2 := fun i => if i.val < 3 then 0 else 1
  refine ⟨f, ?_⟩
  intro j
  fin_cases j <;> decide

private theorem sixItems_fits : Fits (blocks sixItems) (bins 2 6) :=
  (packing_iff sixItems_pos (by decide) (by decide) sixItems_total).mp sixItems_packs

private theorem sixItems_reeb :
    ReebAt levels0345 (early (blocks sixItems)).layers (late (bins 2 6)).layers 1 :=
  (packing_reeb_iff sixItems_pos (by decide) (by decide) sixItems_total).mp sixItems_packs

private theorem sixItems_strict_tree :
    TreeAt levels0345 (early (blocks sixItems)) (late (bins 2 6)) .strict 1 :=
  (packing_tree_strict_iff sixItems_pos (by decide) (by decide) sixItems_total).mp sixItems_packs

private theorem sixItems_closed_tree :
    TreeAt levels0345 (early (blocks sixItems)) (late (bins 2 6)) .closed 1 :=
  (packing_tree_closed_iff sixItems_pos (by decide) (by decide) sixItems_total).mp sixItems_packs

private def noItems : List ℕ := [3, 1]

private theorem noItems_pos : ∀ s ∈ noItems, 0 < s := by
  intro s hs
  simp [noItems] at hs
  omega

private theorem noItems_total : noItems.sum = 2 * 2 := by
  rfl

private theorem noItems_do_not_pack : ¬ Packs noItems 2 2 := by
  rintro ⟨f, hf⟩
  let i0 : Fin noItems.length := ⟨0, by simp [noItems]⟩
  have hmem : i0 ∈ Finset.univ.filter (fun i : Fin noItems.length => f i = f i0) := by
    simp
  have hle : noItems.get i0 ≤
      (Finset.univ.filter (fun i : Fin noItems.length => f i = f i0)).sum
        (fun i => noItems.get i) :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) hmem
  rw [hf (f i0)] at hle
  norm_num [noItems] at hle

private theorem noItems_do_not_fit : ¬ Fits (blocks noItems) (bins 2 2) := by
  intro h
  exact noItems_do_not_pack ((packing_iff noItems_pos (by decide) (by decide) noItems_total).mpr h)

private theorem noItems_do_not_reeb :
    ¬ ReebAt levels0345 (early (blocks noItems)).layers (late (bins 2 2)).layers 1 := by
  intro h
  exact noItems_do_not_pack ((packing_reeb_iff noItems_pos (by decide) (by decide) noItems_total).mpr h)

private theorem noItems_do_not_strict_tree :
    ¬ TreeAt levels0345 (early (blocks noItems)) (late (bins 2 2)) .strict 1 := by
  intro h
  exact noItems_do_not_pack ((packing_tree_strict_iff noItems_pos (by decide) (by decide) noItems_total).mpr h)

private theorem noItems_do_not_closed_tree :
    ¬ TreeAt levels0345 (early (blocks noItems)) (late (bins 2 2)) .closed 1 := by
  intro h
  exact noItems_do_not_pack ((packing_tree_closed_iff noItems_pos (by decide) (by decide) noItems_total).mpr h)

private theorem repeated_positions_pack : Packs [1, 1] 1 2 := by
  refine ⟨fun _ => 0, ?_⟩
  intro j
  fin_cases j
  decide

private theorem repeated_positions_have_distinct_groups :
    (blocks [1, 1]).group (0 : Fin 2) ≠ (blocks [1, 1]).group (1 : Fin 2) := by
  decide

private theorem empty_blocks_shape :
    (blocks ([] : List ℕ)).atoms = 0 ∧ (blocks []).groups = 0 := by
  constructor <;> rfl

private theorem zeroSize_blocks_shape :
    (blocks [0, 2, 0]).atoms = 2 ∧
      (blocks [0, 2, 0]).groups = 3 ∧
      (blocks [0, 2, 0]).group (0 : Fin 2) = (1 : Fin 3) ∧
      (blocks [0, 2, 0]).group (1 : Fin 2) = (1 : Fin 3) := by
  decide

private theorem unequal_blocks_order :
    List.ofFn (fun a => ((blocks [2, 0, 1]).group a).val) = [0, 0, 2] := by
  rw [ofFn_blocks_group]
  decide

end TDA.Reeb.Complexity
