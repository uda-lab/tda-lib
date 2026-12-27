import TDA.Reeb.Complexity.MergeBridge
import TDA.Reeb.Complexity.BucketMaps

namespace TDA.Reeb.Complexity

/-- `Packs xs m B` means that the positions of `xs` can be assigned to `m` groups, each with
total size `B`. -/
def Packs (xs : List ℕ) (m B : ℕ) : Prop :=
  ∃ f : Fin xs.length → Fin m, ∀ j : Fin m,
    (Finset.univ.filter (fun i => f i = j)).sum (fun i => xs.get i) = B

/-- A packing is decidable, by trying every assignment of the positions. -/
instance Packs.instDecidable (xs : List ℕ) (m B : ℕ) : Decidable (Packs xs m B) :=
  inferInstanceAs (Decidable (∃ f : Fin xs.length → Fin m, ∀ j : Fin m,
    (Finset.univ.filter (fun i => f i = j)).sum (fun i => xs.get i) = B))

private def itemTokenList (xs : List ℕ) : List (Fin xs.length) :=
  (List.finRange xs.length).flatMap fun i => List.replicate (xs.get i) i

private theorem sum_map_finRange {n : ℕ} (f : Fin n → ℕ) :
    ((List.finRange n).map f).sum = ∑ i : Fin n, f i := by
  rw [← List.sum_toFinset _ (List.nodup_finRange n)]
  simp

private theorem sum_get_finRange (xs : List ℕ) :
    (∑ i : Fin xs.length, xs.get i) = xs.sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      simp only [List.length_cons, Fin.sum_univ_succ, List.get_cons_zero,
        List.get_cons_succ', List.sum_cons]
      rw [ih]

private theorem itemTokenList_length (xs : List ℕ) : (itemTokenList xs).length = xs.sum := by
  simp only [itemTokenList, List.length_flatMap, List.length_replicate]
  rw [sum_map_finRange]
  exact sum_get_finRange xs

private theorem itemTokenList_count (xs : List ℕ) (i : Fin xs.length) :
    (itemTokenList xs).count i = xs.get i := by
  rw [itemTokenList, List.count_flatMap]
  rw [sum_map_finRange]
  simp [List.count_replicate, beq_iff_eq]

private def itemTokens (xs : List ℕ) : List.Vector (Fin xs.length) xs.sum :=
  ⟨itemTokenList xs, itemTokenList_length xs⟩

/-- The bucket data whose atoms list each item position once for every unit of its size. -/
@[reducible]
def blocks (xs : List ℕ) : Buckets where
  atoms := xs.sum
  groups := xs.length
  group := fun a => (itemTokens xs).get a

/-- The group positions of the atoms in order: the item position `i` repeated once for every unit
of its size, for `i = 0, 1, …`. -/
theorem ofFn_blocks_group (xs : List ℕ) :
    List.ofFn (fun a => ((blocks xs).group a).val) =
      (List.range xs.length).flatMap fun i => List.replicate (xs.getD i 0) i := by
  have hlist : List.ofFn (blocks xs).group = itemTokenList xs :=
    (List.Vector.toList_ofFn _).symm.trans
      (congrArg List.Vector.toList (List.Vector.ofFn_get (itemTokens xs)))
  have hrange : List.range xs.length = (List.finRange xs.length).map Fin.val := by
    apply List.ext_getElem <;> simp
  rw [List.ofFn_comp' (blocks xs).group Fin.val, hlist, itemTokenList, List.map_flatMap, hrange,
    List.flatMap_map]
  simp

/-- The bucket data with `m` distinct group positions, each containing `B` atom positions. -/
@[reducible]
def bins (m B : ℕ) : Buckets := blocks (List.replicate m B)

/-- The group position of the item `i` has as many atoms as the size of the item. -/
theorem card_blocks_group_eq (xs : List ℕ) (i : Fin xs.length) :
    (Finset.univ.filter (fun a : Fin (blocks xs).atoms => (blocks xs).group a = i)).card =
      xs.get i := by
  classical
  change (Finset.univ.filter (fun a : Fin xs.sum => (itemTokens xs).get a = i)).card = xs.get i
  calc
    _ = (itemTokens xs).toList.count i :=
      (Fin.card_filter_univ_eq_vector_get_eq_count i (itemTokens xs)).symm
    _ = xs.get i := by simpa [itemTokens] using itemTokenList_count xs i

private theorem assigned_block_fiber_card {xs : List ℕ} {m : ℕ}
    (f : Fin (blocks xs).groups → Fin m) (j : Fin m)
    [DecidablePred (fun a : Fin (blocks xs).atoms => f ((blocks xs).group a) = j)] :
    (Finset.univ.filter (fun a : Fin (blocks xs).atoms => f ((blocks xs).group a) = j)).card =
      (Finset.univ.filter (fun i : Fin (blocks xs).groups => f i = j)).sum
        (fun i => xs.get i) := by
  classical
  let s : Finset (Fin (blocks xs).atoms) :=
    Finset.univ.filter (fun a => f ((blocks xs).group a) = j)
  let t : Finset (Fin (blocks xs).groups) := Finset.univ.filter (fun i => f i = j)
  have hmap : (s : Set (Fin (blocks xs).atoms)).MapsTo (blocks xs).group (t : Set _) := by
    intro a ha
    have hassign : f ((blocks xs).group a) = j := by simpa [s] using ha
    simpa [t] using hassign
  calc
    s.card = ∑ i ∈ t, (s.filter fun a => (blocks xs).group a = i).card :=
      Finset.card_eq_sum_card_fiberwise hmap
    _ = ∑ i ∈ t, xs.get i := by
      apply Finset.sum_congr rfl
      intro i hi
      have hs : s.filter (fun a => (blocks xs).group a = i) =
          Finset.univ.filter (fun a : Fin (blocks xs).atoms => (blocks xs).group a = i) := by
        ext a
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · exact fun h => h.2
        · intro h
          refine ⟨?_, h⟩
          have hassign : f i = j := by simpa [t] using hi
          simp [s, h, hassign]
      rw [hs]
      let i' : Fin xs.length := Fin.cast (by rfl) i
      simpa [i'] using card_blocks_group_eq xs i'

private def binGroupEquiv (m B : ℕ) : Fin (bins m B).groups ≃ Fin m :=
  finCongr (List.length_replicate (n := m) (a := B))

private theorem bin_fiber_card (m B : ℕ) (j : Fin m)
    [DecidablePred (fun a : Fin (bins m B).atoms =>
      binGroupEquiv m B ((bins m B).group a) = j)] :
    (Finset.univ.filter (fun a : Fin (bins m B).atoms =>
      binGroupEquiv m B ((bins m B).group a) = j)).card = B := by
  classical
  let e := binGroupEquiv m B
  let i : Fin (List.replicate m B).length := e.symm j
  have hp (a : Fin (bins m B).atoms) :
      e ((bins m B).group a) = j ↔ (bins m B).group a = i := by
    constructor
    · intro h
      apply e.injective
      simpa [i] using h
    · intro h
      rw [h]
      exact Equiv.apply_symm_apply e j
  have hfilter :
      (Finset.univ.filter (fun a : Fin (bins m B).atoms => e ((bins m B).group a) = j)) =
        (Finset.univ.filter (fun a : Fin (bins m B).atoms => (bins m B).group a = i)) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hp a
  have hget : (List.replicate m B).get i = B := by
    simp
  rw [hfilter]
  simpa [e, i, bins, binGroupEquiv, hget] using card_blocks_group_eq (List.replicate m B) i

/-- A nonempty list of positive sizes has filled bucket data. -/
theorem filled_blocks {xs : List ℕ} (hx : ∀ s ∈ xs, 0 < s) (hne : xs ≠ []) :
    Filled (blocks xs) := by
  constructor
  · obtain ⟨s, hs⟩ := List.exists_mem_of_ne_nil xs hne
    exact (hx s hs).trans_le (List.le_sum_of_mem hs)
  · intro i
    have hc : 0 < Fintype.card {a : Fin (blocks xs).atoms // (blocks xs).group a = i} := by
      rw [Fintype.card_subtype, card_blocks_group_eq]
      exact hx (xs.get i) (List.get_mem xs i)
    rcases Fintype.card_pos_iff.mp hc with ⟨⟨a, ha⟩⟩
    exact ⟨a, ha⟩

/-- A positive number of bins of positive size has filled bucket data. -/
theorem filled_bins {m B : ℕ} (hm : 0 < m) (hb : 0 < B) : Filled (bins m B) :=
  filled_blocks (fun _ hs => (List.eq_of_mem_replicate hs).symm ▸ hb)
    (fun h => hm.ne' ((List.replicate_eq_nil_iff _).1 h))

private theorem ne_nil_of_sum {xs : List ℕ} {m B : ℕ} (hm : 0 < m) (hb : 0 < B)
    (ht : xs.sum = m * B) : xs ≠ [] := by
  rintro rfl
  exact (Nat.mul_pos hm hb).ne ht

private theorem packing_fits {xs : List ℕ} {m B : ℕ} :
    Packs xs m B ↔ Fits (blocks xs) (bins m B) := by
  classical
  let e := binGroupEquiv m B
  constructor
  · rintro ⟨f, hf⟩
    have hcard (j : Fin m) :
        Fintype.card {a : Fin (blocks xs).atoms // f ((blocks xs).group a) = j} =
          Fintype.card {b : Fin (bins m B).atoms // e ((bins m B).group b) = j} := by
      rw [Fintype.card_subtype, Fintype.card_subtype, assigned_block_fiber_card, hf,
        bin_fiber_card]
    let fibers (j : Fin m) :
        {a : Fin (blocks xs).atoms // f ((blocks xs).group a) = j} ≃
          {b : Fin (bins m B).atoms // e ((bins m B).group b) = j} :=
      Fintype.equivOfCardEq (hcard j)
    let p := Equiv.ofFiberEquiv fibers
    refine ⟨p, e.symm ∘ f, ?_⟩
    intro a
    have hp := Equiv.ofFiberEquiv_map fibers a
    calc
      (bins m B).group (p a) = e.symm (e ((bins m B).group (p a))) := by simp
      _ = e.symm (f ((blocks xs).group a)) := by rw [hp]
  · rintro ⟨p, h, hc⟩
    let f : Fin xs.length → Fin m := e ∘ h
    refine ⟨f, ?_⟩
    intro j
    have hcomm (a : Fin (blocks xs).atoms) :
        e ((bins m B).group (p a)) = f ((blocks xs).group a) := by
      change e ((bins m B).group (p a)) = e (h ((blocks xs).group a))
      exact congrArg (fun g => e g) (hc a)
    have heq :
        Fintype.card {a : Fin (blocks xs).atoms // f ((blocks xs).group a) = j} =
          Fintype.card {b : Fin (bins m B).atoms // e ((bins m B).group b) = j} := by
      exact Fintype.card_congr (p.subtypeEquiv fun a => by
        rw [hcomm])
    rw [Fintype.card_subtype, Fintype.card_subtype] at heq
    rw [assigned_block_fiber_card, bin_fiber_card] at heq
    exact heq

private theorem packing_layer_token_count {xs : List ℕ} {m B : ℕ} :
    (∑ i : Fin 4, (early (blocks xs)).layers.verts i) +
        (∑ e : Fin 3, (early (blocks xs)).layers.arcs e) +
        (∑ i : Fin 4, (late (bins m B)).layers.verts i) +
        (∑ e : Fin 3, (late (bins m B)).layers.arcs e) =
      2 * xs.sum + 4 * xs.length + 4 * (m * B) + 2 * m + 2 := by
  simp [Merge.layers, early, late, bins, blocks, List.sum_replicate,
    Fin.sum_univ_succ]
  omega

/-- A positive-size packing is equivalent to a fit of the corresponding bucket data. -/
theorem packing_iff {xs : List ℕ} {m B : ℕ}
    (hx : ∀ s ∈ xs, 0 < s) (hm : 0 < m) (hb : 0 < B)
    (ht : xs.sum = m * B) :
    Packs xs m B ↔ Fits (blocks xs) (bins m B) := by
  have _ha : Filled (blocks xs) := filled_blocks hx (ne_nil_of_sum hm hb ht)
  have _hb : Filled (bins m B) := filled_bins hm hb
  exact packing_fits

/-- A positive-size packing is equivalent to a radius-one interleaving of its early and late
component cosheaves. -/
theorem packing_reeb_iff {xs : List ℕ} {m B : ℕ}
    (hx : ∀ s ∈ xs, 0 < s) (hm : 0 < m) (hb : 0 < B)
    (ht : xs.sum = m * B) :
    Packs xs m B ↔ ReebAt levels0345 (early (blocks xs)).layers
      (late (bins m B)).layers 1 := by
  let a := filled_blocks hx (ne_nil_of_sum hm hb ht)
  let b := filled_bins hm hb
  calc
    Packs xs m B ↔ Fits (blocks xs) (bins m B) := packing_iff hx hm hb ht
    _ ↔ TreeAt levels0345 (early (blocks xs)) (late (bins m B)) .strict 1 :=
      (bucket_iff a b).symm
    _ ↔ ReebAt levels0345 (early (blocks xs)).layers (late (bins m B)).layers 1 :=
      treeAt_strict_iff levels0345 (early (blocks xs)) (late (bins m B)) 1

/-- A positive-size packing is equivalent to a radius-one interleaving of its strict merge
trees. -/
theorem packing_tree_strict_iff {xs : List ℕ} {m B : ℕ}
    (hx : ∀ s ∈ xs, 0 < s) (hm : 0 < m) (hb : 0 < B)
    (ht : xs.sum = m * B) :
    Packs xs m B ↔ TreeAt levels0345 (early (blocks xs)) (late (bins m B)) .strict 1 := by
  exact (packing_iff hx hm hb ht).trans
    (bucket_iff (filled_blocks hx (ne_nil_of_sum hm hb ht)) (filled_bins hm hb)).symm

/-- A positive-size packing is equivalent to a radius-one interleaving of its closed merge
trees. -/
theorem packing_tree_closed_iff {xs : List ℕ} {m B : ℕ}
    (hx : ∀ s ∈ xs, 0 < s) (hm : 0 < m) (hb : 0 < B)
    (ht : xs.sum = m * B) :
    Packs xs m B ↔ TreeAt levels0345 (early (blocks xs)) (late (bins m B)) .closed 1 := by
  exact (packing_reeb_iff hx hm hb ht).trans
    (treeAt_iff levels0345 (early (blocks xs)) (late (bins m B)) .closed 1).symm

end TDA.Reeb.Complexity
