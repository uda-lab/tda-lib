import TDA.Reeb.Complexity.Packing
import TDA.Reeb.Complexity.Reach
import TDA.Reeb.Complexity.RoundTrip

/-!
# Clients of the packing and natural-table interfaces

The first part packs a list of parcels into vans. A list of positive sizes with an assignment of
its positions gives a radius-one interleaving of merge trees over the closed cut, then one over
the strict cut and a geometric one, and a geometric interleaving gives an assignment back. An
explicit interleaving keeps two parcels of equal size apart by their positions. A second list has
the right total and no assignment, so its trees have no interleaving at radius one.

The second part takes merge trees on the grid `0 < 1/2 < 3/2`. Two trees whose branches merge at
`1/2` and at `3/2` are interleaved exactly at the radii of at least `3/4`. The interleaving at
`3/4` is turned into two natural tables on the critical grids of `around` and recovered from them.
Rows are read at the window `(1/8, 5/8)`, which is not a cell, and at the cell that represents its
envelope. Two trees that differ by a relabelling give tables of radius `0`, read at windows around
and below the height `1/2`.
-/

set_option autoImplicit false

open CategoryTheory
open scoped NNReal

namespace TDA.Reeb.Complexity

open OpenInterval

/-! ### Packing a list of parcels -/

private abbrev parcels : List ℕ := [2, 1, 5, 2, 4]

private theorem parcels_pos : ∀ s ∈ parcels, 0 < s := by decide

private theorem parcels_total : parcels.sum = 2 * 7 := by decide

/-- The van of each position. The two parcels of size `2`, at the positions `0` and `3`, go to
different vans. -/
private def loads : Fin parcels.length → Fin 2 := ![0, 1, 0, 1, 1]

/-- The same loads with the two parcels of size `2` exchanged. -/
private def swapped : Fin parcels.length → Fin 2 := ![1, 1, 0, 0, 1]

private theorem loads_packs : Packs parcels 2 7 := ⟨loads, by decide⟩

example : parcels.get 0 = parcels.get 3 ∧ loads ≠ swapped ∧
    ∀ j, (Finset.univ.filter (fun i => swapped i = j)).sum (fun i => parcels.get i) = 7 := by
  decide

private abbrev Geometric (X Y : Merge 3) (ε : ℝ≥0) :=
  RGraph.GeometricInterleaving ε ((RGraph.toRGraph levels0345.real).obj X.layers.data)
    ((RGraph.toRGraph levels0345.real).obj Y.layers.data)

/-- A packing of any list of positive sizes gives a closed-cut interleaving, and from it a
strict-cut and a geometric one. -/
private theorem witnesses {xs : List ℕ} {m B : ℕ} (hx : ∀ s ∈ xs, 0 < s) (hm : 0 < m)
    (hB : 0 < B) (ht : xs.sum = m * B) (h : Packs xs m B) :
    TreeAt levels0345 (early (blocks xs)) (late (bins m B)) .closed 1 ∧
      TreeAt levels0345 (early (blocks xs)) (late (bins m B)) .strict 1 ∧
      Nonempty (Geometric (early (blocks xs)) (late (bins m B)) 1) := by
  have hc := (packing_tree_closed_iff hx hm hB ht).1 h
  exact ⟨hc, (treeAt_cut_iff _ _ _ _).2 hc, (treeAt_geometric_iff _ _ _ .closed _).1 hc⟩

/-- Conversely a geometric interleaving gives an assignment of the positions. -/
private theorem assignment {xs : List ℕ} {m B : ℕ} (hx : ∀ s ∈ xs, 0 < s) (hm : 0 < m)
    (hB : 0 < B) (ht : xs.sum = m * B)
    (i : Geometric (early (blocks xs)) (late (bins m B)) 1) :
    ∃ f : Fin xs.length → Fin m, ∀ j, ∑ i with f i = j, xs.get i = B :=
  (packing_tree_closed_iff hx hm hB ht).2 ((treeAt_geometric_iff _ _ _ .closed _).2 ⟨i⟩)

example : Nonempty (Geometric (early (blocks parcels)) (late (bins 2 7)) 1) :=
  (witnesses parcels_pos (by decide) (by decide) parcels_total loads_packs).2.2

/-- Three parcels with the right total that do not fill two vans. -/
private abbrev bulky : List ℕ := [5, 5, 4]

private theorem bulky_not_packs : ¬ Packs bulky 2 7 := by decide

private theorem bulky_isEmpty :
    IsEmpty (Geometric (early (blocks bulky)) (late (bins 2 7)) 1) :=
  ⟨fun i => bulky_not_packs (assignment (by decide) (by decide) (by decide) (by decide) i)⟩

private theorem bulky_reeb :
    ¬ ReebAt levels0345 (early (blocks bulky)).layers (late (bins 2 7)).layers 1 := fun h =>
  bulky_not_packs ((packing_reeb_iff (by decide) (by decide) (by decide) (by decide)).2 h)

/-! ### An explicit interleaving that follows the loads -/

/-- The units of the parcels, placed in the van of their parcel. The unit `2` is the parcel at the
position `1` and goes to the second van. -/
private def slots : Equiv.Perm (Fin 14) where
  toFun := ![0, 1, 7, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13]
  invFun := ![0, 1, 3, 4, 5, 6, 7, 2, 8, 9, 10, 11, 12, 13]
  left_inv := by decide
  right_inv := by decide

private theorem parcels_atoms : (blocks parcels).atoms = 14 := by decide

private theorem vans_atoms : (bins 2 7).atoms = 14 := by decide

private def move : Fin (blocks parcels).atoms ≃ Fin (bins 2 7).atoms :=
  ((finCongr parcels_atoms).trans slots).trans (finCongr vans_atoms.symm)

/-- The first unit of the parcel at the position `0`. -/
private def unitA : Fin (blocks parcels).atoms := ⟨0, by decide⟩

/-- The first unit of the parcel at the position `3`. -/
private def unitB : Fin (blocks parcels).atoms := ⟨8, by decide⟩

private theorem move_group (a : Fin (blocks parcels).atoms) :
    (bins 2 7).group (move a) = loads ((blocks parcels).group a) := by
  revert a
  decide

private noncomputable def carry : SetInterleaving 1
    (tree levels0345 (early (blocks parcels)) .strict)
    (tree levels0345 (late (bins 2 7)) .strict) :=
  ofFits (filled_blocks parcels_pos (by decide)) (filled_bins (by decide) (by decide)) move loads
    move_group

private theorem four_pos : (0 : ℝ) < 4 := by norm_num

/-- At the time `4` the label of a unit is the position of its parcel. One unit later its image is
the van of that parcel. -/
private theorem carry_label (a : Fin (blocks parcels).atoms) :
    earlyGroups (blocks parcels) (by norm_num) (by norm_num) (earlyEval _ four_pos a) =
        (blocks parcels).group a ∧
      lateGroups (bins 2 7) (by norm_num) (by norm_num)
        (carry.toFun 4 (earlyEval _ four_pos a)) = loads ((blocks parcels).group a) := by
  constructor
  · rw [earlyEval_groups _ (by norm_num) (by norm_num), Equiv.apply_symm_apply]
  · rw [carry, ofFits_toFun, lateEval_groups _ (by norm_num) (by norm_num),
      Equiv.apply_symm_apply]
    exact move_group a

/-- The two parcels of size `2` have different labels at the time `4` and reach different vans. -/
private theorem equal_sizes_distinct :
    earlyEval (blocks parcels) four_pos unitA ≠ earlyEval (blocks parcels) four_pos unitB ∧
      carry.toFun 4 (earlyEval _ four_pos unitA) ≠ carry.toFun 4 (earlyEval _ four_pos unitB) := by
  constructor <;> intro h
  · have h' := congrArg (earlyGroups (blocks parcels) (by norm_num) (by norm_num)) h
    rw [(carry_label unitA).1, (carry_label unitB).1] at h'
    exact absurd h' (by decide)
  · have h' := congrArg (lateGroups (bins 2 7) (by norm_num) (by norm_num)) h
    rw [(carry_label unitA).2, (carry_label unitB).2] at h'
    exact absurd h' (by decide)

/-- For every list, the parcel at the position `i` has `xs.get i` units. -/
example (xs : List ℕ) (i : Fin xs.length) :
    Fintype.card {a // (blocks xs).group a = i} = xs.get i := by
  rw [Fintype.card_subtype, card_blocks_group_eq]

/-! ### Two branches that merge at different heights -/

/-- The heights `0`, `1/2` and `3/2`. -/
private def gauge : Grid 2 := ⟨![0, 1 / 2, 3 / 2], by decide +kernel⟩

/-- Two branches from the height `0` that merge at `1/2`. -/
private def soon : Merge 2 where
  size := ![2, 1, 1]
  step
    | 0 => (![0, 0] : Fin 2 → Fin 1)
    | 1 => (![0] : Fin 1 → Fin 1)
  root := rfl

/-- Two branches from the height `0` that merge at `3/2`. -/
private def later : Merge 2 where
  size := ![2, 2, 1]
  step
    | 0 => (![0, 1] : Fin 2 → Fin 2)
    | 1 => (![0, 0] : Fin 2 → Fin 1)
  root := rfl

private theorem gauge_zero : (gauge.q 0 : ℝ) = 0 := by simp [gauge]

private theorem gauge_one : (gauge.q 1 : ℝ) = 1 / 2 := by simp [gauge]

private theorem gauge_two : (gauge.q 2 : ℝ) = 3 / 2 := by simp [gauge]

private theorem one_le_stage {t : ℝ} : 1 ≤ stage gauge .strict t ↔ 0 < t := by
  simpa [gauge_zero] using succ_le_stage_iff gauge .strict t 0

private theorem two_le_stage {t : ℝ} : 2 ≤ stage gauge .strict t ↔ 1 / 2 < t := by
  simpa [gauge_one] using succ_le_stage_iff gauge .strict t 1

private theorem three_le_stage {t : ℝ} : 3 ≤ stage gauge .strict t ↔ 3 / 2 < t := by
  simpa [gauge_two] using succ_le_stage_iff gauge .strict t 2

/-- From the second height on, the tree `soon` has one label. -/
private theorem soon_eq {i : Fin 4} (h : 2 ≤ i) (x y : Fin (width soon i)) : x = y := by
  revert i
  decide

/-- From the third height on, the tree `later` has one label. -/
private theorem later_eq {i : Fin 4} (h : 3 ≤ i) (x y : Fin (width later i)) : x = y := by
  revert i
  decide

/-- The label of `later` above the first of its two branches. -/
private def first {i : Fin 4} (h : 1 ≤ i) : Fin (width later i) :=
  advance later h (0 : Fin 2)

/-- The label of `soon` above the first of its two branches. -/
private def only {i : Fin 4} (h : 1 ≤ i) : Fin (width soon i) :=
  advance soon h (0 : Fin 2)

private theorem advance_first {i j : Fin 4} (h : 1 ≤ i) (hij : i ≤ j) :
    advance later hij (first h) = first (h.trans hij) :=
  advance_trans later h hij _

private theorem advance_only {i j : Fin 4} (h : 1 ≤ i) (hij : i ≤ j) :
    advance soon hij (only h) = only (h.trans hij) :=
  advance_trans soon h hij _

private theorem pos_of_label {X : Merge 2} {t : ℝ} (x : (tree gauge X .strict).obj t) : 0 < t := by
  rw [← one_le_stage]
  by_contra h0
  have h : stage gauge .strict t = 0 := by
    revert h0
    generalize stage gauge .strict t = i
    revert i
    decide
  exact Fin.elim0 (Fin.cast (congrArg (width X) h) x)

private theorem stage_add {t : ℝ} (ε : ℝ≥0) (h : 0 < t) : 1 ≤ stage gauge .strict (t + ε) :=
  one_le_stage.2 (by positivity)

/-- Send every label of `soon` to the first branch of `later`. -/
private noncomputable def toLater (ε : ℝ≥0) (t : ℝ) (x : (tree gauge soon .strict).obj t) :
    (tree gauge later .strict).obj (t + ε) :=
  first (stage_add ε (pos_of_label x))

/-- Send every label of `later` to the first branch of `soon`. -/
private noncomputable def toSoon (ε : ℝ≥0) (t : ℝ) (y : (tree gauge later .strict).obj t) :
    (tree gauge soon .strict).obj (t + ε) :=
  only (stage_add ε (pos_of_label y))

private theorem toLater_natural (ε : ℝ≥0) {s t : ℝ} (h : s ≤ t)
    (x : (tree gauge soon .strict).obj s) :
    toLater ε t ((tree gauge soon .strict).map (homOfLE h) x) =
      (tree gauge later .strict).map (homOfLE (add_le_add_left h _)) (toLater ε s x) :=
  (advance_first (stage_add ε (pos_of_label x)) (stage_mono _ _ (add_le_add_left h _))).symm

private theorem toSoon_natural (ε : ℝ≥0) {s t : ℝ} (h : s ≤ t)
    (y : (tree gauge later .strict).obj s) :
    toSoon ε t ((tree gauge later .strict).map (homOfLE h) y) =
      (tree gauge soon .strict).map (homOfLE (add_le_add_left h _)) (toSoon ε s y) :=
  (advance_only (stage_add ε (pos_of_label y)) (stage_mono _ _ (add_le_add_left h _))).symm

/-- For every radius of at least `3/4`, the two maps to the first branches are an interleaving. -/
private noncomputable def follow (ε : ℝ≥0) (hε : 3 / 4 ≤ (ε : ℝ)) :
    SetInterleaving ε (tree gauge soon .strict) (tree gauge later .strict) :=
  .ofPointwise (toLater ε) (toSoon ε) (toLater_natural ε) (toSoon_natural ε)
    (fun _ x => soon_eq (two_le_stage.2 (by linarith [pos_of_label x])) _ _)
    (fun _ y => later_eq (three_le_stage.2 (by linarith [pos_of_label y])) _ _)

private theorem follow_toFun (ε : ℝ≥0) (hε : 3 / 4 ≤ (ε : ℝ)) :
    (follow ε hε).toFun = toLater ε :=
  SetInterleaving.ofPointwise_toFun _ (toSoon ε) (toLater_natural ε) (toSoon_natural ε) _ _

/-- The two trees are interleaved exactly at the radii of at least `3/4`, for both cuts. -/
private theorem treeAt_soon_later (b : Cut) (ε : ℝ≥0) :
    TreeAt gauge soon later b ε ↔ 3 / 4 ≤ (ε : ℝ) := by
  have hcut : TreeAt gauge soon later b ε ↔ TreeAt gauge soon later .strict ε := by
    cases b
    · exact Iff.rfl
    · exact (treeAt_cut_iff _ _ _ _).symm
  refine hcut.trans ⟨?_, fun h => ⟨follow ε h⟩⟩
  rintro ⟨i⟩
  by_contra! hε
  -- The two branches of `later` are still distinct at the time `3/2`.
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = 3 / 2 - 2 * ε := ⟨_, rfl⟩
  have h1 : 1 ≤ stage gauge .strict t := one_le_stage.2 (by linarith)
  have h2 : ¬ 3 ≤ stage gauge .strict (t + ε + ε) := by
    rw [three_le_stage]
    linarith
  have key : ∀ i j : Fin 4, ∀ (_ : 1 ≤ i) (hij : i ≤ j), ¬ 3 ≤ j →
      ∃ x y : Fin (width later i), advance later hij x ≠ advance later hij y := by decide
  obtain ⟨x, y, hxy⟩ := key _ _ h1 (stage_mono gauge .strict (SetInterleaving.le_add_add t ε)) h2
  refine hxy ((i.toFun_invFun t x).symm.trans (Eq.trans ?_ (i.toFun_invFun t y)))
  exact congrArg (i.toFun (t + ε))
    (soon_eq (two_le_stage.2 (by linarith)) (i.invFun t x) (i.invFun t y))

/-! ### Rows of the tables of an interleaving at the client's own window -/

/-- The table of the first map of the interleaving `i` on the critical grid of radius `r`, read at
the window `(a, b)` on the class of a vertex, is the class of any vertex of the thickened window
with the same label at the time `b + r`. -/
private theorem row_vertex {n : ℕ} {g : Grid n} {X Y : Merge n} {r : Radius}
    (i : SetInterleaving (eps r) (tree g X .strict) (tree g Y .strict)) {a b : ℝ} (hab : a < b)
    {e e' : Fin (n + 1)} (v : Fin (X.size e)) (v' : Fin (Y.size e'))
    (he : g.real.value e ∈ ioo a b) (he' : g.real.value e' ∈ thicken (eps r) (ioo a b))
    (hb : g.real.value e' < b + eps r)
    (h : i.toFun b (advance X ((succ_le_stage_iff g .strict b e).2 (mem_ioo.1 he).2) v) =
      advance Y ((succ_le_stage_iff g .strict (b + eps r) e').2 hb) v') :
    applyAt (adequate_around g r) ((tableEquiv (adequate_around g r)).symm i.cosheaf.φ) (ioo a b)
        (Quot.mk link ⟨.inl ⟨e, v⟩, (support_inl_le_envelope_iff g.real X.layers e v).2 he⟩) =
      Quot.mk link
        ⟨.inl ⟨e', v'⟩, (support_inl_le_envelope_iff g.real Y.layers e' v').2 he'⟩ := by
  have hu := upper_ioo hab
  have hlive : Live g (ioo a b) := ⟨_, he, g.real.strictMono.monotone (Fin.zero_le e),
    g.real.strictMono.monotone (Fin.le_last e)⟩
  have hlive' : Live g (thicken (eps r) (ioo a b)) :=
    ⟨_, he', g.real.strictMono.monotone (Fin.zero_le e'),
      g.real.strictMono.monotone (Fin.le_last e')⟩
  have hu' := ray_upper_shift (ε := eps r) hlive hu
  apply (partsEquiv g.real Y.layers _).injective
  rw [applyAt_tableEquiv_symm]
  apply (live_ray_bijective g Y hlive' hu' (le_iio_of_upper_eq hu')).injective
  apply (ray g Y (b + eps r)).injective
  refine (i.ray_cosheaf_φ hu _).trans ?_
  rw [← partsEquiv_natural, ← partsEquiv_natural, push_mk, push_mk]
  refine (congrArg (i.toFun b) (ray_mk_vertex g X e v (mem_ioo.1 he).2)).trans (h.trans ?_)
  exact (ray_mk_vertex g Y e' v' hb).symm

/-- The radius `3/4`. -/
private def rad : Radius := ⟨3 / 4, by norm_num⟩

private theorem rad_val : (eps rad : ℝ) = 3 / 4 := by
  rw [coe_eps]
  norm_num [rad]

/-- The critical grid of radius `3/4` around `gauge`. -/
private abbrev fine : Σ k, Grid k := around gauge rad

/-- The test grid for the round trips. -/
private abbrev finer : Σ k, Grid k := around fine.2 rad

private noncomputable def matching :
    Interleaving (eps rad) (soon.layers.data.toCosheaf gauge.real)
      (later.layers.data.toCosheaf gauge.real) :=
  (follow (eps rad) rad_val.ge).cosheaf

private abbrev TablePair :=
  {p : Table gauge.real fine.2.real soon.layers later.layers (eps rad) ×
      Table gauge.real fine.2.real later.layers soon.layers (eps rad) //
    Round (adequate_around gauge rad) finer.2.real p.1 p.2 ∧
      Round (adequate_around gauge rad) finer.2.real p.2 p.1}

/-- The two tables of `matching`, with their round trips on the test grid. -/
private noncomputable def rows : TablePair :=
  tablesEquiv (adequate_around gauge rad) (adequate_around fine.2 rad) matching

/-- The tables determine the interleaving they come from. -/
example : (tablesEquiv (adequate_around gauge rad) (adequate_around fine.2 rad)).symm rows =
    matching :=
  Equiv.symm_apply_apply _ _

/-- Any two tables with round trips on these grids give an interleaving of the merge trees, for
both cuts. -/
private theorem treeAt_of_tables (p : TablePair) (b : Cut) :
    TreeAt gauge soon later b (eps rad) :=
  (treeAt_iff _ _ _ _ _).2 ((tables_iff (adequate_around gauge rad) (adequate_around fine.2 rad)).2
    ⟨p.1.1, p.1.2, p.2⟩)

/-- The interleaving rebuilt from a pair of tables has the rows of the tables as its maps. -/
private theorem rebuilt_app (p : TablePair) (I : OpenInterval)
    (x : Parts gauge.real soon.layers I) (y : Parts gauge.real later.layers I) :
    let i := (tablesEquiv (adequate_around gauge rad) (adequate_around fine.2 rad)).symm p
    i.φ.app I (partsEquiv _ _ I x) =
        partsEquiv _ _ _ (applyAt (adequate_around gauge rad) p.1.1 I x) ∧
      i.ψ.app I (partsEquiv _ _ I y) =
        partsEquiv _ _ _ (applyAt (adequate_around gauge rad) p.1.2 I y) := by
  intro i
  constructor
  · rw [tablesEquiv_symm_φ, tableEquiv_app]
  · rw [tablesEquiv_symm_ψ, tableEquiv_app]

/-- No two tables at the radius `1/2` have both round trips, on any adequate grids. -/
private theorem no_tables_half {m k : ℕ} {T : CriticalValues m} {U : CriticalValues k}
    {ε : ℝ≥0} (hε : (ε : ℝ) = 1 / 2) (h : Adequate gauge.real T ε) (q : Adequate T U ε)
    (a : Table gauge.real T soon.layers later.layers ε)
    (b : Table gauge.real T later.layers soon.layers ε) :
    ¬ (Round h U a b ∧ Round h U b a) := by
  intro hr
  have ht := (treeAt_soon_later .strict ε).1
    ((treeAt_iff _ _ _ _ _).2 ((tables_iff h q).2 ⟨a, b, hr⟩))
  norm_num [hε] at ht

/-- The window `(1/8, 5/8)` as a grid of two heights. -/
private def window : Grid 1 := ⟨![1 / 8, 5 / 8], by decide +kernel⟩

/-- The cell between the two heights of a grid with two heights. -/
private def between : Cell 1 := some ⟨(1, 2), by decide⟩

private theorem view_between (w : Grid 1) :
    view w.real between = ioo (w.q 0 : ℝ) (w.q 1 : ℝ) :=
  view_level w.real (i := 0) (j := 1) (by decide)

private theorem view_window : view window.real between = ioo (1 / 8) (5 / 8) := by
  rw [view_between]
  norm_num [window]

/-- Rounding a window at radius `0` finds the cell of its envelope. -/
private theorem view_round_zero {m : ℕ} (t : Grid m) (w : Grid 1) :
    view t.real (roundCell t w ⟨0, le_rfl⟩ between) = t.real.envelope (view w.real between) := by
  rw [roundCell_spec, eps_zero, thicken_zero]

/-- The cell of the critical grid whose rows give the values at the window. -/
private def windowCell : Cell fine.1 := roundCell fine.2 window ⟨0, le_rfl⟩ between

private theorem windowCell_spec :
    view fine.2.real windowCell = fine.2.real.envelope (ioo (1 / 8) (5 / 8)) := by
  rw [windowCell, view_round_zero, view_window]

private theorem half_mem : gauge.real.value 1 ∈ ioo (1 / 8) (5 / 8) := by
  rw [Grid.real_value, gauge_one, mem_ioo]
  norm_num

private theorem thick_window :
    thicken (eps rad) (ioo (1 / 8) (5 / 8)) = ioo (-(5 / 8)) (11 / 8) := by
  rw [thicken_ioo (by norm_num), rad_val]
  norm_num

private theorem zero_mem : gauge.real.value 0 ∈ thicken (eps rad) (ioo (1 / 8) (5 / 8)) := by
  rw [thick_window, Grid.real_value, gauge_zero, mem_ioo]
  norm_num

private theorem half_mem' : gauge.real.value 1 ∈ thicken (eps rad) (ioo (1 / 8) (5 / 8)) :=
  le_thicken _ _ half_mem

/-- The class of the label `v` at the height `1/2`, in an interval around that height. -/
private def atHalf (X : Merge 2) (v : Fin (X.size 1)) {I : OpenInterval}
    (h : gauge.real.value 1 ∈ I) : Parts gauge.real X.layers I :=
  Quot.mk link ⟨.inl ⟨1, v⟩, (support_inl_le_envelope_iff gauge.real X.layers 1 v).2 h⟩

/-- The class of the label `v` at the height `0`, in an interval around that height. -/
private def atZero (X : Merge 2) (v : Fin (X.size 0)) {I : OpenInterval}
    (h : gauge.real.value 0 ∈ I) : Parts gauge.real X.layers I :=
  Quot.mk link ⟨.inl ⟨0, v⟩, (support_inl_le_envelope_iff gauge.real X.layers 0 v).2 h⟩

/-- The two branches of `later` are distinct in the window. -/
private theorem later_distinct :
    atHalf later (0 : Fin 2) half_mem ≠ atHalf later (1 : Fin 2) half_mem := by
  refine mt (linkedBit_iff_of_view_eq gauge later.layers
    (c := roundCell gauge window ⟨0, le_rfl⟩ between)
    (by rw [view_round_zero, view_window]) _ _).2 ?_
  decide +kernel

/-- They are still distinct in the window thickened by `3/4`. -/
private theorem later_distinct_thick :
    atZero later (0 : Fin 2) zero_mem ≠ atZero later (1 : Fin 2) zero_mem := by
  refine mt (linkedBit_iff_of_view_eq gauge later.layers
    (c := roundCell gauge window rad between)
    (by rw [roundCell_spec, view_window]) _ _).2 ?_
  decide +kernel

private theorem rows_fst : rows.1.1 = (tableEquiv (adequate_around gauge rad)).symm
    (follow (eps rad) rad_val.ge).cosheaf.φ := by
  rw [rows, tablesEquiv_apply, matching]

private theorem rows_snd : rows.1.2 = (tableEquiv (adequate_around gauge rad)).symm
    (SetInterleaving.cosheaf (follow (eps rad) rad_val.ge).symm).φ := by
  rw [rows, tablesEquiv_apply, matching, SetInterleaving.cosheaf_symm]
  rfl

/-- The row of `soon` at the window: the merged label goes to the first branch of `later`. -/
private theorem row_soon :
    applyAt (adequate_around gauge rad) rows.1.1 (ioo (1 / 8) (5 / 8))
      (atHalf soon (0 : Fin 1) half_mem) = atZero later (0 : Fin 2) zero_mem := by
  rw [rows_fst]
  refine row_vertex (follow (eps rad) rad_val.ge) (by norm_num) _ _ half_mem zero_mem ?_ ?_
  · rw [Grid.real_value, gauge_zero, rad_val]
    norm_num
  · rw [follow_toFun]
    rfl

/-- The row of `later` at the window: its two distinct branches go to the one label of `soon`. -/
private theorem row_later (v : Fin 2) :
    applyAt (adequate_around gauge rad) rows.1.2 (ioo (1 / 8) (5 / 8))
      (atHalf later v half_mem) = atHalf soon (0 : Fin 1) half_mem' := by
  have hb : gauge.real.value 1 < 5 / 8 + (eps rad : ℝ) := by
    rw [Grid.real_value, gauge_one, rad_val]
    norm_num
  rw [rows_snd]
  refine row_vertex (follow (eps rad) rad_val.ge).symm (by norm_num) _ _ half_mem half_mem' hb ?_
  exact soon_eq (two_le_stage.2 (by rw [rad_val]; norm_num)) _ _

/-- The same rows, read in the table itself at the cell `windowCell`. -/
private theorem run_window (v : Fin 2) :
    rows.1.1.run windowCell (push _ _ ((fine.2.real.le_envelope _).trans windowCell_spec.ge)
        (atHalf soon (0 : Fin 1) half_mem)) =
      push _ _ (thicken_mono ((fine.2.real.le_envelope _).trans windowCell_spec.ge))
        (atZero later (0 : Fin 2) zero_mem) ∧
    rows.1.2.run windowCell (push _ _ ((fine.2.real.le_envelope _).trans windowCell_spec.ge)
        (atHalf later v half_mem)) =
      push _ _ (thicken_mono ((fine.2.real.le_envelope _).trans windowCell_spec.ge))
        (atHalf soon (0 : Fin 1) half_mem') :=
  ⟨(applyAt_eq_iff _ _ windowCell_spec _ _).1 row_soon,
    (applyAt_eq_iff _ _ windowCell_spec _ _).1 (row_later v)⟩

/-! ### Radius zero at a critical height -/

/-- Three branches from the height `0`; the first two merge at `1/2`. -/
private def fork : Merge 2 where
  size := ![3, 2, 1]
  step
    | 0 => (![0, 0, 1] : Fin 3 → Fin 2)
    | 1 => (![0, 0] : Fin 2 → Fin 1)
  root := rfl

/-- The same shape with other labels: the last two branches merge at `1/2`. -/
private def spoon : Merge 2 where
  size := ![3, 2, 1]
  step
    | 0 => (![0, 1, 1] : Fin 3 → Fin 2)
    | 1 => (![0, 0] : Fin 2 → Fin 1)
  root := rfl

/-- The relabelling from `fork` to `spoon`: the branches `0`, `1`, `2` become `1`, `2`, `0`. -/
private def relabel : (i : Fin 4) → Fin (width fork i) → Fin (width spoon i)
  | 0 => (![] : Fin 0 → Fin 0)
  | 1 => (![1, 2, 0] : Fin 3 → Fin 3)
  | 2 => (![1, 0] : Fin 2 → Fin 2)
  | 3 => (![0] : Fin 1 → Fin 1)

/-- The inverse relabelling. -/
private def relabelBack : (i : Fin 4) → Fin (width spoon i) → Fin (width fork i)
  | 0 => (![] : Fin 0 → Fin 0)
  | 1 => (![2, 0, 1] : Fin 3 → Fin 3)
  | 2 => (![1, 0] : Fin 2 → Fin 2)
  | 3 => (![0] : Fin 1 → Fin 1)

private theorem relabel_advance : ∀ (i j : Fin 4) (h : i ≤ j) (x : Fin (width fork i)),
    relabel j (advance fork h x) = advance spoon h (relabel i x) := by decide

private theorem relabelBack_advance : ∀ (i j : Fin 4) (h : i ≤ j) (x : Fin (width spoon i)),
    relabelBack j (advance spoon h x) = advance fork h (relabelBack i x) := by decide

private theorem relabelBack_relabel : ∀ (i : Fin 4) (x : Fin (width fork i)),
    relabelBack i (relabel i x) = x := by decide

private theorem relabel_relabelBack : ∀ (i : Fin 4) (x : Fin (width spoon i)),
    relabel i (relabelBack i x) = x := by decide

private theorem relabel_square {i j k l : Fin 4} (hij : i ≤ j) (hjl : j ≤ l) (hik : i ≤ k)
    (hkl : k ≤ l) (x : Fin (width fork i)) :
    advance spoon hjl (relabel j (advance fork hij x)) =
      advance spoon hkl (advance spoon hik (relabel i x)) := by
  rw [relabel_advance]
  exact (advance_trans spoon hij hjl _).trans (advance_trans spoon hik hkl _).symm

private theorem relabelBack_square {i j k l : Fin 4} (hij : i ≤ j) (hjl : j ≤ l) (hik : i ≤ k)
    (hkl : k ≤ l) (x : Fin (width spoon i)) :
    advance fork hjl (relabelBack j (advance spoon hij x)) =
      advance fork hkl (advance fork hik (relabelBack i x)) := by
  rw [relabelBack_advance]
  exact (advance_trans fork hij hjl _).trans (advance_trans fork hik hkl _).symm

private theorem relabel_round {i j k : Fin 4} (hij : i ≤ j) (hjk : j ≤ k)
    (x : Fin (width fork i)) :
    advance fork hjk (relabelBack j (advance spoon hij (relabel i x))) =
      advance fork (hij.trans hjk) x := by
  rw [relabelBack_advance, relabelBack_relabel, advance_trans fork hij hjk]

private theorem relabelBack_round {i j k : Fin 4} (hij : i ≤ j) (hjk : j ≤ k)
    (x : Fin (width spoon i)) :
    advance spoon hjk (relabel j (advance fork hij (relabelBack i x))) =
      advance spoon (hij.trans hjk) x := by
  rw [relabel_advance, relabel_relabelBack, advance_trans spoon hij hjk]

private theorem stage_le_add (t : ℝ) (ε : ℝ≥0) :
    stage gauge .strict t ≤ stage gauge .strict (t + ε) :=
  stage_mono _ _ (le_add_of_nonneg_right ε.coe_nonneg)

/-- The relabelling, followed by the tree map. -/
private noncomputable def rename (ε : ℝ≥0) (t : ℝ) (x : (tree gauge fork .strict).obj t) :
    (tree gauge spoon .strict).obj (t + ε) :=
  advance spoon (stage_le_add t ε) (relabel _ x)

/-- The inverse relabelling, followed by the tree map. -/
private noncomputable def renameBack (ε : ℝ≥0) (t : ℝ) (y : (tree gauge spoon .strict).obj t) :
    (tree gauge fork .strict).obj (t + ε) :=
  advance fork (stage_le_add t ε) (relabelBack _ y)

private theorem rename_natural (ε : ℝ≥0) {s t : ℝ} (h : s ≤ t)
    (x : (tree gauge fork .strict).obj s) :
    rename ε t ((tree gauge fork .strict).map (homOfLE h) x) =
      (tree gauge spoon .strict).map (homOfLE (add_le_add_left h _)) (rename ε s x) :=
  relabel_square (stage_mono _ _ h) _ _ (stage_mono _ _ (add_le_add_left h _)) x

private theorem renameBack_natural (ε : ℝ≥0) {s t : ℝ} (h : s ≤ t)
    (y : (tree gauge spoon .strict).obj s) :
    renameBack ε t ((tree gauge spoon .strict).map (homOfLE h) y) =
      (tree gauge fork .strict).map (homOfLE (add_le_add_left h _)) (renameBack ε s y) :=
  relabelBack_square (stage_mono _ _ h) _ _ (stage_mono _ _ (add_le_add_left h _)) y

/-- The relabelling, followed by the tree maps, is an interleaving at every radius. -/
private noncomputable def renamed (ε : ℝ≥0) :
    SetInterleaving ε (tree gauge fork .strict) (tree gauge spoon .strict) :=
  .ofPointwise (rename ε) (renameBack ε) (rename_natural ε) (renameBack_natural ε)
    (fun _ x => relabel_round _ _ x) (fun _ y => relabelBack_round _ _ y)

private theorem renamed_toFun (ε : ℝ≥0) : (renamed ε).toFun = rename ε :=
  SetInterleaving.ofPointwise_toFun _ (renameBack ε) (rename_natural ε) (renameBack_natural ε) _ _

/-- The radius `0`. -/
private abbrev still : Radius := ⟨0, le_rfl⟩

private theorem fork_spoon_zero (b : Cut) : TreeAt gauge fork spoon b 0 := by
  rw [← eps_zero, treeAt_iff, ← treeAt_strict_iff]
  exact ⟨renamed (eps still)⟩

/-- The table of `renamed` from `fork` to `spoon` at the radius `0`. -/
private noncomputable def zeroTable : Table gauge.real (around gauge still).2.real fork.layers
    spoon.layers (eps still) :=
  (tablesEquiv (adequate_around gauge still) (adequate_around (around gauge still).2 still)
    (renamed (eps still)).cosheaf).1.1

/-- At the radius `0` every row is injective, at every interval. -/
private theorem zeroTable_injective (I : OpenInterval) :
    Function.Injective (applyAt (adequate_around gauge still) zeroTable I) := by
  intro x y h
  have q := adequate_around (around gauge still).2 still
  have hr := (tablesEquiv (adequate_around gauge still) q
    (renamed (eps still)).cosheaf).2.1.applyAt_applyAt q I
  have hxy := (hr x).symm.trans ((congrArg _ h).trans (hr y))
  have hE : gauge.real.envelope I =
      gauge.real.envelope (thicken (eps still) (thicken (eps still) I)) := by
    rw [eps_zero, thicken_zero, thicken_zero]
  rw [← moveEq_eq_push _ _ hE, ← moveEq_eq_push _ _ hE] at hxy
  exact (moveEq _ _ hE).injective hxy

/-- At a window around the critical height `1/2` the merged label `0` of `fork` goes to the merged
label `1` of `spoon`. -/
private theorem zeroTable_half :
    applyAt (adequate_around gauge still) zeroTable (ioo (1 / 8) (5 / 8))
      (atHalf fork (0 : Fin 2) half_mem) =
      atHalf spoon (1 : Fin 2) (le_thicken (eps still) _ half_mem) := by
  have hb : gauge.real.value 1 < 5 / 8 + (eps still : ℝ) :=
    (mem_ioo.1 half_mem).2.trans_le (le_add_of_nonneg_right (eps still).coe_nonneg)
  rw [zeroTable, tablesEquiv_apply]
  refine row_vertex (renamed (eps still)) (by norm_num) _ _ half_mem
    (le_thicken (eps still) _ half_mem) hb ?_
  have hs : relabel (Fin.succ 1) (0 : Fin 2) = (1 : Fin 2) := rfl
  rw [renamed_toFun]
  refine (congrArg (advance spoon (stage_le_add _ _)) (relabel_advance _ _ _ _)).trans ?_
  exact (advance_trans spoon _ _ _).trans (congrArg (advance spoon _) hs)

/-- The class of the arc that starts at the branch `v` at the height `0`, in an interval that
meets the gap above that height. -/
private def onArc (X : Merge 2) (v : Fin (X.size 0)) {I : OpenInterval}
    (h : ∃ t ∈ I, t ∈ gauge.real.K 0) : Parts gauge.real X.layers I :=
  Quot.mk link ⟨.inr ⟨0, v⟩, (support_inr_le_envelope_iff gauge.real X.layers 0 v).2 h⟩

private theorem quarter_mem : (1 / 4 : ℝ) ∈ gauge.real.K 0 := by
  rw [CriticalValues.mem_K]
  exact ⟨gauge_zero.trans_lt (by norm_num), lt_of_lt_of_eq (by norm_num) gauge_one.symm⟩

private theorem gap_half : ∃ t ∈ ioo (1 / 8) (5 / 8), t ∈ gauge.real.K 0 :=
  ⟨1 / 4, mem_ioo.2 (by norm_num), quarter_mem⟩

private theorem gap_low : ∃ t ∈ ioo (1 / 8) (3 / 8), t ∈ gauge.real.K 0 :=
  ⟨1 / 4, mem_ioo.2 (by norm_num), quarter_mem⟩

/-- The window `(1/8, 3/8)`, which contains no critical height. -/
private def lowWindow : Grid 1 := ⟨![1 / 8, 3 / 8], by decide +kernel⟩

private theorem view_lowWindow : view lowWindow.real between = ioo (1 / 8) (3 / 8) := by
  rw [view_between]
  norm_num [lowWindow]

/-- Around the critical height the rows of the first two branches agree and the third differs. -/
private theorem zeroTable_rows_half :
    applyAt (adequate_around gauge still) zeroTable _ (onArc fork (0 : Fin 3) gap_half) =
        applyAt (adequate_around gauge still) zeroTable _ (onArc fork (1 : Fin 3) gap_half) ∧
      applyAt (adequate_around gauge still) zeroTable _ (onArc fork (0 : Fin 3) gap_half) ≠
        applyAt (adequate_around gauge still) zeroTable _ (onArc fork (2 : Fin 3) gap_half) := by
  have hc : view gauge.real (roundCell gauge window still between) =
      gauge.real.envelope (ioo (1 / 8) (5 / 8)) := by
    rw [view_round_zero, view_window]
  refine ⟨congrArg _ ((linkedBit_iff_of_view_eq gauge fork.layers hc _ _).1 ?_),
    (zeroTable_injective _).ne (mt (linkedBit_iff_of_view_eq gauge fork.layers hc _ _).2 ?_)⟩ <;>
  decide +kernel

/-- Below the critical height the rows of the first two branches differ. -/
private theorem zeroTable_rows_low :
    applyAt (adequate_around gauge still) zeroTable _ (onArc fork (0 : Fin 3) gap_low) ≠
      applyAt (adequate_around gauge still) zeroTable _ (onArc fork (1 : Fin 3) gap_low) := by
  refine (zeroTable_injective _).ne (mt (linkedBit_iff_of_view_eq gauge fork.layers
    (c := roundCell gauge lowWindow still between)
    (by rw [view_round_zero, view_lowWindow]) _ _).2 ?_)
  decide +kernel

/-! ### Evaluation -/

/-- The two endpoint positions of a cell. -/
private def positions {n : ℕ} (c : Cell n) : Option (ℕ × ℕ) :=
  c.map fun p => (p.1.1.val, p.1.2.val)

-- A list that packs and one that does not.
#guard decide (Packs parcels 2 7)
#guard !decide (Packs bulky 2 7)
-- The same parcels do not fill seven vans of size two.
#guard !decide (Packs parcels 7 2)
-- The units of the parcels carry the position of their parcel, those of the vans their van.
#guard (List.ofFn (blocks parcels).group).map Fin.val = [0, 0, 1, 2, 2, 2, 2, 2, 3, 3, 4, 4, 4, 4]
#guard (List.ofFn (bins 2 7).group).map Fin.val = [0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1]
-- The levels of the critical grids of radius `3/4` and `0`, and the size of the test grid.
#guard List.ofFn fine.2.q = [-3 / 4, -1 / 4, 0, 1 / 2, 3 / 4, 5 / 4, 3 / 2, 9 / 4]
#guard List.ofFn (around gauge still).2.q = [0, 1 / 2, 3 / 2]
#guard finer.1 + 1 = 12
-- The cells found for the window; the empty cell stays empty.
#guard positions windowCell = some (3, 5)
#guard positions (roundCell gauge window rad between) = some (0, 3)
#guard positions (roundCell gauge window rad none) = none
end TDA.Reeb.Complexity
