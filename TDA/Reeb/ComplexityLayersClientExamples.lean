import Mathlib.Combinatorics.SimpleGraph.Finite
import TDA.Reeb.Complexity.FlagsSimpleGraph
import TDA.Reeb.Complexity.Reach
import TDA.Reeb.Complexity.Subdivision
import TDA.Reeb.Complexity.TokenEquiv
import TDA.Reeb.ConstructiblePerturbation
import TDA.Reeb.HeightMapPair
import TDA.Reeb.IntervalTranslation

/-!
# Using Reeb layers, flag graphs and reachability from outside the library

One layer diagram, a circle with two arms, is placed on two rational grids that share only the
height `1`, and its two versions are compared on the union grid. A second diagram on the upper grid
is shown not to be interleaved with the first one below radius `1`. Simple graphs on a client vertex
type are compared through their flag diagrams, and pendant-leaf graphs through `plain_iff`.
Reachability bits decide which points of the realization lie in one component of a window.
-/

set_option autoImplicit false

open CategoryTheory
open scoped NNReal

namespace TDA.Reeb.Complexity

open CylinderPresentation OpenInterval

/-! ### A layer diagram on two grids -/

private def lowGrid : Grid 2 where
  q := ![0, 1, 3]
  increasing := by decide +kernel

private def highGrid : Grid 2 where
  q := ![-(1 / 2), 1, 4]
  increasing := by decide +kernel

/-- Two arcs from the bottom vertex to the middle vertex, then one arc to each of two tops. -/
private def armed : Layers 2 where
  verts := ![1, 1, 2]
  arcs := ![2, 2]
  left := fun e => match e with
    | ⟨0, _⟩ => fun _ => (0 : Fin 1)
    | ⟨1, _⟩ => fun _ => (0 : Fin 1)
  right := fun e => match e with
    | ⟨0, _⟩ => fun _ => (0 : Fin 1)
    | ⟨1, _⟩ => fun z => z

/-- The diagram `armed` with its two tops identified. -/
private def closed : Layers 2 where
  verts := ![1, 1, 1]
  arcs := ![2, 2]
  left := fun e => match e with
    | ⟨0, _⟩ => fun _ => (0 : Fin 1)
    | ⟨1, _⟩ => fun _ => (0 : Fin 1)
  right := fun e => match e with
    | ⟨0, _⟩ => fun _ => (0 : Fin 1)
    | ⟨1, _⟩ => fun _ => (0 : Fin 1)

private def common : Σ k, Grid k := unionGrid lowGrid highGrid

private theorem low_extends : Extends lowGrid common.2 := unionGrid_extends_left _ _

private theorem high_extends : Extends highGrid common.2 := unionGrid_extends_right _ _

private def lowSplit : Layers common.1 := splitLayers lowGrid common.2 low_extends armed

private def highSplit : Layers common.1 := splitLayers highGrid common.2 high_extends armed

private def closedSplit : Layers common.1 := splitLayers highGrid common.2 high_extends closed

-- The height `1` occurs in both grids and once in the union: five levels, not six.
example : List.ofFn common.2.q = [-(1 / 2), 0, 1, 3, 4] := by decide +kernel

example : common.1 + 1 < 2 + 2 + 2 := by decide +kernel

example : common.1 + 1 ≤ 2 + 2 + 2 := unionGrid_length_le lowGrid highGrid

example : List.ofFn lowSplit.verts = [0, 1, 1, 2, 0] ∧ List.ofFn lowSplit.arcs = [0, 2, 2, 0] := by
  decide +kernel

example : List.ofFn highSplit.verts = [1, 2, 1, 2, 2] ∧
    List.ofFn highSplit.arcs = [2, 2, 2, 2] := by
  decide +kernel

private theorem armed_size : (∑ i, armed.verts i) + ∑ e, armed.arcs e = 8 := by decide

example (j : Fin (common.1 + 1)) : highSplit.verts j ≤ 8 :=
  (splitLayers_verts_le _ _ _ _ j).trans armed_size.le

example (j : Fin common.1) : highSplit.arcs j ≤ 8 :=
  (splitLayers_arcs_le _ _ _ _ j).trans armed_size.le

/-- The block sizes over the common grid for an arbitrary diagram on the lower grid. -/
private theorem low_sizes (L : Layers 2) :
    (splitLayers lowGrid common.2 low_extends L).verts ⟨0, by decide +kernel⟩ = 0 ∧
    (splitLayers lowGrid common.2 low_extends L).verts ⟨2, by decide +kernel⟩ = L.verts 1 ∧
    (splitLayers lowGrid common.2 low_extends L).arcs ⟨1, by decide +kernel⟩ = L.arcs 0 ∧
    (splitLayers lowGrid common.2 low_extends L).arcs ⟨3, by decide +kernel⟩ = 0 :=
  ⟨splitLayers_verts_of_outside _ _ _ _ (.inl (by decide +kernel)),
    splitLayers_verts_of_eq _ _ _ _ (by decide +kernel),
    splitLayers_arcs_of_subset_gap _ _ _ _ (by decide +kernel) (by decide +kernel),
    splitLayers_arcs_of_outside _ _ _ _ (.inr (by decide +kernel))⟩

/-- An old arc contributes one vertex at the height `0`, which is new for the upper grid. -/
private theorem high_size (L : Layers 2) :
    (splitLayers highGrid common.2 high_extends L).verts ⟨1, by decide +kernel⟩ = L.arcs 0 :=
  splitLayers_verts_of_mem_gap _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem levels_dist : dist lowGrid.real.value highGrid.real.value ≤ 1 := by
  refine (dist_pi_le_iff zero_le_one).2 fun i => ?_
  rw [Grid.real_value, Grid.real_value, Real.dist_eq]
  fin_cases i <;> norm_num [lowGrid, highGrid, abs_le]

/-- Moving the levels by at most `1` gives an interleaving of the two component cosheaves. -/
private noncomputable def armedInterleaving {ε : ℝ≥0} (hε : 1 ≤ ε) :
    Interleaving ε (armed.data.toCosheaf lowGrid.real) (armed.data.toCosheaf highGrid.real) :=
  (HeightMapPair.ofUniformBound (fun x =>
    ((ofFiniteData armed.data).abs_height_sub_height_levelMap_le lowGrid.real highGrid.real x).trans
      (levels_dist.trans (by exact_mod_cast hε)))).interleaving.isoRight
    (intervalComponentsOver.mapIso
      ((ofFiniteData armed.data).levelOverIso lowGrid.real highGrid.real))

private theorem high_nonempty (L : Layers 2) (v : Fin (L.verts 2)) {ε : ℝ≥0} (hε : ε < 1) :
    Nonempty ((L.data.toCosheaf highGrid.real).obj (ioi (3 + ε))) := by
  have h : highGrid.real.value 2 ∈ ioi (3 + ε) := by
    have : (ε : ℝ) < 1 := by exact_mod_cast hε
    rw [Grid.real_value, mem_ioi]
    norm_num [highGrid]
    linarith
  exact ⟨partsEquiv _ _ _
    (Quot.mk link ⟨.inl ⟨2, v⟩, (support_inl_le_envelope_iff _ _ 2 _).2 h⟩)⟩

private theorem low_isEmpty (ε : ℝ≥0) :
    IsEmpty ((armed.data.toCosheaf lowGrid.real).obj (thicken ε (ioi (3 + ε)))) := by
  have hle (i : Fin 3) : lowGrid.real.value i ≤ 3 := by
    rw [Grid.real_value]
    fin_cases i <;> norm_num [lowGrid]
  rw [thicken_ioi, add_sub_cancel_right]
  refine ⟨fun c => ?_⟩
  obtain ⟨⟨⟨i, v⟩ | ⟨e, z⟩, hx⟩, -⟩ := Quot.exists_rep ((partsEquiv _ _ _).symm c)
  · exact ((support_inl_le_envelope_iff _ _ i v).1 hx).not_ge (hle i)
  · obtain ⟨t, ht, hK⟩ := (support_inr_le_envelope_iff _ _ e z).1 hx
    exact (mem_ioi.1 ht).not_ge ((lowGrid.real.mem_K.1 hK).2.le.trans (hle _))

/-- On the common grid the two subdivisions are interleaved exactly from the radius `1` on. -/
private theorem split_reebAt_iff (ε : ℝ≥0) :
    ReebAt common.2 lowSplit highSplit ε ↔ 1 ≤ ε := by
  constructor
  · intro h
    obtain ⟨i⟩ := (splitReebAt_iff low_extends high_extends armed armed ε).1 h
    by_contra hε
    exact (Interleaving.isEmpty_of_nonempty_of_isEmpty
      (high_nonempty armed (0 : Fin 2) (not_le.1 hε))
      (low_isEmpty ε)).false i.symm
  · exact fun hε => (splitReebAt_iff low_extends high_extends armed armed ε).2
      ⟨armedInterleaving hε⟩

/-- Two different diagrams on the two grids: no radius below `1` interleaves them, since only the
upper one reaches the height `4`. -/
private theorem two_diagrams {ε : ℝ≥0} (h : ReebAt common.2 lowSplit closedSplit ε) : 1 ≤ ε := by
  obtain ⟨i⟩ := (splitReebAt_iff low_extends high_extends armed closed ε).1 h
  by_contra hε
  exact (Interleaving.isEmpty_of_nonempty_of_isEmpty
    (high_nonempty closed (0 : Fin 1) (not_le.1 hε)) (low_isEmpty ε)).false i.symm

/-- The predicate on the subdivisions bounds the distance of the original cosheaves. -/
private theorem original_distance_le {ε : ℝ≥0}
    (h : ReebAt common.2 lowSplit highSplit ε) :
    interleavingDistance (armed.data.toCosheaf lowGrid.real)
      (armed.data.toCosheaf highGrid.real) ≤ ε :=
  interleavingDistance_le_of_nonempty ((splitReebAt_iff low_extends high_extends armed armed ε).1 h)

example : interleavingDistance (armed.data.toCosheaf lowGrid.real)
    (armed.data.toCosheaf highGrid.real) ≤ (1 : ℝ≥0) :=
  original_distance_le ((split_reebAt_iff 1).2 le_rfl)

/-- The subdivisions are also interleaved as graphs, at the same radius. -/
private theorem split_geometric : Nonempty (RGraph.GeometricInterleaving 1
    ((RGraph.toRGraph common.2.real).obj lowSplit.data)
    ((RGraph.toRGraph common.2.real).obj highSplit.data)) :=
  (reebAt_iff _ _ _ _).1 ((split_reebAt_iff 1).2 le_rfl)

/-- A positive radius is needed, so the original realizations are not isomorphic over `ℝ`. -/
private theorem realizations_not_iso :
    IsEmpty (RGraph.toOver lowGrid.real armed.data ≅ RGraph.toOver highGrid.real armed.data) := by
  refine ⟨fun i => ?_⟩
  have h : ReebAt common.2 lowSplit highSplit 0 :=
    (splitReebAt_iff low_extends high_extends armed armed 0).2
      ⟨(Interleaving.refl 0 _).isoRight (intervalComponentsOver.mapIso i)⟩
  exact not_lt_of_ge ((split_reebAt_iff 0).1 h) zero_lt_one

example : ¬ IsoYes common.2 lowSplit highSplit := fun h =>
  not_nonempty_iff.2 realizations_not_iso
    ((splitIsoYes_iff low_extends high_extends armed armed).1 h)

/-! ### Simple graphs through their flag diagrams -/

/-- The vertices of the first graph: `none` is its centre. -/
private abbrev Stop := Option (Fin 3)

/-- Three spokes at `none`. -/
private abbrev star : SimpleGraph Stop where
  Adj a b := (a = none ∧ b ≠ none) ∨ (b = none ∧ a ≠ none)
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

/-- The star with its centre at the position `2`. -/
private abbrev shifted : SimpleGraph (Fin 4) where
  Adj a b := (a = 2 ∧ b ≠ 2) ∨ (b = 2 ∧ a ≠ 2)
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

/-- The path `0 - 1 - 2 - 3`, with as many vertices and edges as `star`. -/
private abbrev line : SimpleGraph (Fin 4) where
  Adj a b := a.val + 1 = b.val ∨ b.val + 1 = a.val
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

private def stopPosition : Stop ≃ Fin 4 where
  toFun a := a.elim 0 Fin.succ
  invFun := ![none, some 0, some 1, some 2]
  left_inv := by decide
  right_inv := by decide

private def starTable : Adj 4 := .ofSimpleGraph star stopPosition

private def shiftedTable : Adj 4 := .ofSimpleGraph shifted (.refl _)

private def lineTable : Adj 4 := .ofSimpleGraph line (.refl _)

example : edgePairs starTable = [(0, 1), (0, 2), (0, 3)] ∧
    edgePairs shiftedTable = [(0, 2), (1, 2), (2, 3)] ∧
    edgePairs lineTable = [(0, 1), (1, 2), (2, 3)] := by decide

-- All three flag diagrams have block sizes `4, 3` and `6`.
example : (flags starTable).verts 0 = 4 ∧ (flags starTable).verts 1 = 3 ∧
    (flags starTable).arcs 0 = 6 ∧ (flags lineTable).verts 1 = 3 ∧
    (flags lineTable).arcs 0 = 6 := by
  rw [flags_verts_zero, flags_verts_one, flags_arcs, flags_verts_one, flags_arcs]
  decide

/-- From a flag-diagram isomorphism to an adjacency-preserving bijection. -/
private theorem same_adjacency (h : IsoYes levels01 (flags starTable) (flags shiftedTable)) :
    ∃ p : Stop ≃ Fin 4, ∀ a b, shifted.Adj (p a) (p b) ↔ star.Adj a b := by
  obtain ⟨i⟩ := (flags_ofSimpleGraph_iff star shifted stopPosition (.refl _)).1 h
  exact ⟨i.toEquiv, fun _ _ => i.map_rel_iff⟩

private def starToShifted : star ≃g shifted where
  toFun a := a.elim 2 ![0, 1, 3]
  invFun := ![some 0, some 1, none, some 2]
  left_inv := by decide
  right_inv := by decide
  map_rel_iff' := by decide +revert

/-- From a graph isomorphism to a flag-diagram isomorphism. -/
private theorem star_shifted_flags : IsoYes levels01 (flags starTable) (flags shiftedTable) :=
  (flags_ofSimpleGraph_iff star shifted stopPosition (.refl _)).2 ⟨starToShifted⟩

example : SameAdj starTable.bit shiftedTable.bit := (flags_iff _ _).1 star_shifted_flags

example : ∃ p : Stop ≃ Fin 4, ∀ a b, shifted.Adj (p a) (p b) ↔ star.Adj a b :=
  same_adjacency star_shifted_flags

/-- Equal block sizes do not make the diagrams isomorphic: no vertex of `line` has degree `3`. -/
private theorem star_line_flags : ¬ IsoYes levels01 (flags starTable) (flags lineTable) := by
  rw [starTable, lineTable, flags_ofSimpleGraph_iff]
  rintro ⟨i⟩
  have h3 : star.degree none = 3 := by decide
  have hle : ∀ v, line.degree v ≤ 2 := by decide
  exact absurd ((i.degree_eq none).trans h3) (by have := hle (i none); omega)

/-! ### Pendant-leaf graphs as simple graphs -/

/-- The pendant-leaf graph of a layer diagram, as a client simple graph. -/
private abbrev leafGraph {n : ℕ} (L : Layers n) : SimpleGraph (Node L) where
  Adj x y := plain L x y = true
  symm := ⟨fun x y h => (plain_symm L y x).trans h⟩
  loopless := ⟨fun x h => Bool.false_ne_true ((plain_loopless L x).symm.trans h)⟩

private theorem leafGraph_iff {n : ℕ} (g : Grid n) (L N : Layers n) :
    Nonempty (leafGraph L ≃g leafGraph N) ↔ IsoYes g L N :=
  (sameAdj_iff_nonempty_iso (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl)).symm.trans (plain_iff g L N)

private theorem armed_closed : IsEmpty (leafGraph armed ≃g leafGraph closed) := by
  refine ⟨fun i => ?_⟩
  obtain ⟨f, hv, -⟩ := (isoYes_iff_bijective lowGrid armed closed).1
    ((leafGraph_iff lowGrid armed closed).1 ⟨i⟩)
  have h := Fintype.card_of_bijective (hv 2)
  exact absurd h (by decide)

/-- The listed edges are exactly the adjacent pairs in list order. -/
private theorem listed_edge (i j : Fin (nodes armed).length) :
    (i, j) ∈ plainEdges armed ↔
      i < j ∧ (leafGraph armed).Adj (nodeEquiv armed i) (nodeEquiv armed j) :=
  mem_plainEdges armed i j

example : (tokens armed).length = 8 ∧ (nodes armed).length ≤ (2 * 2 + 3) * 8 :=
  ⟨by decide, (nodes_length_le armed).trans (by decide)⟩

/-! ### Components of a window through reachability bits -/

private def loopArc (z : Fin 2) : Token armed := .inr ⟨0, z⟩

private def top (v : Fin 2) : Token armed := .inl ⟨2, v⟩

/-- The gap window `(0, 1)`. -/
private def gapCell : Cell 2 := some ⟨(1, 2), by decide⟩

/-- The window `(0, 3)`, which contains the middle vertex. -/
private def starCell : Cell 2 := some ⟨(1, 3), by decide⟩

example : linkedBit lowGrid armed gapCell (loopArc 0) (loopArc 1) = false ∧
    linkedBit lowGrid armed starCell (loopArc 0) (loopArc 1) = true ∧
    linkedBit lowGrid armed starCell (top 0) (top 1) = false := by decide +kernel

private theorem starCell_view : view lowGrid.real starCell = ioo 0 3 := by
  refine (view_level lowGrid.real (i := 0) (j := 2) (by decide)).trans ?_
  rw [Grid.real_value, Grid.real_value]
  norm_num [lowGrid]

private theorem gapCell_view : view lowGrid.real gapCell = ioo 0 1 := by
  refine (view_level lowGrid.real (i := 0) (j := 1) (by decide)).trans ?_
  rw [Grid.real_value, Grid.real_value]
  norm_num [lowGrid]

/-- The height `1/2`, in the first gap. -/
private noncomputable def half : (lowGrid.real.K 0 : Set ℝ) :=
  ⟨1 / 2, lowGrid.real.mem_K.2 (by
    rw [Grid.real_value, Grid.real_value]; norm_num [lowGrid])⟩

/-- The point at height `1/2` on one of the two arcs of the circle. -/
private noncomputable def loopPoint (z : Fin 2) :
    (ofFiniteData armed.data).Realization lowGrid.real :=
  (ofFiniteData armed.data).ofStrip lowGrid.real 0 (z, half)

private abbrev Window (I : OpenInterval) := (ofFiniteData armed.data).heightPreimage lowGrid.real I

/-- The point of the arc `z` in a window that contains the height `1/2`. -/
private noncomputable def loopPointIn (z : Fin 2) {I : OpenInterval} (h : (1 / 2 : ℝ) ∈ I) :
    Window I := ⟨loopPoint z, h⟩

private theorem half_active (z : Fin 2) {I : OpenInterval} (h : (1 / 2 : ℝ) ∈ I) :
    support lowGrid.real armed (loopArc z) ≤ lowGrid.real.envelope I :=
  (support_inr_le_envelope_iff lowGrid.real armed 0 z).2 ⟨half, h, half.2⟩

/-- For a window represented by a cell, the bit decides whether the two points are in one
component. The window itself need not be normalized. -/
private theorem loop_component_iff {c : Cell 2} {I : OpenInterval}
    (hc : view lowGrid.real c = lowGrid.real.envelope I) (h : (1 / 2 : ℝ) ∈ I) (z w : Fin 2) :
    linkedBit lowGrid armed c (loopArc z) (loopArc w) = true ↔
      (ZerothHomotopy.mk (loopPointIn z h) = ZerothHomotopy.mk (loopPointIn w h)) := by
  refine (linkedBit_iff_of_view_eq lowGrid armed hc
    ⟨loopArc z, half_active z h⟩ ⟨loopArc w, half_active w h⟩).trans ?_
  rw [← (partsEquiv lowGrid.real armed I).injective.eq_iff]
  exact Eq.congr (partsEquiv_mk_arc lowGrid.real armed 0 z half h)
    (partsEquiv_mk_arc lowGrid.real armed 0 w half h)

private theorem half_gap : (1 / 2 : ℝ) ∈ ioo 0 1 := by norm_num [mem_ioo]

/-- In the gap window the two points lie in different components. -/
private theorem gap_components_ne :
    ZerothHomotopy.mk (loopPointIn 0 half_gap) ≠ ZerothHomotopy.mk (loopPointIn 1 half_gap) := by
  rw [Ne, ← loop_component_iff (c := gapCell) (by rw [← gapCell_view, view_normal])]
  decide +kernel

/-- The window `(1/3, 2)` does not end at levels; its envelope is `(0, 3)`. -/
private theorem narrow_envelope :
    view lowGrid.real starCell = lowGrid.real.envelope (ioo (1 / 3) 2) := by
  apply le_antisymm
  · refine lowGrid.real.le_envelope_of_hits (fun i hi => ?_) ⟨1, ?_, by norm_num [mem_ioo]⟩
    · rw [starCell_view, Grid.real_value, mem_ioo] at hi
      rw [Grid.real_value, mem_ioo]
      fin_cases i <;> simp_all [lowGrid]
      norm_num
    · rw [starCell_view]
      norm_num [mem_ioo]
  · rw [← view_normal (S := lowGrid.real) starCell]
    refine lowGrid.real.envelope_mono ?_
    rw [starCell_view]
    exact fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩

private theorem half_narrow : (1 / 2 : ℝ) ∈ ioo (1 / 3) 2 := by norm_num [mem_ioo]

/-- Around the middle vertex the two points lie in one component. -/
private theorem narrow_components_eq :
    ZerothHomotopy.mk (loopPointIn 0 half_narrow) =
      ZerothHomotopy.mk (loopPointIn 1 half_narrow) :=
  (loop_component_iff narrow_envelope half_narrow 0 1).1 (by decide +kernel)

private theorem narrow_le_tall : ioo (1 / 3) 2 ≤ ioo 0 4 :=
  fun _ hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩

/-- Along a window inclusion the pushed class is the component of the same point. -/
private theorem push_loop (z : Fin 2) {I J : OpenInterval} (hIJ : I ≤ J) (h : (1 / 2 : ℝ) ∈ I) :
    partsEquiv lowGrid.real armed J
        (push lowGrid.real armed hIJ (Quot.mk link ⟨loopArc z, half_active z h⟩)) =
      ZerothHomotopy.mk (loopPointIn z (hIJ h)) :=
  (partsEquiv_natural lowGrid.real armed hIJ _).trans <|
    (congrArg ((armed.data.toCosheaf lowGrid.real).map (homOfLE hIJ))
      (partsEquiv_mk_arc lowGrid.real armed 0 z half h)).trans
        (intervalComponents_map_mk _ _ _)

/-- The equality in `(1/3, 2)` is carried to the larger window `(0, 4)`. -/
private theorem tall_components_eq :
    ZerothHomotopy.mk (loopPointIn 0 (narrow_le_tall half_narrow)) =
      ZerothHomotopy.mk (loopPointIn 1 (narrow_le_tall half_narrow)) := by
  have h := (linkedBit_iff_of_view_eq lowGrid armed narrow_envelope
    ⟨loopArc 0, half_active 0 half_narrow⟩ ⟨loopArc 1, half_active 1 half_narrow⟩).1
      (by decide +kernel)
  rw [← push_loop 0 narrow_le_tall half_narrow, h, push_loop 1 narrow_le_tall half_narrow]

/-- A true bit stays true in every larger cell; activity comes from the bit itself. -/
private theorem linkedBit_mono {n : ℕ} (g : Grid n) (L : Layers n) {c d : Cell n}
    (hcd : cellLE c d = true) {x y : Token L} (h : linkedBit g L c x y = true) :
    linkedBit g L d x y = true := by
  obtain ⟨hx, hy⟩ := activeBit_of_linkedBit g L c h
  have hle : view g.real c ≤ view g.real d := (cellLE_spec c d).1 hcd
  have he := (linkedBit_iff g L c ⟨x, (activeBit_iff g L c x).1 hx⟩
    ⟨y, (activeBit_iff g L c y).1 hy⟩).1 h
  have hp := congrArg (push g.real L hle) he
  rw [push_mk, push_mk] at hp
  exact (linkedBit_iff g L d ⟨x, _⟩ ⟨y, _⟩).2 hp

/-- The window `(0, ∞)`. -/
private def upperCell : Cell 2 := some ⟨(1, 4), by decide⟩

example : linkedBit lowGrid armed upperCell (loopArc 0) (loopArc 1) = true :=
  linkedBit_mono lowGrid armed (c := starCell) (by decide) (by decide +kernel)

/-- Every point of a window lies in the component named by an active token: its vertex, or the
arc through it. -/
private theorem exists_token {I : OpenInterval} (q : Window I) :
    ∃ x : Active lowGrid.real armed I,
      partsEquiv lowGrid.real armed I (Quot.mk link x) = ZerothHomotopy.mk q := by
  obtain ⟨q, hq⟩ := q
  rcases (ofFiniteData armed.data).exists_rep lowGrid.real q with ⟨i, v, rfl⟩ | ⟨e, ⟨z, t⟩, rfl⟩
  · exact ⟨_, partsEquiv_mk_vertex lowGrid.real armed i v hq⟩
  · exact ⟨_, partsEquiv_mk_arc lowGrid.real armed e z t hq⟩

/-! ### Evaluation

The tops have height `3`, so they are inactive in `(0, 3)` and linked in `(0, ∞)`; an inactive
token is not linked even to itself. -/

#eval common.2.q |> List.ofFn
#eval edgePairs shiftedTable
#eval activeBit lowGrid armed starCell (loopArc 0)
#eval activeBit lowGrid armed starCell (top 0)
#eval linkedBit lowGrid armed upperCell (top 0) (top 1)
#eval linkedBit lowGrid armed gapCell (loopArc 0) (loopArc 1)
#eval linkedBit lowGrid armed starCell (top 0) (top 0)
#eval linkedBit lowGrid armed none (loopArc 0) (loopArc 0)

end TDA.Reeb.Complexity
