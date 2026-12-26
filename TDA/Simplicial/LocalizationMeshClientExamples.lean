import TDA.Simplicial.Localization.Lift

set_option autoImplicit false

/-!
# Client examples for support thresholds and the unit-edge subdivision

The complex `strip` on `Fin 5` consists of the filled triangles `{0, 1, 3}` and `{1, 2, 3}`,
which share the edge `{1, 3}`, and the three edges of the triangle `{2, 3, 4}`, which is not
filled. The weights are `3` on `{1, 3}`, `2` on the two edges at `0` and `1` elsewhere.

* The pentagon `0 → 1 → 2 → 4 → 3 → 0` has weighted support `7`. It is homologous to the
  hollow triangle `{2, 3, 4}` of support `3`, so the budget `3` is met and some filling meets it,
  and any filling within a budget gives attainability back. The budget `0` is not met. The
  quadrilateral `0 → 1 → 2 → 3 → 0` is a boundary and meets the budget `0`.
* In the subdivision with depth `2` the middle segment of `{1, 3}` is a face with vertices
  numbered `7` and `8`. It lies at position `3` of both perimeters, which traverse it in opposite
  directions. The mesh has `95` edges and `60` triangles. The old vertices `1` and `3` no longer
  span an edge, while `2` and `4` do.
* The lift of a cycle takes on that segment the coefficient of `{1, 3}`.
-/

open TDA.Simplicial TDA.Simplicial.Localization

namespace TDA.Simplicial.LocalizationMeshClientExamples

/-! ### The complex, the weights and the cycles -/

private def stripFaces : Finset (Finset (Fin 5)) :=
  {{0}, {1}, {2}, {3}, {4}, {0, 1}, {1, 2}, {2, 3}, {0, 3}, {1, 3}, {2, 4}, {3, 4},
    {0, 1, 3}, {1, 2, 3}}

set_option maxRecDepth 10000 in
private theorem stripFaces_closed :
    ∀ s ∈ stripFaces, ∀ u ∈ s.powerset, u.Nonempty → u ∈ stripFaces := by decide

private def strip : FiniteComplex 5 where
  faces := stripFaces
  nonempty := by decide
  downClosed hs hu hus := stripFaces_closed _ hs _ (Finset.mem_powerset.mpr hus) hu

private def wt (s : Finset (Fin 5)) : ℕ := if s = {1, 3} then 3 else if 0 ∈ s then 2 else 1

private theorem wt_pos (s : Finset (Fin 5)) : 0 < wt s := by
  unfold wt
  split_ifs <;> omega

/-- The chain with coefficient one on the listed edges. -/
private def chain (E : Finset (Finset (Fin 5))) : Chain1 strip :=
  fun e => if e.1 ∈ E then 1 else 0

/-- A list of edges is a cycle when every vertex lies on an even number of them. -/
private theorem chain_mem (E : Finset (Finset (Fin 5)))
    (h : ∀ u ∈ strip.faces, u.card = 1 →
      ∑ s ∈ strip.faces with s.card = 2,
        (if u ⊆ s then if s ∈ E then (1 : F) else 0 else 0) = 0) :
    chain E ∈ Cycle1 strip :=
  (mem_coordinateCycles_binary strip.toPre 0 (chain E)).mpr fun v =>
    (strip.sum_face (d := 1) fun s => if v.1 ⊆ s then if s ∈ E then (1 : F) else 0 else 0).trans
      (h v.1 v.2.1 v.2.2)

private def pentagonEdges : Finset (Finset (Fin 5)) := {{0, 1}, {1, 2}, {2, 4}, {3, 4}, {0, 3}}
private def hollowEdges : Finset (Finset (Fin 5)) := {{2, 3}, {2, 4}, {3, 4}}
private def quadEdges : Finset (Finset (Fin 5)) := {{0, 1}, {1, 2}, {2, 3}, {0, 3}}
private def earEdges : Finset (Finset (Fin 5)) := {{0, 1}, {0, 3}, {1, 3}}

set_option maxRecDepth 10000 in
private def pentagon : Cycle1 strip := ⟨chain pentagonEdges, chain_mem _ (by decide)⟩

set_option maxRecDepth 10000 in
private def hollow : Cycle1 strip := ⟨chain hollowEdges, chain_mem _ (by decide)⟩

set_option maxRecDepth 10000 in
private def quad : Cycle1 strip := ⟨chain quadEdges, chain_mem _ (by decide)⟩

set_option maxRecDepth 10000 in
private def ear : Cycle1 strip := ⟨chain earEdges, chain_mem _ (by decide)⟩

private theorem cost_chain (E : Finset (Finset (Fin 5))) :
    cost strip (fun e => wt e.1) (chain E) =
      ∑ s ∈ strip.faces with s.card = 2,
        if (if s ∈ E then (1 : F) else 0) = 0 then 0 else wt s :=
  strip.sum_face (d := 1) fun s => if (if s ∈ E then (1 : F) else 0) = 0 then 0 else wt s

private theorem cost_pentagon : cost strip (fun e => wt e.1) pentagon.val = 7 :=
  (cost_chain _).trans (by decide)

private theorem cost_hollow : cost strip (fun e => wt e.1) hollow.val = 3 :=
  (cost_chain _).trans (by decide)

/-! ### Workflow 1: classes, budgets and fillings -/

/-- The sum of both filled triangles bounds the quadrilateral. -/
private theorem boundary_both :
    coordinateBoundaryToCycles strip.toPre F 1 (fun _ => 1) = quad := by
  apply Subtype.ext
  funext e
  refine (boundary_apply_binary strip.toPre 1 (fun _ => 1) e).trans
    ((strip.sum_face (d := 2) fun s => if e.1 ⊆ s then (1 : F) else 0).trans ?_)
  have h : ∀ u ∈ strip.faces, u.card = 2 →
      ∑ s ∈ strip.faces with s.card = 3, (if u ⊆ s then (1 : F) else 0) =
        if u ∈ quadEdges then 1 else 0 := by decide
  exact h e.1 e.2.1 e.2.2

private theorem quad_mem : quad ∈ coordinateBoundaries strip.toPre F 1 :=
  (mem_coordinateBoundaries_iff strip.toPre F 1 quad).mpr
    ⟨fun _ => 1, (coordinateBoundaryToCycles_coe strip.toPre F 1 _).symm.trans
      (congrArg Subtype.val boundary_both)⟩

private theorem hollow_sub_pentagon : hollow - pentagon = quad := by
  apply Subtype.ext
  funext e
  have h : ∀ u ∈ strip.faces, u.card = 2 →
      (if u ∈ hollowEdges then (1 : F) else 0) - (if u ∈ pentagonEdges then 1 else 0) =
        if u ∈ quadEdges then 1 else 0 := by decide
  exact h e.1 e.2.1 e.2.2

/-- The hollow triangle and the pentagon have the same class. -/
private theorem same_class :
    (coordinateBoundaries strip.toPre F 1).mkQ hollow =
      (coordinateBoundaries strip.toPre F 1).mkQ pentagon :=
  (Submodule.Quotient.eq _).mpr (hollow_sub_pentagon ▸ quad_mem)

/-- Equality of classes and the support of the hollow triangle meet the budget `3`. -/
private theorem pentagon_three : attainable strip (fun e => wt e.1) pentagon 3 :=
  (attainable_iff_quotient strip _ pentagon 3).mpr ⟨hollow, same_class, cost_hollow.le⟩

/-- The budget `3` yields a filling of the pentagon with residual support at most `3`. -/
private theorem pentagon_filling :
    ∃ x : Face strip.toPre 2 → F,
      cost strip (fun e => wt e.1)
        (pentagon.val + (boundaryMatrix strip.toPre F 1).mulVec x) ≤ 3 :=
  (attainable_iff_filling strip _ pentagon 3).mp pentagon_three

/-- A filling within a budget gives attainability back. -/
private theorem pentagon_recover {k : ℕ} (x : Face strip.toPre 2 → F)
    (hx : cost strip (fun e => wt e.1)
      (pentagon.val + (boundaryMatrix strip.toPre F 1).mulVec x) ≤ k) :
    attainable strip (fun e => wt e.1) pentagon k :=
  (attainable_iff_filling strip _ pentagon k).mpr ⟨x, hx⟩

/-- The pentagon's own support is a budget, and so is the larger number `10`. -/
private theorem pentagon_ten : attainable strip (fun e => wt e.1) pentagon 10 :=
  attainable_mono strip _ (by omega)
    (cost_pentagon ▸ attainable_self strip (fun e => wt e.1) pentagon)

/-- The quadrilateral is a boundary, so it meets the budget `0`. -/
private theorem quad_zero : attainable strip (fun e => wt e.1) quad 0 :=
  (attainable_zero_iff_mem_boundaries strip _ (fun e => wt_pos e.1) quad).mpr quad_mem

/-- The edge `{2, 4}` lies in no filled triangle, so the pentagon is not a boundary and does not
meet the budget `0`. -/
private theorem pentagon_not_zero : ¬ attainable strip (fun e => wt e.1) pentagon 0 := by
  rw [attainable_zero_iff_mem_boundaries strip _ fun e => wt_pos e.1]
  intro hm
  obtain ⟨x, hx⟩ := (mem_coordinateBoundaries_iff strip.toPre F 1 pentagon).mp hm
  have h := congrFun hx ⟨{2, 4}, by decide, by decide⟩
  rw [← coordinateBoundaryToCycles_coe, boundary_apply_binary strip.toPre 1 x] at h
  have hfree : ∀ s ∈ strip.faces, s.card = 3 → ¬ ({2, 4} : Finset (Fin 5)) ⊆ s := by decide
  rw [Finset.sum_eq_zero fun σ _ => ite_eq_right (hfree σ.1 σ.2.1 σ.2.2)] at h
  exact absurd h (by decide)

/-! ### Workflow 2: a segment on the shared edge -/

/-- The subdivision data: the weights above and two private rings in each collar. -/
private def plan : Plan 5 where
  base := strip
  dim := by decide
  weight e := wt e.1
  positive e := wt_pos e.1
  depth := 2
  depth_pos := by omega

private def left : Face plan.base.toPre 2 := ⟨{0, 1, 3}, by decide, by decide⟩
private def right : Face plan.base.toPre 2 := ⟨{1, 2, 3}, by decide, by decide⟩
private def shared : EdgeOf plan.base := ⟨{1, 3}, by decide, by decide⟩

private theorem left_sides : (side plan left 0).1 = {0, 1} ∧ side plan left 1 = shared ∧
    (side plan left 2).1 = {0, 3} := by
  obtain ⟨h0, h1, h2⟩ := triangle_vertices left (a := 0) (b := 1) (c := 3) (by decide)
    (by decide) rfl
  refine ⟨?_, Subtype.ext ?_, ?_⟩
  · rw [side_zero_val, h0, h1]
  · rw [side_one_val, h1, h2]
    rfl
  · rw [side_two_val, h0, h2]

private theorem right_sides : (side plan right 0).1 = {1, 2} ∧ (side plan right 1).1 = {2, 3} ∧
    side plan right 2 = shared := by
  obtain ⟨h0, h1, h2⟩ := triangle_vertices right (a := 1) (b := 2) (c := 3) (by decide)
    (by decide) rfl
  refine ⟨?_, ?_, Subtype.ext ?_⟩
  · rw [side_zero_val, h0, h1]
  · rw [side_one_val, h1, h2]
  · rw [side_two_val, h0, h2]
    rfl

private theorem weight_of_val {e : EdgeOf plan.base} {s : Finset (Fin 5)} (h : e.1 = s) :
    plan.weight e = wt s := congrArg wt h

private theorem left_weights : plan.weight (side plan left 0) = 2 ∧
    plan.weight (side plan left 1) = 3 ∧ plan.weight (side plan left 2) = 2 :=
  ⟨(weight_of_val left_sides.1).trans (by decide),
    (weight_of_val (congrArg Subtype.val left_sides.2.1)).trans (by decide),
    (weight_of_val left_sides.2.2).trans (by decide)⟩

private theorem right_weights : plan.weight (side plan right 0) = 1 ∧
    plan.weight (side plan right 1) = 1 ∧ plan.weight (side plan right 2) = 3 :=
  ⟨(weight_of_val right_sides.1).trans (by decide),
    (weight_of_val right_sides.2.1).trans (by decide),
    (weight_of_val (congrArg Subtype.val right_sides.2.2)).trans (by decide)⟩

private theorem perimeters : perimeter plan left = 7 ∧ perimeter plan right = 5 := by
  obtain ⟨l0, l1, l2⟩ := left_weights
  obtain ⟨r0, r1, r2⟩ := right_weights
  constructor
  · rw [perimeter, l0, l1, l2]
  · rw [perimeter, r0, r1, r2]

/-- The middle of the three segments of the shared edge. -/
private def middle : Fin (plan.weight shared) := ⟨1, by decide⟩

/-- The middle segment is a face of the mesh, by the membership criterion on tags. -/
private theorem middle_mem :
    ({pathVertex plan shared middle.castSucc, pathVertex plan shared middle.succ} :
      Finset (Fin (vertices plan))) ∈ (mesh plan).faces := by
  rw [mem_mesh, Finset.map_insert, Finset.map_singleton]
  simp only [Equiv.coe_toEmbedding, numEquiv_symm_pathVertex]
  rw [← edgeTags_segment]
  exact edgeTags_mem plan _

/-- The tags behind the other vertex maps, read off their numbers. -/
private theorem decoded_tags (v : Fin 5) (p : Fin (perimeter plan left)) (k : Fin 3) :
    (numEquiv plan).symm (oldVertex plan v) = .old v ∧
      (numEquiv plan).symm (perimVertex plan left p) = perimTag plan left p ∧
      (numEquiv plan).symm (ringVertex plan left k p) = ringTag plan left k p ∧
      (numEquiv plan).symm (centerVertex plan left) = .center left :=
  ⟨numEquiv_symm_oldVertex v, numEquiv_symm_perimVertex left p, numEquiv_symm_ringVertex left k p,
    numEquiv_symm_centerVertex left⟩

/-- The two ends of the middle segment have the labels `7` and `8`: five old labels, one
private vertex on each of the two earlier edges `{0, 1}` and `{0, 3}`, then the path. -/
private theorem middle_labels :
    (pathVertex plan shared middle.castSucc : ℕ) = 7 ∧
      (pathVertex plan shared middle.succ : ℕ) = 8 := by
  have h : pathStart plan shared = 2 := by decide
  constructor
  · rw [pathVertex_val shared _ (by decide) (by decide), h]
    rfl
  · rw [pathVertex_val shared _ (by decide) (by decide), h]
    rfl

/-- The path of the shared edge runs from the old vertex `1` to the old vertex `3`. -/
private theorem shared_ends : pathVertex plan shared 0 = oldVertex plan 1 ∧
    pathVertex plan shared (Fin.last _) = oldVertex plan 3 := by
  obtain ⟨hlo, hhi⟩ := edge_ends shared (a := 1) (b := 3) (by decide) rfl
  exact ⟨by rw [pathVertex_zero, hlo], by rw [pathVertex_last, hhi]⟩

/-- An edge of the mesh joins consecutive perimeter vertices of a triangle when it is a segment
of the side found at that position. -/
private theorem segment_of_side {t : Face plan.base.toPre 2} {p : Fin (perimeter plan t)}
    {s : Fin 3} {q : Fin (plan.weight (side plan t s))} (hp : perimEquiv p = ⟨s, q⟩)
    {e : EdgeOf plan.base} (he : side plan t s = e) {i : Fin (plan.weight e)}
    (hi : (q : ℕ) = i) :
    (segment plan e i).1 = {perimVertex plan t p, perimVertex plan t (Patch.cycNext p)} := by
  subst he
  obtain rfl : q = i := Fin.ext hi
  rw [← segment_perimEquiv, hp]

/-- On the second side of a triangle the perimeter runs along the path of that side. -/
private theorem perim_forwards {t : Face plan.base.toPre 2} {e : EdgeOf plan.base}
    (he : side plan t 1 = e) (i : Fin (plan.weight e)) {p : Fin (perimeter plan t)}
    (hp : (p : ℕ) = plan.weight (side plan t 0) + i) :
    perimVertex plan t p = pathVertex plan e i.castSucc := by
  subst he
  rw [← perimVertex_side_one t i.castSucc]
  exact congrArg _ (Fin.ext hp)

/-- On the third side it runs against that path. -/
private theorem perim_backwards {t : Face plan.base.toPre 2} {e : EdgeOf plan.base}
    (he : side plan t 2 = e) (i : Fin (plan.weight e)) {p : Fin (perimeter plan t)}
    (hp : (p : ℕ) = plan.weight (side plan t 0) + plan.weight (side plan t 1) + i.rev) :
    perimVertex plan t p = pathVertex plan e i.succ := by
  subst he
  rw [← Fin.rev_rev i, ← perimVertex_side_two t i.rev]
  exact congrArg _ (Fin.ext hp)

/-- The first triangle meets the middle segment at position `3`, forwards: its perimeter has
there the first end of the segment. -/
private theorem middle_left : ∃ p : Fin (perimeter plan left), (p : ℕ) = 3 ∧
    perimVertex plan left p = pathVertex plan shared middle.castSucc ∧
    (segment plan shared middle).1 =
      {perimVertex plan left p, perimVertex plan left (Patch.cycNext p)} := by
  obtain ⟨l0, l1, -⟩ := left_weights
  refine ⟨_, ?_, perim_forwards left_sides.2.1 middle rfl,
    segment_of_side (perimEquiv_side_one ⟨1, by omega⟩) left_sides.2.1 rfl⟩
  simp only [l0]

/-- The second triangle meets the same segment at position `3`, backwards: its perimeter has
there the second end of the segment. -/
private theorem middle_right : ∃ p : Fin (perimeter plan right), (p : ℕ) = 3 ∧
    perimVertex plan right p = pathVertex plan shared middle.succ ∧
    (segment plan shared middle).1 =
      {perimVertex plan right p, perimVertex plan right (Patch.cycNext p)} := by
  obtain ⟨r0, r1, r2⟩ := right_weights
  refine ⟨_, ?_, perim_backwards right_sides.2.2 middle ?_,
    segment_of_side (perimEquiv_side_two ⟨1, by omega⟩) right_sides.2.2 ?_⟩
  · simp only [r0, r1]
  · rfl
  · simp only [Fin.val_rev, r2]
    rfl

private theorem sum_triangles (f : Face plan.base.toPre 2 → ℕ) :
    ∑ t, f t = f left + f right := by
  have h : ∀ s ∈ strip.faces, s.card = 3 → s = {0, 1, 3} ∨ s = {1, 2, 3} := by decide
  have hne : left ≠ right := fun h' => absurd (congrArg Subtype.val h') (by decide)
  rw [← Finset.sum_pair hne]
  refine (Finset.sum_subset (Finset.subset_univ _) fun t _ ht => (ht ?_).elim).symm
  rw [Finset.mem_insert, Finset.mem_singleton]
  exact (h t.1 t.2.1 t.2.2).imp Subtype.ext Subtype.ext

/-- The mesh has `11` path segments and `7 * (7 + 5)` collar edges. -/
private theorem mesh_edges : Fintype.card (EdgeOf (mesh plan)) = 95 := by
  rw [card_edges, sum_triangles, perimeters.1, perimeters.2]
  have h : ∑ e : EdgeOf plan.base, plan.weight e = 11 :=
    (strip.sum_face (d := 1) wt).trans (by decide)
  rw [h]
  rfl

private theorem mesh_triangles : Fintype.card (Face (mesh plan).toPre 2) = 60 := by
  rw [card_triangles, sum_triangles, perimeters.1, perimeters.2]
  rfl

/-- The base has seven edges. -/
private theorem base_edges : Fintype.card (EdgeOf strip) = 7 :=
  strip.card_face.trans (by decide)

/-- The old ends of the shared edge span no mesh edge, because its weight is `3`. -/
private theorem shared_not_mem :
    ({oldVertex plan 1, oldVertex plan 3} : Finset (Fin (vertices plan))) ∉
      (mesh plan).faces := by
  rw [pair_oldVertex_mem_iff plan (by decide)]
  rintro ⟨e, he, hw⟩
  exact absurd ((weight_of_val he).symm.trans hw) (by decide)

/-- The edge `{2, 4}` has weight one and stays an edge between old vertices. -/
private theorem unit_mem :
    ({oldVertex plan 2, oldVertex plan 4} : Finset (Fin (vertices plan))) ∈
      (mesh plan).faces :=
  (pair_oldVertex_mem_iff plan (by decide)).mpr
    ⟨⟨{2, 4}, by decide, by decide⟩, rfl, by decide⟩

/-- A mesh edge between two old vertices comes from a base edge, so both ends are vertices of the
base. -/
private theorem old_ends_mem {a b : Fin 5} (hab : a ≠ b)
    (h : ({oldVertex plan a, oldVertex plan b} : Finset (Fin (vertices plan))) ∈
      (mesh plan).faces) :
    {a, b} ∈ plan.base.faces ∧ {a} ∈ plan.base.faces ∧ {b} ∈ plan.base.faces := by
  obtain ⟨e, he, -⟩ := (pair_oldVertex_mem_iff plan hab).mp h
  exact ⟨he ▸ e.2.1,
    (singleton_oldVertex_mem_iff plan a).mp
      ((mesh plan).downClosed h (Finset.singleton_nonempty _) (by simp)),
    (singleton_oldVertex_mem_iff plan b).mp
      ((mesh plan).downClosed h (Finset.singleton_nonempty _) (by simp))⟩

/-! ### The lift on the segment -/

/-- The boundary of the first triangle, as a cycle of the base complex of the plan. -/
private def baseEar : Cycle1 plan.base := ear

/-- The pentagon, as a cycle of the base complex of the plan. -/
private def basePentagon : Cycle1 plan.base := pentagon

/-- The lift of a cycle takes on the middle segment the coefficient of the shared edge. -/
private theorem lift_middle (z : Cycle1 plan.base) :
    (liftCycle plan z).val (segment plan shared middle) = z.val shared := by
  rw [liftCycle_val, liftChain_segment]

/-- The boundary of the first triangle uses the shared edge and the pentagon does not. -/
private theorem lift_values :
    (liftCycle plan baseEar).val (segment plan shared middle) = 1 ∧
      (liftCycle plan basePentagon).val (segment plan shared middle) = 0 := by
  rw [lift_middle, lift_middle]
  exact ⟨by decide, by decide⟩

/-- The mesh edge found through `mem_mesh`. -/
private noncomputable def middleEdge : EdgeOf (mesh plan) :=
  ⟨_, middle_mem, Finset.card_pair fun h => by
    have h' := congrArg Fin.val h
    rw [middle_labels.1, middle_labels.2] at h'
    exact absurd h' (by decide)⟩

/-- It is the segment on which the lift is evaluated. -/
private theorem lift_middleEdge : (liftCycle plan baseEar).val middleEdge = 1 := by
  obtain h : segment plan shared middle = middleEdge :=
    Subtype.ext (segment_val shared middle)
  exact h ▸ lift_values.1

/-- The unit support of the lifted pentagon is its weighted support. -/
private theorem lift_cost_pentagon :
    cost (mesh plan) (fun _ => 1) (liftCycle plan basePentagon).val = 7 :=
  (lift_cost basePentagon).trans cost_pentagon

/-- The budget `3` transfers to the unit-weight mesh. -/
private theorem lift_pentagon_three :
    attainable (mesh plan) (fun _ => 1) (liftCycle plan basePentagon) 3 :=
  lift_attainable plan basePentagon 3 pentagon_three

end TDA.Simplicial.LocalizationMeshClientExamples
