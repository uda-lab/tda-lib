import TDA.Simplicial.Localization.Subdivision

set_option autoImplicit false

/-!
# Fixtures for the unit-edge subdivision

* One triangle on `Fin 3` with weight `2` on `{0, 2}` and `1` elsewhere, at depth `1`: perimeter
  `4`, nine vertices, `20` edges and `12` triangles; the old triangle and the heavy edge are not
  faces, the unit edge `{0, 1}` is.
* The triangles `{0, 1, 2}` and `{0, 2, 3}` on `Fin 4` sharing the weight-two edge `{0, 2}`: the
  first perimeter traverses it as `2 → 0`, the second as `0 → 2`, so the two perimeters list the
  same two segments in reverse order; the private vertices of each collar avoid the other collar
  and the other perimeter.
* A standalone weight-two edge: three vertices, two edges and no triangle.
* The empty complexes on `Fin 0` and `Fin 1` stay empty, and an isolated vertex stays isolated.
* One triangle with unit weights at depth `2`: `10` vertices, `24` edges and `15` triangles,
  and each edge of the intermediate ring lies in a triangle of both bands.
-/

open TDA.Simplicial TDA.Simplicial.Patch TDA.Simplicial.Localization

namespace TDA.Simplicial.InternalSubdivisionFixtures

/-! ### Sums over the faces of a fixture complex -/

private theorem sum_faces {n d : ℕ} (C : FiniteComplex n) (g : Finset (Fin n) → ℕ) :
    ∑ e : Face C.toPre d, g e.1 = ∑ s ∈ C.faces with s.card = d + 1, g s :=
  (Finset.sum_subtype _ (fun s => by rw [Finset.mem_filter, FiniteComplex.mem_toPre]) g).symm

private theorem card_faces {n d : ℕ} (C : FiniteComplex n) :
    Fintype.card (Face C.toPre d) = (C.faces.filter fun s => s.card = d + 1).card := by
  rw [Fintype.card_eq_sum_ones, sum_faces C (fun _ => 1), Finset.card_eq_sum_ones]

/-! ### One triangle with weight `2` on `{0, 2}` at depth `1` -/

/-- The filled triangle on `Fin 3`. -/
def tri3 : FiniteComplex 3 where
  faces := {{0}, {1}, {2}, {0, 1}, {0, 2}, {1, 2}, {0, 1, 2}}
  nonempty := by decide
  downClosed := by decide

/-- Weight `2` on `{0, 2}` and `1` on the other edges, depth `1`. -/
def heavy : Plan 3 where
  base := tri3
  dim := by decide
  weight e := if e.1 = {0, 2} then 2 else 1
  positive e := by by_cases h : e.1 = ({0, 2} : Finset (Fin 3)) <;> simp [h]
  depth := 1
  depth_pos := by omega

/-- The triangle `{0, 1, 2}` of a plan on `tri3`. -/
def tri3Face (L : Plan 3) (hL : L.base = tri3) : Face L.base.toPre 2 :=
  ⟨{0, 1, 2}, by rw [hL]; decide, by decide⟩

private theorem tri3Face_unique (L : Plan 3) (hL : L.base = tri3) (t : Face L.base.toPre 2) :
    t = tri3Face L hL := by
  apply Subtype.ext
  have h : ∀ s ∈ tri3.faces, s.card = 3 → s = {0, 1, 2} := by decide
  have ht : t.1 ∈ tri3.faces := by rw [← hL]; exact t.2.1
  exact h t.1 ht t.2.2

private theorem tri3_vertex (L : Plan 3) (hL : L.base = tri3) (t : Face L.base.toPre 2) :
    triVertex t = (OrderIso.refl (Fin 3)).toOrderEmbedding := by
  obtain rfl := tri3Face_unique L hL t
  exact (Finset.orderEmbOfFin_unique' (tri3Face L hL).2.2
    (fun i => by fin_cases i <;> simp [tri3Face])).symm

private theorem tri3_sides (L : Plan 3) (hL : L.base = tri3) (t : Face L.base.toPre 2) :
    (side L t 0).1 = {0, 1} ∧ (side L t 1).1 = {1, 2} ∧ (side L t 2).1 = {0, 2} := by
  rw [side_zero_val, side_one_val, side_two_val, tri3_vertex L hL t]
  exact ⟨rfl, rfl, rfl⟩

private theorem tri3_sum (L : Plan 3) (hL : L.base = tri3) (f : Face L.base.toPre 2 → ℕ) :
    ∑ t, f t = f (tri3Face L hL) :=
  Fintype.sum_eq_single _ fun t ht => absurd (tri3Face_unique L hL t) ht

/-- The triangle has perimeter `1 + 1 + 2 = 4`. -/
theorem heavy_perimeter : perimeter heavy (tri3Face heavy rfl) = 4 := by
  obtain ⟨h0, h1, h2⟩ := tri3_sides heavy rfl (tri3Face heavy rfl)
  show (if _ then 2 else 1) + (if _ then 2 else 1) + (if _ then 2 else 1) = 4
  rw [h0, h1, h2]
  decide

/-- Three old vertices, one path vertex and five collar vertices. -/
theorem heavy_vertices : vertices heavy = 9 := by
  rw [vertices_eq, tri3_sum heavy rfl, heavy_perimeter]
  have := sum_faces (d := 1) tri3 fun s => (if s = {0, 2} then 2 else 1) - 1
  change ∑ e : EdgeOf tri3, ((if e.1 = {0, 2} then 2 else 1) - 1) = _ at this
  change 3 + ∑ e : EdgeOf tri3, ((if e.1 = {0, 2} then 2 else 1) - 1) + _ = 9
  rw [this]
  decide

/-- All nine vertex labels are vertices of the subdivision. -/
theorem heavy_vertexFaces : Fintype.card (Face (mesh heavy).toPre 0) = 9 := by
  rw [card_vertexFaces, tri3_sum heavy rfl, heavy_perimeter]
  have := sum_faces (d := 1) tri3 fun s => (if s = {0, 2} then 2 else 1) - 1
  change ∑ e : EdgeOf tri3, ((if e.1 = {0, 2} then 2 else 1) - 1) = _ at this
  change Fintype.card (Face tri3.toPre 0) +
    ∑ e : EdgeOf tri3, ((if e.1 = {0, 2} then 2 else 1) - 1) + _ = 9
  rw [this, card_faces]
  decide

/-- Four segments and sixteen collar edges. -/
theorem heavy_edges : Fintype.card (EdgeOf (mesh heavy)) = 20 := by
  rw [card_edges, tri3_sum heavy rfl, heavy_perimeter]
  have := sum_faces (d := 1) tri3 fun s => if s = {0, 2} then 2 else 1
  change ∑ e : EdgeOf tri3, (if e.1 = {0, 2} then 2 else 1) = _ at this
  change ∑ e : EdgeOf tri3, (if e.1 = {0, 2} then 2 else 1) + _ = 20
  rw [this]
  decide

/-- Eight strip triangles and four cap triangles. -/
theorem heavy_triangles : Fintype.card (Face (mesh heavy).toPre 2) = 12 := by
  rw [card_triangles, tri3_sum heavy rfl, heavy_perimeter]
  rfl

/-- The old triangle is not a face, the heavy edge `{0, 2}` is not an edge, and the unit edge
`{0, 1}` is one. -/
theorem heavy_old_faces :
    {oldVertex heavy 0, oldVertex heavy 1, oldVertex heavy 2} ∉ (mesh heavy).faces ∧
      {oldVertex heavy 0, oldVertex heavy 2} ∉ (mesh heavy).faces ∧
      {oldVertex heavy 0, oldVertex heavy 1} ∈ (mesh heavy).faces := by
  have hinj := oldVertex_injective (L := heavy)
  refine ⟨fun h => ?_, ?_, ?_⟩
  · have hc : ({oldVertex heavy 0, oldVertex heavy 1, oldVertex heavy 2} :
        Finset (Fin (vertices heavy))).card = 3 :=
      Finset.card_eq_three.mpr ⟨_, _, _, hinj.ne (by decide), hinj.ne (by decide),
        hinj.ne (by decide), rfl⟩
    obtain ⟨a, ha, hne⟩ := exists_not_oldVertex_of_triangle heavy ⟨_, h, hc⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl
    exacts [hne 0 rfl, hne 1 rfl, hne 2 rfl]
  · rw [pair_oldVertex_mem_iff heavy (by decide)]
    rintro ⟨e, he, hw⟩
    change (if e.1 = {0, 2} then 2 else 1) = 1 at hw
    rw [he] at hw
    exact absurd hw (by decide)
  · rw [pair_oldVertex_mem_iff heavy (by decide)]
    exact ⟨⟨{0, 1}, by decide, by decide⟩, rfl, by decide⟩

/-! ### Two triangles sharing an oppositely traversed weight-two edge -/

private theorem perimEquiv_zero {n : ℕ} {L : Plan n} {t : Face L.base.toPre 2}
    {p : Fin (perimeter L t)} (q : Fin (L.weight (side L t 0))) (h : (p : ℕ) = q) :
    perimEquiv p = ⟨0, q⟩ := by
  obtain ⟨p, hp⟩ := p
  dsimp only at h
  subst h
  exact perimEquiv_side_zero q

private theorem perimEquiv_two {n : ℕ} {L : Plan n} {t : Face L.base.toPre 2}
    {p : Fin (perimeter L t)} (q : Fin (L.weight (side L t 2)))
    (h : (p : ℕ) = L.weight (side L t 0) + L.weight (side L t 1) + q) :
    perimEquiv p = ⟨2, q.rev⟩ := by
  obtain ⟨p, hp⟩ := p
  dsimp only at h
  subst h
  exact perimEquiv_side_two q

private theorem perimVertex_zero' {n : ℕ} {L : Plan n} {t : Face L.base.toPre 2}
    {p : Fin (perimeter L t)} (q : Fin (L.weight (side L t 0) + 1)) (h : (p : ℕ) = q) :
    perimVertex L t p = pathVertex L (side L t 0) q := by
  obtain ⟨p, hp⟩ := p
  dsimp only at h
  subst h
  exact perimVertex_side_zero t q

private theorem perimVertex_two' {n : ℕ} {L : Plan n} {t : Face L.base.toPre 2}
    {p : Fin (perimeter L t)} (q : Fin (L.weight (side L t 2)))
    (h : (p : ℕ) = L.weight (side L t 0) + L.weight (side L t 1) + q) :
    perimVertex L t p = pathVertex L (side L t 2) q.rev.succ := by
  obtain ⟨p, hp⟩ := p
  dsimp only at h
  subst h
  exact perimVertex_side_two t q

/-- The triangles `{0, 1, 2}` and `{0, 2, 3}` on `Fin 4`. -/
def kite : FiniteComplex 4 where
  faces := {{0}, {1}, {2}, {3}, {0, 1}, {0, 2}, {1, 2}, {0, 3}, {2, 3}, {0, 1, 2}, {0, 2, 3}}
  nonempty := by decide
  downClosed := by decide

/-- Weight `2` on the shared edge `{0, 2}` and `1` elsewhere, depth `1`. -/
def kitePlan : Plan 4 where
  base := kite
  dim := by decide
  weight e := if e.1 = {0, 2} then 2 else 1
  positive e := by by_cases h : e.1 = ({0, 2} : Finset (Fin 4)) <;> simp [h]
  depth := 1
  depth_pos := by omega

/-- The triangle `{0, 1, 2}`. -/
def t012 : Face kitePlan.base.toPre 2 := ⟨{0, 1, 2}, by decide, by decide⟩

/-- The triangle `{0, 2, 3}`. -/
def t023 : Face kitePlan.base.toPre 2 := ⟨{0, 2, 3}, by decide, by decide⟩

/-- The shared edge `{0, 2}`. -/
def e02 : EdgeOf kitePlan.base := ⟨{0, 2}, by decide, by decide⟩

private def emb012 : Fin 3 ↪o Fin 4 :=
  OrderEmbedding.ofStrictMono ![0, 1, 2] (by unfold StrictMono; decide)

private def emb023 : Fin 3 ↪o Fin 4 :=
  OrderEmbedding.ofStrictMono ![0, 2, 3] (by unfold StrictMono; decide)

private theorem t012_vertex : triVertex t012 = emb012 :=
  (Finset.orderEmbOfFin_unique' t012.2.2 (fun i => by fin_cases i <;> decide)).symm

private theorem t023_vertex : triVertex t023 = emb023 :=
  (Finset.orderEmbOfFin_unique' t023.2.2 (fun i => by fin_cases i <;> decide)).symm

private theorem t012_sides : (side kitePlan t012 0).1 = {0, 1} ∧
    (side kitePlan t012 1).1 = {1, 2} ∧ (side kitePlan t012 2).1 = {0, 2} := by
  rw [side_zero_val, side_one_val, side_two_val, t012_vertex]
  exact ⟨by decide, by decide, by decide⟩

private theorem t023_sides : (side kitePlan t023 0).1 = {0, 2} ∧
    (side kitePlan t023 1).1 = {2, 3} ∧ (side kitePlan t023 2).1 = {0, 3} := by
  rw [side_zero_val, side_one_val, side_two_val, t023_vertex]
  exact ⟨by decide, by decide, by decide⟩

/-- The shared edge is the backward third side of `{0, 1, 2}`. -/
theorem t012_side_two : side kitePlan t012 2 = e02 := Subtype.ext t012_sides.2.2

/-- The shared edge is the forward first side of `{0, 2, 3}`. -/
theorem t023_side_zero : side kitePlan t023 0 = e02 := Subtype.ext t023_sides.1

private theorem kite_weight {e : EdgeOf kitePlan.base} {s : Finset (Fin 4)} (h : e.1 = s) :
    kitePlan.weight e = if s = {0, 2} then 2 else 1 := by
  rw [← h]
  rfl

private theorem kite_weights : kitePlan.weight (side kitePlan t012 0) = 1 ∧
    kitePlan.weight (side kitePlan t012 1) = 1 ∧ kitePlan.weight (side kitePlan t012 2) = 2 ∧
    kitePlan.weight (side kitePlan t023 0) = 2 ∧ kitePlan.weight (side kitePlan t023 1) = 1 ∧
    kitePlan.weight (side kitePlan t023 2) = 1 := by
  obtain ⟨a0, a1, a2⟩ := t012_sides
  obtain ⟨b0, b1, b2⟩ := t023_sides
  rw [kite_weight a0, kite_weight a1, kite_weight a2, kite_weight b0, kite_weight b1,
    kite_weight b2]
  decide

/-- Both triangles have perimeter `4`. -/
theorem kite_perimeter : perimeter kitePlan t012 = 4 ∧ perimeter kitePlan t023 = 4 := by
  obtain ⟨a0, a1, a2, b0, b1, b2⟩ := kite_weights
  constructor
  · rw [perimeter, a0, a1, a2]
  · rw [perimeter, b0, b1, b2]

/-- Positions `2` and `3` of the first perimeter are the segments `1` and `0` of `{0, 2}`;
positions `0` and `1` of the second perimeter are its segments `0` and `1`. -/
theorem kite_perimEquiv :
    perimEquiv (L := kitePlan) (t := t012) ⟨2, by rw [kite_perimeter.1]; omega⟩ =
        ⟨2, ⟨1, by rw [kite_weights.2.2.1]; omega⟩⟩ ∧
      perimEquiv (L := kitePlan) (t := t012) ⟨3, by rw [kite_perimeter.1]; omega⟩ =
        ⟨2, ⟨0, by rw [kite_weights.2.2.1]; omega⟩⟩ ∧
      perimEquiv (L := kitePlan) (t := t023) ⟨0, by rw [kite_perimeter.2]; omega⟩ =
        ⟨0, ⟨0, by rw [kite_weights.2.2.2.1]; omega⟩⟩ ∧
      perimEquiv (L := kitePlan) (t := t023) ⟨1, by rw [kite_perimeter.2]; omega⟩ =
        ⟨0, ⟨1, by rw [kite_weights.2.2.2.1]; omega⟩⟩ := by
  obtain ⟨a0, a1, a2, b0, -, -⟩ := kite_weights
  refine ⟨?_, ?_, perimEquiv_zero _ rfl, perimEquiv_zero _ rfl⟩
  · rw [perimEquiv_two ⟨0, by omega⟩ (by dsimp only; omega)]
    exact Sigma.ext rfl (heq_of_eq (Fin.ext (by simp only [Fin.val_rev]; omega)))
  · rw [perimEquiv_two ⟨1, by omega⟩ (by dsimp only; omega)]
    exact Sigma.ext rfl (heq_of_eq (Fin.ext (by simp only [Fin.val_rev]; omega)))

private theorem pathVertex_congr {n : ℕ} {L : Plan n} {e e' : EdgeOf L.base} (h : e = e')
    {i : Fin (L.weight e + 1)} {i' : Fin (L.weight e' + 1)} (hi : (i : ℕ) = i') :
    pathVertex L e i = pathVertex L e' i' := by
  subst h
  rw [Fin.ext hi]

/-- The two perimeters run along the path of `{0, 2}` in opposite directions: position `0` of
both is the old vertex `0`, and positions `3` and `2` of the first are positions `1` and `2`
of the second. -/
theorem kite_reversed :
    perimVertex kitePlan t012 ⟨0, by rw [kite_perimeter.1]; omega⟩ =
        perimVertex kitePlan t023 ⟨0, by rw [kite_perimeter.2]; omega⟩ ∧
      perimVertex kitePlan t012 ⟨3, by rw [kite_perimeter.1]; omega⟩ =
        perimVertex kitePlan t023 ⟨1, by rw [kite_perimeter.2]; omega⟩ ∧
      perimVertex kitePlan t012 ⟨2, by rw [kite_perimeter.1]; omega⟩ =
        perimVertex kitePlan t023 ⟨2, by rw [kite_perimeter.2]; omega⟩ := by
  obtain ⟨a0, a1, a2, b0, -, -⟩ := kite_weights
  have hs := t012_side_two.trans t023_side_zero.symm
  refine ⟨?_, ?_, ?_⟩
  · rw [perimVertex_zero' 0 (Fin.val_zero _).symm, perimVertex_zero' 0 (Fin.val_zero _).symm,
      pathVertex_zero, pathVertex_zero, (edge_ends _ (by decide) t012_sides.1).1,
      (edge_ends _ (by decide) t023_sides.1).1]
  · rw [perimVertex_two' ⟨1, by omega⟩ (by dsimp only; omega),
      perimVertex_zero' ⟨1, by omega⟩ rfl]
    exact pathVertex_congr hs (by simp only [Fin.val_succ, Fin.val_rev]; omega)
  · rw [perimVertex_two' ⟨0, by omega⟩ (by dsimp only; omega),
      perimVertex_zero' ⟨2, by omega⟩ rfl]
    exact pathVertex_congr hs (by simp only [Fin.val_succ, Fin.val_rev]; omega)

/-- The segment between positions `2` and `3` of the first perimeter is the segment between
positions `1` and `2` of the second, and the segment between positions `3` and `0` of the
first is the segment between positions `0` and `1` of the second. -/
theorem kite_segments :
    (segment kitePlan (side kitePlan t012
        (perimEquiv (L := kitePlan) (t := t012) ⟨2, by rw [kite_perimeter.1]; omega⟩).1)
        (perimEquiv (L := kitePlan) (t := t012) ⟨2, by rw [kite_perimeter.1]; omega⟩).2).1 =
      (segment kitePlan (side kitePlan t023
        (perimEquiv (L := kitePlan) (t := t023) ⟨1, by rw [kite_perimeter.2]; omega⟩).1)
        (perimEquiv (L := kitePlan) (t := t023) ⟨1, by rw [kite_perimeter.2]; omega⟩).2).1 ∧
    (segment kitePlan (side kitePlan t012
        (perimEquiv (L := kitePlan) (t := t012) ⟨3, by rw [kite_perimeter.1]; omega⟩).1)
        (perimEquiv (L := kitePlan) (t := t012) ⟨3, by rw [kite_perimeter.1]; omega⟩).2).1 =
      (segment kitePlan (side kitePlan t023
        (perimEquiv (L := kitePlan) (t := t023) ⟨0, by rw [kite_perimeter.2]; omega⟩).1)
        (perimEquiv (L := kitePlan) (t := t023) ⟨0, by rw [kite_perimeter.2]; omega⟩).2).1 := by
  obtain ⟨r0, r3, r2⟩ := kite_reversed
  have n2 : cycNext (⟨2, by rw [kite_perimeter.1]; omega⟩ : Fin (perimeter kitePlan t012)) =
      ⟨3, by rw [kite_perimeter.1]; omega⟩ := Fin.ext (by simp [cycNext_val, kite_perimeter.1])
  have n3 : cycNext (⟨3, by rw [kite_perimeter.1]; omega⟩ : Fin (perimeter kitePlan t012)) =
      ⟨0, by rw [kite_perimeter.1]; omega⟩ := Fin.ext (by simp [cycNext_val, kite_perimeter.1])
  have m1 : cycNext (⟨1, by rw [kite_perimeter.2]; omega⟩ : Fin (perimeter kitePlan t023)) =
      ⟨2, by rw [kite_perimeter.2]; omega⟩ := Fin.ext (by simp [cycNext_val, kite_perimeter.2])
  have m0 : cycNext (⟨0, by rw [kite_perimeter.2]; omega⟩ : Fin (perimeter kitePlan t023)) =
      ⟨1, by rw [kite_perimeter.2]; omega⟩ := Fin.ext (by simp [cycNext_val, kite_perimeter.2])
  rw [segment_perimEquiv, segment_perimEquiv, segment_perimEquiv, segment_perimEquiv, n2, n3,
    m1, m0, r2, r3, r0]
  exact ⟨Finset.pair_comm _ _, Finset.pair_comm _ _⟩

/-- The two collars share no private vertex, in both directions, and the private vertices of
each triangle avoid the perimeter of the other. -/
theorem kite_collars_disjoint (k k' : Fin kitePlan.depth) (i p : Fin (perimeter kitePlan t012))
    (i' p' : Fin (perimeter kitePlan t023)) :
    ringVertex kitePlan t012 k.succ i ≠ ringVertex kitePlan t023 k'.succ i' ∧
      centerVertex kitePlan t012 ≠ centerVertex kitePlan t023 ∧
      ringVertex kitePlan t012 k.succ i ≠ centerVertex kitePlan t023 ∧
      ringVertex kitePlan t023 k'.succ i' ≠ centerVertex kitePlan t012 ∧
      ringVertex kitePlan t012 k.succ i ≠ perimVertex kitePlan t023 p' ∧
      centerVertex kitePlan t012 ≠ perimVertex kitePlan t023 p' ∧
      ringVertex kitePlan t023 k'.succ i' ≠ perimVertex kitePlan t012 p ∧
      centerVertex kitePlan t023 ≠ perimVertex kitePlan t012 p := by
  have hne : t012 ≠ t023 := by decide
  exact ⟨ringVertex_succ_ne hne k k' i i', fun h => hne (centerVertex_injective h),
    ringVertex_succ_ne_centerVertex t012 t023 k i,
    ringVertex_succ_ne_centerVertex t023 t012 k' i',
    ringVertex_succ_ne_perimVertex t012 t023 k i p', centerVertex_ne_perimVertex t012 t023 p',
    ringVertex_succ_ne_perimVertex t023 t012 k' i' p, centerVertex_ne_perimVertex t023 t012 p⟩

/-! ### A standalone weight-two edge -/

/-- The edge `{0, 1}` on `Fin 2`. -/
def segment2 : FiniteComplex 2 where
  faces := {{0}, {1}, {0, 1}}
  nonempty := by decide
  downClosed := by decide

/-- Weight `2` and depth `1`. -/
def edgePlan : Plan 2 where
  base := segment2
  dim := by decide
  weight _ := 2
  positive _ := by omega
  depth := 1
  depth_pos := by omega

private theorem segment2_noTri (f : Face edgePlan.base.toPre 2 → ℕ) : ∑ t, f t = 0 := by
  apply Finset.sum_eq_zero
  intro t _
  have h : ∀ s ∈ segment2.faces, s.card ≠ 3 := by decide
  exact absurd t.2.2 (h t.1 t.2.1)

/-- The path of a standalone weight-two edge has three vertices, two edges and no triangle. -/
theorem edgePlan_counts :
    Fintype.card (Face (mesh edgePlan).toPre 0) = 3 ∧
      Fintype.card (EdgeOf (mesh edgePlan)) = 2 ∧
      Fintype.card (Face (mesh edgePlan).toPre 2) = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [card_vertexFaces, segment2_noTri]
    have := sum_faces (d := 1) segment2 fun _ => 2 - 1
    change ∑ e : EdgeOf segment2, (2 - 1) = _ at this
    change Fintype.card (Face segment2.toPre 0) + ∑ e : EdgeOf segment2, (2 - 1) + 0 = 3
    rw [this, card_faces]
    decide
  · rw [card_edges, segment2_noTri]
    have := sum_faces (d := 1) segment2 fun _ => 2
    change ∑ e : EdgeOf segment2, 2 = _ at this
    change ∑ e : EdgeOf segment2, 2 + 0 = 2
    rw [this]
    decide
  · rw [card_triangles, segment2_noTri]

/-! ### Empty complexes and an isolated vertex -/

/-- The empty complex on `Fin k`. -/
def emptyComplex (k : ℕ) : FiniteComplex k where
  faces := ∅
  nonempty := by simp
  downClosed := by simp

/-- Unit weights and depth `1` on the empty complex. -/
def emptyPlan (k : ℕ) : Plan k where
  base := emptyComplex k
  dim := by simp [emptyComplex]
  weight _ := 1
  positive _ := Nat.one_pos
  depth := 1
  depth_pos := Nat.one_pos

/-- The subdivision of the empty complex on `Fin 0` is empty. -/
theorem emptyPlan_zero : (mesh (emptyPlan 0)).faces = ∅ :=
  (mesh_faces_eq_empty_iff _).mpr rfl

/-- The subdivision of the empty complex on `Fin 1` is empty; its unsupported label stays. -/
theorem emptyPlan_one : (mesh (emptyPlan 1)).faces = ∅ ∧ vertices (emptyPlan 1) = 1 := by
  refine ⟨(mesh_faces_eq_empty_iff _).mpr rfl, ?_⟩
  rw [vertices_eq]
  have he : ∀ e : EdgeOf (emptyPlan 1).base, False := fun e => by
    have := e.2.1
    simp [emptyPlan, emptyComplex, FiniteComplex.mem_toPre] at this
  have ht : ∀ t : Face (emptyPlan 1).base.toPre 2, False := fun t => by
    have := t.2.1
    simp [emptyPlan, emptyComplex, FiniteComplex.mem_toPre] at this
  rw [Finset.sum_eq_zero (fun e _ => (he e).elim), Finset.sum_eq_zero (fun t _ => (ht t).elim)]
  rfl

/-- An isolated vertex `0` beside a weight-two edge `{1, 2}` on `Fin 3`. -/
def isolated : FiniteComplex 3 where
  faces := {{0}, {1}, {2}, {1, 2}}
  nonempty := by decide
  downClosed := by decide

/-- Weight `2` and depth `1`. -/
def isolatedPlan : Plan 3 where
  base := isolated
  dim := by decide
  weight _ := 2
  positive _ := by omega
  depth := 1
  depth_pos := by omega

/-- The isolated vertex stays a vertex and lies on no edge of the subdivision. -/
theorem isolated_stays :
    {oldVertex isolatedPlan 0} ∈ (mesh isolatedPlan).faces ∧
      ∀ x : EdgeOf (mesh isolatedPlan), oldVertex isolatedPlan 0 ∉ x.1 := by
  refine ⟨(singleton_oldVertex_mem_iff _ 0).mpr (by decide), fun x hx => ?_⟩
  obtain ⟨e, he⟩ := exists_edge_of_oldVertex_mem _ x hx
  have h : ∀ s ∈ isolated.faces, s.card = 2 → (0 : Fin 3) ∉ s := by decide
  exact h e.1 e.2.1 e.2.2 he

/-! ### One unit triangle at depth `2` -/

/-- Unit weights and depth `2` on the filled triangle. -/
def deep : Plan 3 where
  base := tri3
  dim := by decide
  weight _ := 1
  positive _ := Nat.one_pos
  depth := 2
  depth_pos := by omega

/-- The unit triangle has perimeter `3`. -/
theorem deep_perimeter : perimeter deep (tri3Face deep rfl) = 3 := rfl

/-- Three old vertices and seven collar vertices. -/
theorem deep_vertexFaces :
    vertices deep = 10 ∧ Fintype.card (Face (mesh deep).toPre 0) = 10 := by
  have h0 := sum_faces (d := 1) tri3 fun _ => 1 - 1
  change ∑ e : EdgeOf tri3, (1 - 1) = _ at h0
  constructor
  · rw [vertices_eq, tri3_sum deep rfl, deep_perimeter]
    change 3 + ∑ e : EdgeOf tri3, (1 - 1) + _ = 10
    rw [h0]
    decide
  · rw [card_vertexFaces, tri3_sum deep rfl, deep_perimeter]
    change Fintype.card (Face tri3.toPre 0) + ∑ e : EdgeOf tri3, (1 - 1) + _ = 10
    rw [h0, card_faces]
    decide

/-- Three segments and twenty-one collar edges. -/
theorem deep_edges : Fintype.card (EdgeOf (mesh deep)) = 24 := by
  rw [card_edges, tri3_sum deep rfl, deep_perimeter]
  have := sum_faces (d := 1) tri3 fun _ => 1
  change ∑ e : EdgeOf tri3, 1 = _ at this
  change ∑ e : EdgeOf tri3, 1 + _ = 24
  rw [this]
  decide

/-- Twelve strip triangles and three cap triangles. -/
theorem deep_triangles : Fintype.card (Face (mesh deep).toPre 2) = 15 := by
  rw [card_triangles, tri3_sum deep rfl, deep_perimeter]
  rfl

/-- Each edge of the intermediate ring lies in the inner triangle of band `0` and the outer
triangle of band `1`. -/
theorem deep_intermediate (i : Fin (perimeter deep (tri3Face deep rfl))) :
    (edgeEquiv deep (.inr ⟨tri3Face deep rfl, .ring ⟨0, by decide⟩ i⟩)).1 ⊆
        (triEquiv deep ⟨tri3Face deep rfl, .band ⟨0, by decide⟩ true i⟩).1 ∧
      (edgeEquiv deep (.inr ⟨tri3Face deep rfl, .ring ⟨0, by decide⟩ i⟩)).1 ⊆
        (triEquiv deep ⟨tri3Face deep rfl, .band ⟨1, by decide⟩ false i⟩).1 := by
  rw [edgeEquiv_ring_val, triEquiv_band_val, triEquiv_band_val]
  have h1 : Fin.castSucc (⟨1, by decide⟩ : Fin deep.depth) =
      (⟨0, by decide⟩ : Fin deep.depth).succ := rfl
  rw [h1]
  constructor
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    simp only [stripTri, inner, Finset.mem_insert, Finset.mem_singleton]
    rcases hx with rfl | rfl <;> simp
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    simp only [stripTri, outer, Finset.mem_insert, Finset.mem_singleton]
    rcases hx with rfl | rfl <;> simp

end TDA.Simplicial.InternalSubdivisionFixtures
