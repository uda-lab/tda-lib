import TDA.Simplicial.Localization.Subdivision.Mesh

set_option autoImplicit false

/-!
# A unit-edge subdivision with an independent collar for each triangle

For a plan `L : Plan n`, `mesh L : FiniteComplex (vertices L)` replaces every old edge `e` by a
path of `L.weight e` unit segments and every old triangle `t` by a collar: the perimeter of `t`
(ring `0`, of length `perimeter L t`), `L.depth` private rings of the same length, the cyclic
strip of `TDA.Simplicial.Patch` between consecutive rings, and a cone from a private centre over
the last ring. The old triangles and the unsplit heavy edges are not faces of the mesh; the
supported old singletons stay vertices, and an old edge without cofaces keeps exactly its path.

The vertex maps are `oldVertex`, `pathVertex` (position `0` is the smaller endpoint),
`perimVertex`, `ringVertex` (ring `0` is the perimeter) and `centerVertex`; their labels are
given by prefix sums (`oldVertex_val`, `pathVertex_val`, `ringVertex_succ_val`,
`centerVertex_val`). `segment L e i` is segment `i` of the path of `e`, `perimEquiv` lists the
segments around a perimeter, `edgeEquiv` and `triEquiv` enumerate all edges and triangles of the
mesh without repetition, and the counts follow.
-/

open TDA.Simplicial TDA.Simplicial.Patch

namespace TDA.Simplicial.Localization

variable {n : ℕ}

section Vertices

variable (L : Plan n)

/-- The vertex of an old label. -/
noncomputable def oldVertex (v : Fin n) : Fin (vertices L) := numEquiv L (.old v)

/-- Vertex `i` of the path of `e`, counted from its smaller endpoint. -/
noncomputable def pathVertex (e : EdgeOf L.base) (i : Fin (L.weight e + 1)) :
    Fin (vertices L) :=
  numEquiv L (pathTag L e i)

/-- Vertex `p` of the perimeter of `t`, traversing `v₀ → v₁ → v₂ → v₀`. -/
noncomputable def perimVertex (t : Face L.base.toPre 2) (p : Fin (perimeter L t)) :
    Fin (vertices L) :=
  numEquiv L (perimTag L t p)

/-- Vertex `i` of ring `k` of the collar of `t`; ring `0` is the perimeter. -/
noncomputable def ringVertex (t : Face L.base.toPre 2) (k : Fin (L.depth + 1))
    (i : Fin (perimeter L t)) : Fin (vertices L) :=
  numEquiv L (ringTag L t k i)

/-- The centre of the collar of `t`. -/
noncomputable def centerVertex (t : Face L.base.toPre 2) : Fin (vertices L) :=
  numEquiv L (.center t)

variable {L}

theorem oldVertex_val (v : Fin n) : (oldVertex L v : ℕ) = v := rfl

theorem pathVertex_zero (e : EdgeOf L.base) : pathVertex L e 0 = oldVertex L (edgeLo e) := by
  rw [pathVertex, Fin.val_zero, pathTag_zero]
  rfl

theorem pathVertex_last (e : EdgeOf L.base) :
    pathVertex L e (Fin.last _) = oldVertex L (edgeHi e) := by
  rw [pathVertex, Fin.val_last, pathTag_weight]
  rfl

/-- Interior path vertices follow the old labels and the earlier paths. -/
theorem pathVertex_val (e : EdgeOf L.base) (i : Fin (L.weight e + 1)) (h0 : 0 < (i : ℕ))
    (hw : (i : ℕ) < L.weight e) :
    (pathVertex L e i : ℕ) = n + pathStart L e + (i - 1) := by
  rw [pathVertex, pathTag_of_pos h0 hw]
  rfl

theorem ringVertex_zero (t : Face L.base.toPre 2) : ringVertex L t 0 = perimVertex L t := by
  funext i
  rw [ringVertex, ringTag_zero]
  rfl

/-- Vertex `i` of the private ring `k + 1` follows the earlier collars and `k` earlier rings. -/
theorem ringVertex_succ_val (t : Face L.base.toPre 2) (k : Fin L.depth)
    (i : Fin (perimeter L t)) :
    (ringVertex L t k.succ i : ℕ) =
      n + pathTotal L + triStart L t + (k * perimeter L t + i) := by
  rw [ringVertex, ringTag_succ]
  rfl

/-- The centre is the last vertex of its collar block. -/
theorem centerVertex_val (t : Face L.base.toPre 2) :
    (centerVertex L t : ℕ) = n + pathTotal L + triStart L t + L.depth * perimeter L t := rfl

/-- The first side of the perimeter is the path of `{v₀, v₁}`. -/
theorem perimVertex_side_zero (t : Face L.base.toPre 2) (q : Fin (L.weight (side L t 0) + 1)) :
    perimVertex L t ⟨q, by
      have := q.isLt; have := L.positive (side L t 1); unfold perimeter; omega⟩ =
      pathVertex L (side L t 0) q := by
  rw [perimVertex, pathVertex, perimTag_side_zero (by have := q.isLt; dsimp only; omega)]

/-- The second side of the perimeter is the path of `{v₁, v₂}`. -/
theorem perimVertex_side_one (t : Face L.base.toPre 2) (q : Fin (L.weight (side L t 1) + 1)) :
    perimVertex L t ⟨L.weight (side L t 0) + q, by
      have := q.isLt; have := L.positive (side L t 2); unfold perimeter; omega⟩ =
      pathVertex L (side L t 1) q := by
  rw [perimVertex, pathVertex, perimTag_side_one (by dsimp only; omega)
    (by have := q.isLt; dsimp only; omega),
    Nat.add_sub_cancel_left]

/-- The third side of the perimeter is the path of `{v₀, v₂}`, traversed backwards. -/
theorem perimVertex_side_two (t : Face L.base.toPre 2) (q : Fin (L.weight (side L t 2))) :
    perimVertex L t ⟨L.weight (side L t 0) + L.weight (side L t 1) + q, by
      have := q.isLt; unfold perimeter; omega⟩ =
      pathVertex L (side L t 2) q.rev.succ := by
  rw [perimVertex, pathVertex, perimTag_side_two (by dsimp only; omega)]
  congr 2
  have := q.isLt
  simp only [Fin.val_succ, Fin.val_rev, perimeter]
  omega

/-- Each perimeter is a simple cycle. -/
theorem perimVertex_injective (t : Face L.base.toPre 2) : Function.Injective (perimVertex L t) :=
  fun p q h => Fin.ext (perimTag_injOn p.isLt q.isLt ((numEquiv L).injective h))

/-- Two perimeters meet only at common old vertices and along the paths subdividing common old
edges. -/
theorem perimVertex_eq_perimVertex {t t' : Face L.base.toPre 2} {p : Fin (perimeter L t)}
    {p' : Fin (perimeter L t')} (h : perimVertex L t p = perimVertex L t' p') :
    (∃ v, v ∈ t.1 ∧ v ∈ t'.1 ∧ perimVertex L t p = oldVertex L v) ∨
      ∃ e : EdgeOf L.base, e.1 ⊆ t.1 ∧ e.1 ⊆ t'.1 ∧
        ∃ i : Fin (L.weight e + 1), 0 < (i : ℕ) ∧ (i : ℕ) < L.weight e ∧
          perimVertex L t p = pathVertex L e i := by
  have ht := (numEquiv L).injective h
  rcases perimTag_cases (L := L) (t := t) p with ⟨v, hv, hpv⟩ | ⟨s, k, hpk⟩
  · refine Or.inl ⟨v, hv, perimTag_old_mem (ht.symm.trans hpv), ?_⟩
    rw [perimVertex, hpv]
    rfl
  · rcases perimTag_cases (L := L) (t := t') p' with ⟨v, -, hpv⟩ | ⟨s', k', hpk'⟩
    · rw [hpk, hpv] at ht
      cases ht
    · rw [hpk, hpk'] at ht
      have hs : side L t s = side L t' s' := by
        simp only [Tag.path.injEq] at ht
        exact ht.1
      refine Or.inr ⟨side L t s, side_subset L t s, hs ▸ side_subset L t' s',
        ⟨k + 1, by omega⟩, by simp, by simp; omega, ?_⟩
      rw [perimVertex, pathVertex, hpk, pathTag_of_pos (by simp) (by simp; omega)]
      rfl

/-- Private collar vertices of distinct triangles are distinct. -/
theorem ringVertex_succ_ne {t t' : Face L.base.toPre 2} (h : t ≠ t') (k k' : Fin L.depth)
    (i : Fin (perimeter L t)) (i' : Fin (perimeter L t')) :
    ringVertex L t k.succ i ≠ ringVertex L t' k'.succ i' := by
  intro hv
  have := (numEquiv L).injective hv
  rw [ringTag_succ, ringTag_succ] at this
  simp only [Tag.ring.injEq] at this
  exact h this.1

/-- Distinct triangles have distinct centres. -/
theorem centerVertex_injective : Function.Injective (centerVertex L) := by
  intro t t' h
  have := (numEquiv L).injective h
  simpa using this

end Vertices

section Faces

variable (L : Plan n)

/-- Segment `i` of the path subdividing the old edge `e`. -/
noncomputable def segment (e : EdgeOf L.base) : Fin (L.weight e) → EdgeOf (mesh L) :=
  fun i => edgeEquiv L (.inl ⟨e, i⟩)

variable {L}

private theorem map_pair {α β : Type*} [DecidableEq α] [DecidableEq β] (f : α ↪ β) (a b : α) :
    ({a, b} : Finset α).map f = {f a, f b} := by
  simp [Finset.map_insert]

private theorem map_stripTri {m : ℕ} {α β : Type*} [DecidableEq α] [DecidableEq β] (f : α ↪ β)
    (a b : Fin m → α) (z : Bool × Fin m) :
    (stripTri a b z).map f = stripTri (fun i => f (a i)) (fun i => f (b i)) z := by
  rcases z with ⟨s, i⟩
  cases s <;> simp [stripTri, outer, inner, Finset.map_insert]

private theorem map_stripEdge {m : ℕ} {α β : Type*} [DecidableEq α] [DecidableEq β] (f : α ↪ β)
    (a b : Fin m → α) (r : Fin 4) (i : Fin m) :
    (stripEdge a b (r, i)).map f = stripEdge (fun i => f (a i)) (fun i => f (b i)) (r, i) := by
  fin_cases r <;> simp [stripEdge, Finset.map_insert]

/-- A segment joins two consecutive vertices of its path. -/
theorem segment_val (e : EdgeOf L.base) (i : Fin (L.weight e)) :
    (segment L e i).1 = {pathVertex L e i.castSucc, pathVertex L e i.succ} := by
  rw [segment, edgeEquiv_val]
  exact map_pair _ _ _

/-- Distinct segment labels give distinct edges of the subdivision. -/
theorem segment_injective (L : Plan n) :
    Function.Injective (fun p : Σ e, Fin (L.weight e) => segment L p.1 p.2) :=
  fun _ _ h => Sum.inl_injective ((edgeEquiv L).injective h)

/-- The segment at each perimeter position joins that position to the next one. -/
theorem segment_perimEquiv (t : Face L.base.toPre 2) (p : Fin (perimeter L t)) :
    (segment L (side L t (perimEquiv p).1) (perimEquiv p).2).1 =
      {perimVertex L t p, perimVertex L t (cycNext p)} := by
  rw [segment, edgeEquiv_val, perimEquiv_apply]
  change (segTags L _ _).map _ = _
  rw [segTags_perimSeg, map_pair, perimVertex, perimVertex, perimTag_cycNext]
  rfl

theorem edgeEquiv_inl (p : Σ e : EdgeOf L.base, Fin (L.weight e)) :
    edgeEquiv L (.inl p) = segment L p.1 p.2 := rfl

/-- Edge `i` of the private ring `k + 1`. -/
theorem edgeEquiv_ring_val (t : Face L.base.toPre 2) (k : Fin L.depth)
    (i : Fin (perimeter L t)) :
    (edgeEquiv L (.inr ⟨t, .ring k i⟩)).1 =
      {ringVertex L t k.succ i, ringVertex L t k.succ (cycNext i)} := by
  rw [edgeEquiv_val]
  change ({.ring t k i, .ring t k (cycNext i)} : Finset (Tag L)).map _ = _
  rw [map_pair, ringVertex, ringVertex, ringTag_succ, ringTag_succ]
  rfl

/-- The radial edge at position `i` of band `j`. -/
theorem edgeEquiv_radial_val (t : Face L.base.toPre 2) (j : Fin L.depth)
    (i : Fin (perimeter L t)) :
    (edgeEquiv L (.inr ⟨t, .radial j i⟩)).1 =
      stripEdge (ringVertex L t j.castSucc) (ringVertex L t j.succ) (3, i) := by
  rw [edgeEquiv_val]
  exact map_stripEdge _ _ _ _ _

/-- The diagonal edge at position `i` of band `j`. -/
theorem edgeEquiv_diagonal_val (t : Face L.base.toPre 2) (j : Fin L.depth)
    (i : Fin (perimeter L t)) :
    (edgeEquiv L (.inr ⟨t, .diagonal j i⟩)).1 =
      stripEdge (ringVertex L t j.castSucc) (ringVertex L t j.succ) (2, i) := by
  rw [edgeEquiv_val]
  exact map_stripEdge _ _ _ _ _

/-- The spoke from vertex `i` of the last ring to the centre. -/
theorem edgeEquiv_spoke_val (t : Face L.base.toPre 2) (i : Fin (perimeter L t)) :
    (edgeEquiv L (.inr ⟨t, .spoke i⟩)).1 =
      {ringVertex L t (Fin.last _) i, centerVertex L t} := by
  rw [edgeEquiv_val]
  change ({.ring t (lastBand L) i, .center t} : Finset (Tag L)).map _ = _
  rw [map_pair, ringVertex, ringTag_last]
  rfl

/-- The triangle of band `j` at position `i`: outer for `false`, inner for `true`. -/
theorem triEquiv_band_val (t : Face L.base.toPre 2) (j : Fin L.depth) (s : Bool)
    (i : Fin (perimeter L t)) :
    (triEquiv L ⟨t, .band j s i⟩).1 =
      stripTri (ringVertex L t j.castSucc) (ringVertex L t j.succ) (s, i) := by
  rw [triEquiv_val]
  exact map_stripTri _ _ _ _

/-- The cap triangle at position `i` of the last ring. -/
theorem triEquiv_cap_val (t : Face L.base.toPre 2) (i : Fin (perimeter L t)) :
    (triEquiv L ⟨t, .cap i⟩).1 =
      {centerVertex L t, ringVertex L t (Fin.last _) i,
        ringVertex L t (Fin.last _) (cycNext i)} := by
  rw [triEquiv_val]
  change ({.center t, .ring t (lastBand L) i, .ring t (lastBand L) (cycNext i)} :
    Finset (Tag L)).map _ = _
  simp only [Finset.map_insert, Finset.map_singleton, ringVertex, ringTag_last]
  rfl

end Faces

section Counts

variable (L : Plan n)

private def supportedEquiv :
    {a : Tag L // a.Supported} ≃ {v : Fin n // {v} ∈ L.base.faces} ⊕
      (Σ e : EdgeOf L.base, Fin (L.weight e - 1)) ⊕
      (Σ t : Face L.base.toPre 2, (Fin L.depth × Fin (perimeter L t)) ⊕ Unit) where
  toFun
    | ⟨.old v, h⟩ => .inl ⟨v, h⟩
    | ⟨.path e k, _⟩ => .inr (.inl ⟨e, k⟩)
    | ⟨.ring t k i, _⟩ => .inr (.inr ⟨t, .inl (k, i)⟩)
    | ⟨.center t, _⟩ => .inr (.inr ⟨t, .inr ()⟩)
  invFun
    | .inl ⟨v, h⟩ => ⟨.old v, h⟩
    | .inr (.inl ⟨e, k⟩) => ⟨.path e k, trivial⟩
    | .inr (.inr ⟨t, .inl (k, i)⟩) => ⟨.ring t k i, trivial⟩
    | .inr (.inr ⟨t, .inr ()⟩) => ⟨.center t, trivial⟩
  left_inv := by
    rintro ⟨a, h⟩
    cases a <;> rfl
  right_inv := by
    rintro (⟨v, h⟩ | ⟨e, k⟩ | ⟨t, ⟨k, i⟩ | ⟨⟩⟩) <;> rfl

private noncomputable def baseVertexEquiv :
    {v : Fin n // {v} ∈ L.base.faces} ≃ Face L.base.toPre 0 :=
  Equiv.ofBijective (fun v => ⟨{v.1}, v.2, Finset.card_singleton _⟩)
    ⟨fun a b h => Subtype.ext (Finset.singleton_inj.mp (congrArg Subtype.val h)),
      fun s => by
        obtain ⟨v, hv⟩ := Finset.card_eq_one.mp s.2.2
        refine ⟨⟨v, ?_⟩, Subtype.ext hv.symm⟩
        rw [← hv]
        exact s.2.1⟩

/-- The vertices of the subdivision: the old vertices, `weight e - 1` path vertices per edge
and `depth * perimeter + 1` collar vertices per triangle. -/
theorem card_vertexFaces :
    Fintype.card (Face (mesh L).toPre 0) = Fintype.card (Face L.base.toPre 0) +
      ∑ e, (L.weight e - 1) + ∑ t, (L.depth * perimeter L t + 1) := by
  rw [← Fintype.card_congr (vertexEquiv L), Fintype.card_congr (supportedEquiv L),
    ← Fintype.card_congr (baseVertexEquiv L)]
  simp only [Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin, Fintype.card_prod,
    Fintype.card_unit]
  omega

/-- The edges of the subdivision: the segments of every path and `(3 depth + 1) perimeter`
private edges per triangle. -/
theorem card_edges :
    Fintype.card (EdgeOf (mesh L)) =
      ∑ e, L.weight e + ∑ t, (3 * L.depth + 1) * perimeter L t := by
  rw [← Fintype.card_congr (edgeEquiv L)]
  simp only [Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin, CollarEdge.card]

/-- The triangles of the subdivision: `(2 depth + 1) perimeter` per old triangle. -/
theorem card_triangles :
    Fintype.card (Face (mesh L).toPre 2) = ∑ t, (2 * L.depth + 1) * perimeter L t := by
  rw [← Fintype.card_congr (triEquiv L)]
  simp only [Fintype.card_sigma, CollarTri.card]

/-- Every face of the subdivision has at most three vertices. -/
theorem mesh_card_le (s : Finset (Fin (vertices L))) (hs : s ∈ (mesh L).faces) :
    s.card ≤ 3 := by
  have := card_le_three_of_mem_tagFaces L ((mem_mesh L).mp hs)
  rwa [Finset.card_map] at this

/-- The subdivision is empty exactly when the base complex is empty. -/
theorem mesh_faces_eq_empty_iff : (mesh L).faces = ∅ ↔ L.base.faces = ∅ := by
  rw [← tagFaces_eq_empty_iff L]
  change (tagFaces L).map _ = ∅ ↔ _
  rw [Finset.map_eq_empty]

/-- An old label is a vertex of the subdivision exactly when it is a vertex of the base. -/
theorem singleton_oldVertex_mem_iff (v : Fin n) :
    {oldVertex L v} ∈ (mesh L).faces ↔ {v} ∈ L.base.faces := by
  rw [mem_mesh, Finset.map_singleton, oldVertex, Equiv.toEmbedding_apply,
    Equiv.symm_apply_apply]
  exact singleton_mem_tagFaces L (.old v)

/-- An old vertex on an edge of the subdivision lies on an old edge. -/
theorem exists_edge_of_oldVertex_mem (x : EdgeOf (mesh L)) {v : Fin n}
    (h : oldVertex L v ∈ x.1) : ∃ e : EdgeOf L.base, v ∈ e.1 := by
  obtain ⟨y, rfl⟩ := (edgeEquiv L).surjective x
  rw [edgeEquiv_val, oldVertex, Finset.mem_map_equiv, Equiv.symm_apply_apply] at h
  exact exists_edge_of_old_mem L (edgeTags_mem L y) (edgeTags_card L y) h

end Counts

end TDA.Simplicial.Localization
