import TDA.Simplicial.Localization.Subdivision.Tags

set_option autoImplicit false

/-!
# The faces of the unit-edge subdivision

The generators of the subdivision on tags are the singletons of the supported old labels, the
segments `segTags` of every edge path and the collar triangles `triTags`: in band `j` of the
collar of `t`, the cyclic strip of `TDA.Simplicial.Patch` between rings `j` and `j + 1`, and the
cone over the last ring. `tagFaces L` is their nonempty downward closure, and `mesh L` is its
image under the numbering `numEquiv L`.

`edgeEquiv`, `triEquiv` and `vertexEquiv` identify the edges, triangles and vertices of
`mesh L` with the segment and collar edge labels, the collar triangle labels and the supported
tags.
-/

open TDA.Simplicial TDA.Simplicial.Patch

namespace TDA.Simplicial.Localization

variable {n : ℕ}

/-- Edge labels: the segments of the edge paths, then the private edges of each collar. -/
abbrev EdgeLabel (L : Plan n) :=
  (Σ e : EdgeOf L.base, Fin (L.weight e)) ⊕
    Σ t : Face L.base.toPre 2, CollarEdge L.depth (perimeter L t)

/-- Triangle labels: the triangles of each collar. -/
abbrev TriLabel (L : Plan n) := Σ t : Face L.base.toPre 2, CollarTri L.depth (perimeter L t)

section Defs

variable (L : Plan n)

/-- The tags of each labelled edge. Band `j` lies between rings `j` and `j + 1`. -/
def edgeTags : EdgeLabel L → Finset (Tag L)
  | .inl ⟨e, i⟩ => segTags L e i
  | .inr ⟨t, .ring k i⟩ => {.ring t k i, .ring t k (cycNext i)}
  | .inr ⟨t, .radial j i⟩ => stripEdge (ringTag L t j.castSucc) (ringTag L t j.succ) (3, i)
  | .inr ⟨t, .diagonal j i⟩ => stripEdge (ringTag L t j.castSucc) (ringTag L t j.succ) (2, i)
  | .inr ⟨t, .spoke i⟩ => {.ring t (lastBand L) i, .center t}

/-- The tags of each labelled triangle. -/
def triTags : TriLabel L → Finset (Tag L)
  | ⟨t, .band j s i⟩ => stripTri (ringTag L t j.castSucc) (ringTag L t j.succ) (s, i)
  | ⟨t, .cap i⟩ => {.center t, .ring t (lastBand L) i, .ring t (lastBand L) (cycNext i)}

/-- The generating faces on tags: supported old singletons, segments and collar triangles. -/
noncomputable def generators : Finset (Finset (Tag L)) :=
  ((Finset.univ.filter fun v : Fin n => {v} ∈ L.base.faces).image
      fun v => ({.old v} : Finset (Tag L))) ∪
    (Finset.univ.image fun p : Σ e : EdgeOf L.base, Fin (L.weight e) => segTags L p.1 p.2) ∪
    Finset.univ.image (triTags L)

/-- The nonempty downward closure of the generators. -/
noncomputable def tagFaces : Finset (Finset (Tag L)) :=
  (generators L).biUnion fun g => g.powerset.filter (·.Nonempty)

end Defs

section Closure

variable {L : Plan n}

private theorem generators_cases {g : Finset (Tag L)} (hg : g ∈ generators L)
    {P : Finset (Tag L) → Prop}
    (h1 : ∀ v, {v} ∈ L.base.faces → P {.old v})
    (h2 : ∀ (e : EdgeOf L.base) (i : Fin (L.weight e)), P (segTags L e i))
    (h3 : ∀ x, P (triTags L x)) : P g := by
  simp only [generators, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, true_and] at hg
  rcases hg with (⟨v, hv, rfl⟩ | ⟨p, rfl⟩) | ⟨x, rfl⟩
  · exact h1 v hv
  · exact h2 p.1 p.2
  · exact h3 x

private theorem single_mem_generators {v : Fin n} (hv : {v} ∈ L.base.faces) :
    ({.old v} : Finset (Tag L)) ∈ generators L := by
  simp only [generators, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, true_and]
  exact Or.inl (Or.inl ⟨v, hv, rfl⟩)

private theorem seg_mem_generators (e : EdgeOf L.base) (i : Fin (L.weight e)) :
    segTags L e i ∈ generators L := by
  simp only [generators, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
  exact Or.inl (Or.inr ⟨⟨e, i⟩, rfl⟩)

private theorem tri_mem_generators (x : TriLabel L) : triTags L x ∈ generators L := by
  simp only [generators, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
  exact Or.inr ⟨x, rfl⟩

private theorem mem_tagFaces {u : Finset (Tag L)} :
    u ∈ tagFaces L ↔ u.Nonempty ∧ ∃ g ∈ generators L, u ⊆ g := by
  simp only [tagFaces, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_powerset]
  constructor
  · rintro ⟨g, hg, hu, hne⟩
    exact ⟨hne, g, hg, hu⟩
  · rintro ⟨hne, g, hg, hu⟩
    exact ⟨g, hg, hu, hne⟩

end Closure

/-- The unit-edge subdivision: the tagged faces, numbered by `numEquiv L`. -/
noncomputable def mesh (L : Plan n) : FiniteComplex (vertices L) where
  faces := (tagFaces L).map (numEquiv L).finsetCongr.toEmbedding
  nonempty := by
    intro s hs
    rw [Finset.mem_map_equiv, Equiv.finsetCongr_symm, Equiv.finsetCongr_apply] at hs
    exact Finset.map_nonempty.mp (mem_tagFaces.mp hs).1
  downClosed := by
    intro s u hs hu hus
    rw [Finset.mem_map_equiv, Equiv.finsetCongr_symm, Equiv.finsetCongr_apply] at hs ⊢
    obtain ⟨_, g, hg, hsub⟩ := mem_tagFaces.mp hs
    exact mem_tagFaces.mpr ⟨hu.map, g, hg, (Finset.map_subset_map.mpr hus).trans hsub⟩

section Faces

variable (L : Plan n)

theorem mem_mesh {s : Finset (Fin (vertices L))} :
    s ∈ (mesh L).faces ↔ s.map (numEquiv L).symm.toEmbedding ∈ tagFaces L := by
  change s ∈ (tagFaces L).map _ ↔ _
  rw [Finset.mem_map_equiv, Equiv.finsetCongr_symm, Equiv.finsetCongr_apply]

/-- The faces of `mesh L` of each dimension correspond to the tagged faces of that size. -/
noncomputable def faceEquiv (d : ℕ) :
    Face (mesh L).toPre d ≃ {u : Finset (Tag L) // u ∈ tagFaces L ∧ u.card = d + 1} :=
  (numEquiv L).symm.finsetCongr.subtypeEquiv fun s => by
    rw [Equiv.finsetCongr_apply, Finset.card_map, ← mem_mesh]
    exact Iff.rfl

private theorem faceEquiv_symm_val (d : ℕ)
    (u : {u : Finset (Tag L) // u ∈ tagFaces L ∧ u.card = d + 1}) :
    ((faceEquiv L d).symm u).1 = u.1.map (numEquiv L).toEmbedding := rfl

private theorem gen_mem_tagFaces {g : Finset (Tag L)} (hg : g ∈ generators L)
    (hne : g.Nonempty) : g ∈ tagFaces L :=
  mem_tagFaces.mpr ⟨hne, g, hg, subset_rfl⟩

private theorem strip_hyps (t : Face L.base.toPre 2) (j : Fin L.depth) :
    3 ≤ perimeter L t ∧ Function.Injective (ringTag L t j.castSucc) ∧
      Function.Injective (ringTag L t j.succ) ∧
      Disjoint (Set.range (ringTag L t j.castSucc)) (Set.range (ringTag L t j.succ)) :=
  ⟨three_le_perimeter L t, ringTag_injective _, ringTag_injective _, ringTag_disjoint j⟩

private theorem pair_of_subset_triple {α : Type*} [DecidableEq α] {u : Finset α}
    {x y z : α} (hc : u.card = 2) (hsub : u ⊆ {x, y, z}) :
    u = {x, y} ∨ u = {x, z} ∨ u = {y, z} := by
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hc
  have ha : a ∈ ({x, y, z} : Finset α) := hsub (by simp)
  have hb : b ∈ ({x, y, z} : Finset α) := hsub (by simp)
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
  all_goals first
    | exact absurd rfl hab
    | (left; rfl)
    | (right; left; rfl)
    | (right; right; rfl)
    | (left; exact Finset.pair_comm _ _)
    | (right; left; exact Finset.pair_comm _ _)
    | (right; right; exact Finset.pair_comm _ _)

private theorem ring_ne_next (t : Face L.base.toPre 2) (k : Fin L.depth)
    (i : Fin (perimeter L t)) : (Tag.ring t k i : Tag L) ≠ .ring t k (cycNext i) := by
  intro h
  simp only [Tag.ring.injEq, heq_eq_eq, true_and] at h
  exact cycNext_ne (by have := three_le_perimeter L t; omega) i h.symm

/-- The tags of segment `i` of the path of `e` are those of its two path vertices. -/
theorem edgeTags_segment (e : EdgeOf L.base) (i : Fin (L.weight e)) :
    edgeTags L (.inl ⟨e, i⟩) = {pathTag L e i.castSucc, pathTag L e i.succ} := rfl

theorem edgeTags_card (x : EdgeLabel L) : (edgeTags L x).card = 2 := by
  rcases x with ⟨e, i⟩ | ⟨t, c⟩
  · exact segTags_card i.isLt
  · cases c with
    | ring k i => exact Finset.card_pair (ring_ne_next L t k i)
    | radial j i =>
      obtain ⟨hm, ha, hb, hab⟩ := strip_hyps L t j
      exact ((stripEdge_exhaustive _ _ hm ha hb hab _).mpr ⟨(3, i), rfl⟩).1
    | diagonal j i =>
      obtain ⟨hm, ha, hb, hab⟩ := strip_hyps L t j
      exact ((stripEdge_exhaustive _ _ hm ha hb hab _).mpr ⟨(2, i), rfl⟩).1
    | spoke i => exact Finset.card_pair (by simp)

private theorem triTags_card (x : TriLabel L) : (triTags L x).card = 3 := by
  rcases x with ⟨t, ⟨j, s, i⟩ | i⟩
  · obtain ⟨hm, ha, hb, hab⟩ := strip_hyps L t j
    exact stripTri_card _ _ hm ha hb hab _
  · exact Finset.card_eq_three.mpr ⟨_, _, _, by simp, by simp, ring_ne_next L t _ i, rfl⟩

private theorem triTags_mem (x : TriLabel L) : triTags L x ∈ tagFaces L :=
  gen_mem_tagFaces L (tri_mem_generators x)
    (Finset.card_pos.mp (by rw [triTags_card]; omega))

theorem edgeTags_mem (x : EdgeLabel L) : edgeTags L x ∈ tagFaces L := by
  have hne : (edgeTags L x).Nonempty := Finset.card_pos.mp (by rw [edgeTags_card]; omega)
  refine mem_tagFaces.mpr ⟨hne, ?_⟩
  rcases x with ⟨e, i⟩ | ⟨t, c⟩
  · exact ⟨_, seg_mem_generators e i, subset_rfl⟩
  · cases c with
    | ring k i =>
      refine ⟨_, tri_mem_generators ⟨t, .band k true i⟩, ?_⟩
      intro a ha
      simp only [edgeTags, Finset.mem_insert, Finset.mem_singleton] at ha
      simp only [triTags, stripTri, inner, ringTag_succ, Finset.mem_insert,
        Finset.mem_singleton]
      rcases ha with rfl | rfl <;> simp
    | radial j i =>
      refine ⟨_, tri_mem_generators ⟨t, .band j true i⟩, ?_⟩
      intro a ha
      simp only [edgeTags, stripEdge, Finset.mem_insert, Finset.mem_singleton] at ha
      simp only [triTags, stripTri, inner, Finset.mem_insert, Finset.mem_singleton]
      rcases ha with rfl | rfl <;> simp
    | diagonal j i =>
      refine ⟨_, tri_mem_generators ⟨t, .band j true i⟩, ?_⟩
      intro a ha
      simp only [edgeTags, stripEdge, Finset.mem_insert, Finset.mem_singleton] at ha
      simp only [triTags, stripTri, inner, Finset.mem_insert, Finset.mem_singleton]
      rcases ha with rfl | rfl <;> simp
    | spoke i =>
      refine ⟨_, tri_mem_generators ⟨t, .cap i⟩, ?_⟩
      intro a ha
      simp only [edgeTags, Finset.mem_insert, Finset.mem_singleton] at ha
      simp only [triTags, Finset.mem_insert, Finset.mem_singleton]
      rcases ha with rfl | rfl <;> simp

/-! ### Profiles: owner and ring range of a labelled face -/

private structure Profile (u : Finset (Tag L)) (o : Option (Face L.base.toPre 2))
    (lo hi : ℕ) : Prop where
  owner_mem : ∀ a ∈ u, a.owner = none ∨ a.owner = o
  level_mem : ∀ a ∈ u, lo ≤ a.level ∧ a.level ≤ hi
  top : ∃ a ∈ u, a.owner = o ∧ a.level = hi
  bot : ∃ a ∈ u, a.level = lo

private theorem Profile.unique {u : Finset (Tag L)} {o o' : Option (Face L.base.toPre 2)}
    {lo lo' hi hi' : ℕ} (h : Profile L u o lo hi) (h' : Profile L u o' lo' hi') :
    o = o' ∧ lo = lo' ∧ hi = hi' := by
  obtain ⟨a, ha, hao, hal⟩ := h.top
  obtain ⟨a', ha', hao', hal'⟩ := h'.top
  obtain ⟨b, hb, hbl⟩ := h.bot
  obtain ⟨b', hb', hbl'⟩ := h'.bot
  have e1 := (h'.level_mem a ha).2
  have e2 := (h.level_mem a' ha').2
  have e3 := (h'.level_mem b hb).1
  have e4 := (h.level_mem b' hb').1
  refine ⟨?_, by omega, by omega⟩
  rcases h'.owner_mem a ha with h1 | h1
  · rcases h.owner_mem a' ha' with h2 | h2
    · exact hao.symm.trans (h1.trans (h2.symm.trans hao'))
    · exact (hao'.symm.trans h2).symm
  · exact hao.symm.trans h1

private def eOwner : EdgeLabel L → Option (Face L.base.toPre 2)
  | .inl _ => none
  | .inr ⟨t, _⟩ => some t

private def eLo : EdgeLabel L → ℕ
  | .inl _ => 0
  | .inr ⟨_, .ring k _⟩ => k + 1
  | .inr ⟨_, .radial j _⟩ => j
  | .inr ⟨_, .diagonal j _⟩ => j
  | .inr ⟨_, .spoke _⟩ => L.depth

private def eHi : EdgeLabel L → ℕ
  | .inl _ => 0
  | .inr ⟨_, .ring k _⟩ => k + 1
  | .inr ⟨_, .radial j _⟩ => j + 1
  | .inr ⟨_, .diagonal j _⟩ => j + 1
  | .inr ⟨_, .spoke _⟩ => L.depth + 1

private theorem level_last (t : Face L.base.toPre 2) (i : Fin (perimeter L t)) :
    (Tag.ring t (lastBand L) i : Tag L).level = L.depth := by
  have := L.depth_pos
  simp only [Tag.level, lastBand]
  omega

private theorem pair_profile {x y : Tag L} {o : Option (Face L.base.toPre 2)} {lo hi : ℕ}
    (hx : (x.owner = none ∨ x.owner = o) ∧ x.level = lo) (hy : y.owner = o ∧ y.level = hi)
    (hle : lo ≤ hi) : Profile L {x, y} o lo hi where
  owner_mem a ha := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl
    · exact hx.1
    · exact Or.inr hy.1
  level_mem a ha := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl <;> omega
  top := ⟨y, by simp, hy⟩
  bot := ⟨x, by simp, hx.2⟩

private theorem edgeTags_profile (x : EdgeLabel L) :
    Profile L (edgeTags L x) (eOwner L x) (eLo L x) (eHi L x) := by
  rcases x with ⟨e, i⟩ | ⟨t, c⟩
  · exact pair_profile L ⟨Or.inl (owner_pathTag _ _), level_pathTag _ _⟩
      ⟨owner_pathTag _ _, level_pathTag _ _⟩ le_rfl
  · cases c with
    | ring k i =>
      exact pair_profile L ⟨Or.inr rfl, rfl⟩ ⟨rfl, rfl⟩ le_rfl
    | radial j i =>
      refine pair_profile L ⟨owner_ringTag _ _, level_ringTag _ _⟩ ⟨?_, ?_⟩
        (by simp only [eLo, eHi]; omega)
      · rw [ringTag_succ]; rfl
      · rw [level_ringTag]; rfl
    | diagonal j i =>
      refine pair_profile L ⟨owner_ringTag _ _, level_ringTag _ _⟩ ⟨?_, ?_⟩
        (by simp only [eLo, eHi]; omega)
      · rw [ringTag_succ]; rfl
      · rw [level_ringTag]; rfl
    | spoke i =>
      exact pair_profile L ⟨Or.inr rfl, level_last L t i⟩ ⟨rfl, rfl⟩ (by simp [eLo, eHi])

private def tLo : TriLabel L → ℕ
  | ⟨_, .band j _ _⟩ => j
  | ⟨_, .cap _⟩ => L.depth

private def tHi : TriLabel L → ℕ
  | ⟨_, .band j _ _⟩ => j + 1
  | ⟨_, .cap _⟩ => L.depth + 1

private theorem triTags_profile (x : TriLabel L) :
    Profile L (triTags L x) (some x.1) (tLo L x) (tHi L x) := by
  rcases x with ⟨t, ⟨j, s, i⟩ | i⟩
  · have hown : ∀ k i, (ringTag L t k i).owner = none ∨ (ringTag L t k i).owner = some t :=
      owner_ringTag
    have hlev : ∀ k i, (ringTag L t k i).level = k := level_ringTag
    refine ⟨?_, ?_, ?_, ⟨ringTag L t j.castSucc i, ?_, by rw [hlev]; rfl⟩⟩
    · intro a ha
      cases s <;> simp only [triTags, stripTri, outer, inner, Finset.mem_insert,
        Finset.mem_singleton] at ha <;> rcases ha with rfl | rfl | rfl <;> exact hown _ _
    · intro a ha
      cases s <;> simp only [triTags, stripTri, outer, inner, Finset.mem_insert,
        Finset.mem_singleton] at ha <;> rcases ha with rfl | rfl | rfl <;>
        simp only [hlev, Fin.val_castSucc, Fin.val_succ, tLo, tHi] <;> omega
    · refine ⟨ringTag L t j.succ (cycNext i), ?_, by rw [ringTag_succ]; rfl,
        by rw [hlev]; rfl⟩
      cases s <;> simp [triTags, stripTri, outer, inner]
    · cases s <;> simp [triTags, stripTri, outer, inner]
  · refine ⟨?_, ?_, ⟨.center t, by simp [triTags], rfl, rfl⟩,
      ⟨.ring t (lastBand L) i, by simp [triTags], level_last L t i⟩⟩
    · intro a ha
      simp only [triTags, Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl | rfl <;> exact Or.inr rfl
    · intro a ha
      simp only [triTags, Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl | rfl
      · simp [Tag.level, tLo, tHi]
      · rw [level_last]; simp [tLo, tHi]
      · rw [level_last]; simp [tLo, tHi]

/-! ### Injectivity -/

private theorem segTags_inj {e e' : EdgeOf L.base} {i : Fin (L.weight e)}
    {i' : Fin (L.weight e')} (h : segTags L e i = segTags L e' i') :
    e = e' ∧ (i : ℕ) = i' := by
  have key : ∀ {e e' : EdgeOf L.base} {i i' : ℕ}, i < L.weight e → 2 ≤ L.weight e →
      segTags L e i = segTags L e' i' → e = e' := by
    intro e e' i i' hi hw h
    obtain ⟨k, hk⟩ : ∃ k : Fin (L.weight e - 1), Tag.path e k ∈ segTags L e i := by
      rcases Nat.eq_zero_or_pos i with rfl | hpos
      · refine ⟨⟨0, by omega⟩, ?_⟩
        rw [segTags, pathTag_of_pos (by omega) (show 0 + 1 < L.weight e by omega)]
        simp
      · refine ⟨⟨i - 1, by omega⟩, ?_⟩
        rw [segTags, pathTag_of_pos hpos hi]
        simp
    rw [h] at hk
    simp only [segTags, Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with hk | hk
    · exact (pathTag_eq_path hk.symm).symm
    · exact (pathTag_eq_path hk.symm).symm
  by_cases hw : 2 ≤ L.weight e
  · obtain rfl := key i.isLt hw h
    exact ⟨rfl, segTags_injOn i.isLt i'.isLt h⟩
  by_cases hw' : 2 ≤ L.weight e'
  · obtain rfl := key i'.isLt hw' h.symm
    exact ⟨rfl, segTags_injOn i.isLt i'.isLt h⟩
  have h1 : L.weight e = 1 := by have := L.positive e; omega
  have h1' : L.weight e' = 1 := by have := L.positive e'; omega
  have hi : (i : ℕ) = 0 := by have := i.isLt; omega
  have hi' : (i' : ℕ) = 0 := by have := i'.isLt; omega
  have hw1 : pathTag L e 1 = .old (edgeHi e) := by rw [← pathTag_weight e, h1]
  have hw1' : pathTag L e' 1 = .old (edgeHi e') := by rw [← pathTag_weight e', h1']
  rw [segTags, segTags, hi, hi', zero_add, pathTag_zero, pathTag_zero, hw1, hw1'] at h
  refine ⟨Subtype.ext ?_, by rw [hi, hi']⟩
  have hsub : e.1 ⊆ e'.1 := by
    rw [edge_eq e, edge_eq e']
    intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    have hmem : (Tag.old v : Tag L) ∈ ({.old (edgeLo e'), .old (edgeHi e')} : Finset _) := by
      rw [← h]
      rcases hv with rfl | rfl <;> simp
    simp only [Finset.mem_insert, Finset.mem_singleton, Tag.old.injEq] at hmem
    simpa using hmem
  exact Finset.eq_of_subset_of_card_le hsub (by rw [e.2.2, e'.2.2])

private theorem edgeTags_injective : Function.Injective (edgeTags L) := by
  intro x y h
  have hp := edgeTags_profile L y
  rw [← h] at hp
  obtain ⟨ho, hlo, hhi⟩ := Profile.unique L (edgeTags_profile L x) hp
  rcases x with ⟨e, i⟩ | ⟨t, c⟩ <;> rcases y with ⟨e', i'⟩ | ⟨t', c'⟩
  · obtain ⟨rfl, hi⟩ := segTags_inj L h
    rw [Fin.ext hi]
  · simp [eOwner] at ho
  · simp [eOwner] at ho
  simp only [eOwner, Option.some.injEq] at ho
  subst ho
  obtain ⟨hm, -⟩ := strip_hyps L t (lastBand L)
  cases c with
  | ring k i =>
    cases c' with
    | ring k' i' =>
      simp only [eLo] at hlo
      obtain rfl : k = k' := Fin.ext (by omega)
      have := cycPair_injective (fun i => (Tag.ring t k i : Tag L)) hm
        (fun a b h => by simpa using h) h
      rw [this]
    | radial j i' => simp only [eLo, eHi] at hlo hhi; omega
    | diagonal j i' => simp only [eLo, eHi] at hlo hhi; omega
    | spoke i' => simp only [eLo, eHi] at hlo hhi; omega
  | radial j i =>
    cases c' with
    | ring k' i' => simp only [eLo, eHi] at hlo hhi; omega
    | radial j' i' =>
      simp only [eLo] at hlo
      obtain rfl : j = j' := Fin.ext hlo
      obtain ⟨hm, ha, hb, hab⟩ := strip_hyps L t j
      have := stripEdge_injective _ _ hm ha hb hab
        (show stripEdge _ _ (3, i) = stripEdge _ _ (3, i') from h)
      simp only [Prod.mk.injEq, true_and] at this
      rw [this]
    | diagonal j' i' =>
      simp only [eLo] at hlo
      obtain rfl : j = j' := Fin.ext hlo
      obtain ⟨hm, ha, hb, hab⟩ := strip_hyps L t j
      have := stripEdge_injective _ _ hm ha hb hab
        (show stripEdge _ _ (3, i) = stripEdge _ _ (2, i') from h)
      simp at this
    | spoke i' => simp only [eLo] at hlo; have := j.isLt; omega
  | diagonal j i =>
    cases c' with
    | ring k' i' => simp only [eLo, eHi] at hlo hhi; omega
    | radial j' i' =>
      simp only [eLo] at hlo
      obtain rfl : j = j' := Fin.ext hlo
      obtain ⟨hm, ha, hb, hab⟩ := strip_hyps L t j
      have := stripEdge_injective _ _ hm ha hb hab
        (show stripEdge _ _ (2, i) = stripEdge _ _ (3, i') from h)
      simp at this
    | diagonal j' i' =>
      simp only [eLo] at hlo
      obtain rfl : j = j' := Fin.ext hlo
      obtain ⟨hm, ha, hb, hab⟩ := strip_hyps L t j
      have := stripEdge_injective _ _ hm ha hb hab
        (show stripEdge _ _ (2, i) = stripEdge _ _ (2, i') from h)
      simp only [Prod.mk.injEq, true_and] at this
      rw [this]
    | spoke i' => simp only [eLo] at hlo; have := j.isLt; omega
  | spoke i =>
    cases c' with
    | ring k' i' => simp only [eLo, eHi] at hlo hhi; omega
    | radial j' i' => simp only [eLo] at hlo; have := j'.isLt; omega
    | diagonal j' i' => simp only [eLo] at hlo; have := j'.isLt; omega
    | spoke i' =>
      have hmem : (Tag.ring t (lastBand L) i : Tag L) ∈ edgeTags L (.inr ⟨t, .spoke i'⟩) := by
        rw [← h]
        simp [edgeTags]
      simp only [edgeTags, Finset.mem_insert, Finset.mem_singleton, Tag.ring.injEq,
        heq_eq_eq, true_and, reduceCtorEq, or_false] at hmem
      rw [hmem]

private theorem triTags_injective : Function.Injective (triTags L) := by
  intro x y h
  have hp := triTags_profile L y
  rw [← h] at hp
  obtain ⟨ho, hlo, hhi⟩ := Profile.unique L (triTags_profile L x) hp
  rcases x with ⟨t, c⟩
  rcases y with ⟨t', c'⟩
  simp only [Option.some.injEq] at ho
  subst ho
  cases c with
  | band j s i =>
    cases c' with
    | band j' s' i' =>
      simp only [tLo] at hlo
      obtain rfl : j = j' := Fin.ext hlo
      obtain ⟨hm, ha, hb, hab⟩ := strip_hyps L t j
      have := stripTri_injective _ _ hm ha hb hab h
      simp only [Prod.mk.injEq] at this
      rw [this.1, this.2]
    | cap i' => simp only [tHi] at hhi; have := j.isLt; omega
  | cap i =>
    cases c' with
    | band j' s' i' => simp only [tHi] at hhi; have := j'.isLt; omega
    | cap i' =>
      have hnot : ∀ k : Fin (perimeter L t), (Tag.center t : Tag L) ∉
          ({.ring t (lastBand L) k, .ring t (lastBand L) (cycNext k)} : Finset (Tag L)) := by
        intro k
        simp
      have h' := congrArg (fun u => Finset.erase u (Tag.center t)) h
      simp only [triTags] at h'
      rw [Finset.erase_insert (hnot i), Finset.erase_insert (hnot i')] at h'
      obtain ⟨hm, -⟩ := strip_hyps L t (lastBand L)
      have := cycPair_injective (fun i => (Tag.ring t (lastBand L) i : Tag L)) hm
        (fun a b h => by simpa using h) h'
      rw [this]

/-! ### Surjectivity -/

private theorem edgeTags_surj {u : Finset (Tag L)} (hu : u ∈ tagFaces L) (hc : u.card = 2) :
    ∃ x, edgeTags L x = u := by
  obtain ⟨-, g, hg, hsub⟩ := mem_tagFaces.mp hu
  revert hsub
  refine generators_cases hg (P := fun g => u ⊆ g → ∃ x, edgeTags L x = u) ?_ ?_ ?_
  · intro v _ hsub
    have := Finset.card_le_card hsub
    simp only [Finset.card_singleton] at this
    omega
  · intro e i hsub
    refine ⟨.inl ⟨e, i⟩, (Finset.eq_of_subset_of_card_le hsub ?_).symm⟩
    rw [hc]
    exact (segTags_card i.isLt).le
  · rintro ⟨t, ⟨j, s, i⟩ | i⟩ hsub
    · obtain ⟨hm, ha, hb, hab⟩ := strip_hyps L t j
      obtain ⟨⟨r, i'⟩, hq⟩ := (stripEdge_exhaustive _ _ hm ha hb hab u).mp ⟨hc, (s, i), hsub⟩
      subst hq
      fin_cases r
      · by_cases hj : (j : ℕ) = 0
        · have hj0 : j.castSucc = 0 := Fin.ext (by simp [hj])
          refine ⟨.inl ⟨side L t (perimSeg i').1, (perimSeg i').2⟩, ?_⟩
          simp only [edgeTags, stripEdge, hj0, ringTag_zero]
          rw [segTags_perimSeg, perimTag_cycNext]
        · have hk : j.castSucc = (⟨j - 1, by omega⟩ : Fin L.depth).succ :=
            Fin.ext (by simp; omega)
          refine ⟨.inr ⟨t, .ring ⟨j - 1, by omega⟩ i'⟩, ?_⟩
          simp only [edgeTags, stripEdge, hk, ringTag_succ]
      · exact ⟨.inr ⟨t, .ring j i'⟩, by simp [edgeTags, stripEdge, ringTag_succ]⟩
      · exact ⟨.inr ⟨t, .diagonal j i'⟩, rfl⟩
      · exact ⟨.inr ⟨t, .radial j i'⟩, rfl⟩
    · simp only [triTags] at hsub
      rcases pair_of_subset_triple hc hsub with rfl | rfl | rfl
      · exact ⟨.inr ⟨t, .spoke i⟩, Finset.pair_comm _ _⟩
      · exact ⟨.inr ⟨t, .spoke (cycNext i)⟩, Finset.pair_comm _ _⟩
      · exact ⟨.inr ⟨t, .ring (lastBand L) i⟩, rfl⟩

private theorem triTags_surj {u : Finset (Tag L)} (hu : u ∈ tagFaces L) (hc : u.card = 3) :
    ∃ x, triTags L x = u := by
  obtain ⟨-, g, hg, hsub⟩ := mem_tagFaces.mp hu
  revert hsub
  refine generators_cases hg (P := fun g => u ⊆ g → ∃ x, triTags L x = u) ?_ ?_ ?_
  · intro v _ hsub
    have := Finset.card_le_card hsub
    simp only [Finset.card_singleton] at this
    omega
  · intro e i hsub
    have h1 := Finset.card_le_card hsub
    have h2 : (segTags L e i).card ≤ 2 := Finset.card_le_two
    omega
  · intro x hsub
    exact ⟨x, (Finset.eq_of_subset_of_card_le hsub (by rw [hc, triTags_card])).symm⟩

/-- Every face of the tagged closure has at most three tags. -/
theorem card_le_three_of_mem_tagFaces {u : Finset (Tag L)} (hu : u ∈ tagFaces L) :
    u.card ≤ 3 := by
  obtain ⟨-, g, hg, hsub⟩ := mem_tagFaces.mp hu
  refine (Finset.card_le_card hsub).trans ?_
  refine generators_cases hg (P := fun g => g.card ≤ 3) ?_ ?_ ?_
  · intro v _
    simp
  · intro e i
    exact Finset.card_le_two.trans (by omega)
  · intro x
    rw [triTags_card]

/-! ### Vertices -/

/-- A tag is a vertex of the subdivision: an old label whose singleton is stored, or a private
vertex. -/
def Tag.Supported : Tag L → Prop
  | .old v => {v} ∈ L.base.faces
  | _ => True

instance (a : Tag L) : Decidable a.Supported := by
  cases a <;> unfold Tag.Supported <;> infer_instance

private theorem ringTag_old_mem {t : Face L.base.toPre 2} {k : Fin (L.depth + 1)}
    {i : Fin (perimeter L t)} {v : Fin n} (h : ringTag L t k i = .old v) : v ∈ t.1 := by
  unfold ringTag at h
  split_ifs at h
  exact perimTag_old_mem h

private theorem old_mem_triTags {x : TriLabel L} {v : Fin n}
    (h : (Tag.old v : Tag L) ∈ triTags L x) : v ∈ x.1.1 := by
  rcases x with ⟨t, ⟨j, s, i⟩ | i⟩
  · cases s <;> simp only [triTags, stripTri, outer, inner, Finset.mem_insert,
      Finset.mem_singleton] at h <;> rcases h with h | h | h <;> exact ringTag_old_mem L h.symm
  · simp [triTags] at h

private theorem singleton_mem_of_mem {v : Fin n} {s : Finset (Fin n)} (hs : s ∈ L.base.faces)
    (hv : v ∈ s) : {v} ∈ L.base.faces :=
  L.base.downClosed hs (Finset.singleton_nonempty v) (Finset.singleton_subset_iff.mpr hv)

theorem singleton_mem_tagFaces (a : Tag L) :
    ({a} : Finset (Tag L)) ∈ tagFaces L ↔ a.Supported := by
  constructor
  · intro ha
    obtain ⟨-, g, hg, hsub⟩ := mem_tagFaces.mp ha
    have hag : a ∈ g := hsub (Finset.mem_singleton_self a)
    cases a with
    | old v =>
      show {v} ∈ L.base.faces
      revert hag
      refine generators_cases hg (P := fun g => (Tag.old v : Tag L) ∈ g →
        {v} ∈ L.base.faces) ?_ ?_ ?_
      · intro w hw h
        simp only [Finset.mem_singleton, Tag.old.injEq] at h
        rwa [h]
      · intro e i h
        simp only [segTags, Finset.mem_insert, Finset.mem_singleton] at h
        rcases h with h | h <;> exact singleton_mem_of_mem L e.2.1 (pathTag_old_mem h.symm)
      · intro x h
        exact singleton_mem_of_mem L x.1.2.1 (old_mem_triTags L h)
    | path e k => trivial
    | ring t k i => trivial
    | center t => trivial
  · intro ha
    refine mem_tagFaces.mpr ⟨Finset.singleton_nonempty a, ?_⟩
    cases a with
    | old v => exact ⟨_, single_mem_generators ha, subset_rfl⟩
    | path e k =>
      have := k.isLt
      refine ⟨_, seg_mem_generators e ⟨k + 1, by omega⟩, ?_⟩
      rw [Finset.singleton_subset_iff, segTags, pathTag_of_pos (i := k + 1) (by omega) (by omega)]
      simp
    | ring t k i =>
      refine ⟨_, tri_mem_generators ⟨t, .band k true i⟩, ?_⟩
      simp [triTags, stripTri, inner, ringTag_succ]
    | center t =>
      refine ⟨_, tri_mem_generators
        ⟨t, .cap ⟨0, by have := three_le_perimeter L t; omega⟩⟩, ?_⟩
      simp [triTags]

/-- The tagged closure is empty exactly when the base complex has no faces. -/
theorem tagFaces_eq_empty_iff : tagFaces L = ∅ ↔ L.base.faces = ∅ := by
  constructor
  · intro h
    by_contra hne
    obtain ⟨s, hs⟩ := Finset.nonempty_iff_ne_empty.mpr hne
    obtain ⟨v, hv⟩ := L.base.nonempty s hs
    have hmem := (singleton_mem_tagFaces L (.old v)).mpr (singleton_mem_of_mem L hs hv)
    rw [h] at hmem
    simp at hmem
  · intro h
    apply Finset.eq_empty_of_forall_notMem
    intro u hu
    obtain ⟨-, g, hg, -⟩ := mem_tagFaces.mp hu
    refine generators_cases hg (P := fun _ => False) ?_ ?_ ?_
    · intro v hv
      rw [h] at hv
      simp at hv
    · intro e _
      have he : e.1 ∈ L.base.faces := e.2.1
      rw [h] at he
      simp at he
    · intro x
      have hx : x.1.1 ∈ L.base.faces := x.1.2.1
      rw [h] at hx
      simp at hx

/-- An old label on a two-tag face lies on an old edge. -/
theorem exists_edge_of_old_mem {u : Finset (Tag L)} (hu : u ∈ tagFaces L) (hc : u.card = 2)
    {v : Fin n} (hv : (Tag.old v : Tag L) ∈ u) : ∃ e : EdgeOf L.base, v ∈ e.1 := by
  obtain ⟨-, g, hg, hsub⟩ := mem_tagFaces.mp hu
  have hvg := hsub hv
  revert hsub hvg
  refine generators_cases hg (P := fun g => u ⊆ g → (Tag.old v : Tag L) ∈ g →
    ∃ e : EdgeOf L.base, v ∈ e.1) ?_ ?_ ?_
  · intro w _ hsub _
    have := Finset.card_le_card hsub
    simp only [Finset.card_singleton] at this
    omega
  · intro e i _ h
    simp only [segTags, Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with h | h
    · exact ⟨e, pathTag_old_mem h.symm⟩
    · exact ⟨e, pathTag_old_mem h.symm⟩
  · intro x _ h
    have hvt := old_mem_triTags L h
    rw [triangle_eq x.1] at hvt
    simp only [Finset.mem_insert, Finset.mem_singleton] at hvt
    rcases hvt with rfl | rfl | rfl
    · exact ⟨side L x.1 0, by rw [side_zero_val]; simp⟩
    · exact ⟨side L x.1 0, by rw [side_zero_val]; simp⟩
    · exact ⟨side L x.1 1, by rw [side_one_val]; simp⟩

/-! ### Equivalences -/

/-- The labelled edges are exactly the edges of the subdivision. -/
noncomputable def edgeEquiv : EdgeLabel L ≃ EdgeOf (mesh L) :=
  (Equiv.ofBijective (fun x => (⟨edgeTags L x, edgeTags_mem L x, edgeTags_card L x⟩ :
      {u : Finset (Tag L) // u ∈ tagFaces L ∧ u.card = 1 + 1}))
    ⟨fun x y h => edgeTags_injective L (congrArg Subtype.val h),
      fun u => by
        obtain ⟨x, hx⟩ := edgeTags_surj L u.2.1 u.2.2
        exact ⟨x, Subtype.ext hx⟩⟩).trans (faceEquiv L 1).symm

theorem edgeEquiv_val (x : EdgeLabel L) :
    (edgeEquiv L x).1 = (edgeTags L x).map (numEquiv L).toEmbedding := rfl

/-- The labelled triangles are exactly the triangles of the subdivision. -/
noncomputable def triEquiv : TriLabel L ≃ Face (mesh L).toPre 2 :=
  (Equiv.ofBijective (fun x => (⟨triTags L x, triTags_mem L x, triTags_card L x⟩ :
      {u : Finset (Tag L) // u ∈ tagFaces L ∧ u.card = 2 + 1}))
    ⟨fun x y h => triTags_injective L (congrArg Subtype.val h),
      fun u => by
        obtain ⟨x, hx⟩ := triTags_surj L u.2.1 u.2.2
        exact ⟨x, Subtype.ext hx⟩⟩).trans (faceEquiv L 2).symm

theorem triEquiv_val (x : TriLabel L) :
    (triEquiv L x).1 = (triTags L x).map (numEquiv L).toEmbedding := rfl

/-- The supported tags are exactly the vertices of the subdivision. -/
noncomputable def vertexEquiv : {a : Tag L // a.Supported} ≃ Face (mesh L).toPre 0 :=
  (Equiv.ofBijective (fun a => (⟨{a.1}, (singleton_mem_tagFaces L a.1).mpr a.2,
      Finset.card_singleton _⟩ : {u : Finset (Tag L) // u ∈ tagFaces L ∧ u.card = 0 + 1}))
    ⟨fun a b h => Subtype.ext (Finset.singleton_inj.mp (congrArg Subtype.val h)),
      fun u => by
        obtain ⟨a, ha⟩ := Finset.card_eq_one.mp u.2.2
        have hs := u.2.1
        rw [ha] at hs
        exact ⟨⟨a, (singleton_mem_tagFaces L a).mp hs⟩, Subtype.ext ha.symm⟩⟩).trans
    (faceEquiv L 0).symm

theorem vertexEquiv_val (a : {a : Tag L // a.Supported}) :
    (vertexEquiv L a).1 = {numEquiv L a.1} := rfl

end Faces

end TDA.Simplicial.Localization
