import TDA.Simplicial.Patch.Index
import Mathlib.Logic.Relation

set_option autoImplicit false

/-!
# Edge stars and column connectivity of the port complex

For `P : Ports r c` an edge label is `incident` to a triangle label when its vertex pair lies in
the triangle. `row_incident_iff` and `rowStarEquiv` identify the triangles on the row edge
`(i, h)` with the ports of row `i`: the inner second-strip triangle `portFace P j s h` of each
list position `s` of each column `j` with `(P.rows j).get s = i`. `privateStar P j e` names the
two triangles on an edge `e` of column `j`, both in column `j`, and
`privateStar_incident_iff`, `private_incident_iff` and `pad_incident_iff` classify the edge
stars of column and padding edges. `adjacent P j` joins distinct triangles of column `j` that
share an edge of that column, and `connected` joins any two triangles of a column.
-/

namespace TDA.Simplicial.Patch

open TDA.Simplicial

variable {r c : ℕ}

/-- An edge label is incident to a triangle label when its vertex pair lies in the triangle. -/
def incident (P : Ports r c) (e : Edge P) (t : Tri P) : Prop :=
  edge P e ⊆ tri P t

/-- The inner triangle at index `h` of the second strip of port `s` in column `j`. -/
def portFace (P : Ports r c) (j : Fin c) (s : Occ P j) (h : Fin 3) : Tri P :=
  .inl ⟨j, .inr (.inr (s, true, true, h))⟩

/-- The row edge label `(i, h)` is the row edge `rowEdge P i h`. -/
theorem edge_row (P : Ports r c) (i : Fin r) (h : Fin 3) :
    edge P (.inl (i, h)) = rowEdge P i h := rfl

/-- The row edge at `h` joins the row vertices at `h` and `cycNext h`. -/
theorem rowEdge_eq_pair (P : Ports r c) (i : Fin r) (h : Fin 3) :
    rowEdge P i h = {rowRing P i h, rowRing P i (cycNext h)} := rfl

/-- The inner boundary edge at `h` of the second strip of a port is the row edge at `h` of
its row, with the row vertices in the same order. -/
theorem stripEdge_inner_eq_rowEdge (P : Ports r c) (j : Fin c) (s : Occ P j) (h : Fin 3) :
    stripEdge (collarRing P j s) (rowRing P ((P.rows j).get s)) (1, h) =
      rowEdge P ((P.rows j).get s) h := rfl

/-- The port face at `h` is the private-triple vertex at `h` with the row edge at `h`. -/
theorem tri_portFace (P : Ports r c) (j : Fin c) (s : Occ P j) (h : Fin 3) :
    tri P (portFace P j s h) =
      {collarRing P j s h, rowRing P ((P.rows j).get s) h,
        rowRing P ((P.rows j).get s) (cycNext h)} := rfl

/-! ## Vertex bookkeeping -/

private theorem mem_stripTri {m : ℕ} {V : Type*} [DecidableEq V] {a b : Fin m → V}
    {z : Bool × Fin m} {v : V} (hv : v ∈ stripTri a b z) :
    (∃ u, v = a u) ∨ ∃ u, v = b u := by
  rcases z with ⟨_ | _, i⟩ <;>
    simp only [stripTri, outer, inner, Finset.mem_insert, Finset.mem_singleton] at hv <;>
    rcases hv with rfl | rfl | rfl <;>
    first
    | exact Or.inl ⟨_, rfl⟩
    | exact Or.inr ⟨_, rfl⟩

private theorem rim_next_val {n : ℕ} (g : Fin (n + 3)) :
    (cycNext g).val = if g.val = n + 2 then 0 else g.val + 1 := by
  change (finRotate (n + 2).succ g).val = _
  rw [coe_finRotate]
  simp only [Fin.ext_iff, Fin.val_last]

private theorem rim_prev_ne {n : ℕ} (g : Fin (n + 3)) : (finRotate (n + 3)).symm g ≠ g := by
  intro h
  have hn : cycNext ((finRotate (n + 3)).symm g) = g := (finRotate (n + 3)).apply_symm_apply g
  rw [h, Fin.ext_iff, rim_next_val] at hn
  split_ifs at hn <;> omega

private theorem rim_prev_next {n : ℕ} (g : Fin (n + 3)) :
    (finRotate (n + 3)).symm (cycNext g) = g :=
  (finRotate (n + 3)).symm_apply_apply g

private theorem rim_next_ne {n : ℕ} (g : Fin (n + 3)) : cycNext g ≠ g := by
  intro h
  rw [Fin.ext_iff, rim_next_val] at h
  split_ifs at h <;> omega

private theorem rim_next_next_ne {n : ℕ} (g : Fin (n + 3)) : cycNext (cycNext g) ≠ g := by
  intro h
  rw [Fin.ext_iff, rim_next_val, rim_next_val] at h
  split_ifs at h <;> omega

private theorem rim_eq_of_pair {n : ℕ} {g g' : Fin (n + 3)}
    (h1 : g = g' ∨ g = cycNext g') (h2 : cycNext g = g' ∨ cycNext g = cycNext g') :
    g = g' := by
  rcases h1 with h1 | rfl
  · exact h1
  · rcases h2 with h2 | h2
    · exact absurd h2 (rim_next_next_ne g')
    · exact absurd ((finRotate (n + 3)).injective h2) (rim_next_ne g')

private theorem rim_mem_first (P : Ports r c) (j : Fin c) (s : Occ P j) (z : Bool × Fin 3)
    (g : Rim P j) (hv : rimVertex P j g ∈ stripTri (gapRing P j s) (collarRing P j s) z) :
    g = Fin.castAdd 3 s ∨ g = cycNext (Fin.castAdd 3 s) := by
  rcases mem_stripTri hv with ⟨u, hu⟩ | ⟨u, hu⟩
  · fin_cases u
    · simp [gapRing, rimVertex, topPole] at hu
    · simp only [gapRing, rimVertex] at hu
      exact Or.inl (by simpa using hu)
    · simp only [gapRing, rimVertex] at hu
      exact Or.inr (by simpa using hu)
  · simp [rimVertex, collarRing] at hu

private theorem bottom_not_mem_first (P : Ports r c) (j : Fin c) (s : Occ P j)
    (z : Bool × Fin 3) : bottomPole P j ∉ stripTri (gapRing P j s) (collarRing P j s) z := by
  intro hv
  rcases mem_stripTri hv with ⟨u, hu⟩ | ⟨u, hu⟩
  · fin_cases u <;> simp [gapRing, rimVertex, topPole, bottomPole] at hu
  · simp [bottomPole, collarRing] at hu

/-- A vertex of a column `j` triangle is a vertex of column `j` or a row vertex. -/
private theorem mem_tri_col (P : Ports r c) (j : Fin c) (x : PatchTri P j) (v : Fin (size P))
    (hv : v ∈ tri P (.inl ⟨j, x⟩)) :
    (∃ w, v = code P (.inr (.inl ⟨j, w⟩))) ∨ ∃ i u, v = rowRing P i u := by
  have hgap : ∀ (s : Occ P j) (u : Fin 3), ∃ w, gapRing P j s u = code P (.inr (.inl ⟨j, w⟩)) := by
    intro s u
    fin_cases u
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
  rcases x with g | t | ⟨s, _ | _, hh, z⟩
  · simp only [tri, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl <;> exact Or.inl ⟨_, rfl⟩
  · simp only [tri, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl <;> exact Or.inl ⟨_, rfl⟩
  · rcases mem_stripTri hv with ⟨u, rfl⟩ | ⟨u, rfl⟩
    · exact Or.inl (hgap s u)
    · exact Or.inl ⟨_, rfl⟩
  · rcases mem_stripTri hv with ⟨u, rfl⟩ | ⟨u, rfl⟩
    · exact Or.inl ⟨_, rfl⟩
    · exact Or.inr ⟨_, _, rfl⟩

private theorem col_eq_of_mem (P : Ports r c) {j j' : Fin c}
    {w : Fin 2 ⊕ Rim P j ⊕ (Occ P j × Fin 3)} {x : PatchTri P j'}
    (hv : code P (.inr (.inl ⟨j, w⟩)) ∈ tri P (.inl ⟨j', x⟩)) : j = j' := by
  rcases mem_tri_col P j' x _ hv with ⟨w', hw⟩ | ⟨i, u, hu⟩
  · have h := congrArg Sigma.fst (Sum.inl_injective (Sum.inr_injective ((code P).injective hw)))
    exact h
  · simp [rowRing] at hu

private theorem col_not_mem_pad (P : Ports r c) {j : Fin c}
    (w : Fin 2 ⊕ Rim P j ⊕ (Occ P j × Fin 3)) :
    code P (.inr (.inl ⟨j, w⟩)) ∉ tri P (.inr ()) := by
  simp [tri, padVertex]

private theorem localEdge_has_col (P : Ports r c) (j : Fin c) (e : LocalEdge P j) :
    ∃ w, code P (.inr (.inl ⟨j, w⟩)) ∈ edge P (.inr (.inl ⟨j, e⟩)) := by
  rcases e with ⟨f, g⟩ | ⟨s, q, h⟩
  · refine ⟨.inr (.inl g), ?_⟩
    fin_cases f <;> simp [edge, rimVertex]
  · fin_cases q
    · exact ⟨.inr (.inr (s, h)), by simp [edge, collarRing]⟩
    · exact ⟨.inr (.inr (s, h)), by simp [edge, collarRing]⟩
    · exact ⟨.inr (.inr (s, cycNext h)), by simp [edge, collarRing]⟩
    · exact ⟨.inr (.inr (s, h)), by simp [edge, collarRing]⟩
    · exact ⟨.inr (.inr (s, h)), by simp [edge, collarRing]⟩

private theorem col_of_incident (P : Ports r c) (j : Fin c) (e : LocalEdge P j) (t : Tri P)
    (ht : incident P (.inr (.inl ⟨j, e⟩)) t) : ∃ x, t = .inl ⟨j, x⟩ := by
  obtain ⟨w, hw⟩ := localEdge_has_col P j e
  rcases t with ⟨j', x⟩ | ⟨⟩
  · cases col_eq_of_mem P (ht hw)
    exact ⟨x, rfl⟩
  · exact absurd (ht hw) (col_not_mem_pad P w)

private theorem collar_mem_patch (P : Ports r c) (j : Fin c) (s : Occ P j) (u : Fin 3)
    (x : PatchTri P j) (hv : collarRing P j s u ∈ tri P (.inl ⟨j, x⟩)) :
    ∃ b hh t, x = .inr (.inr (s, b, hh, t)) := by
  rcases x with g | t | ⟨s', b, hh, t⟩
  · simp [tri, collarRing, bottomPole, rimVertex] at hv
  · simp [tri, collarRing, topPole, rimVertex] at hv
  · have hs : s' = s := by
      cases b
      · rcases mem_stripTri hv with ⟨w, hw⟩ | ⟨w, hw⟩
        · exact absurd hw.symm (gapRing_ne_collarRing P j s' w j s u)
        · simp [collarRing] at hw
          exact hw.1.symm
      · rcases mem_stripTri hv with ⟨w, hw⟩ | ⟨w, hw⟩
        · simp [collarRing] at hw
          exact hw.1.symm
        · exact absurd hw (collarRing_ne_rowRing P j s u _ w)
    subst hs
    exact ⟨b, hh, t, rfl⟩

/-! ## Row stars -/

private theorem row_not_mem_first (P : Ports r c) (j : Fin c) (s : Occ P j) (z : Bool × Fin 3)
    (i : Fin r) (u : Fin 3) :
    rowRing P i u ∉ stripTri (gapRing P j s) (collarRing P j s) z := by
  intro hv
  rcases mem_stripTri hv with ⟨w, hw⟩ | ⟨w, hw⟩
  · exact gapRing_ne_rowRing P j s w i u hw.symm
  · exact collarRing_ne_rowRing P j s w i u hw.symm

/-- A triangle contains the row edge `(i, h)` exactly when it is the port face at `h` of a list
position `s` of a column `j` with `(P.rows j).get s = i`. -/
theorem row_incident_iff (P : Ports r c) (i : Fin r) (h : Fin 3) (t : Tri P) :
    incident P (.inl (i, h)) t ↔
      ∃ j s, (P.rows j).get s = i ∧ t = portFace P j s h := by
  constructor
  · intro ht
    have hmem : rowRing P i h ∈ tri P t := ht (by simp [edge, rowEdge])
    rcases t with ⟨j, g | t | ⟨s, _ | _, hh, z⟩⟩ | ⟨⟩
    · simp [tri, rowRing, bottomPole, rimVertex] at hmem
    · simp [tri, rowRing, topPole, rimVertex] at hmem
    · exact absurd hmem (row_not_mem_first P j s (hh, z) i h)
    · have hi : i = (P.rows j).get s := by
        rcases mem_stripTri hmem with ⟨w, hw⟩ | ⟨w, hw⟩
        · exact absurd hw.symm (collarRing_ne_rowRing P j s w i h)
        · simp only [rowRing, EmbeddingLike.apply_eq_iff_eq, Sum.inl.injEq,
            Prod.mk.injEq] at hw
          exact hw.1
      subst hi
      have hz := (innerEdge_incident_iff (collarRing P j s) (rowRing P ((P.rows j).get s))
        le_rfl (collarRing_injective P j s) (rowRing_injective P _)
        (collarRing_disjoint_rowRing P j s _) h (hh, z)).1 ht
      simp only [Prod.mk.injEq] at hz
      obtain ⟨rfl, rfl⟩ := hz
      exact ⟨j, s, rfl, rfl⟩
    · simp [tri, rowRing, padVertex] at hmem
  · rintro ⟨j, s, rfl, rfl⟩
    exact rowEdge_subset_tri P j s h

private theorem portFace_injective (P : Ports r c) (h : Fin 3) {p q : Σ j : Fin c, Occ P j}
    (hpq : portFace P p.1 p.2 h = portFace P q.1 q.2 h) : p = q := by
  obtain ⟨j, s⟩ := p
  obtain ⟨j', s'⟩ := q
  simp only [portFace, Sum.inl.injEq, Sigma.mk.inj_iff] at hpq
  obtain ⟨rfl, hs⟩ := hpq
  simp only [heq_eq_eq, Sum.inr.injEq, Prod.mk.injEq, and_true] at hs
  rw [hs]

/-- The ports of row `i` correspond to the triangles on the row edge `(i, h)`: the list
position `s` of column `j` goes to `portFace P j s h`. -/
noncomputable def rowStarEquiv (P : Ports r c) (i : Fin r) (h : Fin 3) :
    {p : (Σ j : Fin c, Occ P j) // (P.rows p.1).get p.2 = i} ≃
      {t : Tri P // incident P (.inl (i, h)) t} :=
  Equiv.ofBijective
    (fun p => ⟨portFace P p.val.1 p.val.2 h,
      (row_incident_iff P i h _).2 ⟨p.val.1, p.val.2, p.2, rfl⟩⟩)
    ⟨fun p q hpq => Subtype.ext (portFace_injective P h (congrArg Subtype.val hpq)),
      fun t => by
        obtain ⟨j, s, hs, ht⟩ := (row_incident_iff P i h t.val).1 t.2
        exact ⟨⟨⟨j, s⟩, hs⟩, Subtype.ext ht.symm⟩⟩

/-- The triangle of a port of row `i` is its port face at `h`. -/
theorem rowStarEquiv_val (P : Ports r c) (i : Fin r) (h : Fin 3)
    (p : {p : (Σ j : Fin c, Occ P j) // (P.rows p.1).get p.2 = i}) :
    (rowStarEquiv P i h p).val = portFace P p.val.1 p.val.2 h := rfl

/-! ## Padding stars -/

/-- Each padding edge lies in the padding triangle and in no other triangle. -/
theorem pad_incident_iff (P : Ports r c) (h : Fin 3) (t : Tri P) :
    incident P (.inr (.inr h)) t ↔ t = .inr () := by
  constructor
  · intro ht
    have hmem : padVertex P h ∈ tri P t := ht (by simp [edge])
    rcases t with ⟨j, x⟩ | ⟨⟩
    · rcases mem_tri_col P j x _ hmem with ⟨w, hw⟩ | ⟨i, u, hu⟩
      · simp [padVertex] at hw
      · simp [padVertex, rowRing] at hu
    · rfl
  · rintro rfl
    fin_cases h <;> simp [incident, edge, tri, Finset.insert_subset_iff,
      (by decide : cycNext (0 : Fin 3) = 1), (by decide : cycNext (1 : Fin 3) = 2),
      (by decide : cycNext (2 : Fin 3) = 0)]

/-! ## Private stars -/

/-- The triangle above rim gap `g` of column `j` at `slot`: the outer first-strip triangle at
`slot` of port `s` for the gap `g = Fin.castAdd 3 s` of a port, and the intact top triangle `t`
for `g = Fin.natAdd (P.rows j).length t`. -/
def capTri (P : Ports r c) (j : Fin c) (slot : Fin 3) (g : Rim P j) : PatchTri P j :=
  Fin.addCases (motive := fun _ => PatchTri P j)
    (fun s => .inr (.inr (s, false, false, slot))) (fun t => .inr (.inl t)) g

/-- The two triangles on an edge of column `j`. For the rim edge at `g`: the bottom triangle
at `g` and `capTri P j 1 g`; for the top spoke at `g`: `capTri P j 0 g` and `capTri P j 2` at
the previous gap; for the bottom spoke at `g`: the bottom triangles at `g` and at the previous
gap. For port `s` at index `h`, with the strip labels of `stripTri`: the private ring edge lies
in the inner first-strip and the outer second-strip triangle at `h`, a radial edge in the inner
triangle at `h` and the outer triangle at `(finRotate 3).symm h` of its strip, and a diagonal
in the outer and inner triangles at `h` of its strip. -/
def privateStar (P : Ports r c) (j : Fin c) : LocalEdge P j → PatchTri P j × PatchTri P j
  | .inl (0, g) => (.inl g, capTri P j 1 g)
  | .inl (1, g) => (capTri P j 0 g, capTri P j 2 ((finRotate _).symm g))
  | .inl (2, g) => (.inl g, .inl ((finRotate _).symm g))
  | .inr (s, 0, h) => (.inr (.inr (s, false, true, h)), .inr (.inr (s, true, false, h)))
  | .inr (s, 1, h) =>
      (.inr (.inr (s, false, true, h)), .inr (.inr (s, false, false, (finRotate 3).symm h)))
  | .inr (s, 2, h) => (.inr (.inr (s, false, false, h)), .inr (.inr (s, false, true, h)))
  | .inr (s, 3, h) =>
      (.inr (.inr (s, true, true, h)), .inr (.inr (s, true, false, (finRotate 3).symm h)))
  | .inr (s, 4, h) => (.inr (.inr (s, true, false, h)), .inr (.inr (s, true, true, h)))

private theorem capTri_castAdd (P : Ports r c) (j : Fin c) (slot : Fin 3) (s : Occ P j) :
    capTri P j slot (Fin.castAdd 3 s) = .inr (.inr (s, false, false, slot)) := by
  simp [capTri]

private theorem capTri_natAdd (P : Ports r c) (j : Fin c) (slot : Fin 3) (t : Fin 3) :
    capTri P j slot (Fin.natAdd (P.rows j).length t) = .inr (.inl t) := by
  simp [capTri]

private theorem capTri_cases (P : Ports r c) (j : Fin c) (slot : Fin 3) (g : Rim P j) :
    (∃ s, g = Fin.castAdd 3 s ∧ capTri P j slot g = .inr (.inr (s, false, false, slot))) ∨
      ∃ t, g = Fin.natAdd (P.rows j).length t ∧ capTri P j slot g = .inr (.inl t) := by
  induction g using Fin.addCases with
  | left s => exact Or.inl ⟨s, rfl, capTri_castAdd P j slot s⟩
  | right t => exact Or.inr ⟨t, rfl, capTri_natAdd P j slot t⟩

/-- The two triangles of `privateStar` are distinct. -/
theorem privateStar_ne (P : Ports r c) (j : Fin c) (e : LocalEdge P j) :
    (privateStar P j e).1 ≠ (privateStar P j e).2 := by
  rcases e with ⟨f, g⟩ | ⟨s, q, h⟩
  · fin_cases f
    · simp only [privateStar]
      rcases capTri_cases P j 1 g with ⟨s, -, h1⟩ | ⟨t, -, h1⟩ <;> rw [h1] <;> simp
    · obtain ⟨p, rfl⟩ : ∃ p, g = cycNext p :=
        ⟨(finRotate _).symm g, ((finRotate _).apply_symm_apply g).symm⟩
      simp only [privateStar, rim_prev_next]
      rcases capTri_cases P j 0 (cycNext p) with ⟨s, -, h1⟩ | ⟨t, hg, h1⟩ <;>
        rcases capTri_cases P j 2 p with ⟨s', -, h2⟩ | ⟨t', hp, h2⟩ <;>
        rw [h1, h2] <;> simp
      rintro rfl
      exact rim_next_ne p (hg.trans hp.symm)
    · simp only [privateStar, ne_eq, Sum.inl.injEq]
      exact fun hx => rim_prev_ne g hx.symm
  · fin_cases q <;> simp [privateStar]

private theorem rimEdge_eq (P : Ports r c) (j : Fin c) (s : Occ P j) :
    edge P (.inr (.inl ⟨j, .inl (0, Fin.castAdd 3 s)⟩)) =
      stripEdge (gapRing P j s) (collarRing P j s) (0, 1) := by
  simp [edge, stripEdge, gapRing, (by decide : cycNext (1 : Fin 3) = 2)]

private theorem topSpoke_eq_start (P : Ports r c) (j : Fin c) (s : Occ P j) :
    edge P (.inr (.inl ⟨j, .inl (1, Fin.castAdd 3 s)⟩)) =
      stripEdge (gapRing P j s) (collarRing P j s) (0, 0) := by
  simp [edge, stripEdge, gapRing, (by decide : cycNext (0 : Fin 3) = 1)]

private theorem topSpoke_eq_end (P : Ports r c) (j : Fin c) (s : Occ P j) :
    edge P (.inr (.inl ⟨j, .inl (1, cycNext (Fin.castAdd 3 s))⟩)) =
      stripEdge (gapRing P j s) (collarRing P j s) (0, 2) := by
  simp [edge, stripEdge, gapRing, (by decide : cycNext (2 : Fin 3) = 0), Finset.pair_comm]

private theorem shell_star_fst (P : Ports r c) (j : Fin c) (f : Fin 3) (g : Rim P j) :
    incident P (.inr (.inl ⟨j, .inl (f, g)⟩)) (.inl ⟨j, (privateStar P j (.inl (f, g))).1⟩) := by
  fin_cases f
  · show edge P _ ⊆ tri P (.inl ⟨j, .inl g⟩)
    simp [edge, tri, Finset.insert_subset_iff]
  · show edge P _ ⊆ tri P (.inl ⟨j, capTri P j 0 g⟩)
    rcases capTri_cases P j 0 g with ⟨s, rfl, h1⟩ | ⟨t, rfl, h1⟩ <;> rw [h1]
    · show edge P (.inr (.inl ⟨j, .inl (1, Fin.castAdd 3 s)⟩)) ⊆ _
      rw [topSpoke_eq_start]
      exact (outerEdge_incident_iff _ _ le_rfl (gapRing_injective P j s)
        (collarRing_injective P j s) (gapRing_disjoint_collarRing P j s) 0 (false, 0)).2 rfl
    · simp [edge, tri, Finset.insert_subset_iff]
  · show edge P _ ⊆ tri P (.inl ⟨j, .inl g⟩)
    simp [edge, tri, Finset.insert_subset_iff]

private theorem shell_star_snd (P : Ports r c) (j : Fin c) (f : Fin 3) (g : Rim P j) :
    incident P (.inr (.inl ⟨j, .inl (f, g)⟩)) (.inl ⟨j, (privateStar P j (.inl (f, g))).2⟩) := by
  fin_cases f
  · show edge P _ ⊆ tri P (.inl ⟨j, capTri P j 1 g⟩)
    rcases capTri_cases P j 1 g with ⟨s, rfl, h1⟩ | ⟨t, rfl, h1⟩ <;> rw [h1]
    · show edge P (.inr (.inl ⟨j, .inl (0, Fin.castAdd 3 s)⟩)) ⊆ _
      rw [rimEdge_eq]
      exact (outerEdge_incident_iff _ _ le_rfl (gapRing_injective P j s)
        (collarRing_injective P j s) (gapRing_disjoint_collarRing P j s) 1 (false, 1)).2 rfl
    · simp [edge, tri, Finset.insert_subset_iff]
  · obtain ⟨p, rfl⟩ : ∃ p, g = cycNext p :=
      ⟨(finRotate _).symm g, ((finRotate _).apply_symm_apply g).symm⟩
    show edge P _ ⊆ tri P (.inl ⟨j, capTri P j 2 ((finRotate _).symm (cycNext p))⟩)
    rw [rim_prev_next]
    rcases capTri_cases P j 2 p with ⟨s, rfl, h1⟩ | ⟨t, rfl, h1⟩ <;> rw [h1]
    · show edge P (.inr (.inl ⟨j, .inl (1, cycNext (Fin.castAdd 3 s))⟩)) ⊆ _
      rw [topSpoke_eq_end]
      exact (outerEdge_incident_iff _ _ le_rfl (gapRing_injective P j s)
        (collarRing_injective P j s) (gapRing_disjoint_collarRing P j s) 2 (false, 2)).2 rfl
    · simp [edge, tri, Finset.insert_subset_iff]
  · obtain ⟨p, rfl⟩ : ∃ p, g = cycNext p :=
      ⟨(finRotate _).symm g, ((finRotate _).apply_symm_apply g).symm⟩
    show edge P _ ⊆ tri P (.inl ⟨j, .inl ((finRotate _).symm (cycNext p))⟩)
    rw [rim_prev_next]
    simp [edge, tri, Finset.insert_subset_iff]

private theorem port_star (P : Ports r c) (j : Fin c) (s : Occ P j) (q : Fin 5) (h : Fin 3) :
    incident P (.inr (.inl ⟨j, .inr (s, q, h)⟩))
        (.inl ⟨j, (privateStar P j (.inr (s, q, h))).1⟩) ∧
      incident P (.inr (.inl ⟨j, .inr (s, q, h)⟩))
        (.inl ⟨j, (privateStar P j (.inr (s, q, h))).2⟩) := by
  have ga := gapRing_injective P j s
  have ca := collarRing_injective P j s
  have da := gapRing_disjoint_collarRing P j s
  have ra := rowRing_injective P ((P.rows j).get s)
  have db := collarRing_disjoint_rowRing P j s ((P.rows j).get s)
  fin_cases q
  · exact ⟨(innerEdge_incident_iff _ _ le_rfl ga ca da h (true, h)).2 rfl,
      (outerEdge_incident_iff _ _ le_rfl ca ra db h (false, h)).2 rfl⟩
  · exact ⟨(radial_incident_iff _ _ le_rfl ga ca da h (true, h)).2 (Or.inl rfl),
      (radial_incident_iff _ _ le_rfl ga ca da h (false, _)).2 (Or.inr rfl)⟩
  · exact ⟨(diagonal_incident_iff _ _ le_rfl ga ca da h (false, h)).2 (Or.inl rfl),
      (diagonal_incident_iff _ _ le_rfl ga ca da h (true, h)).2 (Or.inr rfl)⟩
  · exact ⟨(radial_incident_iff _ _ le_rfl ca ra db h (true, h)).2 (Or.inl rfl),
      (radial_incident_iff _ _ le_rfl ca ra db h (false, _)).2 (Or.inr rfl)⟩
  · exact ⟨(diagonal_incident_iff _ _ le_rfl ca ra db h (false, h)).2 (Or.inl rfl),
      (diagonal_incident_iff _ _ le_rfl ca ra db h (true, h)).2 (Or.inr rfl)⟩

private theorem star_incident (P : Ports r c) (j : Fin c) (e : LocalEdge P j) :
    incident P (.inr (.inl ⟨j, e⟩)) (.inl ⟨j, (privateStar P j e).1⟩) ∧
      incident P (.inr (.inl ⟨j, e⟩)) (.inl ⟨j, (privateStar P j e).2⟩) := by
  rcases e with ⟨f, g⟩ | ⟨s, q, h⟩
  · exact ⟨shell_star_fst P j f g, shell_star_snd P j f g⟩
  · exact port_star P j s q h

private theorem shell_of_incident (P : Ports r c) (j : Fin c) (f : Fin 3) (g : Rim P j)
    (x : PatchTri P j) (hx : incident P (.inr (.inl ⟨j, .inl (f, g)⟩)) (.inl ⟨j, x⟩)) :
    x = (privateStar P j (.inl (f, g))).1 ∨ x = (privateStar P j (.inl (f, g))).2 := by
  fin_cases f
  · show x = .inl g ∨ x = capTri P j 1 g
    have h1 : rimVertex P j g ∈ tri P (.inl ⟨j, x⟩) := hx (by simp [edge])
    have h2 : rimVertex P j (cycNext g) ∈ tri P (.inl ⟨j, x⟩) := hx (by simp [edge])
    rcases x with g' | t | ⟨s, _ | _, hh, z⟩
    · simp [tri, rimVertex, bottomPole] at h1 h2
      exact Or.inl (congrArg Sum.inl (rim_eq_of_pair h1 h2)).symm
    · simp [tri, rimVertex, topPole] at h1 h2
      rw [rim_eq_of_pair h1 h2, capTri_natAdd]
      exact Or.inr rfl
    · obtain rfl := rim_eq_of_pair (rim_mem_first P j s _ g h1) (rim_mem_first P j s _ _ h2)
      have hz := (outerEdge_incident_iff _ _ le_rfl (gapRing_injective P j s)
        (collarRing_injective P j s) (gapRing_disjoint_collarRing P j s) 1 (hh, z)).1
        (by rw [← rimEdge_eq]; exact hx)
      simp only [Prod.mk.injEq] at hz
      obtain ⟨rfl, rfl⟩ := hz
      rw [capTri_castAdd]
      exact Or.inr rfl
    · rcases mem_stripTri h1 with ⟨u, hu⟩ | ⟨u, hu⟩
      · simp [rimVertex, collarRing] at hu
      · simp [rimVertex, rowRing] at hu
  · show x = capTri P j 0 g ∨ x = capTri P j 2 ((finRotate _).symm g)
    have h0 : topPole P j ∈ tri P (.inl ⟨j, x⟩) := hx (by simp [edge])
    have h1 : rimVertex P j g ∈ tri P (.inl ⟨j, x⟩) := hx (by simp [edge])
    rcases x with g' | t | ⟨s, _ | _, hh, z⟩
    · simp [tri, topPole, bottomPole, rimVertex] at h0
    · simp [tri, rimVertex, topPole] at h1
      rcases h1 with rfl | rfl
      · rw [capTri_natAdd]
        exact Or.inl rfl
      · rw [rim_prev_next, capTri_natAdd]
        exact Or.inr rfl
    · rcases rim_mem_first P j s _ g h1 with rfl | rfl
      · have hz := (outerEdge_incident_iff _ _ le_rfl (gapRing_injective P j s)
          (collarRing_injective P j s) (gapRing_disjoint_collarRing P j s) 0 (hh, z)).1
          (by rw [← topSpoke_eq_start]; exact hx)
        simp only [Prod.mk.injEq] at hz
        obtain ⟨rfl, rfl⟩ := hz
        rw [capTri_castAdd]
        exact Or.inl rfl
      · have hz := (outerEdge_incident_iff _ _ le_rfl (gapRing_injective P j s)
          (collarRing_injective P j s) (gapRing_disjoint_collarRing P j s) 2 (hh, z)).1
          (by rw [← topSpoke_eq_end]; exact hx)
        simp only [Prod.mk.injEq] at hz
        obtain ⟨rfl, rfl⟩ := hz
        rw [rim_prev_next, capTri_castAdd]
        exact Or.inr rfl
    · rcases mem_stripTri h0 with ⟨u, hu⟩ | ⟨u, hu⟩
      · simp [topPole, collarRing] at hu
      · simp [topPole, rowRing] at hu
  · show x = .inl g ∨ x = .inl ((finRotate _).symm g)
    have h0 : bottomPole P j ∈ tri P (.inl ⟨j, x⟩) := hx (by simp [edge])
    have h1 : rimVertex P j g ∈ tri P (.inl ⟨j, x⟩) := hx (by simp [edge])
    rcases x with g' | t | ⟨s, _ | _, hh, z⟩
    · simp [tri, rimVertex, bottomPole] at h1
      rcases h1 with rfl | rfl
      · exact Or.inl rfl
      · rw [rim_prev_next]
        exact Or.inr rfl
    · simp [tri, topPole, bottomPole, rimVertex] at h0
    · exact absurd h0 (bottom_not_mem_first P j s _)
    · rcases mem_stripTri h0 with ⟨u, hu⟩ | ⟨u, hu⟩
      · simp [bottomPole, collarRing] at hu
      · simp [bottomPole, rowRing] at hu

private theorem gap_not_mem_second (P : Ports r c) (j : Fin c) (s : Occ P j) (u : Fin 3)
    (z : Bool × Fin 3) :
    gapRing P j s u ∉ stripTri (collarRing P j s) (rowRing P ((P.rows j).get s)) z := by
  intro hv
  rcases mem_stripTri hv with ⟨w, hw⟩ | ⟨w, hw⟩
  · exact gapRing_ne_collarRing P j s u j s w hw
  · exact gapRing_ne_rowRing P j s u _ w hw

private theorem port_of_incident (P : Ports r c) (j : Fin c) (s : Occ P j) (q : Fin 5)
    (h : Fin 3) (x : PatchTri P j)
    (hx : incident P (.inr (.inl ⟨j, .inr (s, q, h)⟩)) (.inl ⟨j, x⟩)) :
    x = (privateStar P j (.inr (s, q, h))).1 ∨ x = (privateStar P j (.inr (s, q, h))).2 := by
  have ga := gapRing_injective P j s
  have ca := collarRing_injective P j s
  have da := gapRing_disjoint_collarRing P j s
  have ra := rowRing_injective P ((P.rows j).get s)
  have db := collarRing_disjoint_rowRing P j s ((P.rows j).get s)
  obtain ⟨w, hw⟩ : ∃ u, collarRing P j s u ∈ edge P (.inr (.inl ⟨j, .inr (s, q, h)⟩)) := by
    fin_cases q
    · exact ⟨h, by simp [edge]⟩
    · exact ⟨h, by simp [edge]⟩
    · exact ⟨cycNext h, by simp [edge]⟩
    · exact ⟨h, by simp [edge]⟩
    · exact ⟨h, by simp [edge]⟩
  obtain ⟨b, hh, z, rfl⟩ := collar_mem_patch P j s w x (hx hw)
  have hg : ∀ u, gapRing P j s u ∈ edge P (.inr (.inl ⟨j, .inr (s, q, h)⟩)) →
      b = false := by
    intro u hu
    cases b
    · rfl
    · exact absurd (hx hu) (gap_not_mem_second P j s u (hh, z))
  have hr : ∀ i u, rowRing P i u ∈ edge P (.inr (.inl ⟨j, .inr (s, q, h)⟩)) →
      b = true := by
    intro i u hu
    cases b
    · exact absurd (hx hu) (row_not_mem_first P j s (hh, z) i u)
    · rfl
  fin_cases q
  · cases b
    · have hz := (innerEdge_incident_iff _ _ le_rfl ga ca da h (hh, z)).1 hx
      simp only [Prod.mk.injEq] at hz
      obtain ⟨rfl, rfl⟩ := hz
      exact Or.inl rfl
    · have hz := (outerEdge_incident_iff _ _ le_rfl ca ra db h (hh, z)).1 hx
      simp only [Prod.mk.injEq] at hz
      obtain ⟨rfl, rfl⟩ := hz
      exact Or.inr rfl
  · obtain rfl := hg h (by simp [edge])
    rcases (radial_incident_iff _ _ le_rfl ga ca da h (hh, z)).1 hx with hz | hz <;>
      simp only [Prod.mk.injEq] at hz <;> obtain ⟨rfl, rfl⟩ := hz
    · exact Or.inl rfl
    · exact Or.inr rfl
  · obtain rfl := hg h (by simp [edge])
    rcases (diagonal_incident_iff _ _ le_rfl ga ca da h (hh, z)).1 hx with hz | hz <;>
      simp only [Prod.mk.injEq] at hz <;> obtain ⟨rfl, rfl⟩ := hz
    · exact Or.inl rfl
    · exact Or.inr rfl
  · obtain rfl := hr ((P.rows j).get s) h (by simp [edge])
    rcases (radial_incident_iff _ _ le_rfl ca ra db h (hh, z)).1 hx with hz | hz <;>
      simp only [Prod.mk.injEq] at hz <;> obtain ⟨rfl, rfl⟩ := hz
    · exact Or.inl rfl
    · exact Or.inr rfl
  · obtain rfl := hr ((P.rows j).get s) (cycNext h) (by simp [edge])
    rcases (diagonal_incident_iff _ _ le_rfl ca ra db h (hh, z)).1 hx with hz | hz <;>
      simp only [Prod.mk.injEq] at hz <;> obtain ⟨rfl, rfl⟩ := hz
    · exact Or.inl rfl
    · exact Or.inr rfl

/-- A triangle contains an edge of column `j` exactly when it is one of the two triangles of
`privateStar P j e`, both in column `j`. -/
theorem privateStar_incident_iff (P : Ports r c) (j : Fin c) (e : LocalEdge P j) (t : Tri P) :
    incident P (.inr (.inl ⟨j, e⟩)) t ↔
      t = .inl ⟨j, (privateStar P j e).1⟩ ∨ t = .inl ⟨j, (privateStar P j e).2⟩ := by
  constructor
  · intro ht
    obtain ⟨x, rfl⟩ := col_of_incident P j e t ht
    have hx : x = (privateStar P j e).1 ∨ x = (privateStar P j e).2 := by
      rcases e with ⟨f, g⟩ | ⟨s, q, h⟩
      · exact shell_of_incident P j f g x ht
      · exact port_of_incident P j s q h x ht
    rcases hx with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact (star_incident P j e).1
    · exact (star_incident P j e).2

/-- Each edge of column `j` lies in exactly two distinct triangles, both in column `j`. -/
theorem private_incident_iff (P : Ports r c) (j : Fin c) (e : LocalEdge P j) :
    ∃ x y : PatchTri P j, x ≠ y ∧
      ∀ t : Tri P, incident P (.inr (.inl ⟨j, e⟩)) t ↔
        t = .inl ⟨j, x⟩ ∨ t = .inl ⟨j, y⟩ :=
  ⟨_, _, privateStar_ne P j e, privateStar_incident_iff P j e⟩

/-! ## Connectivity of a column patch -/

/-- Two triangles of column `j` are adjacent when they are distinct and share an edge of
column `j`. -/
def adjacent (P : Ports r c) (j : Fin c) (x y : PatchTri P j) : Prop :=
  x ≠ y ∧ ∃ e : LocalEdge P j,
    incident P (.inr (.inl ⟨j, e⟩)) (.inl ⟨j, x⟩) ∧ incident P (.inr (.inl ⟨j, e⟩)) (.inl ⟨j, y⟩)

private theorem adjacent_symm (P : Ports r c) (j : Fin c) {x y : PatchTri P j}
    (h : adjacent P j x y) : adjacent P j y x :=
  ⟨h.1.symm, h.2.elim fun e he => ⟨e, he.2, he.1⟩⟩

private theorem adjacent_star (P : Ports r c) (j : Fin c) (e : LocalEdge P j) :
    adjacent P j (privateStar P j e).1 (privateStar P j e).2 :=
  ⟨privateStar_ne P j e, e, star_incident P j e⟩

private theorem path_symm (P : Ports r c) (j : Fin c) {x y : PatchTri P j}
    (h : Relation.ReflTransGen (adjacent P j) x y) :
    Relation.ReflTransGen (adjacent P j) y x := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact (Relation.ReflTransGen.single (adjacent_symm P j hbc)).trans ih

private theorem first_adjacent (P : Ports r c) (j : Fin c) (s : Occ P j) (a b : Bool × Fin 3)
    (hab : stripAdjacent (gapRing P j s) (collarRing P j s) a b) :
    adjacent P j (.inr (.inr (s, false, a.1, a.2))) (.inr (.inr (s, false, b.1, b.2))) := by
  obtain ⟨hne, i, hi | hi⟩ := hab
  · refine ⟨?_, .inr (s, 2, i), hi.1, hi.2⟩
    intro hx
    simp only [Sum.inr.injEq, Prod.mk.injEq, true_and] at hx
    exact hne (Prod.ext hx.1 hx.2)
  · refine ⟨?_, .inr (s, 1, i), hi.1, hi.2⟩
    intro hx
    simp only [Sum.inr.injEq, Prod.mk.injEq, true_and] at hx
    exact hne (Prod.ext hx.1 hx.2)

private theorem second_adjacent (P : Ports r c) (j : Fin c) (s : Occ P j) (a b : Bool × Fin 3)
    (hab : stripAdjacent (collarRing P j s) (rowRing P ((P.rows j).get s)) a b) :
    adjacent P j (.inr (.inr (s, true, a.1, a.2))) (.inr (.inr (s, true, b.1, b.2))) := by
  obtain ⟨hne, i, hi | hi⟩ := hab
  · refine ⟨?_, .inr (s, 4, i), hi.1, hi.2⟩
    intro hx
    simp only [Sum.inr.injEq, Prod.mk.injEq, true_and] at hx
    exact hne (Prod.ext hx.1 hx.2)
  · refine ⟨?_, .inr (s, 3, i), hi.1, hi.2⟩
    intro hx
    simp only [Sum.inr.injEq, Prod.mk.injEq, true_and] at hx
    exact hne (Prod.ext hx.1 hx.2)

private theorem bottom_path (P : Ports r c) (j : Fin c) (g : Rim P j) :
    Relation.ReflTransGen (adjacent P j) (.inl 0) (.inl g) := by
  obtain ⟨v, hv⟩ := g
  induction v with
  | zero =>
      have h0 : (0 : Rim P j) = ⟨0, hv⟩ := Fin.ext (by simp)
      exact h0 ▸ Relation.ReflTransGen.refl
  | succ v ih =>
      have hprev : (finRotate _).symm (⟨v + 1, hv⟩ : Rim P j) = ⟨v, by omega⟩ := by
        rw [Equiv.symm_apply_eq]
        apply Fin.ext
        change v + 1 = (cycNext (⟨v, by omega⟩ : Rim P j)).val
        rw [rim_next_val]
        simp only [Fin.val_mk]
        split_ifs <;> omega
      have hstep := adjacent_symm P j (adjacent_star P j (.inl (2, ⟨v + 1, hv⟩)))
      simp only [privateStar, hprev] at hstep
      exact (ih (by omega)).tail hstep

private theorem base_path (P : Ports r c) (j : Fin c) (x : PatchTri P j) :
    Relation.ReflTransGen (adjacent P j) (.inl 0) x := by
  have hfirst : ∀ (s : Occ P j) (z : Bool × Fin 3),
      Relation.ReflTransGen (adjacent P j) (.inl 0) (.inr (.inr (s, false, z.1, z.2))) := by
    intro s z
    have hrim := adjacent_star P j (.inl (0, Fin.castAdd 3 s))
    simp only [privateStar, capTri_castAdd] at hrim
    have hstrip := Relation.ReflTransGen.lift
      (r := stripAdjacent (gapRing P j s) (collarRing P j s)) (p := adjacent P j)
      (fun z : Bool × Fin 3 => (Sum.inr (Sum.inr (s, false, z.1, z.2)) : PatchTri P j))
      (fun a b hab => first_adjacent P j s a b hab) _ _
      (strip_connected _ _ le_rfl (gapRing_injective P j s) (collarRing_injective P j s)
        (gapRing_disjoint_collarRing P j s) (false, 1) z)
    exact ((bottom_path P j _).tail hrim).trans hstrip
  rcases x with g | t | ⟨s, _ | _, hh, z⟩
  · exact bottom_path P j g
  · have hrim := adjacent_star P j (.inl (0, Fin.natAdd (P.rows j).length t))
    simp only [privateStar, capTri_natAdd] at hrim
    exact (bottom_path P j _).tail hrim
  · exact hfirst s (hh, z)
  · have hring := adjacent_star P j (.inr (s, 0, 0))
    simp only [privateStar] at hring
    have hstrip := Relation.ReflTransGen.lift
      (r := stripAdjacent (collarRing P j s) (rowRing P ((P.rows j).get s)))
      (p := adjacent P j)
      (fun z : Bool × Fin 3 => (Sum.inr (Sum.inr (s, true, z.1, z.2)) : PatchTri P j))
      (fun a b hab => second_adjacent P j s a b hab) _ _
      (strip_connected _ _ le_rfl (collarRing_injective P j s)
        (rowRing_injective P ((P.rows j).get s)) (collarRing_disjoint_rowRing P j s _)
        (false, 0) (hh, z))
    exact ((hfirst s (true, 0)).tail hring).trans hstrip

/-- Any two triangles of column `j` are joined by a chain of adjacent triangles. -/
theorem connected (P : Ports r c) (j : Fin c) (x y : PatchTri P j) :
    Relation.ReflTransGen (adjacent P j) x y :=
  (path_symm P j (base_path P j x)).trans (base_path P j y)

end TDA.Simplicial.Patch
