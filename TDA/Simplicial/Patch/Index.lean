import TDA.Simplicial.Patch.Complex

set_option autoImplicit false

/-!
# Face indices of the port complex

For `P : Ports r c` the edges of `complex P` carry the labels `Edge P`: the three row edges of
every row, per column the shell edges and five edge families per port, and the three edges of
the padding triangle. `edge P` sends a label to its two vertex labels. `edgeEquiv P` and
`triEquiv P` identify the labels `Edge P` and `Tri P` with the one- and two-dimensional faces
of `K P`, with `edgeEquiv_val` and `triEquiv_val` as forward equations. `card_face_zero`,
`card_face_one`, `card_face_two` and `faces_card` count the faces by dimension and in total.
-/

namespace TDA.Simplicial.Patch

open TDA.Simplicial

variable {r c : ℕ}

/-- Edge tags of one column patch. A shell tag `(f, g)` is the rim edge (`f = 0`), the top
spoke (`f = 1`) or the bottom spoke (`f = 2`) at rim index `g`. A port tag `(s, q, h)` is, at
cyclic index `h`, the private ring edge (`q = 0`), the radial (`q = 1`) or diagonal (`q = 2`)
edge of the first strip, or the radial (`q = 3`) or diagonal (`q = 4`) edge of the second
strip of port `s`. -/
abbrev LocalEdge (P : Ports r c) (j : Fin c) :=
  (Fin 3 × Rim P j) ⊕ (Occ P j × Fin 5 × Fin 3)

/-- Edge tags of the port complex: the row edges, the column patches and the padding
triangle. -/
abbrev Edge (P : Ports r c) :=
  (Fin r × Fin 3) ⊕ (Σ j : Fin c, LocalEdge P j) ⊕ Fin 3

/-- The two vertex labels of each tagged edge. At cyclic index `h` of a strip from the ring
`a` to the ring `b`, the radial edge is `{a h, b h}` and the diagonal is
`{a h, b (cycNext h)}`; the first strip of port `s` runs from `gapRing P j s` to
`collarRing P j s`, the second from `collarRing P j s` to the ring of row
`(P.rows j).get s`. -/
def edge (P : Ports r c) : Edge P → Finset (Fin (size P))
  | Sum.inl (i, h) => rowEdge P i h
  | Sum.inr (Sum.inl ⟨j, Sum.inl (0, g)⟩) => {rimVertex P j g, rimVertex P j (cycNext g)}
  | Sum.inr (Sum.inl ⟨j, Sum.inl (1, g)⟩) => {topPole P j, rimVertex P j g}
  | Sum.inr (Sum.inl ⟨j, Sum.inl (2, g)⟩) => {bottomPole P j, rimVertex P j g}
  | Sum.inr (Sum.inl ⟨j, Sum.inr (s, 0, h)⟩) =>
      {collarRing P j s h, collarRing P j s (cycNext h)}
  | Sum.inr (Sum.inl ⟨j, Sum.inr (s, 1, h)⟩) => {gapRing P j s h, collarRing P j s h}
  | Sum.inr (Sum.inl ⟨j, Sum.inr (s, 2, h)⟩) =>
      {gapRing P j s h, collarRing P j s (cycNext h)}
  | Sum.inr (Sum.inl ⟨j, Sum.inr (s, 3, h)⟩) =>
      {collarRing P j s h, rowRing P ((P.rows j).get s) h}
  | Sum.inr (Sum.inl ⟨j, Sum.inr (s, 4, h)⟩) =>
      {collarRing P j s h, rowRing P ((P.rows j).get s) (cycNext h)}
  | Sum.inr (Sum.inr h) => {padVertex P h, padVertex P (cycNext h)}

/-! ## Vertex bookkeeping -/

private theorem cycNext_ne {n : ℕ} (g : Fin (n + 3)) : cycNext g ≠ g := by
  intro h
  have hv := congrArg Fin.val h
  change (finRotate (n + 2).succ g).val = g.val at hv
  rw [coe_finRotate] at hv
  split_ifs at hv with hl
  · subst hl
    simp at hv
  · omega

private theorem cycNext_inj {m : ℕ} {a b : Fin m} : cycNext a = cycNext b ↔ a = b :=
  (finRotate m).injective.eq_iff

private theorem cycNext_zero : cycNext (0 : Fin 3) = 1 := by decide

private theorem cycNext_one : cycNext (1 : Fin 3) = 2 := by decide

private theorem cycNext_two : cycNext (2 : Fin 3) = 0 := by decide

private theorem pair_eq_pair_iff {α : Type*} [DecidableEq α] {x y z w : α} :
    ({x, y} : Finset α) = {z, w} ↔ x = z ∧ y = w ∨ x = w ∧ y = z := by
  rw [← Finset.coe_inj, Finset.coe_pair, Finset.coe_pair, Set.pair_eq_pair_iff]

private theorem pair_of_card_two_subset_triple {α : Type*} [DecidableEq α]
    {e : Finset α} {x y z : α} (hcard : e.card = 2) (hsub : e ⊆ ({x, y, z} : Finset α)) :
    e = {x, y} ∨ e = {x, z} ∨ e = {y, z} := by
  obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hcard
  have hu : u ∈ ({x, y, z} : Finset α) := hsub (by simp)
  have hv : v ∈ ({x, y, z} : Finset α) := hsub (by simp)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
  rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
    first
    | exact absurd rfl huv
    | simp [Finset.pair_comm]

private theorem rimVertex_injective (P : Ports r c) (j : Fin c) :
    Function.Injective (rimVertex P j) := by
  intro x y hxy
  simpa [rimVertex] using hxy

private theorem gapRing_injective (P : Ports r c) (j : Fin c) (s : Occ P j) :
    Function.Injective (gapRing P j s) := by
  have hne := cycNext_ne (Fin.castAdd 3 s)
  intro x y hxy
  fin_cases x <;> fin_cases y <;>
    simp [gapRing, topPole, rimVertex, hne, hne.symm] at hxy ⊢

private theorem collarRing_injective (P : Ports r c) (j : Fin c) (s : Occ P j) :
    Function.Injective (collarRing P j s) := by
  intro x y hxy
  simpa [collarRing] using hxy

private theorem rowRing_injective (P : Ports r c) (i : Fin r) :
    Function.Injective (rowRing P i) := by
  intro x y hxy
  simpa [rowRing] using hxy

private theorem padVertex_injective (P : Ports r c) : Function.Injective (padVertex P) := by
  intro x y hxy
  simpa [padVertex] using hxy

private theorem gapRing_ne_collarRing (P : Ports r c) (j : Fin c) (s : Occ P j) (h : Fin 3)
    (j' : Fin c) (s' : Occ P j') (h' : Fin 3) : gapRing P j s h ≠ collarRing P j' s' h' := by
  fin_cases h <;> simp [gapRing, topPole, rimVertex, collarRing]

private theorem gapRing_ne_rowRing (P : Ports r c) (j : Fin c) (s : Occ P j) (h : Fin 3)
    (i : Fin r) (h' : Fin 3) : gapRing P j s h ≠ rowRing P i h' := by
  fin_cases h <;> simp [gapRing, topPole, rimVertex, rowRing]

private theorem collarRing_ne_rowRing (P : Ports r c) (j : Fin c) (s : Occ P j) (h : Fin 3)
    (i : Fin r) (h' : Fin 3) : collarRing P j s h ≠ rowRing P i h' := by
  simp [collarRing, rowRing]

private theorem gapRing_disjoint_collarRing (P : Ports r c) (j : Fin c) (s : Occ P j) :
    Disjoint (Set.range (gapRing P j s)) (Set.range (collarRing P j s)) := by
  rw [Set.disjoint_left]
  rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
  exact gapRing_ne_collarRing P j s x j s y hy.symm

private theorem collarRing_disjoint_rowRing (P : Ports r c) (j : Fin c) (s : Occ P j)
    (i : Fin r) : Disjoint (Set.range (collarRing P j s)) (Set.range (rowRing P i)) := by
  rw [Set.disjoint_left]
  rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
  exact collarRing_ne_rowRing P j s x i y hy.symm

/-- The column of a column vertex, and `none` for row and padding vertices. -/
private def colOf (P : Ports r c) (v : Fin (size P)) : Option (Fin c) :=
  match (code P).symm v with
  | Sum.inr (Sum.inl x) => some x.1
  | _ => none

/-- The port of a collar vertex, and `none` for every other vertex. -/
private def collarOf (P : Ports r c) (v : Fin (size P)) : Option (Σ j : Fin c, Occ P j) :=
  match (code P).symm v with
  | Sum.inr (Sum.inl ⟨j, Sum.inr (Sum.inr (s, _))⟩) => some ⟨j, s⟩
  | _ => none

private theorem colOf_rowRing (P : Ports r c) (i : Fin r) (t : Fin 3) :
    colOf P (rowRing P i t) = none := by
  simp [colOf, rowRing]

private theorem colOf_topPole (P : Ports r c) (j : Fin c) : colOf P (topPole P j) = some j := by
  simp [colOf, topPole]

private theorem colOf_bottomPole (P : Ports r c) (j : Fin c) :
    colOf P (bottomPole P j) = some j := by
  simp [colOf, bottomPole]

private theorem colOf_rimVertex (P : Ports r c) (j : Fin c) (g : Rim P j) :
    colOf P (rimVertex P j g) = some j := by
  simp [colOf, rimVertex]

private theorem colOf_collarRing (P : Ports r c) (j : Fin c) (s : Occ P j) (t : Fin 3) :
    colOf P (collarRing P j s t) = some j := by
  simp [colOf, collarRing]

private theorem colOf_gapRing (P : Ports r c) (j : Fin c) (s : Occ P j) (t : Fin 3) :
    colOf P (gapRing P j s t) = some j := by
  fin_cases t <;> simp [gapRing, colOf_topPole, colOf_rimVertex]

private theorem colOf_padVertex (P : Ports r c) (t : Fin 3) :
    colOf P (padVertex P t) = none := by
  simp [colOf, padVertex]

private theorem collarOf_rowRing (P : Ports r c) (i : Fin r) (t : Fin 3) :
    collarOf P (rowRing P i t) = none := by
  simp [collarOf, rowRing]

private theorem collarOf_topPole (P : Ports r c) (j : Fin c) :
    collarOf P (topPole P j) = none := by
  simp [collarOf, topPole]

private theorem collarOf_bottomPole (P : Ports r c) (j : Fin c) :
    collarOf P (bottomPole P j) = none := by
  simp [collarOf, bottomPole]

private theorem collarOf_rimVertex (P : Ports r c) (j : Fin c) (g : Rim P j) :
    collarOf P (rimVertex P j g) = none := by
  simp [collarOf, rimVertex]

private theorem collarOf_collarRing (P : Ports r c) (j : Fin c) (s : Occ P j) (t : Fin 3) :
    collarOf P (collarRing P j s t) = some ⟨j, s⟩ := by
  simp [collarOf, collarRing]

private theorem collarOf_gapRing (P : Ports r c) (j : Fin c) (s : Occ P j) (t : Fin 3) :
    collarOf P (gapRing P j s t) = none := by
  fin_cases t <;> simp [gapRing, collarOf_topPole, collarOf_rimVertex]

private theorem collarOf_padVertex (P : Ports r c) (t : Fin 3) :
    collarOf P (padVertex P t) = none := by
  simp [collarOf, padVertex]

attribute [local simp] colOf_rowRing colOf_topPole colOf_bottomPole colOf_rimVertex
  colOf_collarRing colOf_gapRing colOf_padVertex collarOf_rowRing collarOf_topPole
  collarOf_bottomPole collarOf_rimVertex collarOf_collarRing collarOf_gapRing
  collarOf_padVertex

/-! ## Distinct edge labels -/

private theorem edge_col_has (P : Ports r c) (j : Fin c) (x : LocalEdge P j) :
    ∃ v ∈ edge P (Sum.inr (Sum.inl ⟨j, x⟩)), colOf P v = some j := by
  rcases x with ⟨f, g⟩ | ⟨s, q, h⟩
  · fin_cases f <;> simp [edge]
  · fin_cases q <;> simp [edge]

private theorem edge_col_only (P : Ports r c) (j : Fin c) (x : LocalEdge P j) :
    ∀ v ∈ edge P (Sum.inr (Sum.inl ⟨j, x⟩)), colOf P v = some j ∨ colOf P v = none := by
  rcases x with ⟨f, g⟩ | ⟨s, q, h⟩
  · fin_cases f <;> simp [edge]
  · fin_cases q <;> simp [edge]

private theorem rowEdge_colOf (P : Ports r c) (i : Fin r) (h : Fin 3) :
    ∀ v ∈ rowEdge P i h, colOf P v = none := by
  simp [rowEdge]

private theorem padEdge_colOf (P : Ports r c) (h : Fin 3) :
    ∀ v ∈ edge P (Sum.inr (Sum.inr h)), colOf P v = none := by
  simp [edge]

private theorem rowEdge_eq_rowEdge (P : Ports r c) {i i' : Fin r} {h h' : Fin 3}
    (heq : rowEdge P i h = rowEdge P i' h') : i = i' ∧ h = h' := by
  have hi : i = i' := by
    have hm : rowRing P i h ∈ rowEdge P i' h' := by
      rw [← heq]
      simp [rowEdge]
    simp only [rowEdge, rowRing, Finset.mem_insert, Finset.mem_singleton,
      EmbeddingLike.apply_eq_iff_eq, Sum.inl.injEq, Prod.mk.injEq] at hm
    rcases hm with hm | hm
    · exact hm.1
    · exact hm.1
  subst hi
  exact ⟨rfl, cycPair_injective (rowRing P i) le_rfl (rowRing_injective P i)
    (a₁ := h) (a₂ := h') heq⟩

private theorem shell_injective (P : Ports r c) (j : Fin c) :
    Function.Injective (fun x : Fin 3 × Rim P j =>
      edge P (Sum.inr (Sum.inl ⟨j, Sum.inl x⟩))) := by
  rintro ⟨f, g⟩ ⟨f', g'⟩ heq
  fin_cases f <;> fin_cases f'
  · exact Prod.ext rfl (cycPair_injective (rimVertex P j) (by omega)
      (rimVertex_injective P j) (by simpa only [edge] using heq))
  all_goals
    simp only [edge, pair_eq_pair_iff] at heq
    simp [topPole, bottomPole, rimVertex] at heq
  all_goals simp [heq]

/-- The strip side (`false` for the first strip) and the `stripEdge` row of each port edge
family. -/
private def portSlot : Fin 5 → Bool × Fin 4
  | 0 => (false, 1)
  | 1 => (false, 3)
  | 2 => (false, 2)
  | 3 => (true, 3)
  | 4 => (true, 2)

private theorem portSlot_injective : Function.Injective portSlot := by
  decide

private theorem portSlot_true {q : Fin 5} {x : Fin 4} (h : portSlot q = (true, x)) :
    x = 2 ∨ x = 3 := by
  fin_cases q <;> simp [portSlot] at h <;> simp [← h]

/-- A port edge as a strip edge of the first or the second strip of the port. -/
private def portEdge (P : Ports r c) (j : Fin c) (s : Occ P j) :
    Bool × Fin 4 → Fin 3 → Finset (Fin (size P))
  | (false, x), h => stripEdge (gapRing P j s) (collarRing P j s) (x, h)
  | (true, x), h => stripEdge (collarRing P j s) (rowRing P ((P.rows j).get s)) (x, h)

private theorem edge_port (P : Ports r c) (j : Fin c) (s : Occ P j) (q : Fin 5) (h : Fin 3) :
    edge P (Sum.inr (Sum.inl ⟨j, Sum.inr (s, q, h)⟩)) = portEdge P j s (portSlot q) h := by
  fin_cases q <;> rfl

private theorem portEdge_cross (P : Ports r c) (j : Fin c) (s : Occ P j) (x y : Fin 4)
    (hy : y = 2 ∨ y = 3) (h h' : Fin 3) :
    portEdge P j s (false, x) h ≠ portEdge P j s (true, y) h' := by
  intro heq
  rcases hy with rfl | rfl <;> fin_cases x <;>
    simp only [portEdge, stripEdge, pair_eq_pair_iff] at heq <;>
    simp [gapRing_ne_collarRing, gapRing_ne_rowRing, collarRing_ne_rowRing,
      (gapRing_ne_collarRing _ _ _ _ _ _ _).symm, (collarRing_ne_rowRing _ _ _ _ _ _).symm,
      (gapRing_ne_rowRing _ _ _ _ _ _).symm] at heq

private theorem port_injective (P : Ports r c) (j : Fin c) (s : Occ P j) :
    Function.Injective (fun x : Fin 5 × Fin 3 =>
      edge P (Sum.inr (Sum.inl ⟨j, Sum.inr (s, x.1, x.2)⟩))) := by
  rintro ⟨q, h⟩ ⟨q', h'⟩ heq
  simp only [edge_port] at heq
  have key : portSlot q = portSlot q' ∧ h = h' := by
    rcases hq : portSlot q with ⟨b, x⟩
    rcases hq' : portSlot q' with ⟨b', x'⟩
    rw [hq, hq'] at heq
    cases b <;> cases b'
    · have hx := stripEdge_injective (gapRing P j s) (collarRing P j s) le_rfl
        (gapRing_injective P j s) (collarRing_injective P j s)
        (gapRing_disjoint_collarRing P j s) (a₁ := (x, h)) (a₂ := (x', h')) heq
      simp only [Prod.mk.injEq] at hx
      exact ⟨by rw [hx.1], hx.2⟩
    · exact absurd heq (portEdge_cross P j s x x' (portSlot_true hq') h h')
    · exact absurd heq.symm (portEdge_cross P j s x' x (portSlot_true hq) h' h)
    · have hx := stripEdge_injective (collarRing P j s) (rowRing P ((P.rows j).get s)) le_rfl
        (collarRing_injective P j s) (rowRing_injective P _)
        (collarRing_disjoint_rowRing P j s _) (a₁ := (x, h)) (a₂ := (x', h')) heq
      simp only [Prod.mk.injEq] at hx
      exact ⟨by rw [hx.1], hx.2⟩
  rw [portSlot_injective key.1, key.2]

private theorem shell_collarOf (P : Ports r c) (j : Fin c) (x : Fin 3 × Rim P j) :
    ∀ v ∈ edge P (Sum.inr (Sum.inl ⟨j, Sum.inl x⟩)), collarOf P v = none := by
  rcases x with ⟨f, g⟩
  fin_cases f <;> simp [edge]

private theorem port_collarOf_has (P : Ports r c) (j : Fin c) (s : Occ P j) (q : Fin 5)
    (h : Fin 3) :
    ∃ v ∈ edge P (Sum.inr (Sum.inl ⟨j, Sum.inr (s, q, h)⟩)),
      collarOf P v = some ⟨j, s⟩ := by
  fin_cases q <;> simp [edge]

private theorem port_collarOf_only (P : Ports r c) (j : Fin c) (s : Occ P j) (q : Fin 5)
    (h : Fin 3) : ∀ v ∈ edge P (Sum.inr (Sum.inl ⟨j, Sum.inr (s, q, h)⟩)),
      collarOf P v = some ⟨j, s⟩ ∨ collarOf P v = none := by
  fin_cases q <;> simp [edge]

private theorem localEdge_injective (P : Ports r c) (j : Fin c) :
    Function.Injective (fun x : LocalEdge P j => edge P (Sum.inr (Sum.inl ⟨j, x⟩))) := by
  rintro (x | ⟨s, q, h⟩) (y | ⟨s', q', h'⟩) heq
  · rw [shell_injective P j heq]
  · obtain ⟨v, hv, hc⟩ := port_collarOf_has P j s' q' h'
    have hv' : v ∈ edge P (Sum.inr (Sum.inl ⟨j, Sum.inl x⟩)) := heq ▸ hv
    rw [shell_collarOf P j x v hv'] at hc
    exact absurd hc (by simp)
  · obtain ⟨v, hv, hc⟩ := port_collarOf_has P j s q h
    have hv' : v ∈ edge P (Sum.inr (Sum.inl ⟨j, Sum.inl y⟩)) := heq ▸ hv
    rw [shell_collarOf P j y v hv'] at hc
    exact absurd hc (by simp)
  · have hs : s = s' := by
      obtain ⟨v, hv, hc⟩ := port_collarOf_has P j s q h
      have hv' : v ∈ edge P (Sum.inr (Sum.inl ⟨j, Sum.inr (s', q', h')⟩)) := heq ▸ hv
      rcases port_collarOf_only P j s' q' h' v hv' with h1 | h1 <;> rw [hc] at h1
      · simpa using h1
      · exact absurd h1 (by simp)
    subst hs
    have hqh := port_injective P j s (a₁ := (q, h)) (a₂ := (q', h')) heq
    simp only [Prod.mk.injEq] at hqh
    rw [hqh.1, hqh.2]

private theorem col_eq_of_edge_eq (P : Ports r c) {j j' : Fin c} {x : LocalEdge P j}
    {y : LocalEdge P j'}
    (heq : edge P (Sum.inr (Sum.inl ⟨j, x⟩)) = edge P (Sum.inr (Sum.inl ⟨j', y⟩))) :
    j = j' := by
  obtain ⟨v, hv, hc⟩ := edge_col_has P j x
  rw [heq] at hv
  rcases edge_col_only P j' y v hv with h1 | h1 <;> rw [hc] at h1
  · exact Option.some_injective _ h1
  · exact absurd h1 (by simp)

/-- Distinct edge labels give distinct vertex pairs. -/
theorem edge_injective (P : Ports r c) : Function.Injective (edge P) := by
  rintro (⟨i, h⟩ | ⟨j, x⟩ | h) (⟨i', h'⟩ | ⟨j', y⟩ | h') heq
  · obtain ⟨rfl, rfl⟩ := rowEdge_eq_rowEdge P heq
    rfl
  · obtain ⟨v, hv, hc⟩ := edge_col_has P j' y
    rw [← heq] at hv
    rw [rowEdge_colOf P i h v hv] at hc
    exact absurd hc (by simp)
  · have hm : rowRing P i h ∈ edge P (Sum.inr (Sum.inr h')) := by
      rw [← heq]
      simp [edge, rowEdge]
    simp [edge, rowRing, padVertex] at hm
  · obtain ⟨v, hv, hc⟩ := edge_col_has P j x
    rw [heq] at hv
    rw [rowEdge_colOf P i' h' v hv] at hc
    exact absurd hc (by simp)
  · obtain rfl := col_eq_of_edge_eq P heq
    rw [localEdge_injective P j heq]
  · obtain ⟨v, hv, hc⟩ := edge_col_has P j x
    rw [heq] at hv
    rw [padEdge_colOf P h' v hv] at hc
    exact absurd hc (by simp)
  · have hm : rowRing P i' h' ∈ edge P (Sum.inr (Sum.inr h)) := by
      rw [heq]
      simp [edge, rowEdge]
    simp [edge, rowRing, padVertex] at hm
  · obtain ⟨v, hv, hc⟩ := edge_col_has P j' y
    rw [← heq] at hv
    rw [padEdge_colOf P h v hv] at hc
    exact absurd hc (by simp)
  · rw [cycPair_injective (padVertex P) le_rfl (padVertex_injective P)
      (a₁ := h) (a₂ := h') heq]

/-! ## Edges are the one-dimensional faces -/

private theorem padVertex_mem_tri (P : Ports r c) (t : Fin 3) :
    padVertex P t ∈ tri P (Sum.inr ()) := by
  fin_cases t <;> simp [tri]

private theorem edge_card_and_sub (P : Ports r c) (e : Edge P) :
    (edge P e).card = 2 ∧
      ((∃ i t, edge P e = rowEdge P i t) ∨ ∃ z, edge P e ⊆ tri P z) := by
  rcases e with ⟨i, h⟩ | ⟨j, ⟨f, g⟩ | ⟨s, q, h⟩⟩ | h
  · exact ⟨rowEdge_card P i h, Or.inl ⟨i, h, rfl⟩⟩
  · fin_cases f
    · refine ⟨Finset.card_pair ((rimVertex_injective P j).ne (cycNext_ne g).symm),
        Or.inr ⟨Sum.inl ⟨j, Sum.inl g⟩, ?_⟩⟩
      simp [edge, tri, Finset.insert_subset_iff]
    · refine ⟨Finset.card_pair (by simp [topPole, rimVertex]), Or.inr ?_⟩
      refine Fin.addCases (fun o => ?_) (fun t => ?_) g
      · refine ⟨Sum.inl ⟨j, Sum.inr (Sum.inr (o, false, false, 0))⟩, ?_⟩
        simp [edge, tri, stripTri, outer, gapRing, cycNext_zero, Finset.insert_subset_iff]
      · refine ⟨Sum.inl ⟨j, Sum.inr (Sum.inl t)⟩, ?_⟩
        simp [edge, tri, Finset.insert_subset_iff]
    · refine ⟨Finset.card_pair (by simp [bottomPole, rimVertex]),
        Or.inr ⟨Sum.inl ⟨j, Sum.inl g⟩, ?_⟩⟩
      simp [edge, tri, Finset.insert_subset_iff]
  · rw [edge_port]
    rcases portSlot q with ⟨b, x⟩
    cases b
    · obtain ⟨hcard, ⟨hh, t⟩, hz⟩ := (stripEdge_exhaustive (gapRing P j s)
        (collarRing P j s) le_rfl (gapRing_injective P j s) (collarRing_injective P j s)
        (gapRing_disjoint_collarRing P j s) _).2 ⟨(x, h), rfl⟩
      exact ⟨hcard, Or.inr ⟨Sum.inl ⟨j, Sum.inr (Sum.inr (s, false, hh, t))⟩, hz⟩⟩
    · obtain ⟨hcard, ⟨hh, t⟩, hz⟩ := (stripEdge_exhaustive (collarRing P j s)
        (rowRing P ((P.rows j).get s)) le_rfl (collarRing_injective P j s)
        (rowRing_injective P _) (collarRing_disjoint_rowRing P j s _) _).2 ⟨(x, h), rfl⟩
      exact ⟨hcard, Or.inr ⟨Sum.inl ⟨j, Sum.inr (Sum.inr (s, true, hh, t))⟩, hz⟩⟩
  · refine ⟨Finset.card_pair ((padVertex_injective P).ne (cycNext_ne (n := 0) h).symm),
      Or.inr ⟨Sum.inr (), ?_⟩⟩
    simp [edge, Finset.insert_subset_iff, padVertex_mem_tri]

private theorem edge_card (P : Ports r c) (e : Edge P) : (edge P e).card = 2 :=
  (edge_card_and_sub P e).1

private theorem edge_mem (P : Ports r c) (e : Edge P) : edge P e ∈ K P :=
  (mem_iff_of_card_eq_two P (edge_card P e)).2 (edge_card_and_sub P e).2

private theorem edge_surjective (P : Ports r c) {s : Finset (Fin (size P))} (hs : s ∈ K P)
    (h2 : s.card = 2) : ∃ e, edge P e = s := by
  rcases (mem_iff_of_card_eq_two P h2).1 hs with ⟨i, t, rfl⟩ | ⟨z, hz⟩
  · exact ⟨Sum.inl (i, t), rfl⟩
  rcases z with ⟨j, g | t | ⟨o, b, hh, t⟩⟩ | ⟨⟩
  · rcases pair_of_card_two_subset_triple h2 hz with rfl | rfl | rfl
    · exact ⟨Sum.inr (Sum.inl ⟨j, Sum.inl (2, g)⟩), rfl⟩
    · exact ⟨Sum.inr (Sum.inl ⟨j, Sum.inl (2, cycNext g)⟩), rfl⟩
    · exact ⟨Sum.inr (Sum.inl ⟨j, Sum.inl (0, g)⟩), rfl⟩
  · rcases pair_of_card_two_subset_triple h2 hz with rfl | rfl | rfl
    · exact ⟨Sum.inr (Sum.inl ⟨j, Sum.inl (1, Fin.natAdd (P.rows j).length t)⟩), rfl⟩
    · exact ⟨Sum.inr (Sum.inl ⟨j, Sum.inl (1, cycNext (Fin.natAdd (P.rows j).length t))⟩),
        rfl⟩
    · exact ⟨Sum.inr (Sum.inl ⟨j, Sum.inl (0, Fin.natAdd (P.rows j).length t)⟩), rfl⟩
  · cases b
    · obtain ⟨⟨x, h⟩, rfl⟩ := (stripEdge_exhaustive (gapRing P j o) (collarRing P j o)
        le_rfl (gapRing_injective P j o) (collarRing_injective P j o)
        (gapRing_disjoint_collarRing P j o) s).1 ⟨h2, (hh, t), hz⟩
      fin_cases x
      · fin_cases h
        · exact ⟨Sum.inr (Sum.inl ⟨j, Sum.inl (1, Fin.castAdd 3 o)⟩),
            by simp [edge, stripEdge, gapRing, cycNext_zero]⟩
        · exact ⟨Sum.inr (Sum.inl ⟨j, Sum.inl (0, Fin.castAdd 3 o)⟩),
            by simp [edge, stripEdge, gapRing, cycNext_one]⟩
        · exact ⟨Sum.inr (Sum.inl ⟨j, Sum.inl (1, cycNext (Fin.castAdd 3 o))⟩),
            by simp [edge, stripEdge, gapRing, cycNext_two, Finset.pair_comm]⟩
      · exact ⟨Sum.inr (Sum.inl ⟨j, Sum.inr (o, 0, h)⟩), rfl⟩
      · exact ⟨Sum.inr (Sum.inl ⟨j, Sum.inr (o, 2, h)⟩), rfl⟩
      · exact ⟨Sum.inr (Sum.inl ⟨j, Sum.inr (o, 1, h)⟩), rfl⟩
    · obtain ⟨⟨x, h⟩, rfl⟩ := (stripEdge_exhaustive (collarRing P j o)
        (rowRing P ((P.rows j).get o)) le_rfl (collarRing_injective P j o)
        (rowRing_injective P _) (collarRing_disjoint_rowRing P j o _) s).1 ⟨h2, (hh, t), hz⟩
      fin_cases x
      · exact ⟨Sum.inr (Sum.inl ⟨j, Sum.inr (o, 0, h)⟩), rfl⟩
      · exact ⟨Sum.inl ((P.rows j).get o, h), rfl⟩
      · exact ⟨Sum.inr (Sum.inl ⟨j, Sum.inr (o, 4, h)⟩), rfl⟩
      · exact ⟨Sum.inr (Sum.inl ⟨j, Sum.inr (o, 3, h)⟩), rfl⟩
  · rcases pair_of_card_two_subset_triple h2 hz with rfl | rfl | rfl
    · exact ⟨Sum.inr (Sum.inr 0), by simp [edge, cycNext_zero]⟩
    · exact ⟨Sum.inr (Sum.inr 2), by simp [edge, cycNext_two, Finset.pair_comm]⟩
    · exact ⟨Sum.inr (Sum.inr 1), by simp [edge, cycNext_one]⟩

/-- The edge labels enumerate the one-dimensional faces of the port complex. -/
noncomputable def edgeEquiv (P : Ports r c) : Edge P ≃ Face (K P) 1 :=
  Equiv.ofBijective (fun e => ⟨edge P e, edge_mem P e, edge_card P e⟩)
    ⟨fun _ _ h => edge_injective P (congrArg Subtype.val h), fun f => by
      obtain ⟨e, he⟩ := edge_surjective P f.2.1 f.2.2
      exact ⟨e, Subtype.ext he⟩⟩

/-- The face of an edge label is its vertex pair. -/
theorem edgeEquiv_val (P : Ports r c) (e : Edge P) : (edgeEquiv P e).val = edge P e := rfl

/-! ## Distinct triangle labels -/

private theorem tri_col_has (P : Ports r c) (j : Fin c) (x : PatchTri P j) :
    ∃ v ∈ tri P (Sum.inl ⟨j, x⟩), colOf P v = some j := by
  rcases x with g | t | ⟨s, b, h, t⟩
  · exact ⟨bottomPole P j, by simp [tri], by simp⟩
  · exact ⟨topPole P j, by simp [tri], by simp⟩
  · cases b <;> cases h <;> simp [tri, stripTri, outer, inner]

private theorem tri_col_only (P : Ports r c) (j : Fin c) (x : PatchTri P j) :
    ∀ v ∈ tri P (Sum.inl ⟨j, x⟩), colOf P v = some j ∨ colOf P v = none := by
  rcases x with g | t | ⟨s, b, h, t⟩
  · simp [tri]
  · simp [tri]
  · cases b <;> cases h <;> simp [tri, stripTri, outer, inner]

private theorem strip_collarOf_has (P : Ports r c) (j : Fin c) (s : Occ P j) (b h : Bool)
    (t : Fin 3) : ∃ v ∈ tri P (Sum.inl ⟨j, Sum.inr (Sum.inr (s, b, h, t))⟩),
      collarOf P v = some ⟨j, s⟩ := by
  cases b <;> cases h <;> simp [tri, stripTri, outer, inner]

private theorem strip_collarOf_only (P : Ports r c) (j : Fin c) (s : Occ P j) (b h : Bool)
    (t : Fin 3) : ∀ v ∈ tri P (Sum.inl ⟨j, Sum.inr (Sum.inr (s, b, h, t))⟩),
      collarOf P v = some ⟨j, s⟩ ∨ collarOf P v = none := by
  cases b <;> cases h <;> simp [tri, stripTri, outer, inner]

private theorem cap_collarOf (P : Ports r c) (j : Fin c) (x : Rim P j ⊕ Fin 3) :
    ∀ v ∈ tri P (Sum.inl ⟨j, Sum.elim Sum.inl (fun t => Sum.inr (Sum.inl t)) x⟩),
      collarOf P v = none := by
  rcases x with g | t <;> simp [tri]

private theorem second_row_mem (P : Ports r c) (j : Fin c) (s : Occ P j) (h : Bool)
    (t : Fin 3) : rowRing P ((P.rows j).get s) (cycNext t) ∈
      tri P (Sum.inl ⟨j, Sum.inr (Sum.inr (s, true, h, t))⟩) := by
  cases h <;> simp [tri, stripTri, outer, inner]

private theorem first_row_not_mem (P : Ports r c) (j : Fin c) (s : Occ P j) (h : Bool)
    (t : Fin 3) (i : Fin r) (u : Fin 3) :
    rowRing P i u ∉ tri P (Sum.inl ⟨j, Sum.inr (Sum.inr (s, false, h, t))⟩) := by
  cases h <;> simp [tri, stripTri, outer, inner, (gapRing_ne_rowRing _ _ _ _ _ _).symm,
    (collarRing_ne_rowRing _ _ _ _ _ _).symm]

private theorem strip_injective (P : Ports r c) (j : Fin c) :
    Function.Injective (fun x : Occ P j × Bool × Bool × Fin 3 =>
      tri P (Sum.inl ⟨j, Sum.inr (Sum.inr x)⟩)) := by
  rintro ⟨s, b, h, t⟩ ⟨s', b', h', t'⟩ heq
  have hs : s = s' := by
    obtain ⟨v, hv, hc⟩ := strip_collarOf_has P j s b h t
    have hv' : v ∈ tri P (Sum.inl ⟨j, Sum.inr (Sum.inr (s', b', h', t'))⟩) := heq ▸ hv
    rcases strip_collarOf_only P j s' b' h' t' v hv' with h1 | h1 <;> rw [hc] at h1
    · simpa using h1
    · exact absurd h1 (by simp)
  subst hs
  cases b <;> cases b'
  · have hx := stripTri_injective (gapRing P j s) (collarRing P j s) le_rfl
      (gapRing_injective P j s) (collarRing_injective P j s)
      (gapRing_disjoint_collarRing P j s) (a₁ := (h, t)) (a₂ := (h', t')) heq
    simp only [Prod.mk.injEq] at hx
    rw [hx.1, hx.2]
  · have hm := second_row_mem P j s h' t'
    rw [← heq] at hm
    exact absurd hm (first_row_not_mem P j s h t _ _)
  · have hm := second_row_mem P j s h t
    rw [heq] at hm
    exact absurd hm (first_row_not_mem P j s h' t' _ _)
  · have hx := stripTri_injective (collarRing P j s) (rowRing P ((P.rows j).get s)) le_rfl
      (collarRing_injective P j s) (rowRing_injective P _)
      (collarRing_disjoint_rowRing P j s _) (a₁ := (h, t)) (a₂ := (h', t')) heq
    simp only [Prod.mk.injEq] at hx
    rw [hx.1, hx.2]

private theorem cap_injective (P : Ports r c) (j : Fin c) :
    Function.Injective (fun x : Rim P j ⊕ Fin 3 =>
      tri P (Sum.inl ⟨j, Sum.elim Sum.inl (fun t => Sum.inr (Sum.inl t)) x⟩)) := by
  rintro (g | t) (g' | t') heq <;> simp only [Sum.elim_inl, Sum.elim_inr, tri] at heq
  · have hB : ∀ g : Rim P j, bottomPole P j ∉
        ({rimVertex P j g, rimVertex P j (cycNext g)} : Finset (Fin (size P))) := by
      intro g
      simp [bottomPole, rimVertex]
    have he := congrArg (fun S => S.erase (bottomPole P j)) heq
    simp only [Finset.erase_insert (hB g), Finset.erase_insert (hB g')] at he
    rw [cycPair_injective (rimVertex P j) (by omega) (rimVertex_injective P j) he]
  · have hm : bottomPole P j ∈ ({topPole P j, rimVertex P j (Fin.natAdd (P.rows j).length t'),
        rimVertex P j (cycNext (Fin.natAdd (P.rows j).length t'))} :
          Finset (Fin (size P))) := by
      rw [← heq]
      simp
    simp [bottomPole, topPole, rimVertex] at hm
  · have hm : bottomPole P j ∈ ({topPole P j, rimVertex P j (Fin.natAdd (P.rows j).length t),
        rimVertex P j (cycNext (Fin.natAdd (P.rows j).length t))} :
          Finset (Fin (size P))) := by
      rw [heq]
      simp
    simp [bottomPole, topPole, rimVertex] at hm
  · have hT : ∀ g : Rim P j, topPole P j ∉
        ({rimVertex P j g, rimVertex P j (cycNext g)} : Finset (Fin (size P))) := by
      intro g
      simp [topPole, rimVertex]
    have he := congrArg (fun S => S.erase (topPole P j)) heq
    simp only [Finset.erase_insert (hT _)] at he
    have hv := congrArg Fin.val
      (cycPair_injective (rimVertex P j) (by omega) (rimVertex_injective P j) he)
    simp only [Fin.coe_natAdd, Nat.add_left_cancel_iff] at hv
    rw [Fin.ext hv]

private theorem patchTri_injective (P : Ports r c) (j : Fin c) :
    Function.Injective (fun x : PatchTri P j => tri P (Sum.inl ⟨j, x⟩)) := by
  have cap : ∀ x : Rim P j ⊕ Fin 3, ∃ y : PatchTri P j,
      y = Sum.elim Sum.inl (fun t => Sum.inr (Sum.inl t)) x := fun x => ⟨_, rfl⟩
  rintro (g | t | x) (g' | t' | y) heq
  · exact cap_injective P j (a₁ := Sum.inl g) (a₂ := Sum.inl g') heq
  · exact cap_injective P j (a₁ := Sum.inl g) (a₂ := Sum.inr t') heq
  · obtain ⟨v, hv, hc⟩ := strip_collarOf_has P j y.1 y.2.1 y.2.2.1 y.2.2.2
    rw [← heq] at hv
    rw [cap_collarOf P j (Sum.inl g) v hv] at hc
    exact absurd hc (by simp)
  · exact cap_injective P j (a₁ := Sum.inr t) (a₂ := Sum.inl g') heq
  · exact cap_injective P j (a₁ := Sum.inr t) (a₂ := Sum.inr t') heq
  · obtain ⟨v, hv, hc⟩ := strip_collarOf_has P j y.1 y.2.1 y.2.2.1 y.2.2.2
    rw [← heq] at hv
    rw [cap_collarOf P j (Sum.inr t) v hv] at hc
    exact absurd hc (by simp)
  · obtain ⟨v, hv, hc⟩ := strip_collarOf_has P j x.1 x.2.1 x.2.2.1 x.2.2.2
    rw [heq] at hv
    rw [cap_collarOf P j (Sum.inl g') v hv] at hc
    exact absurd hc (by simp)
  · obtain ⟨v, hv, hc⟩ := strip_collarOf_has P j x.1 x.2.1 x.2.2.1 x.2.2.2
    rw [heq] at hv
    rw [cap_collarOf P j (Sum.inr t') v hv] at hc
    exact absurd hc (by simp)
  · rw [strip_injective P j heq]

/-- Distinct triangle labels give distinct vertex triples. -/
theorem tri_injective (P : Ports r c) : Function.Injective (tri P) := by
  rintro (⟨j, x⟩ | ⟨⟩) (⟨j', y⟩ | ⟨⟩) heq
  · have hj : j = j' := by
      obtain ⟨v, hv, hc⟩ := tri_col_has P j x
      rw [heq] at hv
      rcases tri_col_only P j' y v hv with h1 | h1 <;> rw [hc] at h1
      · exact Option.some_injective _ h1
      · exact absurd h1 (by simp)
    subst hj
    rw [patchTri_injective P j heq]
  · obtain ⟨v, hv, hc⟩ := tri_col_has P j x
    rw [heq] at hv
    simp only [tri, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl <;> simp at hc
  · obtain ⟨v, hv, hc⟩ := tri_col_has P j' y
    rw [← heq] at hv
    simp only [tri, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl <;> simp at hc
  · rfl

/-- The triangle labels enumerate the two-dimensional faces of the port complex. -/
noncomputable def triEquiv (P : Ports r c) : Tri P ≃ Face (K P) 2 :=
  Equiv.ofBijective (fun z => ⟨tri P z, tri_mem P z, tri_card P z⟩)
    ⟨fun _ _ h => tri_injective P (congrArg Subtype.val h), fun f => by
      obtain ⟨z, hz⟩ := (mem_iff_of_card_eq_three P f.2.2).1 f.2.1
      exact ⟨z, Subtype.ext hz.symm⟩⟩

/-- The face of a triangle label is its vertex triple. -/
theorem triEquiv_val (P : Ports r c) (z : Tri P) : (triEquiv P z).val = tri P z := rfl

/-! ## Counts by dimension -/

private noncomputable def vertexEquiv (P : Ports r c) : Fin (size P) ≃ Face (K P) 0 :=
  Equiv.ofBijective (fun v => ⟨{v}, singleton_mem P v, Finset.card_singleton v⟩)
    ⟨fun _ _ h => Finset.singleton_injective (congrArg Subtype.val h), fun f => by
      obtain ⟨v, hv⟩ := Finset.card_eq_one.mp f.2.2
      exact ⟨v, Subtype.ext hv.symm⟩⟩

/-- The port complex has `size P = 3 r + 4 mass P + 5 c + 3` vertices. -/
theorem card_face_zero (P : Ports r c) : Nat.card (Face (K P) 0) = size P := by
  rw [← Nat.card_congr (vertexEquiv P), Nat.card_eq_fintype_card, Fintype.card_fin]

private theorem sum_lengths (P : Ports r c) (a b : ℕ) :
    (∑ j : Fin c, (a * (P.rows j).length + b)) = a * mass P + b * c := by
  simp [mass, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Nat.mul_comm]

/-- The port complex has `3 r + 18 mass P + 9 c + 3` edges. -/
theorem card_face_one (P : Ports r c) :
    Nat.card (Face (K P) 1) = 3 * r + 18 * mass P + 9 * c + 3 := by
  rw [← Nat.card_congr (edgeEquiv P), Nat.card_eq_fintype_card]
  simp only [Edge, LocalEdge, Occ, Rim, Fintype.card_sum, Fintype.card_prod,
    Fintype.card_sigma, Fintype.card_fin]
  have hs : (∑ j : Fin c, (3 * ((P.rows j).length + 3) + (P.rows j).length * (5 * 3))) =
      ∑ j : Fin c, (18 * (P.rows j).length + 9) :=
    Finset.sum_congr rfl (fun j _ => by ring)
  rw [hs, sum_lengths]
  ring

/-- The port complex has `13 mass P + 6 c + 1` triangles. -/
theorem card_face_two (P : Ports r c) : Nat.card (Face (K P) 2) = 13 * mass P + 6 * c + 1 := by
  rw [← Nat.card_congr (triEquiv P), Nat.card_eq_fintype_card]
  simp only [Tri, PatchTri, Occ, Rim, Fintype.card_sum, Fintype.card_prod,
    Fintype.card_sigma, Fintype.card_fin, Fintype.card_bool, Fintype.card_unit]
  have hs : (∑ j : Fin c, ((P.rows j).length + 3 + (3 + (P.rows j).length * (2 * (2 * 3))))) =
      ∑ j : Fin c, (13 * (P.rows j).length + 6) :=
    Finset.sum_congr rfl (fun j _ => by ring)
  rw [hs, sum_lengths]

private theorem card_filter_faces (P : Ports r c) (n : ℕ) :
    ((complex P).faces.filter (fun s => s.card = n + 1)).card = Nat.card (Face (K P) n) := by
  rw [← Nat.card_eq_finsetCard]
  exact Nat.card_congr (Equiv.subtypeEquivRight (fun s => by
    simp [Finset.mem_filter, FiniteComplex.mem_toPre]))

/-- The port complex has `6 r + 35 mass P + 20 c + 7` faces. -/
theorem faces_card (P : Ports r c) :
    (complex P).faces.card = 6 * r + 35 * mass P + 20 * c + 7 := by
  have hmaps : ∀ s ∈ (complex P).faces, s.card ∈ ({1, 2, 3} : Finset ℕ) := by
    intro s hs
    have h1 := ((complex P).nonempty s hs).card_pos
    have h3 := card_le_three_of_mem P (s := s) hs
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  rw [Finset.card_eq_sum_card_fiberwise (fun s hs => hmaps s hs),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  have h0 := card_filter_faces P 0
  have h1 := card_filter_faces P 1
  have h2 := card_filter_faces P 2
  simp only [Nat.reduceAdd] at h0 h1 h2
  rw [h0, h1, h2, card_face_zero, card_face_one, card_face_two, size]
  ring

end TDA.Simplicial.Patch
