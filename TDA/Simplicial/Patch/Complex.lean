import TDA.Simplicial.FiniteComplex
import TDA.Simplicial.Patch.Ports
import TDA.Simplicial.Patch.Strip

set_option autoImplicit false

/-!
# The port complex of a sparse column list

For `P : Ports r c` every column `j` with `k = (P.rows j).length` ports carries a patch on
its two poles, a cyclic rim of length `k + 3` and one private triple per port. Pole `0` is
the top pole `T` and pole `1` the bottom pole `B`. The patch has a bottom triangle on every
rim gap and a top triangle on the gaps `k`, `k + 1` and `k + 2`. The top triangle on the gap
of port `s < k` is replaced by two cyclic strips: from `(T, v s, v (s + 1))` to the private
triple of `s`, and from that triple to the three vertices of row `(P.rows j).get s`. Every
row keeps its three row edges, and one disjoint padding triangle is filled.

`complex P` is the nonempty downward closure of the labelled triangles `tri P z` and row
edges `rowEdge P i t` on the vertex labels `Fin (size P)` of `code P`.
-/

namespace TDA.Simplicial.Patch

open TDA.Simplicial

variable {r c : ℕ}

/-- Triangle tags of one column patch: bottom gaps, the three intact top gaps, and for each
port `(s, b, h, t)` the strip triangle `stripTri _ _ (h, t)` of the first (`b = false`) or
second (`b = true`) strip. -/
abbrev PatchTri (P : Ports r c) (j : Fin c) :=
  Rim P j ⊕ Fin 3 ⊕ (Occ P j × Bool × Bool × Fin 3)

/-- Triangle tags of the port complex: the column patches and the padding triangle. -/
abbrev Tri (P : Ports r c) := (Σ j : Fin c, PatchTri P j) ⊕ Unit

/-- The three vertex labels of row `i`, in index order. -/
def rowRing (P : Ports r c) (i : Fin r) (t : Fin 3) : Fin (size P) :=
  code P (Sum.inl (i, t))

/-- The label of the top pole `T` (pole `0`) of column `j`. -/
def topPole (P : Ports r c) (j : Fin c) : Fin (size P) :=
  code P (Sum.inr (Sum.inl ⟨j, Sum.inl 0⟩))

/-- The label of the bottom pole `B` (pole `1`) of column `j`. -/
def bottomPole (P : Ports r c) (j : Fin c) : Fin (size P) :=
  code P (Sum.inr (Sum.inl ⟨j, Sum.inl 1⟩))

/-- The label of rim vertex `g` of column `j`. -/
def rimVertex (P : Ports r c) (j : Fin c) (g : Rim P j) : Fin (size P) :=
  code P (Sum.inr (Sum.inl ⟨j, Sum.inr (Sum.inl g)⟩))

/-- The three labels of the private triple of port `s` in column `j`, in index order. -/
def collarRing (P : Ports r c) (j : Fin c) (s : Occ P j) (t : Fin 3) : Fin (size P) :=
  code P (Sum.inr (Sum.inl ⟨j, Sum.inr (Sum.inr (s, t))⟩))

/-- The label of vertex `t` of the padding triangle. -/
def padVertex (P : Ports r c) (t : Fin 3) : Fin (size P) :=
  code P (Sum.inr (Sum.inr t))

/-- The ordered cycle `(T, v s, v (cycNext s))` around the rim gap of port `s`. -/
def gapRing (P : Ports r c) (j : Fin c) (s : Occ P j) : Fin 3 → Fin (size P) :=
  ![topPole P j, rimVertex P j (Fin.castAdd 3 s), rimVertex P j (cycNext (Fin.castAdd 3 s))]

/-- The labelled triangles of the port complex. -/
def tri (P : Ports r c) : Tri P → Finset (Fin (size P))
  | Sum.inl ⟨j, Sum.inl g⟩ => {bottomPole P j, rimVertex P j g, rimVertex P j (cycNext g)}
  | Sum.inl ⟨j, Sum.inr (Sum.inl t)⟩ =>
      {topPole P j, rimVertex P j (Fin.natAdd (P.rows j).length t),
        rimVertex P j (cycNext (Fin.natAdd (P.rows j).length t))}
  | Sum.inl ⟨j, Sum.inr (Sum.inr (s, false, h, t))⟩ =>
      stripTri (gapRing P j s) (collarRing P j s) (h, t)
  | Sum.inl ⟨j, Sum.inr (Sum.inr (s, true, h, t))⟩ =>
      stripTri (collarRing P j s) (rowRing P ((P.rows j).get s)) (h, t)
  | Sum.inr () => {padVertex P 0, padVertex P 1, padVertex P 2}

/-- The row edge of row `i` between its vertices `t` and `cycNext t`. -/
def rowEdge (P : Ports r c) (i : Fin r) (t : Fin 3) : Finset (Fin (size P)) :=
  {rowRing P i t, rowRing P i (cycNext t)}

/-- The port complex: the nonempty subsets of row edges and labelled triangles. -/
def complex (P : Ports r c) : FiniteComplex (size P) where
  faces :=
    ((Finset.univ : Finset (Fin r × Fin 3)).biUnion (fun e => (rowEdge P e.1 e.2).powerset) ∪
      (Finset.univ : Finset (Tri P)).biUnion (fun z => (tri P z).powerset)).erase ∅
  nonempty := by
    intro s hs
    exact Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hs).1
  downClosed := by
    intro s t hs ht hts
    simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ,
      true_and, Finset.mem_powerset] at hs ⊢
    refine ⟨ht.ne_empty, ?_⟩
    rcases hs.2 with ⟨e, he⟩ | ⟨z, hz⟩
    · exact Or.inl ⟨e, hts.trans he⟩
    · exact Or.inr ⟨z, hts.trans hz⟩

/-- The port complex as a preabstract simplicial complex on `Fin (size P)`. -/
abbrev K (P : Ports r c) := (complex P).toPre

/-- The faces of the port complex are the nonempty subsets of row edges and triangles. -/
theorem mem_complex (P : Ports r c) (s : Finset (Fin (size P))) :
    s ∈ K P ↔ (∃ i t, s.Nonempty ∧ s ⊆ rowEdge P i t) ∨
      (∃ z, s.Nonempty ∧ s ⊆ tri P z) := by
  rw [FiniteComplex.mem_toPre]
  simp only [complex, Finset.mem_erase, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ,
    true_and, Finset.mem_powerset, Prod.exists, ← Finset.nonempty_iff_ne_empty]
  constructor
  · rintro ⟨hne, ⟨i, t, h⟩ | ⟨z, h⟩⟩
    · exact Or.inl ⟨i, t, hne, h⟩
    · exact Or.inr ⟨z, hne, h⟩
  · rintro (⟨i, t, hne, h⟩ | ⟨z, hne, h⟩)
    · exact ⟨hne, Or.inl ⟨i, t, h⟩⟩
    · exact ⟨hne, Or.inr ⟨z, h⟩⟩

/-- The cyclic successor is not a fixed point on any `Fin (n + 3)`. -/
theorem cycNext_ne_self {n : ℕ} (g : Fin (n + 3)) : cycNext g ≠ g := by
  intro h
  have hv := congrArg Fin.val h
  change (finRotate (n + 2).succ g).val = g.val at hv
  rw [coe_finRotate] at hv
  split_ifs at hv with hl
  · subst hl
    simp at hv
  · omega

/-- The three vertices of the gap ring of a port are distinct. -/
theorem gapRing_injective (P : Ports r c) (j : Fin c) (s : Occ P j) :
    Function.Injective (gapRing P j s) := by
  have hne := cycNext_ne_self (Fin.castAdd 3 s)
  intro x y hxy
  fin_cases x <;> fin_cases y <;>
    simp [gapRing, topPole, rimVertex, hne, hne.symm] at hxy ⊢

/-- The three vertices of the private triple of a port are distinct. -/
theorem collarRing_injective (P : Ports r c) (j : Fin c) (s : Occ P j) :
    Function.Injective (collarRing P j s) := by
  intro x y hxy
  simpa [collarRing] using hxy

/-- The three vertices of a row are distinct. -/
theorem rowRing_injective (P : Ports r c) (i : Fin r) :
    Function.Injective (rowRing P i) := by
  intro x y hxy
  simpa [rowRing] using hxy

/-- The gap ring and the private triple of a port share no vertex. -/
theorem gapRing_disjoint_collarRing (P : Ports r c) (j : Fin c) (s : Occ P j) :
    Disjoint (Set.range (gapRing P j s)) (Set.range (collarRing P j s)) := by
  rw [Set.disjoint_left]
  rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
  fin_cases x <;> simp [gapRing, collarRing, topPole, rimVertex] at hy

/-- The private triple of a port shares no vertex with the ring of any row. -/
theorem collarRing_disjoint_rowRing (P : Ports r c) (j : Fin c) (s : Occ P j)
    (i : Fin r) : Disjoint (Set.range (collarRing P j s)) (Set.range (rowRing P i)) := by
  rw [Set.disjoint_left]
  rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
  simp [collarRing, rowRing] at hy

/-- Each row edge has two vertices. -/
theorem rowEdge_card (P : Ports r c) (i : Fin r) (t : Fin 3) : (rowEdge P i t).card = 2 := by
  have ht : t ≠ cycNext t := (cycNext_ne_self (n := 0) t).symm
  exact Finset.card_pair ((rowRing_injective P i).ne ht)

/-- Each row edge is a face of the port complex. -/
theorem rowEdge_mem (P : Ports r c) (i : Fin r) (t : Fin 3) : rowEdge P i t ∈ K P :=
  (mem_complex P _).2 (Or.inl ⟨i, t, Finset.card_pos.mp (by rw [rowEdge_card]; omega),
    subset_rfl⟩)

/-- Each labelled triangle, including the padding triangle, has three vertices. -/
theorem tri_card (P : Ports r c) (z : Tri P) : (tri P z).card = 3 := by
  rcases z with ⟨j, g | t | ⟨s, b, h, t⟩⟩ | ⟨⟩
  · have hg := cycNext_ne_self g
    rw [Finset.card_eq_three]
    exact ⟨_, _, _, by simp [bottomPole, rimVertex], by simp [bottomPole, rimVertex],
      by simp [rimVertex, hg.symm], rfl⟩
  · have hg := cycNext_ne_self (Fin.natAdd (P.rows j).length t)
    rw [Finset.card_eq_three]
    exact ⟨_, _, _, by simp [topPole, rimVertex], by simp [topPole, rimVertex],
      by simp [rimVertex, hg.symm], rfl⟩
  · cases b
    · exact stripTri_card _ _ le_rfl (gapRing_injective P j s) (collarRing_injective P j s)
        (gapRing_disjoint_collarRing P j s) (h, t)
    · exact stripTri_card _ _ le_rfl (collarRing_injective P j s) (rowRing_injective P _)
        (collarRing_disjoint_rowRing P j s _) (h, t)
  · rw [Finset.card_eq_three]
    exact ⟨_, _, _, by simp [padVertex], by simp [padVertex], by simp [padVertex], rfl⟩

/-- Each labelled triangle, including the padding triangle, is a face of the port complex. -/
theorem tri_mem (P : Ports r c) (z : Tri P) : tri P z ∈ K P :=
  (mem_complex P _).2 (Or.inr ⟨z, Finset.card_pos.mp (by rw [tri_card]; omega), subset_rfl⟩)

private theorem singleton_mem_of_mem_tri (P : Ports r c) {v : Fin (size P)} {z : Tri P}
    (h : v ∈ tri P z) : {v} ∈ K P :=
  (mem_complex P _).2 (Or.inr ⟨z, Finset.singleton_nonempty v,
    Finset.singleton_subset_iff.mpr h⟩)

/-- Every vertex label of `Fin (size P)` is a vertex of the port complex. -/
theorem singleton_mem (P : Ports r c) (v : Fin (size P)) : {v} ∈ K P := by
  obtain ⟨x, rfl⟩ := (code P).surjective v
  rcases x with ⟨i, t⟩ | ⟨j, p | g | ⟨s, t⟩⟩ | t
  · exact (mem_complex P _).2 (Or.inl ⟨i, t, Finset.singleton_nonempty _,
      Finset.singleton_subset_iff.mpr (by simp [rowEdge, rowRing])⟩)
  · fin_cases p
    · exact singleton_mem_of_mem_tri P (z := Sum.inl ⟨j, Sum.inr (Sum.inl 0)⟩)
        (by simp [tri, topPole])
    · exact singleton_mem_of_mem_tri P (z := Sum.inl ⟨j, Sum.inl 0⟩)
        (by simp [tri, bottomPole])
  · exact singleton_mem_of_mem_tri P (z := Sum.inl ⟨j, Sum.inl g⟩) (by simp [tri, rimVertex])
  · exact singleton_mem_of_mem_tri P (z := Sum.inl ⟨j, Sum.inr (Sum.inr (s, false, true, t))⟩)
      (by simp [tri, stripTri, inner, collarRing])
  · exact singleton_mem_of_mem_tri P (z := Sum.inr ())
      (by fin_cases t <;> simp [tri, padVertex])

/-- Every face of the port complex has at most three vertices. -/
theorem card_le_three_of_mem (P : Ports r c) {s : Finset (Fin (size P))} (hs : s ∈ K P) :
    s.card ≤ 3 := by
  rcases (mem_complex P s).1 hs with ⟨i, t, -, h⟩ | ⟨z, -, h⟩
  · exact (Finset.card_le_card h).trans (by rw [rowEdge_card]; omega)
  · exact (Finset.card_le_card h).trans (tri_card P z).le

/-- A two-vertex set is a face exactly when it is a row edge or lies in a triangle. -/
theorem mem_iff_of_card_eq_two (P : Ports r c) {s : Finset (Fin (size P))} (hs : s.card = 2) :
    s ∈ K P ↔ (∃ i t, s = rowEdge P i t) ∨ ∃ z, s ⊆ tri P z := by
  have hne : s.Nonempty := Finset.card_pos.mp (by omega)
  rw [mem_complex]
  constructor
  · rintro (⟨i, t, -, h⟩ | ⟨z, -, h⟩)
    · exact Or.inl ⟨i, t, Finset.eq_of_subset_of_card_le h (by rw [rowEdge_card, hs])⟩
    · exact Or.inr ⟨z, h⟩
  · rintro (⟨i, t, h⟩ | ⟨z, h⟩)
    · exact Or.inl ⟨i, t, hne, h.le⟩
    · exact Or.inr ⟨z, hne, h⟩

/-- A three-vertex set is a face exactly when it is a labelled triangle. -/
theorem mem_iff_of_card_eq_three (P : Ports r c) {s : Finset (Fin (size P))}
    (hs : s.card = 3) : s ∈ K P ↔ ∃ z, s = tri P z := by
  rw [mem_complex]
  constructor
  · rintro (⟨i, t, -, h⟩ | ⟨z, -, h⟩)
    · have hle := Finset.card_le_card h
      rw [rowEdge_card, hs] at hle
      omega
    · exact ⟨z, Finset.eq_of_subset_of_card_le h (by rw [tri_card, hs])⟩
  · rintro ⟨z, rfl⟩
    exact Or.inr ⟨z, Finset.card_pos.mp (by rw [tri_card]; omega), subset_rfl⟩

/-- The row edge at index `h` of the row of port `s` lies in the inner triangle at index `h`
of the second strip of `s`. -/
theorem rowEdge_subset_tri (P : Ports r c) (j : Fin c) (s : Occ P j) (h : Fin 3) :
    rowEdge P ((P.rows j).get s) h ⊆
      tri P (Sum.inl ⟨j, Sum.inr (Sum.inr (s, true, true, h))⟩) := by
  intro x hx
  simp only [rowEdge, tri, stripTri, inner, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
  tauto

end TDA.Simplicial.Patch
