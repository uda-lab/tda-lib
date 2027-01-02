module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Set.Disjoint
public import Mathlib.Logic.Equiv.Fin.Rotate
public import Mathlib.Logic.Relation
import Mathlib.Tactic.FinCases

set_option autoImplicit false

namespace TDA.Simplicial.Patch

@[expose] public section

universe u

/-- The next index in the cyclic order on `Fin m`. -/
def cycNext {m : ℕ} (i : Fin m) : Fin m := finRotate m i

/-- The triangle on outer edge `i` and its next inner vertex. -/
def outer {m : ℕ} {V : Type u} [DecidableEq V] (a b : Fin m → V)
    (i : Fin m) : Finset V :=
  {a i, a (cycNext i), b (cycNext i)}

/-- The triangle on inner edge `i` and its current outer vertex. -/
def inner {m : ℕ} {V : Type u} [DecidableEq V] (a b : Fin m → V)
    (i : Fin m) : Finset V :=
  {a i, b i, b (cycNext i)}

/-- The `2m` triangle labels of a strip between two cyclic vertex rings. The faces have three
vertices and are pairwise distinct when the ring maps are injective and disjoint and `3 ≤ m`
(`stripTri_card`, `stripTri_injective`). -/
def stripTri {m : ℕ} {V : Type u} [DecidableEq V] (a b : Fin m → V) :
    Bool × Fin m → Finset V
  | (false, i) => outer a b i
  | (true, i) => inner a b i

/-- The four edge rows: outer boundary, inner boundary, diagonal, and radial. -/
def stripEdge {m : ℕ} {V : Type u} [DecidableEq V] (a b : Fin m → V) :
    Fin 4 × Fin m → Finset V
  | (0, i) => {a i, a (cycNext i)}
  | (1, i) => {b i, b (cycNext i)}
  | (2, i) => {a i, b (cycNext i)}
  | (3, i) => {a i, b i}

/-- Two distinct strip triangles are adjacent when they share a mixed edge. -/
def stripAdjacent {m : ℕ} {V : Type u} [DecidableEq V] (a b : Fin m → V)
    (x y : Bool × Fin m) : Prop :=
  x ≠ y ∧
    ∃ i,
      (stripEdge a b (2, i) ⊆ stripTri a b x ∧
        stripEdge a b (2, i) ⊆ stripTri a b y) ∨
      (stripEdge a b (3, i) ⊆ stripTri a b x ∧
        stripEdge a b (3, i) ⊆ stripTri a b y)

/-- The next index in the cyclic order is the successor modulo the length. -/
theorem cycNext_val {m : ℕ} (i : Fin m) : (cycNext i).val = (i.val + 1) % m := by
  cases m with
  | zero => exact i.elim0
  | succ m =>
    rw [cycNext, coe_finRotate]
    split_ifs with h
    · rw [h, Fin.val_last, Nat.mod_self]
    · have hne : i.val ≠ m := fun h' => h (Fin.ext h')
      rw [Nat.mod_eq_of_lt (by omega)]

/-- On a cycle of length at least two, the next index differs from the index. -/
theorem cycNext_ne {m : ℕ} (hm : 2 ≤ m) (i : Fin m) : cycNext i ≠ i := by
  intro h
  have hv := congrArg Fin.val h
  rw [cycNext_val] at hv
  have hi := i.isLt
  by_cases hlast : i.val + 1 = m
  · rw [hlast, Nat.mod_self] at hv
    omega
  · rw [Nat.mod_eq_of_lt (by omega)] at hv
    omega

/-- A two-element subset of `{x, y, z}` is one of its three pairs. -/
theorem pair_of_card_two_subset_triple {α : Type*} [DecidableEq α]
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

private theorem cycNext_no_two_cycle {m : ℕ} (hm : 3 ≤ m) (i j : Fin m)
    (hij : cycNext i = j) (hji : cycNext j = i) : False := by
  have hm0 : m ≠ 0 := by omega
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm0
  have hn : 2 ≤ n := by omega
  have hlast_ne : (1 : Fin (n + 1)) ≠ Fin.last n := by
    intro h
    have hval := congrArg Fin.val h
    change 1 % (n + 1) = n at hval
    rw [Nat.mod_eq_of_lt (show 1 < n + 1 by omega)] at hval
    omega
  by_cases hi : i = Fin.last n
  · have hj : j = 0 := by
      simpa [cycNext, hi, finRotate_last] using hij.symm
    have hnext : cycNext (0 : Fin (n + 1)) = Fin.last n := by
      rw [← hj, ← hi]
      exact hji
    apply hlast_ne
    simpa [cycNext, finRotate_apply_zero] using hnext
  · by_cases hj : j = Fin.last n
    · have hi0 : i = 0 := by
        simpa [cycNext, hj, finRotate_last] using hji.symm
      have hnext : cycNext (0 : Fin (n + 1)) = Fin.last n := by
        rw [← hi0, ← hj]
        exact hij
      apply hlast_ne
      simpa [cycNext, finRotate_apply_zero] using hnext
    · have hvalij : j.val = i.val + 1 := by
        have hval := congrArg Fin.val hij
        change (finRotate (n + 1) i).val = j.val at hval
        rw [coe_finRotate_of_ne_last hi] at hval
        omega
      have hvalji : i.val = j.val + 1 := by
        have hval := congrArg Fin.val hji
        change (finRotate (n + 1) j).val = i.val at hval
        rw [coe_finRotate_of_ne_last hj] at hval
        omega
      omega

private theorem a_ne_b {m : ℕ} {V : Type u} [DecidableEq V]
    (a b : Fin m → V) (hab : Disjoint (Set.range a) (Set.range b))
    (i j : Fin m) : a i ≠ b j := by
  intro h
  have ha : a i ∈ Set.range a := ⟨i, rfl⟩
  have hb : a i ∈ Set.range b := ⟨j, h.symm⟩
  exact (Set.disjoint_left.mp hab) ha hb

private theorem b_ne_a {m : ℕ} {V : Type u} [DecidableEq V]
    (a b : Fin m → V) (hab : Disjoint (Set.range a) (Set.range b))
    (i j : Fin m) : b i ≠ a j :=
  (a_ne_b a b hab j i).symm

/-- Outer cyclic boundary pairs have distinct labels. -/
theorem cycPair_injective {m : ℕ} {V : Type u} [DecidableEq V]
    (a : Fin m → V) (hm : 3 ≤ m) (ha : Function.Injective a) :
    Function.Injective (fun i : Fin m =>
      ({a i, a (cycNext i)} : Finset V)) := by
  intro i j h
  have hi : a i ∈ ({a j, a (cycNext j)} : Finset V) := by
    have hmem : a i ∈ ({a i, a (cycNext i)} : Finset V) := by simp
    simpa [h] using hmem
  have hnext : a (cycNext i) ∈ ({a j, a (cycNext j)} : Finset V) := by
    have hmem : a (cycNext i) ∈ ({a i, a (cycNext i)} : Finset V) := by simp
    simpa [h] using hmem
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi hnext
  rcases hi with hij | hij
  · have hij' : i = j := ha hij
    subst j
    rcases hnext with hnext | hnext
    · exact False.elim (cycNext_ne (by omega) i (ha hnext))
    · rfl
  · have hij' : i = cycNext j := ha hij
    rcases hnext with hji | hji
    · exact False.elim (cycNext_no_two_cycle hm i j (ha hji) hij'.symm)
    · have hsame : i = j := (finRotate m).injective <| by
        simpa [cycNext] using ha hji
      exact hsame

private theorem outerPair_eq_of_outer_eq {m : ℕ} {V : Type u} [DecidableEq V]
    (a b : Fin m → V) (hab : Disjoint (Set.range a) (Set.range b))
    (i j : Fin m) (h : outer a b i = outer a b j) :
    ({a i, a (cycNext i)} : Finset V) = {a j, a (cycNext j)} := by
  ext v
  constructor
  · intro hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with hvi | hvi
    · have hmem : a i ∈ outer a b j := by
        rw [← h]
        simp [outer]
      simp [outer] at hmem
      rcases hmem with hij | hnext | hb
      · simp [hij, hvi]
      · simp [hnext, hvi]
      · exact False.elim (a_ne_b a b hab i (cycNext j) hb)
    · have hmem : a (cycNext i) ∈ outer a b j := by
        rw [← h]
        simp [outer]
      simp [outer] at hmem
      rcases hmem with hij | hnext | hb
      · simp [hij, hvi]
      · simp [hnext, hvi]
      · exact False.elim (a_ne_b a b hab (cycNext i) (cycNext j) hb)
  · intro hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with hvj | hvj
    · have hmem : a j ∈ outer a b i := by
        rw [h]
        simp [outer]
      simp [outer] at hmem
      rcases hmem with hji | hnext | hb
      · simp [hji, hvj]
      · simp [hnext, hvj]
      · exact False.elim (a_ne_b a b hab j (cycNext i) hb)
    · have hmem : a (cycNext j) ∈ outer a b i := by
        rw [h]
        simp [outer]
      simp [outer] at hmem
      rcases hmem with hji | hnext | hb
      · simp [hji, hvj]
      · simp [hnext, hvj]
      · exact False.elim (a_ne_b a b hab (cycNext j) (cycNext i) hb)

private theorem outer_ne_inner {m : ℕ} {V : Type u} [DecidableEq V]
    (a b : Fin m → V) (hm : 3 ≤ m)
    (ha : Function.Injective a) (hab : Disjoint (Set.range a) (Set.range b))
    (i j : Fin m) : outer a b i ≠ inner a b j := by
  intro h
  have hi : a i ∈ inner a b j := by
    rw [← h]
    simp [outer]
  have hnext : a (cycNext i) ∈ inner a b j := by
    rw [← h]
    simp [outer]
  simp [inner] at hi hnext
  rcases hi with hij | hbi | hbnext
  · rcases hnext with hnext | hbi | hbnext
    · exact cycNext_ne (by omega) i (ha (hnext.trans hij.symm))
    · exact (a_ne_b a b hab (cycNext i) j hbi)
    · exact (a_ne_b a b hab (cycNext i) (cycNext j) hbnext)
  · exact (a_ne_b a b hab i j hbi)
  · exact (a_ne_b a b hab i (cycNext j) hbnext)

/-- Each labelled triangle in a cyclic strip contains three vertices. -/
theorem stripTri_card {m : ℕ} {V : Type u} [DecidableEq V]
    (a b : Fin m → V) (hm : 3 ≤ m) (ha : Function.Injective a)
    (hb : Function.Injective b) (hab : Disjoint (Set.range a) (Set.range b))
    (z : Bool × Fin m) : (stripTri a b z).card = 3 := by
  rcases z with ⟨side, i⟩
  cases side
  · have haa : a i ≠ a (cycNext i) := by
      intro h
      exact cycNext_ne (by omega) i (ha h.symm)
    simp [stripTri, outer, haa, a_ne_b a b hab i (cycNext i),
      a_ne_b a b hab (cycNext i) (cycNext i)]
  · have hbb : b i ≠ b (cycNext i) := by
      intro h
      exact cycNext_ne (by omega) i (hb h.symm)
    simp [stripTri, inner, hbb, a_ne_b a b hab i i,
      a_ne_b a b hab i (cycNext i)]

/-- The `2m` triangle labels describe distinct triangles. -/
theorem stripTri_injective {m : ℕ} {V : Type u} [DecidableEq V]
    (a b : Fin m → V) (hm : 3 ≤ m) (ha : Function.Injective a)
    (hb : Function.Injective b) (hab : Disjoint (Set.range a) (Set.range b)) :
    Function.Injective (stripTri a b) := by
  have _hb := hb
  intro x y h
  rcases x with ⟨bx, i⟩
  rcases y with ⟨bySide, j⟩
  cases bx <;> cases bySide
  · change outer a b i = outer a b j at h
    have hp := outerPair_eq_of_outer_eq a b hab i j h
    have hij := cycPair_injective a hm ha hp
    exact congrArg (fun k => (false, k)) hij
  · change outer a b i = inner a b j at h
    exact False.elim (outer_ne_inner a b hm ha hab i j h)
  · change inner a b i = outer a b j at h
    exact False.elim (outer_ne_inner a b hm ha hab j i h.symm)
  · change inner a b i = inner a b j at h
    have hi : a i ∈ inner a b j := by
      rw [← h]
      simp [inner]
    simp [inner] at hi
    rcases hi with hij | hbi | hbnext
    · exact congrArg (fun k => (true, k)) (ha hij)
    · exact False.elim (a_ne_b a b hab i j hbi)
    · exact False.elim (a_ne_b a b hab i (cycNext j) hbnext)

private theorem aPair_index_of_subset_outer {m : ℕ} {V : Type u}
    [DecidableEq V] (a b : Fin m → V) (hm : 3 ≤ m)
    (ha : Function.Injective a)
    (hab : Disjoint (Set.range a) (Set.range b)) (i j : Fin m)
    (hsub : ({a i, a (cycNext i)} : Finset V) ⊆ outer a b j) : i = j := by
  have hp : ({a i, a (cycNext i)} : Finset V) ⊆
      {a j, a (cycNext j)} := by
    intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with hvi | hvi
    · have hmem : a i ∈ outer a b j := hsub (by simp)
      simp [outer] at hmem
      rcases hmem with h1 | h2 | h3
      · simp [h1, hvi]
      · simp [h2, hvi]
      · exact False.elim (a_ne_b a b hab i (cycNext j) h3)
    · have hmem : a (cycNext i) ∈ outer a b j := hsub (by simp)
      simp [outer] at hmem
      rcases hmem with h1 | h2 | h3
      · simp [h1, hvi]
      · simp [h2, hvi]
      · exact False.elim (a_ne_b a b hab (cycNext i) (cycNext j) h3)
  have hAi : a i ≠ a (cycNext i) := by
    intro h
    exact cycNext_ne (by omega) i (ha h.symm)
  have hAj : a j ≠ a (cycNext j) := by
    intro h
    exact cycNext_ne (by omega) j (ha h.symm)
  have hcardi : ({a i, a (cycNext i)} : Finset V).card = 2 :=
    Finset.card_pair hAi
  have hcardj : ({a j, a (cycNext j)} : Finset V).card = 2 :=
    Finset.card_pair hAj
  have hle : ({a j, a (cycNext j)} : Finset V).card ≤
      ({a i, a (cycNext i)} : Finset V).card := by
    rw [hcardj, hcardi]
  exact cycPair_injective a hm ha (Finset.eq_of_subset_of_card_le hp hle)

private theorem bPair_index_of_subset_inner {m : ℕ} {V : Type u}
    [DecidableEq V] (a b : Fin m → V) (hm : 3 ≤ m)
    (hb : Function.Injective b)
    (hab : Disjoint (Set.range a) (Set.range b)) (i j : Fin m)
    (hsub : ({b i, b (cycNext i)} : Finset V) ⊆ inner a b j) : i = j := by
  have hp : ({b i, b (cycNext i)} : Finset V) ⊆
      {b j, b (cycNext j)} := by
    intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with hvi | hvi
    · have hmem : b i ∈ inner a b j := hsub (by simp)
      simp [inner] at hmem
      rcases hmem with h1 | h2 | h3
      · exact False.elim (b_ne_a a b hab i j h1)
      · simp [h2, hvi]
      · simp [h3, hvi]
    · have hmem : b (cycNext i) ∈ inner a b j := hsub (by simp)
      simp [inner] at hmem
      rcases hmem with h1 | h2 | h3
      · exact False.elim (b_ne_a a b hab (cycNext i) j h1)
      · simp [h2, hvi]
      · simp [h3, hvi]
  have hBi : b i ≠ b (cycNext i) := by
    intro h
    exact cycNext_ne (by omega) i (hb h.symm)
  have hBj : b j ≠ b (cycNext j) := by
    intro h
    exact cycNext_ne (by omega) j (hb h.symm)
  have hcardi : ({b i, b (cycNext i)} : Finset V).card = 2 :=
    Finset.card_pair hBi
  have hcardj : ({b j, b (cycNext j)} : Finset V).card = 2 :=
    Finset.card_pair hBj
  have hle : ({b j, b (cycNext j)} : Finset V).card ≤
      ({b i, b (cycNext i)} : Finset V).card := by
    rw [hcardj, hcardi]
  exact (cycPair_injective b hm hb) (Finset.eq_of_subset_of_card_le hp hle)

private theorem aPair_not_subset_inner {m : ℕ} {V : Type u}
    [DecidableEq V] (a b : Fin m → V) (hm : 3 ≤ m)
    (ha : Function.Injective a)
    (hab : Disjoint (Set.range a) (Set.range b)) (i j : Fin m)
    (hsub : ({a i, a (cycNext i)} : Finset V) ⊆ inner a b j) : False := by
  have hi : a i ∈ inner a b j := hsub (by simp)
  have hnext : a (cycNext i) ∈ inner a b j := hsub (by simp)
  simp [inner] at hi hnext
  rcases hi with hij | hbi | hbnext
  · rcases hnext with hnext | hbi | hbnext
    · exact cycNext_ne (by omega) i (ha (hnext.trans hij.symm))
    · exact a_ne_b a b hab (cycNext i) j hbi
    · exact a_ne_b a b hab (cycNext i) (cycNext j) hbnext
  · exact a_ne_b a b hab i j hbi
  · exact a_ne_b a b hab i (cycNext j) hbnext

private theorem bPair_not_subset_outer {m : ℕ} {V : Type u}
    [DecidableEq V] (a b : Fin m → V) (hm : 3 ≤ m)
    (hb : Function.Injective b)
    (hab : Disjoint (Set.range a) (Set.range b)) (i j : Fin m)
    (hsub : ({b i, b (cycNext i)} : Finset V) ⊆ outer a b j) : False := by
  have hi : b i ∈ outer a b j := hsub (by simp)
  have hnext : b (cycNext i) ∈ outer a b j := hsub (by simp)
  simp [outer] at hi hnext
  rcases hi with hai | hainext | hbij
  · exact b_ne_a a b hab i j hai
  · exact b_ne_a a b hab i (cycNext j) hainext
  · rcases hnext with hainext | hainext' | hnext
    · exact b_ne_a a b hab (cycNext i) j hainext
    · exact b_ne_a a b hab (cycNext i) (cycNext j) hainext'
    · exact cycNext_ne (by omega) i (hb (hnext.trans hbij.symm))

private theorem a_mem_inner_index {m : ℕ} {V : Type u}
    [DecidableEq V] (a b : Fin m → V)
    (ha : Function.Injective a)
    (hab : Disjoint (Set.range a) (Set.range b)) (i j : Fin m)
    (hmem : a i ∈ inner a b j) : i = j := by
  simp [inner] at hmem
  rcases hmem with hij | hbi | hbnext
  · exact ha hij
  · exact False.elim (a_ne_b a b hab i j hbi)
  · exact False.elim (a_ne_b a b hab i (cycNext j) hbnext)

/-- Each outer boundary edge is contained in its one outer triangle. -/
theorem outerEdge_incident_iff {m : ℕ} {V : Type u} [DecidableEq V]
    (a b : Fin m → V) (hm : 3 ≤ m) (ha : Function.Injective a)
    (hb : Function.Injective b) (hab : Disjoint (Set.range a) (Set.range b))
    (i : Fin m) (z : Bool × Fin m) :
    stripEdge a b (0, i) ⊆ stripTri a b z ↔ z = (false, i) := by
  have _hb := hb
  constructor
  · intro h
    rcases z with ⟨side, j⟩
    cases side
    · have hij := aPair_index_of_subset_outer a b hm ha hab i j (by
        simpa [stripEdge, stripTri] using h)
      subst j
      rfl
    · exact False.elim <| aPair_not_subset_inner a b hm ha hab i j (by
        simpa [stripEdge, stripTri] using h)
  · intro hz
    subst z
    simp [stripEdge, stripTri, outer]

/-- Each inner boundary edge is contained in its one inner triangle. -/
theorem innerEdge_incident_iff {m : ℕ} {V : Type u} [DecidableEq V]
    (a b : Fin m → V) (hm : 3 ≤ m) (ha : Function.Injective a)
    (hb : Function.Injective b) (hab : Disjoint (Set.range a) (Set.range b))
    (i : Fin m) (z : Bool × Fin m) :
    stripEdge a b (1, i) ⊆ stripTri a b z ↔ z = (true, i) := by
  have _ha := ha
  constructor
  · intro h
    rcases z with ⟨side, j⟩
    cases side
    · exact False.elim <| bPair_not_subset_outer a b hm hb hab i j (by
        simpa [stripEdge, stripTri] using h)
    · have hij := bPair_index_of_subset_inner a b hm hb hab i j (by
        simpa [stripEdge, stripTri] using h)
      subst j
      rfl
  · intro hz
    subst z
    simp [stripEdge, stripTri, inner]

/-- Each diagonal is incident to its outer and inner triangles. -/
theorem diagonal_incident_iff {m : ℕ} {V : Type u} [DecidableEq V]
    (a b : Fin m → V) (hm : 3 ≤ m) (ha : Function.Injective a)
    (hb : Function.Injective b) (hab : Disjoint (Set.range a) (Set.range b))
    (i : Fin m) (z : Bool × Fin m) :
    stripEdge a b (2, i) ⊆ stripTri a b z ↔
      z = (false, i) ∨ z = (true, i) := by
  have _hm := hm
  constructor
  · intro h
    rcases z with ⟨side, j⟩
    cases side
    · have hmem : b (cycNext i) ∈ outer a b j := h (by simp [stripEdge])
      simp [outer] at hmem
      rcases hmem with ha0 | ha1 | hbb
      · exact False.elim (b_ne_a a b hab (cycNext i) j ha0)
      · exact False.elim (b_ne_a a b hab (cycNext i) (cycNext j) ha1)
      · have hji : cycNext i = cycNext j := hb hbb
        have hij : i = j := (finRotate m).injective <| by
          simpa [cycNext] using hji
        exact Or.inl (congrArg (fun k => (false, k)) hij.symm)
    · have hmem : a i ∈ inner a b j := h (by simp [stripEdge])
      exact Or.inr (congrArg (fun k => (true, k)) <|
        (a_mem_inner_index a b ha hab i j hmem).symm)
  · intro hz
    rcases hz with rfl | rfl <;> simp [stripEdge, stripTri, outer, inner]

/-- Each radial edge is incident to its inner triangle and previous outer triangle. -/
theorem radial_incident_iff {m : ℕ} {V : Type u} [DecidableEq V]
    (a b : Fin m → V) (hm : 3 ≤ m) (ha : Function.Injective a)
    (hb : Function.Injective b) (hab : Disjoint (Set.range a) (Set.range b))
    (i : Fin m) (z : Bool × Fin m) :
    stripEdge a b (3, i) ⊆ stripTri a b z ↔
      z = (true, i) ∨ z = (false, (finRotate m).symm i) := by
  have _hm := hm
  constructor
  · intro h
    rcases z with ⟨side, j⟩
    cases side
    · have hmem : b i ∈ outer a b j := h (by simp [stripEdge])
      simp [outer] at hmem
      rcases hmem with ha0 | ha1 | hbij
      · exact False.elim (b_ne_a a b hab i j ha0)
      · exact False.elim (b_ne_a a b hab i (cycNext j) ha1)
      · have hji : cycNext j = i := hb hbij.symm
        have hpred : (finRotate m).symm i = j :=
          (finRotate m).symm_apply_eq.mpr <| by simpa [cycNext] using hji.symm
        exact Or.inr (congrArg (fun k => (false, k)) hpred.symm)
    · have hmem : a i ∈ inner a b j := h (by simp [stripEdge])
      exact Or.inl (congrArg (fun k => (true, k)) <|
        (a_mem_inner_index a b ha hab i j hmem).symm)
  · intro hz
    rcases hz with rfl | rfl
    · simp [stripEdge, stripTri, inner]
    · change ({a i, b i} : Finset V) ⊆
        ({a ((finRotate m).symm i), a (cycNext ((finRotate m).symm i)),
          b (cycNext ((finRotate m).symm i))} : Finset V)
      have hnext : cycNext ((finRotate m).symm i) = i :=
        (finRotate m).apply_symm_apply i
      rw [hnext]
      simp

private theorem mixedPair_indices {m : ℕ} {V : Type u} [DecidableEq V]
    (a b : Fin m → V) (ha : Function.Injective a) (hb : Function.Injective b)
    (hab : Disjoint (Set.range a) (Set.range b)) (i j k l : Fin m)
    (h : ({a i, b j} : Finset V) = {a k, b l}) : i = k ∧ j = l := by
  have hai : a i ∈ ({a k, b l} : Finset V) := by
    rw [← h]
    simp
  have hbj : b j ∈ ({a k, b l} : Finset V) := by
    rw [← h]
    simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hai hbj
  have hik : i = k := by
    rcases hai with hik | hil
    · exact ha hik
    · exact False.elim (a_ne_b a b hab i l hil)
  have hjl : j = l := by
    rcases hbj with hjk | hjl
    · exact False.elim (b_ne_a a b hab j k hjk)
    · exact hb hjl
  exact ⟨hik, hjl⟩

private theorem aPair_ne_bPair {m : ℕ} {V : Type u} [DecidableEq V]
    (a b : Fin m → V) (hab : Disjoint (Set.range a) (Set.range b))
    (i j k l : Fin m)
    (h : ({a i, a j} : Finset V) = {b k, b l}) : False := by
  have hai : a i ∈ ({b k, b l} : Finset V) := by
    rw [← h]
    simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hai
  rcases hai with hik | hil
  · exact a_ne_b a b hab i k hik
  · exact a_ne_b a b hab i l hil

private theorem aPair_ne_mixedPair {m : ℕ} {V : Type u} [DecidableEq V]
    (a b : Fin m → V) (hab : Disjoint (Set.range a) (Set.range b))
    (i j k l : Fin m)
    (h : ({a i, a j} : Finset V) = {a k, b l}) : False := by
  have hbl : b l ∈ ({a i, a j} : Finset V) := by
    rw [h]
    simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hbl
  rcases hbl with hli | hlj
  · exact b_ne_a a b hab l i hli
  · exact b_ne_a a b hab l j hlj

private theorem bPair_ne_mixedPair {m : ℕ} {V : Type u} [DecidableEq V]
    (a b : Fin m → V) (hab : Disjoint (Set.range a) (Set.range b))
    (i j k l : Fin m)
    (h : ({b i, b j} : Finset V) = {a k, b l}) : False := by
  have hak : a k ∈ ({b i, b j} : Finset V) := by
    rw [h]
    simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hak
  rcases hak with hki | hkj
  · exact a_ne_b a b hab k i hki
  · exact a_ne_b a b hab k j hkj

/-- The four edge rows have distinct two-vertex labels. -/
theorem stripEdge_injective {m : ℕ} {V : Type u} [DecidableEq V]
    (a b : Fin m → V) (hm : 3 ≤ m) (ha : Function.Injective a)
    (hb : Function.Injective b) (hab : Disjoint (Set.range a) (Set.range b)) :
    Function.Injective (stripEdge a b) := by
  intro q q' h
  rcases q with ⟨r, i⟩
  rcases q' with ⟨s, j⟩
  fin_cases r <;> fin_cases s
  · apply Prod.ext
    · rfl
    · exact cycPair_injective a hm ha (by simpa only [stripEdge] using h)
  · exact False.elim <| aPair_ne_bPair a b hab i (cycNext i) j (cycNext j)
      (by simpa only [stripEdge] using h)
  · exact False.elim <| aPair_ne_mixedPair a b hab i (cycNext i) j (cycNext j)
      (by simpa only [stripEdge] using h)
  · exact False.elim <| aPair_ne_mixedPair a b hab i (cycNext i) j j
      (by simpa only [stripEdge] using h)
  · exact False.elim <| aPair_ne_bPair a b hab j (cycNext j) i (cycNext i)
      (by simpa only [stripEdge] using h.symm)
  · apply Prod.ext
    · rfl
    · exact cycPair_injective b hm hb (by simpa only [stripEdge] using h)
  · exact False.elim <| bPair_ne_mixedPair a b hab i (cycNext i) j (cycNext j)
      (by simpa only [stripEdge] using h)
  · exact False.elim <| bPair_ne_mixedPair a b hab i (cycNext i) j j
      (by simpa only [stripEdge] using h)
  · exact False.elim <| aPair_ne_mixedPair a b hab j (cycNext j) i (cycNext i)
      (by simpa only [stripEdge] using h.symm)
  · exact False.elim <| bPair_ne_mixedPair a b hab j (cycNext j) i (cycNext i)
      (by simpa only [stripEdge] using h.symm)
  · have hidx := mixedPair_indices a b ha hb hab i (cycNext i) j (cycNext j)
      (by simpa only [stripEdge] using h)
    apply Prod.ext
    · rfl
    · exact hidx.1
  · have hidx := mixedPair_indices a b ha hb hab i (cycNext i) j j
      (by simpa only [stripEdge] using h)
    exact False.elim (cycNext_ne (by omega) i (hidx.2.trans hidx.1.symm))
  · exact False.elim <| aPair_ne_mixedPair a b hab j (cycNext j) i i
      (by simpa only [stripEdge] using h.symm)
  · exact False.elim <| bPair_ne_mixedPair a b hab j (cycNext j) i i
      (by simpa only [stripEdge] using h.symm)
  · have hidx := mixedPair_indices a b ha hb hab i i j (cycNext j)
      (by simpa only [stripEdge] using h)
    exact False.elim (cycNext_ne (by omega) j (hidx.2.symm.trans hidx.1))
  · have hidx := mixedPair_indices a b ha hb hab i i j j
      (by simpa only [stripEdge] using h)
    apply Prod.ext
    · rfl
    · exact hidx.1

/-- Every two-vertex face of a strip triangle is one of the four labelled edge rows. -/
theorem stripEdge_exhaustive {m : ℕ} {V : Type u} [DecidableEq V]
    (a b : Fin m → V) (hm : 3 ≤ m) (ha : Function.Injective a)
    (hb : Function.Injective b) (hab : Disjoint (Set.range a) (Set.range b))
    (e : Finset V) :
    (e.card = 2 ∧ ∃ z, e ⊆ stripTri a b z) ↔
      ∃ q, e = stripEdge a b q := by
  constructor
  · rintro ⟨hcard, z, hsub⟩
    rcases z with ⟨side, i⟩
    cases side
    · have hparts := pair_of_card_two_subset_triple hcard (by
        simpa [stripTri, outer] using hsub)
      rcases hparts with houter | hdiagonal | hradial
      · exact ⟨(0, i), by simpa [stripEdge] using houter⟩
      · exact ⟨(2, i), by simpa [stripEdge] using hdiagonal⟩
      · exact ⟨(3, cycNext i), by simpa [stripEdge] using hradial⟩
    · have hparts := pair_of_card_two_subset_triple hcard (by
        simpa [stripTri, inner] using hsub)
      rcases hparts with hradial | hdiagonal | hinner
      · exact ⟨(3, i), by simpa [stripEdge] using hradial⟩
      · exact ⟨(2, i), by simpa [stripEdge] using hdiagonal⟩
      · exact ⟨(1, i), by simpa [stripEdge] using hinner⟩
  · rintro ⟨q, he⟩
    rcases q with ⟨r, i⟩
    have hcard : (stripEdge a b (r, i)).card = 2 := by
      fin_cases r
      · have hne : a i ≠ a (cycNext i) := by
          intro h
          exact cycNext_ne (by omega) i (ha h.symm)
        simp [stripEdge, hne]
      · have hne : b i ≠ b (cycNext i) := by
          intro h
          exact cycNext_ne (by omega) i (hb h.symm)
        simp [stripEdge, hne]
      · simp [stripEdge, a_ne_b a b hab i (cycNext i)]
      · simp [stripEdge, a_ne_b a b hab i i]
    have hinc : ∃ z, stripEdge a b (r, i) ⊆ stripTri a b z := by
      fin_cases r
      · exact ⟨(false, i),
          (outerEdge_incident_iff a b hm ha hb hab i (false, i)).2 rfl⟩
      · exact ⟨(true, i),
          (innerEdge_incident_iff a b hm ha hb hab i (true, i)).2 rfl⟩
      · exact ⟨(false, i),
          (diagonal_incident_iff a b hm ha hb hab i (false, i)).2 (Or.inl rfl)⟩
      · exact ⟨(true, i),
          (radial_incident_iff a b hm ha hb hab i (true, i)).2 (Or.inl rfl)⟩
    rw [he]
    exact ⟨hcard, hinc⟩

private theorem diagonal_adjacent {m : ℕ} {V : Type u} [DecidableEq V]
    (a b : Fin m → V) (hm : 3 ≤ m) (ha : Function.Injective a)
    (hb : Function.Injective b) (hab : Disjoint (Set.range a) (Set.range b))
    (i : Fin m) : stripAdjacent a b (false, i) (true, i) := by
  refine ⟨by simp, i, Or.inl ?_⟩
  exact ⟨(diagonal_incident_iff a b hm ha hb hab i (false, i)).2 (Or.inl rfl),
    (diagonal_incident_iff a b hm ha hb hab i (true, i)).2 (Or.inr rfl)⟩

private theorem outerPrev_adjacent_inner {m : ℕ} {V : Type u} [DecidableEq V]
    (a b : Fin m → V) (hm : 3 ≤ m) (ha : Function.Injective a)
    (hb : Function.Injective b) (hab : Disjoint (Set.range a) (Set.range b))
    (i : Fin m) : stripAdjacent a b (false, (finRotate m).symm i) (true, i) := by
  refine ⟨by simp, i, Or.inr ?_⟩
  exact ⟨(radial_incident_iff a b hm ha hb hab i
      (false, (finRotate m).symm i)).2 (Or.inr rfl),
    (radial_incident_iff a b hm ha hb hab i (true, i)).2 (Or.inl rfl)⟩

private theorem stripAdjacent_symm {m : ℕ} {V : Type u} [DecidableEq V]
    (a b : Fin m → V) {x y : Bool × Fin m}
    (h : stripAdjacent a b x y) : stripAdjacent a b y x := by
  rcases h with ⟨hne, ⟨i, hinc⟩⟩
  refine ⟨hne.symm, i, ?_⟩
  rcases hinc with hdiag | hrad
  · exact Or.inl ⟨hdiag.2, hdiag.1⟩
  · exact Or.inr ⟨hrad.2, hrad.1⟩

/-- The dual cyclic rings make the full triangulated strip connected by mixed edges. -/
theorem strip_connected {m : ℕ} {V : Type u} [DecidableEq V]
    (a b : Fin m → V) (hm : 3 ≤ m) (ha : Function.Injective a)
    (hb : Function.Injective b) (hab : Disjoint (Set.range a) (Set.range b))
    (x y : Bool × Fin m) :
    Relation.ReflTransGen (stripAdjacent a b) x y := by
  have hm0 : m ≠ 0 := by omega
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm0
  let R := stripAdjacent a b
  have houter : ∀ i : Fin (n + 1), Relation.ReflTransGen R (false, 0) (false, i) := by
    intro i
    induction i using Fin.induction with
    | zero => exact Relation.ReflTransGen.refl
    | succ i ih =>
      have hprev : (finRotate (n + 1)).symm i.succ = i.castSucc := by
        apply (finRotate (n + 1)).injective
        simp
      have hrad : R (false, i.castSucc) (true, i.succ) := by
        simpa [R, hprev] using
          (outerPrev_adjacent_inner a b hm ha hb hab (i.succ))
      have hdiag : R (true, i.succ) (false, i.succ) :=
        stripAdjacent_symm a b (diagonal_adjacent a b hm ha hb hab i.succ)
      exact ih.trans ((Relation.ReflTransGen.single hrad).trans
        (Relation.ReflTransGen.single hdiag))
  have hbase : ∀ z : Bool × Fin (n + 1),
      Relation.ReflTransGen R (false, 0) z := by
    intro z
    rcases z with ⟨side, i⟩
    cases side
    · exact houter i
    · exact (houter i).trans (Relation.ReflTransGen.single
        (diagonal_adjacent a b hm ha hb hab i))
  let hsymm : Std.Symm R := ⟨fun p q h => stripAdjacent_symm a b h⟩
  let hclosure : Std.Symm (Relation.ReflTransGen R) :=
    @Relation.ReflTransGen.stdSymm _ R hsymm
  exact (@Std.Symm.symm _ (Relation.ReflTransGen R) hclosure (false, 0) x (hbase x)).trans
    (hbase y)

end
end TDA.Simplicial.Patch
