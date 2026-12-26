import TDA.Simplicial.Localization.Basic
import TDA.Simplicial.Boundary
import TDA.Simplicial.Patch.Strip
import Mathlib.Combinatorics.Colex

set_option autoImplicit false

/-!
# Tagged vertices of the unit-edge subdivision

A `Plan n` bundles a finite complex `base` on `Fin n` whose stored faces have at most three
vertices, a positive weight on each edge and a positive collar depth. The subdivision keeps the
`n` old labels, adds `weight e - 1` private vertices on the path of each edge `e`, and gives each
triangle `t` with perimeter `m = perimeter L t` the private vertices of `depth` rings of length
`m` and one centre.

The vertices are first described by the tagged disjoint sum `Tag L`. The sides of a triangle
with increasing vertices `v₀ < v₁ < v₂` are `side L t 0 = {v₀, v₁}`, `side L t 1 = {v₁, v₂}`
and `side L t 2 = {v₀, v₂}`; the perimeter traverses them as `v₀ → v₁ → v₂ → v₀`, so the
third side is traversed backwards. `pathTag L e i` is the `i`-th vertex of the path of `e`
from its smaller endpoint, `perimTag L t p` the `p`-th vertex of the perimeter and
`ringTag L t k i` the `i`-th vertex of ring `k`, ring `0` being the perimeter.

`Tag.index` numbers the tags: old labels first, then the path interiors edge by edge, then the
collar blocks triangle by triangle, each block in the colex order of the stored faces;
`numEquiv L` is the resulting bijection with `Fin (vertices L)`.
-/

open TDA.Simplicial TDA.Simplicial.Patch

namespace TDA.Simplicial.Localization

/-- The data of a unit-edge subdivision with an independent collar for each triangle. -/
structure Plan (n : ℕ) where
  /-- The complex that is subdivided. -/
  base : FiniteComplex n
  /-- Every stored face has at most three vertices. -/
  dim : ∀ s ∈ base.faces, s.card ≤ 3
  /-- The number of unit segments replacing each edge. -/
  weight : EdgeOf base → ℕ
  /-- Every edge is replaced by at least one segment. -/
  positive : ∀ e, 0 < weight e
  /-- The number of private rings in each collar. -/
  depth : ℕ
  /-- Every collar has at least one private ring. -/
  depth_pos : 0 < depth

section Block

variable {ι κ : Type*} [DecidableEq ι] [LinearOrder κ]

private theorem block_add_le (S : Finset ι) (key : ι → κ) (f : ι → ℕ) {i i' : ι}
    (hi : i ∈ S) (hlt : key i < key i') :
    (∑ x ∈ S with key x < key i, f x) + f i ≤ ∑ x ∈ S with key x < key i', f x := by
  have hsub : insert i (S.filter fun x => key x < key i) ⊆
      S.filter fun x => key x < key i' := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact Finset.mem_filter.mpr ⟨hi, hlt⟩
    · obtain ⟨hxS, hxlt⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨hxS, hxlt.trans hlt⟩
  have hnot : i ∉ S.filter fun x => key x < key i := by simp
  have hle := Finset.sum_le_sum_of_subset (f := f) hsub
  rw [Finset.sum_insert hnot] at hle
  omega

private theorem block_lt (S : Finset ι) (key : ι → κ) (f : ι → ℕ) {i : ι} {j : ℕ}
    (hi : i ∈ S) (hj : j < f i) :
    (∑ x ∈ S with key x < key i, f x) + j < ∑ x ∈ S, f x := by
  have hsub : insert i (S.filter fun x => key x < key i) ⊆ S := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hi
    · exact (Finset.mem_filter.mp hx).1
  have hnot : i ∉ S.filter fun x => key x < key i := by simp
  have hle := Finset.sum_le_sum_of_subset (f := f) hsub
  rw [Finset.sum_insert hnot] at hle
  omega

private theorem block_inj (S : Finset ι) (key : ι → κ) (f : ι → ℕ)
    (hkey : ∀ x ∈ S, ∀ y ∈ S, key x = key y → x = y) {i i' : ι} {j j' : ℕ}
    (hi : i ∈ S) (hi' : i' ∈ S) (hj : j < f i) (hj' : j' < f i')
    (h : (∑ x ∈ S with key x < key i, f x) + j =
      (∑ x ∈ S with key x < key i', f x) + j') :
    i = i' ∧ j = j' := by
  rcases lt_trichotomy (key i) (key i') with hlt | heq | hlt
  · have := block_add_le S key f hi hlt
    omega
  · obtain rfl := hkey i hi i' hi' heq
    exact ⟨rfl, by omega⟩
  · have := block_add_le S key f hi' hlt
    omega

end Block

private theorem mul_add_inj {m k k' i i' : ℕ} (hi : i < m) (hi' : i' < m)
    (h : k * m + i = k' * m + i') : k = k' ∧ i = i' := by
  rcases lt_trichotomy k k' with hk | rfl | hk
  · have hle : (k + 1) * m ≤ k' * m := Nat.mul_le_mul_right m hk
    rw [Nat.succ_mul] at hle
    generalize k * m = a at *
    generalize k' * m = b at *
    omega
  · exact ⟨rfl, by omega⟩
  · have hle : (k' + 1) * m ≤ k * m := Nat.mul_le_mul_right m hk
    rw [Nat.succ_mul] at hle
    generalize k * m = a at *
    generalize k' * m = b at *
    omega

private theorem mul_add_lt {m k D i : ℕ} (hk : k < D) (hi : i < m) :
    k * m + i < D * m := by
  have hle : (k + 1) * m ≤ D * m := Nat.mul_le_mul_right m hk
  rw [Nat.succ_mul] at hle
  generalize k * m = a at *
  omega

end TDA.Simplicial.Localization

namespace TDA.Simplicial.Patch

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

end TDA.Simplicial.Patch

namespace TDA.Simplicial.Localization

variable {n : ℕ}

section Sides

variable {C : FiniteComplex n}

/-- The increasing enumeration of the three vertices of a triangle. -/
def triVertex (t : Face C.toPre 2) : Fin 3 ↪o Fin n := t.1.orderEmbOfFin t.2.2

/-- The smaller endpoint of an edge. -/
def edgeLo (e : EdgeOf C) : Fin n := e.1.orderEmbOfFin e.2.2 0

/-- The larger endpoint of an edge. -/
def edgeHi (e : EdgeOf C) : Fin n := e.1.orderEmbOfFin e.2.2 1

theorem triVertex_mem (t : Face C.toPre 2) (i : Fin 3) : triVertex t i ∈ t.1 :=
  Finset.orderEmbOfFin_mem _ _ _

theorem triVertex_injective (t : Face C.toPre 2) : Function.Injective (triVertex t) :=
  (triVertex t).injective

/-- A triangle consists of its three enumerated vertices. -/
theorem triangle_eq (t : Face C.toPre 2) :
    t.1 = {triVertex t 0, triVertex t 1, triVertex t 2} := by
  have h01 : triVertex t 0 ≠ triVertex t 1 := (triVertex_injective t).ne (by decide)
  have h02 : triVertex t 0 ≠ triVertex t 2 := (triVertex_injective t).ne (by decide)
  have h12 : triVertex t 1 ≠ triVertex t 2 := (triVertex_injective t).ne (by decide)
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> exact triVertex_mem t _
  · rw [t.2.2, Finset.card_eq_three.mpr ⟨_, _, _, h01, h02, h12, rfl⟩]

/-- The enumerated vertices of a triangle `{a, b, c}` with `a < b < c`. -/
theorem triangle_vertices (t : Face C.toPre 2) {a b c : Fin n} (hab : a < b) (hbc : b < c)
    (ht : t.1 = {a, b, c}) :
    triVertex t 0 = a ∧ triVertex t 1 = b ∧ triVertex t 2 = c := by
  have hmono : StrictMono ![a, b, c] := by
    rw [Fin.strictMono_iff_lt_succ]
    intro i
    fin_cases i
    · exact hab
    · exact hbc
  have h : triVertex t = OrderEmbedding.ofStrictMono ![a, b, c] hmono :=
    (Finset.orderEmbOfFin_unique' t.2.2 fun i => by
      rw [ht]
      fin_cases i <;> simp).symm
  rw [h]
  exact ⟨rfl, rfl, rfl⟩

theorem edgeLo_mem (e : EdgeOf C) : edgeLo e ∈ e.1 := Finset.orderEmbOfFin_mem _ _ _

theorem edgeHi_mem (e : EdgeOf C) : edgeHi e ∈ e.1 := Finset.orderEmbOfFin_mem _ _ _

theorem edgeLo_lt_edgeHi (e : EdgeOf C) : edgeLo e < edgeHi e :=
  (e.1.orderEmbOfFin e.2.2).strictMono (by decide)

/-- An edge consists of its two endpoints. -/
theorem edge_eq (e : EdgeOf C) : e.1 = {edgeLo e, edgeHi e} := by
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact edgeLo_mem e
    · exact edgeHi_mem e
  · rw [e.2.2, Finset.card_pair (edgeLo_lt_edgeHi e).ne]

/-- The endpoints of an edge `{a, b}` with `a < b`. -/
theorem edge_ends (e : EdgeOf C) {a b : Fin n} (hab : a < b) (he : e.1 = {a, b}) :
    edgeLo e = a ∧ edgeHi e = b := by
  have hlo := edgeLo_mem e
  have hhi := edgeHi_mem e
  have hlt := edgeLo_lt_edgeHi e
  rw [he, Finset.mem_insert, Finset.mem_singleton] at hlo hhi
  rcases hlo with hlo | hlo <;> rcases hhi with hhi | hhi <;> rw [hlo, hhi] at hlt
  · exact absurd hlt (lt_irrefl _)
  · exact ⟨hlo, hhi⟩
  · exact absurd (hlt.trans hab) (lt_irrefl _)
  · exact absurd hlt (lt_irrefl _)

end Sides

/-- The vertex position deleted to obtain each side of a triangle. -/
def sideDeleted : Fin 3 → Fin 3
  | 0 => 2
  | 1 => 0
  | 2 => 1

/-- The three sides of an old triangle, in perimeter order: `{v₀, v₁}`, `{v₁, v₂}` and
`{v₀, v₂}` for the increasing vertices `v₀ < v₁ < v₂`. -/
def side (L : Plan n) (t : Face L.base.toPre 2) (s : Fin 3) : EdgeOf L.base :=
  deletedFace L.base.toPre 1 t (sideDeleted s)

section SideValues

variable (L : Plan n) (t : Face L.base.toPre 2)

private theorem side_val (s : Fin 3) :
    (side L t s).1 = t.1.erase (triVertex t (sideDeleted s)) := rfl

private theorem erase_triple {α : Type*} [DecidableEq α] {a b c : α} (hab : a ≠ b)
    (hac : a ≠ c) (hbc : b ≠ c) :
    ({a, b, c} : Finset α).erase c = {a, b} ∧ ({a, b, c} : Finset α).erase a = {b, c} ∧
      ({a, b, c} : Finset α).erase b = {a, c} := by
  refine ⟨?_, ?_, ?_⟩ <;> ext x <;>
    simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] <;>
    constructor
  · rintro ⟨hx, h | h | h⟩
    · exact Or.inl h
    · exact Or.inr h
    · exact absurd h hx
  · rintro (rfl | rfl)
    · exact ⟨hac, Or.inl rfl⟩
    · exact ⟨hbc, Or.inr (Or.inl rfl)⟩
  · rintro ⟨hx, h | h | h⟩
    · exact absurd h hx
    · exact Or.inl h
    · exact Or.inr h
  · rintro (rfl | rfl)
    · exact ⟨fun h => hab h.symm, Or.inr (Or.inl rfl)⟩
    · exact ⟨fun h => hac h.symm, Or.inr (Or.inr rfl)⟩
  · rintro ⟨hx, h | h | h⟩
    · exact Or.inl h
    · exact absurd h hx
    · exact Or.inr h
  · rintro (rfl | rfl)
    · exact ⟨hab, Or.inl rfl⟩
    · exact ⟨fun h => hbc h.symm, Or.inr (Or.inr rfl)⟩

private theorem tv_ne :
    triVertex t 0 ≠ triVertex t 1 ∧ triVertex t 0 ≠ triVertex t 2 ∧
      triVertex t 1 ≠ triVertex t 2 :=
  ⟨(triVertex_injective t).ne (by decide), (triVertex_injective t).ne (by decide),
    (triVertex_injective t).ne (by decide)⟩

theorem side_zero_val : (side L t 0).1 = {triVertex t 0, triVertex t 1} := by
  obtain ⟨h01, h02, h12⟩ := tv_ne L t
  rw [side_val, triangle_eq t]
  exact (erase_triple h01 h02 h12).1

theorem side_one_val : (side L t 1).1 = {triVertex t 1, triVertex t 2} := by
  obtain ⟨h01, h02, h12⟩ := tv_ne L t
  rw [side_val, triangle_eq t]
  exact (erase_triple h01 h02 h12).2.1

theorem side_two_val : (side L t 2).1 = {triVertex t 0, triVertex t 2} := by
  obtain ⟨h01, h02, h12⟩ := tv_ne L t
  rw [side_val, triangle_eq t]
  exact (erase_triple h01 h02 h12).2.2

theorem side_subset (s : Fin 3) : (side L t s).1 ⊆ t.1 := by
  rw [side_val]
  exact Finset.erase_subset _ _

private theorem tv_lt01 : triVertex t 0 < triVertex t 1 := (triVertex t).strictMono (by decide)

private theorem tv_lt12 : triVertex t 1 < triVertex t 2 := (triVertex t).strictMono (by decide)

private theorem tv_lt02 : triVertex t 0 < triVertex t 2 := (triVertex t).strictMono (by decide)

theorem side_zero_ends :
    edgeLo (side L t 0) = triVertex t 0 ∧ edgeHi (side L t 0) = triVertex t 1 :=
  edge_ends _ (tv_lt01 L t) (side_zero_val L t)

theorem side_one_ends :
    edgeLo (side L t 1) = triVertex t 1 ∧ edgeHi (side L t 1) = triVertex t 2 :=
  edge_ends _ (tv_lt12 L t) (side_one_val L t)

theorem side_two_ends :
    edgeLo (side L t 2) = triVertex t 0 ∧ edgeHi (side L t 2) = triVertex t 2 :=
  edge_ends _ (tv_lt02 L t) (side_two_val L t)

/-- The three sides of a triangle are distinct edges. -/
theorem side_injective : Function.Injective (side L t) := by
  obtain ⟨h01, h02, h12⟩ := tv_ne L t
  have v0 := side_zero_val L t
  have v1 := side_one_val L t
  have v2 := side_two_val L t
  have key : ∀ (a b : Fin 3) (x : Fin n), x ∈ (side L t a).1 → x ∉ (side L t b).1 →
      side L t a ≠ side L t b := fun a b x ha hb h => hb (h ▸ ha)
  intro a b h
  match a, b, h with
  | 0, 0, _ => rfl
  | 1, 1, _ => rfl
  | 2, 2, _ => rfl
  | 0, 1, h => exact absurd h (key 0 1 (triVertex t 0) (by simp [v0]) (by simp [v1, h01, h02]))
  | 0, 2, h =>
    exact absurd h (key 0 2 (triVertex t 1) (by simp [v0]) (by simp [v2, h01.symm, h12]))
  | 1, 0, h =>
    exact absurd h (key 1 0 (triVertex t 2) (by simp [v1]) (by simp [v0, h02.symm, h12.symm]))
  | 1, 2, h =>
    exact absurd h (key 1 2 (triVertex t 1) (by simp [v1]) (by simp [v2, h01.symm, h12]))
  | 2, 0, h =>
    exact absurd h (key 2 0 (triVertex t 2) (by simp [v2]) (by simp [v0, h02.symm, h12.symm]))
  | 2, 1, h => exact absurd h (key 2 1 (triVertex t 0) (by simp [v2]) (by simp [v1, h01, h02]))

end SideValues

/-- The perimeter of an old triangle: the sum of the weights of its three sides. -/
def perimeter (L : Plan n) (t : Face L.base.toPre 2) : ℕ :=
  L.weight (side L t 0) + L.weight (side L t 1) + L.weight (side L t 2)

/-- Every perimeter has length at least three. -/
theorem three_le_perimeter (L : Plan n) (t : Face L.base.toPre 2) : 3 ≤ perimeter L t := by
  have h0 := L.positive (side L t 0)
  have h1 := L.positive (side L t 1)
  have h2 := L.positive (side L t 2)
  unfold perimeter
  omega

/-- The private edges of one collar with `D` rings of length `m`: edge `i` of ring `k + 1`
(`ring k i`), and in band `j`, between rings `j` and `j + 1`, the radial and diagonal edges at
position `i`; `spoke i` joins vertex `i` of the last ring to the centre. -/
inductive CollarEdge (D m : ℕ) where
  | ring (k : Fin D) (i : Fin m)
  | radial (j : Fin D) (i : Fin m)
  | diagonal (j : Fin D) (i : Fin m)
  | spoke (i : Fin m)
  deriving DecidableEq

/-- The triangles of one collar: in band `j`, the outer (`false`) and inner (`true`) strip
triangle at position `i`, and the cap triangle at position `i` of the last ring. -/
inductive CollarTri (D m : ℕ) where
  | band (j : Fin D) (s : Bool) (i : Fin m)
  | cap (i : Fin m)
  deriving DecidableEq

namespace CollarEdge

/-- Collar edges as a sum of product types. -/
def equivSum (D m : ℕ) :
    CollarEdge D m ≃ (Fin D × Fin m) ⊕ (Fin D × Fin m) ⊕ (Fin D × Fin m) ⊕ Fin m where
  toFun
    | ring k i => .inl (k, i)
    | radial j i => .inr (.inl (j, i))
    | diagonal j i => .inr (.inr (.inl (j, i)))
    | spoke i => .inr (.inr (.inr i))
  invFun
    | .inl (k, i) => ring k i
    | .inr (.inl (j, i)) => radial j i
    | .inr (.inr (.inl (j, i))) => diagonal j i
    | .inr (.inr (.inr i)) => spoke i
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with ⟨k, i⟩ | ⟨j, i⟩ | ⟨j, i⟩ | i <;> rfl

instance (D m : ℕ) : Fintype (CollarEdge D m) := Fintype.ofEquiv _ (equivSum D m).symm

/-- One collar has `(3D + 1) m` private edges. -/
theorem card (D m : ℕ) : Fintype.card (CollarEdge D m) = (3 * D + 1) * m := by
  rw [Fintype.card_congr (equivSum D m)]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  ring

end CollarEdge

namespace CollarTri

/-- Collar triangles as a sum of product types. -/
def equivSum (D m : ℕ) : CollarTri D m ≃ (Fin D × Bool × Fin m) ⊕ Fin m where
  toFun
    | band j s i => .inl (j, s, i)
    | cap i => .inr i
  invFun
    | .inl (j, s, i) => band j s i
    | .inr i => cap i
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with ⟨j, s, i⟩ | i <;> rfl

instance (D m : ℕ) : Fintype (CollarTri D m) := Fintype.ofEquiv _ (equivSum D m).symm

/-- One collar has `(2D + 1) m` triangles. -/
theorem card (D m : ℕ) : Fintype.card (CollarTri D m) = (2 * D + 1) * m := by
  rw [Fintype.card_congr (equivSum D m)]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  ring

end CollarTri

/-- The tagged vertices: old labels, the interior vertices of each edge path, the vertices of
the private rings `1, …, depth` of each collar (`ring t k i` lies on ring `k + 1`), and the
centre of each collar.

`Tag` is the numbering device behind the vertex maps of `TDA.Simplicial.Localization.Subdivision`;
the interface is formed by those vertex maps (`oldVertex`, `pathVertex`, `perimVertex`,
`ringVertex`, `centerVertex`) with their value and separation lemmas. -/
inductive Tag (L : Plan n) where
  | old (v : Fin n)
  | path (e : EdgeOf L.base) (k : Fin (L.weight e - 1))
  | ring (t : Face L.base.toPre 2) (k : Fin L.depth) (i : Fin (perimeter L t))
  | center (t : Face L.base.toPre 2)
  deriving DecidableEq

namespace Tag

variable {L : Plan n}

/-- Tags as a sum of finite types. -/
def equivSum (L : Plan n) :
    Tag L ≃ Fin n ⊕ (Σ e : EdgeOf L.base, Fin (L.weight e - 1)) ⊕
      (Σ t : Face L.base.toPre 2, (Fin L.depth × Fin (perimeter L t)) ⊕ Unit) where
  toFun
    | old v => .inl v
    | path e k => .inr (.inl ⟨e, k⟩)
    | ring t k i => .inr (.inr ⟨t, .inl (k, i)⟩)
    | center t => .inr (.inr ⟨t, .inr ()⟩)
  invFun
    | .inl v => old v
    | .inr (.inl ⟨e, k⟩) => path e k
    | .inr (.inr ⟨t, .inl (k, i)⟩) => ring t k i
    | .inr (.inr ⟨t, .inr ()⟩) => center t
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with v | ⟨e, k⟩ | ⟨t, ⟨k, i⟩ | ⟨⟩⟩ <;> rfl

noncomputable instance (L : Plan n) : Fintype (Tag L) := Fintype.ofEquiv _ (equivSum L).symm

/-- The collar owning a private ring or centre tag. -/
def owner : Tag L → Option (Face L.base.toPre 2)
  | ring t _ _ => some t
  | center t => some t
  | _ => none

/-- The ring of a collar tag: `k + 1` on ring `k + 1`, `depth + 1` at the centre, and `0` for
old labels and path vertices. -/
def level : Tag L → ℕ
  | ring _ k _ => k + 1
  | center _ => L.depth + 1
  | _ => 0

end Tag

/-- The stored edges, enumerated from the stored faces. -/
def edgeFinset (L : Plan n) : Finset (EdgeOf L.base) :=
  L.base.faces.subtype fun s => s ∈ L.base.toPre ∧ s.card = 1 + 1

/-- The stored triangles, enumerated from the stored faces. -/
def triFinset (L : Plan n) : Finset (Face L.base.toPre 2) :=
  L.base.faces.subtype fun s => s ∈ L.base.toPre ∧ s.card = 2 + 1

private theorem mem_edgeFinset (L : Plan n) (e : EdgeOf L.base) : e ∈ edgeFinset L :=
  Finset.mem_subtype.mpr e.2.1

private theorem mem_triFinset (L : Plan n) (t : Face L.base.toPre 2) : t ∈ triFinset L :=
  Finset.mem_subtype.mpr t.2.1

private theorem edgeFinset_eq_univ (L : Plan n) : edgeFinset L = Finset.univ :=
  Finset.eq_univ_of_forall (mem_edgeFinset L)

private theorem triFinset_eq_univ (L : Plan n) : triFinset L = Finset.univ :=
  Finset.eq_univ_of_forall (mem_triFinset L)

/-- The number of private vertices of one collar. -/
def collarSize (L : Plan n) (t : Face L.base.toPre 2) : ℕ := L.depth * perimeter L t + 1

/-- The number of private path vertices before the path of `e`. -/
def pathStart (L : Plan n) (e : EdgeOf L.base) : ℕ :=
  ∑ x ∈ edgeFinset L with toColex x.1 < toColex e.1, (L.weight x - 1)

/-- The number of private path vertices. -/
def pathTotal (L : Plan n) : ℕ := ∑ e ∈ edgeFinset L, (L.weight e - 1)

/-- The number of private collar vertices before the collar of `t`. -/
def triStart (L : Plan n) (t : Face L.base.toPre 2) : ℕ :=
  ∑ x ∈ triFinset L with toColex x.1 < toColex t.1, collarSize L x

/-- The number of vertex labels of the subdivision: the old labels, the private path vertices
and the private collar vertices. -/
def vertices (L : Plan n) : ℕ := n + pathTotal L + ∑ t ∈ triFinset L, collarSize L t

/-- The vertex count as sums over all edges and all triangles. -/
theorem vertices_eq (L : Plan n) :
    vertices L = n + ∑ e, (L.weight e - 1) + ∑ t, (L.depth * perimeter L t + 1) := by
  rw [vertices, pathTotal, edgeFinset_eq_univ, triFinset_eq_univ]
  rfl

namespace Tag

variable {L : Plan n}

/-- The label of a tag: old labels keep their value, path interiors follow by prefix sums
over the edges, and collar blocks follow by prefix sums over the triangles, each with its
rings in order and its centre last. -/
def index : Tag L → ℕ
  | old v => v
  | path e k => n + pathStart L e + k
  | ring t k i => n + pathTotal L + triStart L t + (k * perimeter L t + i)
  | center t => n + pathTotal L + triStart L t + L.depth * perimeter L t

private theorem colex_inj {d : ℕ} (S : Finset (Face L.base.toPre d)) :
    ∀ x ∈ S, ∀ y ∈ S, toColex x.1 = toColex y.1 → x = y :=
  fun _ _ _ _ h => Subtype.ext (toColex_inj.mp h)

private theorem path_lt (e : EdgeOf L.base) (k : Fin (L.weight e - 1)) :
    pathStart L e + k < pathTotal L :=
  block_lt (edgeFinset L) (fun x => toColex x.1) (fun x => L.weight x - 1)
    (mem_edgeFinset L e) k.isLt

private theorem offset_lt (t : Face L.base.toPre 2) (k : Fin L.depth)
    (i : Fin (perimeter L t)) : k * perimeter L t + i < collarSize L t := by
  have := mul_add_lt k.isLt i.isLt
  unfold collarSize
  omega

private theorem collar_lt (t : Face L.base.toPre 2) {j : ℕ} (hj : j < collarSize L t) :
    triStart L t + j < ∑ x ∈ triFinset L, collarSize L x :=
  block_lt (triFinset L) (fun x => toColex x.1) (collarSize L) (mem_triFinset L t) hj

private theorem index_lt (a : Tag L) : a.index < vertices L := by
  unfold vertices
  cases a with
  | old v => exact lt_of_lt_of_le v.isLt (by omega)
  | path e k =>
    have := path_lt e k
    simp only [index]
    omega
  | ring t k i =>
    have := collar_lt t (offset_lt t k i)
    simp only [index]
    omega
  | center t =>
    have := collar_lt t (show L.depth * perimeter L t < collarSize L t by
      unfold collarSize; omega)
    simp only [index]
    omega

private theorem collar_inj {t t' : Face L.base.toPre 2} {j j' : ℕ}
    (hj : j < collarSize L t) (hj' : j' < collarSize L t')
    (h : triStart L t + j = triStart L t' + j') : t = t' ∧ j = j' :=
  block_inj (triFinset L) (fun x => toColex x.1) (collarSize L) (colex_inj _)
    (mem_triFinset L t) (mem_triFinset L t') hj hj' h

private theorem index_injective : Function.Injective (index (L := L)) := by
  intro a b h
  cases a with
  | old v =>
    cases b with
    | old w => exact congrArg old (Fin.ext h)
    | path e k => have := v.isLt; simp only [index] at h; omega
    | ring t k i => have := v.isLt; simp only [index] at h; omega
    | center t => have := v.isLt; simp only [index] at h; omega
  | path e k =>
    cases b with
    | old w => have := w.isLt; simp only [index] at h; omega
    | path e' k' =>
      simp only [index] at h
      obtain ⟨rfl, hk⟩ := block_inj (edgeFinset L) (fun x => toColex x.1)
        (fun x => L.weight x - 1) (colex_inj _) (mem_edgeFinset L e) (mem_edgeFinset L e')
        k.isLt k'.isLt (show pathStart L e + k = pathStart L e' + k' by omega)
      exact congrArg (path e) (Fin.ext hk)
    | ring t k' i => have := path_lt e k; simp only [index] at h; omega
    | center t => have := path_lt e k; simp only [index] at h; omega
  | ring t k i =>
    cases b with
    | old w => have := w.isLt; simp only [index] at h; omega
    | path e k' => have := path_lt e k'; simp only [index] at h; omega
    | ring t' k' i' =>
      simp only [index] at h
      obtain ⟨rfl, hj⟩ := collar_inj (offset_lt t k i) (offset_lt t' k' i') (by omega)
      obtain ⟨hk, hi⟩ := mul_add_inj i.isLt i'.isLt hj
      rw [Fin.ext hk, Fin.ext hi]
    | center t' =>
      simp only [index] at h
      obtain ⟨rfl, hj⟩ := collar_inj (offset_lt t k i)
        (show L.depth * perimeter L t' < collarSize L t' by unfold collarSize; omega)
        (by omega)
      have := mul_add_lt k.isLt i.isLt
      omega
  | center t =>
    cases b with
    | old w => have := w.isLt; simp only [index] at h; omega
    | path e k' => have := path_lt e k'; simp only [index] at h; omega
    | ring t' k' i' =>
      simp only [index] at h
      obtain ⟨rfl, hj⟩ := collar_inj
        (show L.depth * perimeter L t < collarSize L t by unfold collarSize; omega)
        (offset_lt t' k' i') (by omega)
      have := mul_add_lt k'.isLt i'.isLt
      omega
    | center t' =>
      simp only [index] at h
      obtain ⟨rfl, -⟩ := collar_inj
        (show L.depth * perimeter L t < collarSize L t by unfold collarSize; omega)
        (show L.depth * perimeter L t' < collarSize L t' by unfold collarSize; omega)
        (by omega)
      rfl

/-- There are exactly `vertices L` tags. -/
private theorem card_eq (L : Plan n) : Fintype.card (Tag L) = vertices L := by
  rw [Fintype.card_congr (equivSum L), vertices_eq]
  simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_sigma, Fintype.card_prod,
    Fintype.card_unit]
  omega

end Tag

/-- The numbering of the tags by `Fin (vertices L)`. -/
noncomputable def numEquiv (L : Plan n) : Tag L ≃ Fin (vertices L) :=
  Equiv.ofBijective (fun a => ⟨a.index, a.index_lt⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun _ _ h => Tag.index_injective (congrArg Fin.val h),
        by rw [Tag.card_eq, Fintype.card_fin]⟩)

private theorem numEquiv_val (L : Plan n) (a : Tag L) : (numEquiv L a).val = a.index := rfl

section Paths

variable (L : Plan n)

/-- The `i`-th vertex of the path of `e`, counted from its smaller endpoint; positions from
`weight e` on give the larger endpoint. -/
def pathTag (e : EdgeOf L.base) (i : ℕ) : Tag L :=
  if hi : i = 0 then .old (edgeLo e)
  else if h : i < L.weight e then .path e ⟨i - 1, by omega⟩
  else .old (edgeHi e)

/-- The two endpoints of segment `i` of the path of `e`. -/
def segTags (e : EdgeOf L.base) (i : ℕ) : Finset (Tag L) :=
  {pathTag L e i, pathTag L e (i + 1)}

variable {L}

theorem pathTag_zero (e : EdgeOf L.base) : pathTag L e 0 = .old (edgeLo e) := by
  simp [pathTag]

theorem pathTag_weight (e : EdgeOf L.base) : pathTag L e (L.weight e) = .old (edgeHi e) := by
  have := L.positive e
  rw [pathTag, dite_eq_right (by omega), dite_eq_right (lt_irrefl _)]

theorem pathTag_of_pos {e : EdgeOf L.base} {i : ℕ} (h0 : 0 < i) (hw : i < L.weight e) :
    pathTag L e i = .path e ⟨i - 1, by omega⟩ := by
  rw [pathTag, dite_eq_right (by omega), dite_eq_left hw]

private theorem pathTag_injOn {e : EdgeOf L.base} {i j : ℕ} (hi : i ≤ L.weight e)
    (hj : j ≤ L.weight e) (h : pathTag L e i = pathTag L e j) : i = j := by
  have hlt := edgeLo_lt_edgeHi e
  unfold pathTag at h
  split_ifs at h with h1 h2 h3 h4 h5 h6 <;>
    simp only [Tag.old.injEq, Tag.path.injEq, heq_eq_eq, Fin.mk.injEq, true_and] at h
  · omega
  · exact absurd h (ne_of_lt hlt)
  · omega
  · exact absurd h (ne_of_lt hlt).symm
  · omega

private theorem pathTag_eq_old {e : EdgeOf L.base} {i : ℕ} {v : Fin n}
    (h : pathTag L e i = .old v) : v = edgeLo e ∨ v = edgeHi e := by
  unfold pathTag at h
  split_ifs at h <;> simp only [Tag.old.injEq] at h
  · exact Or.inl h.symm
  · exact Or.inr h.symm

theorem pathTag_old_mem {e : EdgeOf L.base} {i : ℕ} {v : Fin n}
    (h : pathTag L e i = .old v) : v ∈ e.1 := by
  rcases pathTag_eq_old h with rfl | rfl
  · exact edgeLo_mem e
  · exact edgeHi_mem e

theorem pathTag_eq_path {e e' : EdgeOf L.base} {i : ℕ} {k : Fin (L.weight e' - 1)}
    (h : pathTag L e i = .path e' k) : e = e' := by
  unfold pathTag at h
  split_ifs at h
  simp only [Tag.path.injEq] at h
  exact h.1

private theorem pathTag_cases (e : EdgeOf L.base) (i : ℕ) :
    (∃ v, pathTag L e i = .old v) ∨ ∃ k, pathTag L e i = .path e k := by
  unfold pathTag
  split_ifs
  · exact Or.inl ⟨_, rfl⟩
  · exact Or.inr ⟨_, rfl⟩
  · exact Or.inl ⟨_, rfl⟩

theorem owner_pathTag (e : EdgeOf L.base) (i : ℕ) : (pathTag L e i).owner = none := by
  unfold pathTag
  split_ifs <;> rfl

theorem level_pathTag (e : EdgeOf L.base) (i : ℕ) : (pathTag L e i).level = 0 := by
  unfold pathTag
  split_ifs <;> rfl

theorem segTags_card {e : EdgeOf L.base} {i : ℕ} (hi : i < L.weight e) :
    (segTags L e i).card = 2 := by
  apply Finset.card_pair
  intro h
  have := pathTag_injOn (by omega) (by omega) h
  omega

/-- Segments of one path are distinct. -/
theorem segTags_injOn {e : EdgeOf L.base} {i j : ℕ} (hi : i < L.weight e)
    (hj : j < L.weight e) (h : segTags L e i = segTags L e j) : i = j := by
  have h1 : pathTag L e i ∈ segTags L e j := h ▸ Finset.mem_insert_self _ _
  have h2 : pathTag L e (i + 1) ∈ segTags L e j :=
    h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  simp only [segTags, Finset.mem_insert, Finset.mem_singleton] at h1 h2
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · have := pathTag_injOn (by omega) (by omega) h1
    omega
  · exact pathTag_injOn (by omega) (by omega) h1
  · have := pathTag_injOn (by omega) (by omega) h1
    have := pathTag_injOn (by omega) (by omega) h2
    omega
  · have := pathTag_injOn (by omega) (by omega) h2
    omega

end Paths

section Perimeter

variable (L : Plan n) (t : Face L.base.toPre 2)

/-- The `p`-th vertex of the perimeter of `t`, traversing `v₀ → v₁ → v₂ → v₀`; the position
`perimeter L t` returns to `v₀`. -/
def perimTag (p : ℕ) : Tag L :=
  if p < L.weight (side L t 0) then pathTag L (side L t 0) p
  else if p < L.weight (side L t 0) + L.weight (side L t 1) then
    pathTag L (side L t 1) (p - L.weight (side L t 0))
  else pathTag L (side L t 2) (perimeter L t - p)

variable {L t}

theorem perimTag_side_zero {p : ℕ} (hp : p ≤ L.weight (side L t 0)) :
    perimTag L t p = pathTag L (side L t 0) p := by
  have h1 := L.positive (side L t 1)
  rcases Nat.lt_or_ge p (L.weight (side L t 0)) with h | h
  · rw [perimTag, ite_eq_left h]
  · have hp' : p = L.weight (side L t 0) := by omega
    subst hp'
    rw [perimTag, ite_eq_right (lt_irrefl _), ite_eq_left (by omega), Nat.sub_self, pathTag_zero,
      pathTag_weight, (side_zero_ends L t).2, (side_one_ends L t).1]

theorem perimTag_side_one {p : ℕ} (hp : L.weight (side L t 0) ≤ p)
    (hp' : p ≤ L.weight (side L t 0) + L.weight (side L t 1)) :
    perimTag L t p = pathTag L (side L t 1) (p - L.weight (side L t 0)) := by
  have h0 := L.positive (side L t 0)
  rcases Nat.lt_or_ge p (L.weight (side L t 0) + L.weight (side L t 1)) with h | h
  · rw [perimTag, ite_eq_right (by omega), ite_eq_left h]
  · have he : p - L.weight (side L t 0) = L.weight (side L t 1) := by omega
    have hm : perimeter L t - p = L.weight (side L t 2) := by unfold perimeter; omega
    rw [perimTag, ite_eq_right (by omega), ite_eq_right (by omega), he, hm, pathTag_weight,
      pathTag_weight, (side_one_ends L t).2, (side_two_ends L t).2]

theorem perimTag_side_two {p : ℕ} (hp : L.weight (side L t 0) + L.weight (side L t 1) ≤ p) :
    perimTag L t p = pathTag L (side L t 2) (perimeter L t - p) := by
  rw [perimTag, ite_eq_right (by omega), ite_eq_right (by omega)]

/-- The perimeter closes up. -/
private theorem perimTag_perimeter : perimTag L t (perimeter L t) = perimTag L t 0 := by
  rw [perimTag_side_two (by unfold perimeter; omega), Nat.sub_self,
    perimTag_side_zero (Nat.zero_le _), pathTag_zero, pathTag_zero,
    (side_zero_ends L t).1, (side_two_ends L t).1]

theorem perimTag_cycNext (p : Fin (perimeter L t)) :
    perimTag L t (cycNext p) = perimTag L t (p + 1) := by
  rw [cycNext_val]
  have := p.isLt
  by_cases h : p.val + 1 = perimeter L t
  · rw [h, Nat.mod_self, perimTag_perimeter]
  · rw [Nat.mod_eq_of_lt (by omega)]

/-- Every perimeter vertex is an old vertex of `t` or an interior path vertex of a side. -/
theorem perimTag_cases (p : ℕ) :
    (∃ v ∈ t.1, perimTag L t p = .old v) ∨
      ∃ s k, perimTag L t p = .path (side L t s) k := by
  have key : ∀ (s : Fin 3) (i : ℕ), perimTag L t p = pathTag L (side L t s) i →
      (∃ v ∈ t.1, perimTag L t p = .old v) ∨
        ∃ s k, perimTag L t p = .path (side L t s) k := by
    intro s i h
    rcases pathTag_cases (side L t s) i with ⟨v, hv⟩ | ⟨k, hk⟩
    · exact Or.inl ⟨v, side_subset L t s (pathTag_old_mem hv), h.trans hv⟩
    · exact Or.inr ⟨s, k, h.trans hk⟩
  by_cases h0 : p < L.weight (side L t 0)
  · exact key 0 p (by rw [perimTag, ite_eq_left h0])
  by_cases h1 : p < L.weight (side L t 0) + L.weight (side L t 1)
  · exact key 1 _ (by rw [perimTag, ite_eq_right h0, ite_eq_left h1])
  · exact key 2 _ (by rw [perimTag, ite_eq_right h0, ite_eq_right h1])

theorem perimTag_old_mem {p : ℕ} {v : Fin n} (h : perimTag L t p = .old v) : v ∈ t.1 := by
  rcases perimTag_cases (L := L) (t := t) p with ⟨w, hw, hw'⟩ | ⟨s, k, hk⟩
  · rw [hw'] at h
    cases h
    exact hw
  · rw [hk] at h
    cases h

private theorem owner_perimTag (p : ℕ) : (perimTag L t p).owner = none := by
  unfold perimTag
  split_ifs <;> exact owner_pathTag _ _

theorem level_perimTag (p : ℕ) : (perimTag L t p).level = 0 := by
  unfold perimTag
  split_ifs <;> exact level_pathTag _ _

private def perimPos (t : Face L.base.toPre 2) : Tag L → ℕ
  | .old v =>
    if v = triVertex t 0 then 0
    else if v = triVertex t 1 then L.weight (side L t 0)
    else L.weight (side L t 0) + L.weight (side L t 1)
  | .path e k =>
    if e = side L t 0 then k + 1
    else if e = side L t 1 then L.weight (side L t 0) + k + 1
    else perimeter L t - k - 1
  | _ => 0

private theorem perimPos_perimTag {p : ℕ} (hp : p < perimeter L t) :
    perimPos t (perimTag L t p) = p := by
  obtain ⟨h01, h02, h12⟩ := tv_ne L t
  have s01 : side L t 0 ≠ side L t 1 := (side_injective L t).ne (by decide)
  have s02 : side L t 0 ≠ side L t 2 := (side_injective L t).ne (by decide)
  have s12 : side L t 1 ≠ side L t 2 := (side_injective L t).ne (by decide)
  have hm : perimeter L t =
      L.weight (side L t 0) + L.weight (side L t 1) + L.weight (side L t 2) := rfl
  rcases Nat.lt_or_ge p (L.weight (side L t 0)) with h0 | h0
  · rw [perimTag_side_zero h0.le]
    rcases Nat.eq_zero_or_pos p with rfl | hpos
    · simp [pathTag_zero, perimPos, (side_zero_ends L t).1]
    · rw [pathTag_of_pos hpos h0]
      simp only [perimPos, ite_eq_left]
      omega
  rcases Nat.lt_or_ge p (L.weight (side L t 0) + L.weight (side L t 1)) with h1 | h1
  · rw [perimTag_side_one h0 h1.le]
    rcases Nat.eq_or_lt_of_le h0 with heq | hlt
    · rw [← heq, Nat.sub_self, pathTag_zero, (side_one_ends L t).1]
      simp [perimPos, h01.symm]
    · rw [pathTag_of_pos (by omega) (by omega)]
      simp only [perimPos, ite_eq_right s01.symm, ite_eq_left]
      omega
  · rw [perimTag_side_two h1]
    rcases Nat.eq_or_lt_of_le h1 with heq | hlt
    · rw [show perimeter L t - p = L.weight (side L t 2) by omega, pathTag_weight,
        (side_two_ends L t).2]
      simp [perimPos, h02.symm, h12.symm]
      omega
    · rw [pathTag_of_pos (by omega) (by omega)]
      simp only [perimPos, ite_eq_right s02.symm, ite_eq_right s12.symm]
      omega

/-- The perimeter is a simple cycle: its `perimeter L t` vertices are distinct. -/
theorem perimTag_injOn {p q : ℕ} (hp : p < perimeter L t) (hq : q < perimeter L t)
    (h : perimTag L t p = perimTag L t q) : p = q := by
  rw [← perimPos_perimTag hp, ← perimPos_perimTag hq, h]

/-- The segment of the perimeter at each position: forward on the first two sides, and with
reversed segment index on the backward third side. -/
def perimSeg (p : Fin (perimeter L t)) : Σ s : Fin 3, Fin (L.weight (side L t s)) :=
  if h0 : p.val < L.weight (side L t 0) then ⟨0, ⟨p, h0⟩⟩
  else if h1 : p.val < L.weight (side L t 0) + L.weight (side L t 1) then
    ⟨1, ⟨p - L.weight (side L t 0), by omega⟩⟩
  else ⟨2, ⟨perimeter L t - 1 - p, by
    have := p.isLt; have := L.positive (side L t 2); unfold perimeter at *; omega⟩⟩

private theorem perimSeg_injective : Function.Injective (perimSeg (L := L) (t := t)) := by
  intro p q h
  apply Fin.ext
  have hp := p.isLt
  have hq := q.isLt
  unfold perimSeg at h
  split_ifs at h <;>
    simp only [Sigma.mk.injEq, Fin.reduceEq, false_and, heq_eq_eq, Fin.mk.injEq,
      true_and] at h
  all_goals simp only [perimeter] at hp hq h ⊢; omega

/-- The equivalence between perimeter positions and the segments of the three sides. -/
noncomputable def perimEquiv : Fin (perimeter L t) ≃ Σ s : Fin 3, Fin (L.weight (side L t s)) :=
  Equiv.ofBijective perimSeg
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨perimSeg_injective, by
        rw [Fintype.card_fin, Fintype.card_sigma, Fin.sum_univ_three]
        simp only [Fintype.card_fin]
        rfl⟩)

theorem perimEquiv_apply (p : Fin (perimeter L t)) : perimEquiv p = perimSeg p := rfl

/-- Positions on the first side give its segments in order. -/
theorem perimEquiv_side_zero (q : Fin (L.weight (side L t 0))) :
    perimEquiv ⟨q, by unfold perimeter; omega⟩ = (⟨0, q⟩ : Σ s : Fin 3,
      Fin (L.weight (side L t s))) := by
  rw [perimEquiv_apply, perimSeg, dite_eq_left q.isLt]

/-- Positions on the second side give its segments in order. -/
theorem perimEquiv_side_one (q : Fin (L.weight (side L t 1))) :
    perimEquiv ⟨L.weight (side L t 0) + q, by unfold perimeter; omega⟩ =
      (⟨1, q⟩ : Σ s : Fin 3, Fin (L.weight (side L t s))) := by
  rw [perimEquiv_apply, perimSeg, dite_eq_right (by dsimp only; omega),
    dite_eq_left (by simp)]
  simp

/-- Positions on the third side, traversed backwards, give its segments in reverse order. -/
theorem perimEquiv_side_two (q : Fin (L.weight (side L t 2))) :
    perimEquiv ⟨L.weight (side L t 0) + L.weight (side L t 1) + q,
        by unfold perimeter; omega⟩ =
      (⟨2, Fin.rev q⟩ : Σ s : Fin 3, Fin (L.weight (side L t s))) := by
  rw [perimEquiv_apply, perimSeg, dite_eq_right (by dsimp only; omega),
    dite_eq_right (by dsimp only; omega)]
  have := q.isLt
  congr 2
  simp only [perimeter]
  omega

/-- The segment at each perimeter position joins that position to the next one. -/
theorem segTags_perimSeg (p : Fin (perimeter L t)) :
    segTags L (side L t (perimSeg p).1) (perimSeg p).2 =
      {perimTag L t p, perimTag L t (p + 1)} := by
  have hp := p.isLt
  have hm : perimeter L t =
      L.weight (side L t 0) + L.weight (side L t 1) + L.weight (side L t 2) := rfl
  by_cases h0 : p.val < L.weight (side L t 0)
  · rw [show perimSeg p = ⟨0, ⟨p, h0⟩⟩ by rw [perimSeg, dite_eq_left h0]]
    rw [perimTag_side_zero h0.le, perimTag_side_zero h0]
    rfl
  by_cases h1 : p.val < L.weight (side L t 0) + L.weight (side L t 1)
  · rw [show perimSeg p = ⟨1, ⟨p - L.weight (side L t 0), by omega⟩⟩ by
      rw [perimSeg, dite_eq_right h0, dite_eq_left h1]]
    rw [perimTag_side_one (by omega) h1.le, perimTag_side_one (by omega) (by omega),
      show (p : ℕ) + 1 - L.weight (side L t 0) = p - L.weight (side L t 0) + 1 by omega]
    rfl
  · rw [show perimSeg p = ⟨2, ⟨perimeter L t - 1 - p, by omega⟩⟩ by
      rw [perimSeg, dite_eq_right h0, dite_eq_right h1]]
    rw [perimTag_side_two (by omega), perimTag_side_two (by omega),
      show perimeter L t - (p + 1) = perimeter L t - 1 - p by omega,
      show perimeter L t - p = perimeter L t - 1 - p + 1 by omega, Finset.pair_comm]
    rfl

end Perimeter

/-- The last private ring. -/
def lastBand (L : Plan n) : Fin L.depth := ⟨L.depth - 1, by have := L.depth_pos; omega⟩

section Rings

variable (L : Plan n) (t : Face L.base.toPre 2)

/-- Vertex `i` of ring `k` of the collar of `t`; ring `0` is the perimeter. -/
def ringTag (k : Fin (L.depth + 1)) (i : Fin (perimeter L t)) : Tag L :=
  if h : k.val = 0 then perimTag L t i
  else .ring t ⟨k.val - 1, by have := k.isLt; omega⟩ i

variable {L t}

theorem ringTag_zero (i : Fin (perimeter L t)) : ringTag L t 0 i = perimTag L t i := by
  simp [ringTag]

theorem ringTag_succ (k : Fin L.depth) (i : Fin (perimeter L t)) :
    ringTag L t k.succ i = .ring t k i := by
  rw [ringTag, dite_eq_right (by simp)]
  congr 1

theorem ringTag_last (i : Fin (perimeter L t)) :
    ringTag L t (Fin.last L.depth) i = .ring t (lastBand L) i := by
  have := L.depth_pos
  rw [ringTag, dite_eq_right (by simp; omega)]
  rfl

theorem level_ringTag (k : Fin (L.depth + 1)) (i : Fin (perimeter L t)) :
    (ringTag L t k i).level = k := by
  unfold ringTag
  split_ifs with h
  · rw [level_perimTag, h]
  · simp only [Tag.level]
    omega

theorem owner_ringTag (k : Fin (L.depth + 1)) (i : Fin (perimeter L t)) :
    (ringTag L t k i).owner = none ∨ (ringTag L t k i).owner = some t := by
  unfold ringTag
  split_ifs
  · exact Or.inl (owner_perimTag _)
  · exact Or.inr rfl

theorem ringTag_injective (k : Fin (L.depth + 1)) : Function.Injective (ringTag L t k) := by
  intro i j h
  unfold ringTag at h
  split_ifs at h
  · exact Fin.ext (perimTag_injOn i.isLt j.isLt h)
  · simp only [Tag.ring.injEq, heq_eq_eq, true_and] at h
    exact h

theorem ringTag_disjoint (j : Fin L.depth) :
    Disjoint (Set.range (ringTag L t j.castSucc)) (Set.range (ringTag L t j.succ)) := by
  rw [Set.disjoint_left]
  rintro x ⟨i, rfl⟩ ⟨i', h⟩
  have := congrArg Tag.level h
  rw [level_ringTag, level_ringTag] at this
  simp at this

end Rings

end TDA.Simplicial.Localization
