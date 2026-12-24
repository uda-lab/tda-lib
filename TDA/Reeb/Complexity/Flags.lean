import Mathlib.Data.List.NodupEquivFin
import Mathlib.Data.List.ProdSigma
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Logic.Equiv.Fin.Basic
import TDA.Reeb.Complexity.Layers

open TDA.Reeb CategoryTheory

namespace TDA.Reeb.Complexity

/-- A loopless undirected Boolean graph on the finite positional vertex set `Fin n`. -/
structure Adj (n : ℕ) where
  /-- The adjacency bit for each ordered pair of vertex positions. -/
  bit : Fin n → Fin n → Bool
  /-- Adjacency is symmetric. -/
  symm : ∀ i j, bit i j = bit j i
  /-- No vertex is adjacent to itself. -/
  loopless : ∀ i, bit i i = false

/-- Two Boolean adjacency relations are the same up to a bijection of their carriers. -/
def SameAdj {α β : Type} (a : α → α → Bool) (b : β → β → Bool) : Prop :=
  ∃ p : α ≃ β, ∀ i j, b (p i) (p j) = a i j

/-- The executable lexicographic list of upper-triangle edges of `A`. -/
def edgePairs {n : ℕ} (A : Adj n) : List (Fin n × Fin n) :=
  (List.finRange n ×ˢ List.finRange n).filter
    (fun e => decide (e.1.val < e.2.val) && A.bit e.1 e.2)

/-- Membership in `edgePairs` is exactly a true adjacency bit in the upper triangle. -/
theorem mem_edgePairs {n : ℕ} (A : Adj n) (i j : Fin n) :
    (i, j) ∈ edgePairs A ↔ i.val < j.val ∧ A.bit i j = true := by
  simp [edgePairs]

/-- The lexicographic upper-triangle enumeration has no repeated pair. -/
theorem edgePairs_nodup {n : ℕ} (A : Adj n) : (edgePairs A).Nodup := by
  unfold edgePairs
  exact List.Nodup.filter _ ((List.nodup_finRange n).product (List.nodup_finRange n))

/-- The number of edges is bounded by the number of ordered vertex pairs. -/
theorem edgePairs_length_le {n : ℕ} (A : Adj n) : (edgePairs A).length ≤ n * n := by
  calc
    (edgePairs A).length ≤ (List.finRange n ×ˢ List.finRange n).length :=
      List.length_filter_le _ _
    _ = n * n := by simp only [List.length_product, List.length_finRange]

/-- A flag label decodes as an edge index and one of its two endpoint sides, including `d = 0`. -/
def flagPairEquiv (d : ℕ) : Fin (2 * d) ≃ Fin d × Fin 2 :=
  (finCongr (Nat.mul_comm 2 d)).trans finProdFinEquiv.symm

/-- The flag position `2*k+s`, where `k` selects an edge and `s` selects one endpoint. -/
def flagIndex {n : ℕ} (A : Adj n)
    (k : Fin (edgePairs A).length) (s : Fin 2) : Fin (2 * (edgePairs A).length) :=
  (flagPairEquiv (edgePairs A).length).symm (k, s)

/-- The arithmetic value of a flag position is `2*k+s`. -/
theorem flagIndex_val {n : ℕ} (A : Adj n)
    (k : Fin (edgePairs A).length) (s : Fin 2) :
    (flagIndex A k s).val = 2 * k.val + s.val := by
  simp [flagIndex, flagPairEquiv, finProdFinEquiv]
  omega

/-- The rational two-level grid with heights zero and one. -/
def levels01 : Grid 1 where
  q i := (i.val : ℚ)
  increasing := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> norm_num at *

/-- The lower grid level is zero. -/
theorem levels01_q_zero : levels01.q 0 = 0 := by
  rfl

/-- The upper grid level is one. -/
theorem levels01_q_one : levels01.q 1 = 1 := by
  rfl

private def flagLeftEndpoint {n : ℕ} (A : Adj n)
    (x : Fin (2 * (edgePairs A).length)) : Fin n :=
  let z := flagPairEquiv (edgePairs A).length x
  if z.2 = 0 then ((edgePairs A).get z.1).1 else ((edgePairs A).get z.1).2

/-- The two-level flag encoding of a positional simple graph. -/
def flags {n : ℕ} (A : Adj n) : Layers 1 where
  verts i := if i.val = 0 then n else (edgePairs A).length
  arcs _ := 2 * (edgePairs A).length
  left := fun e =>
    Fin.cases
      (motive := fun e => Fin (2 * (edgePairs A).length) →
        Fin (if e.val = 0 then n else (edgePairs A).length))
      (flagLeftEndpoint A)
      (fun e => Fin.elim0 e)
      e
  right _ x := (flagPairEquiv (edgePairs A).length x).1

/-- The low level has one vertex for each input position. -/
theorem flags_verts_zero {n : ℕ} (A : Adj n) : (flags A).verts 0 = n := by
  rfl

/-- The high level has one vertex for each enumerated edge. -/
theorem flags_verts_one {n : ℕ} (A : Adj n) :
    (flags A).verts 1 = (edgePairs A).length := by
  rfl

/-- There are two flags for each enumerated edge. -/
theorem flags_arcs {n : ℕ} (A : Adj n) :
    (flags A).arcs 0 = 2 * (edgePairs A).length := by
  rfl

/-- Flag `2*k+s` has the selected endpoint of the `k`th edge as its low endpoint. -/
theorem flags_left_eq {n : ℕ} (A : Adj n)
    (k : Fin (edgePairs A).length) (s : Fin 2) :
    (flags A).left 0 (flagIndex A k s) =
      if s = 0 then ((edgePairs A).get k).1 else ((edgePairs A).get k).2 := by
  fin_cases s
  · change
      (Fin.cases
        (motive := fun e => Fin (2 * (edgePairs A).length) →
          Fin (if e.val = 0 then n else (edgePairs A).length))
        (flagLeftEndpoint A) (fun e => Fin.elim0 e) (0 : Fin 1))
        (flagIndex A k 0) = ((edgePairs A).get k).1
    rw [Fin.cases_zero]
    simp [flagLeftEndpoint, flagIndex, flagPairEquiv]
  · change
      (Fin.cases
        (motive := fun e => Fin (2 * (edgePairs A).length) →
          Fin (if e.val = 0 then n else (edgePairs A).length))
        (flagLeftEndpoint A) (fun e => Fin.elim0 e) (0 : Fin 1))
        (flagIndex A k 1) = ((edgePairs A).get k).2
    rw [Fin.cases_zero]
    simp [flagLeftEndpoint, flagIndex, flagPairEquiv]

/-- Both flags of the `k`th edge meet its high vertex `k`. -/
theorem flags_right_eq {n : ℕ} (A : Adj n)
    (k : Fin (edgePairs A).length) (s : Fin 2) :
    (flags A).right 0 (flagIndex A k s) = k := by
  simp [flags, flagIndex]

private def orderedPair {n : ℕ} (i j : Fin n) : Fin n × Fin n :=
  if i.val < j.val then (i, j) else (j, i)

private theorem orderedPair_of_lt {n : ℕ} {i j : Fin n} (h : i.val < j.val) :
    orderedPair i j = (i, j) := by
  simp [orderedPair, h]

private theorem orderedPair_of_gt {n : ℕ} {i j : Fin n} (h : j.val < i.val) :
    orderedPair i j = (j, i) := by
  have hn : ¬ i.val < j.val := by omega
  simp [orderedPair, hn]

private theorem orderedPair_symm {n m : ℕ} (p : Fin n ≃ Fin m)
    {i j : Fin n} (hij : i.val < j.val) :
    orderedPair (p.symm (orderedPair (p i) (p j)).1)
      (p.symm (orderedPair (p i) (p j)).2) = (i, j) := by
  by_cases hp : (p i).val < (p j).val
  · have hpFin : p i < p j := Fin.lt_def.mpr hp
    have hijFin : i < j := Fin.lt_def.mpr hij
    simp [orderedPair, hpFin, hijFin]
  · have hne : p i ≠ p j := by
      intro h
      have : i = j := p.injective h
      subst j
      omega
    have hnotFin : ¬ j < i := by
      have hijFin : i < j := Fin.lt_def.mpr hij
      omega
    have hpFin : ¬ p i < p j := fun h => hp (Fin.lt_def.mp h)
    simp [orderedPair, hpFin, hnotFin]

private theorem orderedPair_mem_edgePairs {n m : ℕ} (A : Adj n) (B : Adj m)
    (p : Fin n ≃ Fin m) (h : ∀ i j, B.bit (p i) (p j) = A.bit i j)
    {i j : Fin n} (hij : i.val < j.val) (hbit : A.bit i j = true) :
    orderedPair (p i) (p j) ∈ edgePairs B := by
  have hb : B.bit (p i) (p j) = true := (h i j).trans hbit
  let pi : Fin m := p i
  let pj : Fin m := p j
  by_cases hp : pi.val < pj.val
  · rw [orderedPair_of_lt hp]
    exact (mem_edgePairs B _ _).2 ⟨hp, hb⟩
  · have hne : p i ≠ p j := by
      intro heq
      have : i = j := p.injective heq
      subst j
      omega
    have hjiFin : pj < pi := by
      have hle : pj ≤ pi := by
        apply Fin.le_def.mpr
        have hval : pj.val ≠ pi.val := by
          intro heq
          exact hne (Fin.ext heq.symm)
        omega
      exact lt_of_le_of_ne hle (Ne.symm hne)
    have hji : pj.val < pi.val := Fin.lt_def.mp hjiFin
    have hb' : B.bit (p j) (p i) = true := by
      rw [← B.symm (p i) (p j)]
      exact hb
    rw [orderedPair_of_gt hji]
    exact (mem_edgePairs B _ _).2 ⟨hji, hb'⟩

private def edgePairSubtypeEquiv {n m : ℕ} (A : Adj n) (B : Adj m)
    (p : Fin n ≃ Fin m)
    (h : ∀ i j, B.bit (p i) (p j) = A.bit i j) :
    {e : Fin n × Fin n // e ∈ edgePairs A} ≃
      {e : Fin m × Fin m // e ∈ edgePairs B} where
  toFun e :=
    ⟨orderedPair (p e.1.1) (p e.1.2), by
      have he := (mem_edgePairs A _ _).1 e.2
      exact orderedPair_mem_edgePairs A B p h he.1 he.2⟩
  invFun e :=
    ⟨orderedPair (p.symm e.1.1) (p.symm e.1.2), by
      have he := (mem_edgePairs B _ _).1 e.2
      apply orderedPair_mem_edgePairs B A p.symm
      · intro i j
        simpa using (h (p.symm i) (p.symm j)).symm
      · exact he.1
      · exact he.2⟩
  left_inv e := by
    apply Subtype.ext
    have he := (mem_edgePairs A _ _).1 e.2
    exact orderedPair_symm p he.1
  right_inv e := by
    apply Subtype.ext
    have he := (mem_edgePairs B _ _).1 e.2
    simpa using orderedPair_symm p.symm he.1

/-- The edge-list index bijection induced by a positional graph equivalence. -/
def edgeIndexEquiv {n m : ℕ} (A : Adj n) (B : Adj m)
    (p : Fin n ≃ Fin m)
    (h : ∀ i j, B.bit (p i) (p j) = A.bit i j) :
    Fin (edgePairs A).length ≃ Fin (edgePairs B).length :=
  (List.Nodup.getEquiv (edgePairs A) (edgePairs_nodup A)).trans
    ((edgePairSubtypeEquiv A B p h).trans
      (List.Nodup.getEquiv (edgePairs B) (edgePairs_nodup B)).symm)

private theorem edgeIndexEquiv_get {n m : ℕ} (A : Adj n) (B : Adj m)
    (p : Fin n ≃ Fin m)
    (h : ∀ i j, B.bit (p i) (p j) = A.bit i j)
    (k : Fin (edgePairs A).length) :
    (edgePairs B).get (edgeIndexEquiv A B p h k) =
      orderedPair (p ((edgePairs A).get k).1) (p ((edgePairs A).get k).2) := by
  simp [edgeIndexEquiv, edgePairSubtypeEquiv, List.Nodup.getEquiv]

/-- The endpoint-side bijection required to preserve low endpoints after edge reordering. -/
def sideEquiv {n m : ℕ} (A : Adj n) (p : Fin n ≃ Fin m)
    (k : Fin (edgePairs A).length) : Fin 2 ≃ Fin 2 :=
  if (p ((edgePairs A).get k).1).val < (p ((edgePairs A).get k).2).val then
    Equiv.refl _
  else Equiv.swap 0 1

private theorem orderedPair_side_left {n m : ℕ} (a b : Fin n)
    (p : Fin n → Fin m) (s : Fin 2) :
    (if (if (p a).val < (p b).val then Equiv.refl (Fin 2) else Equiv.swap 0 1) s = 0 then
      (if (p a).val < (p b).val then (p a, p b) else (p b, p a)).1
    else (if (p a).val < (p b).val then (p a, p b) else (p b, p a)).2) =
      p (if s = 0 then a else b) := by
  by_cases h : (p a).val < (p b).val <;> fin_cases s <;> simp [h]

private def flagPairTransport {n m : ℕ} (A : Adj n) (B : Adj m)
    (p : Fin n ≃ Fin m)
    (h : ∀ i j, B.bit (p i) (p j) = A.bit i j) :
    (Fin (edgePairs A).length × Fin 2) ≃
      (Fin (edgePairs B).length × Fin 2) where
  toFun x := (edgeIndexEquiv A B p h x.1, sideEquiv A p x.1 x.2)
  invFun x :=
    let k := (edgeIndexEquiv A B p h).symm x.1
    (k, (sideEquiv A p k).symm x.2)
  left_inv x := by
    rcases x with ⟨k, s⟩
    simp
  right_inv x := by
    rcases x with ⟨k, s⟩
    simp

private def flagTransportEquiv {n m : ℕ} (A : Adj n) (B : Adj m)
    (p : Fin n ≃ Fin m)
    (h : ∀ i j, B.bit (p i) (p j) = A.bit i j) :
    Fin (2 * (edgePairs A).length) ≃ Fin (2 * (edgePairs B).length) :=
  (flagPairEquiv (edgePairs A).length).trans
    ((flagPairTransport A B p h).trans (flagPairEquiv (edgePairs B).length).symm)

private theorem flagTransportEquiv_apply {n m : ℕ} (A : Adj n) (B : Adj m)
    (p : Fin n ≃ Fin m)
    (h : ∀ i j, B.bit (p i) (p j) = A.bit i j)
    (k : Fin (edgePairs A).length) (s : Fin 2) :
    flagTransportEquiv A B p h (flagIndex A k s) =
      flagIndex B (edgeIndexEquiv A B p h k) (sideEquiv A p k s) := by
  simp [flagTransportEquiv, flagPairTransport, flagIndex]

private theorem flags_left_transport {n m : ℕ} (A : Adj n) (B : Adj m)
    (p : Fin n ≃ Fin m)
    (h : ∀ i j, B.bit (p i) (p j) = A.bit i j)
    (k : Fin (edgePairs A).length) (s : Fin 2) :
    (flags B).left 0 (flagTransportEquiv A B p h (flagIndex A k s)) =
      p ((flags A).left 0 (flagIndex A k s)) := by
  rw [flagTransportEquiv_apply, flags_left_eq, flags_left_eq, edgeIndexEquiv_get]
  dsimp [flags]
  simpa [sideEquiv, orderedPair] using
    (orderedPair_side_left ((edgePairs A).get k).1 ((edgePairs A).get k).2 p s)

private theorem flags_right_transport {n m : ℕ} (A : Adj n) (B : Adj m)
    (p : Fin n ≃ Fin m)
    (h : ∀ i j, B.bit (p i) (p j) = A.bit i j)
    (k : Fin (edgePairs A).length) (s : Fin 2) :
    (flags B).right 0 (flagTransportEquiv A B p h (flagIndex A k s)) =
      edgeIndexEquiv A B p h k := by
  rw [flagTransportEquiv_apply, flags_right_eq]

/-- The finite-data map induced by a positional graph equivalence. -/
def flagsHomOfEquiv {n m : ℕ} (A : Adj n) (B : Adj m)
    (p : Fin n ≃ Fin m)
    (h : ∀ i j, B.bit (p i) (p j) = A.bit i j) :
    (flags A).data.Hom (flags B).data where
  v := Fin.cases p (fun _ => edgeIndexEquiv A B p h)
  e := fun _ => flagTransportEquiv A B p h
  left_comm := by
    intro e x
    fin_cases e
    let E := flagPairEquiv (edgePairs A).length
    rcases hp : E x with ⟨k, s⟩
    have hx : x = flagIndex A k s := by
      change x = E.symm (k, s)
      exact (E.left_inv x).symm.trans (congrArg E.symm hp)
    rw [hx]
    change (flags B).left 0 (flagTransportEquiv A B p h (flagIndex A k s)) =
      p ((flags A).left 0 (flagIndex A k s))
    exact flags_left_transport A B p h k s
  right_comm := by
    intro e x
    fin_cases e
    let E := flagPairEquiv (edgePairs A).length
    rcases hp : E x with ⟨k, s⟩
    have hx : x = flagIndex A k s := by
      change x = E.symm (k, s)
      exact (E.left_inv x).symm.trans (congrArg E.symm hp)
    rw [hx]
    change (flags B).right 0 (flagTransportEquiv A B p h (flagIndex A k s)) =
      edgeIndexEquiv A B p h ((flags A).right 0 (flagIndex A k s))
    rw [flags_right_eq]
    exact flags_right_transport A B p h k s

/-- The induced flag map sends `flagIndex A k s` to its transported edge and side. -/
theorem flagsHomOfEquiv_flagIndex {n m : ℕ} (A : Adj n) (B : Adj m)
    (p : Fin n ≃ Fin m)
    (h : ∀ i j, B.bit (p i) (p j) = A.bit i j)
    (k : Fin (edgePairs A).length) (s : Fin 2) :
    (flagsHomOfEquiv A B p h).e 0 (flagIndex A k s) =
      flagIndex B (edgeIndexEquiv A B p h k) (sideEquiv A p k s) := by
  change flagTransportEquiv A B p h (flagIndex A k s) = _
  exact flagTransportEquiv_apply A B p h k s

/-- Both vertex-level maps and the flag map induced by `p` are bijections. -/
theorem flagsHomOfEquiv_bijective {n m : ℕ} (A : Adj n) (B : Adj m)
    (p : Fin n ≃ Fin m)
    (h : ∀ i j, B.bit (p i) (p j) = A.bit i j) :
    (∀ i, Function.Bijective ((flagsHomOfEquiv A B p h).v i)) ∧
    (∀ e, Function.Bijective ((flagsHomOfEquiv A B p h).e e)) := by
  constructor
  · intro i
    fin_cases i
    · exact p.bijective
    · exact (edgeIndexEquiv A B p h).bijective
  · intro e
    fin_cases e
    exact (flagTransportEquiv A B p h).bijective

private theorem flags_common_high_adj {n : ℕ} (A : Adj n)
    (x y : Fin (2 * (edgePairs A).length)) (hxy : x ≠ y)
    (hr : (flags A).right 0 x = (flags A).right 0 y) :
    A.bit ((flags A).left 0 x) ((flags A).left 0 y) = true := by
  let E := flagPairEquiv (edgePairs A).length
  rcases hxpair : E x with ⟨k, s⟩
  rcases hypair : E y with ⟨l, t⟩
  have hx : x = flagIndex A k s := by
    have hh := congrArg E.symm hxpair
    simpa [flagIndex, E] using hh
  have hy : y = flagIndex A l t := by
    have hh := congrArg E.symm hypair
    simpa [flagIndex, E] using hh
  rw [hx, hy, flags_right_eq, flags_right_eq] at hr
  rw [hx, hy, flags_left_eq, flags_left_eq]
  have hkl : k = l := hr
  subst l
  have hst : s ≠ t := by
    intro hst
    apply hxy
    rw [hx, hy, hst]
  have hbit : A.bit ((edgePairs A).get k).1 ((edgePairs A).get k).2 = true :=
    ((mem_edgePairs A _ _).1 (List.get_mem (edgePairs A) k)).2
  fin_cases s <;> fin_cases t
  · exact False.elim (hst rfl)
  · simpa [flags_left_eq] using hbit
  · have hbit' : A.bit ((edgePairs A).get k).2 ((edgePairs A).get k).1 = true := by
      rw [A.symm]
      exact hbit
    simpa [flags_left_eq] using hbit'
  · exact False.elim (hst rfl)

private theorem adj_true_of_hom_upper {n m : ℕ} (A : Adj n) (B : Adj m)
    (f : (flags A).data.Hom (flags B).data)
    (he : ∀ e, Function.Bijective (f.e e))
    (i j : Fin n) (hij : i.val < j.val) (hbit : A.bit i j = true) :
    B.bit (f.v 0 i) (f.v 0 j) = true := by
  have hmem : (i, j) ∈ edgePairs A := (mem_edgePairs A i j).2 ⟨hij, hbit⟩
  let k := (List.Nodup.getEquiv (edgePairs A) (edgePairs_nodup A)).symm ⟨(i, j), hmem⟩
  have hget : (edgePairs A).get k = (i, j) := by
    simp [k, List.Nodup.getEquiv]
  let x := flagIndex A k 0
  let y := flagIndex A k 1
  let xE : (flags A).data.E 0 := x
  let yE : (flags A).data.E 0 := y
  have hxy : x ≠ y := by
    intro hxy
    have := congrArg (flagPairEquiv (edgePairs A).length) hxy
    simpa [x, y, flagIndex] using this
  have hfy : f.e 0 xE ≠ f.e 0 yE := by
    intro hxy'
    exact hxy ((he 0).1 hxy')
  have hxright : (flags A).data.right 0 xE = k := by
    change (flags A).right 0 (flagIndex A k 0) = k
    exact flags_right_eq A k 0
  have hyright : (flags A).data.right 0 yE = k := by
    change (flags A).right 0 (flagIndex A k 1) = k
    exact flags_right_eq A k 1
  have hxleft : (flags A).data.left 0 xE = i := by
    have hleft : (flags A).left 0 (flagIndex A k 0) = ((edgePairs A).get k).1 := by
      simpa using flags_left_eq A k 0
    change (flags A).left 0 (flagIndex A k 0) = i
    exact hleft.trans (congrArg Prod.fst hget)
  have hyleft : (flags A).data.left 0 yE = j := by
    have hleft : (flags A).left 0 (flagIndex A k 1) = ((edgePairs A).get k).2 := by
      simpa using flags_left_eq A k 1
    change (flags A).left 0 (flagIndex A k 1) = j
    exact hleft.trans (congrArg Prod.snd hget)
  have hr : (flags B).right 0 (f.e 0 xE) = (flags B).right 0 (f.e 0 yE) := by
    change (flags B).data.right 0 (f.e 0 xE) = (flags B).data.right 0 (f.e 0 yE)
    rw [f.right_comm, f.right_comm, hxright, hyright]
  have hlx : (flags B).left 0 (f.e 0 xE) = f.v 0 i := by
    change (flags B).data.left 0 (f.e 0 xE) = f.v 0 i
    rw [f.left_comm, hxleft]
    rfl
  have hly : (flags B).left 0 (f.e 0 yE) = f.v 0 j := by
    change (flags B).data.left 0 (f.e 0 yE) = f.v 0 j
    rw [f.left_comm, hyleft]
    rfl
  rw [← hlx, ← hly]
  exact flags_common_high_adj B _ _ hfy hr

private theorem adj_true_of_hom {n m : ℕ} (A : Adj n) (B : Adj m)
    (f : (flags A).data.Hom (flags B).data)
    (he : ∀ e, Function.Bijective (f.e e))
    (i j : Fin n) (hbit : A.bit i j = true) :
    B.bit (f.v 0 i) (f.v 0 j) = true := by
  by_cases hij : i.val < j.val
  · exact adj_true_of_hom_upper A B f he i j hij hbit
  · by_cases hji : j.val < i.val
    · have hbit' : A.bit j i = true := by
        rw [← A.symm i j]
        exact hbit
      have h := adj_true_of_hom_upper A B f he j i hji hbit'
      exact (B.symm (f.v 0 i) (f.v 0 j)).trans h
    · have hijEq : i = j := by
        apply Fin.ext
        omega
      subst j
      have : False := by simp [A.loopless i] at hbit
      exact False.elim this

/-- The two-level flag diagrams are isomorphic exactly when their positional graphs are. -/
theorem flags_iff {n m : ℕ} (A : Adj n) (B : Adj m) :
    IsoYes levels01 (flags A) (flags B) ↔ SameAdj A.bit B.bit := by
  constructor
  · intro hIso
    obtain ⟨f, hv, he⟩ := (isoYes_iff_bijective levels01 (flags A) (flags B)).1 hIso
    let p : Fin n ≃ Fin m := Equiv.ofBijective (f.v 0) (hv 0)
    refine ⟨p, ?_⟩
    intro i j
    have forward : A.bit i j = true → B.bit (p i) (p j) = true := by
      intro hbit
      exact adj_true_of_hom A B f he i j hbit
    let g := FiniteReebData.Hom.inv f hv he
    have hvg : ∀ i, Function.Bijective (g.v i) := by
      intro i
      exact (Equiv.ofBijective (f.v i) (hv i)).symm.bijective
    have heg : ∀ e, Function.Bijective (g.e e) := by
      intro e
      exact (Equiv.ofBijective (f.e e) (he e)).symm.bijective
    have backward : B.bit (p i) (p j) = true → A.bit i j = true := by
      intro hbit
      have h := adj_true_of_hom B A g heg (p i) (p j) hbit
      have hi : g.v 0 (p i) = i := by
        exact Equiv.ofBijective_symm_apply_apply _ (hv 0) i
      have hj : g.v 0 (p j) = j := by
        exact Equiv.ofBijective_symm_apply_apply _ (hv 0) j
      simpa [hi, hj] using h
    cases ha : A.bit i j <;> cases hb : B.bit (p i) (p j)
    · rfl
    · have h := backward hb
      simp_all
    · have h := forward ha
      simp_all
    · rfl
  · rintro ⟨p, h⟩
    apply (isoYes_iff_bijective levels01 (flags A) (flags B)).2
    refine ⟨flagsHomOfEquiv A B p h, ?_, ?_⟩
    · exact (flagsHomOfEquiv_bijective A B p h).1
    · exact (flagsHomOfEquiv_bijective A B p h).2

end TDA.Reeb.Complexity
