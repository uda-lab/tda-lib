import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Combinatorics.SimpleGraph.Acyclic

set_option autoImplicit false

/-!
# Connected components of a simple graph counted by their number of vertices

Let `H` be a simple graph on a vertex type `V`. Its connected components have pairwise disjoint
nonempty vertex sets `c.supp` that cover `V`. The number of components with exactly `k` vertices
is `componentCountOfSize H k`, and `treeComponentCountOfSize H k` counts those among them whose
induced graph `c.toSimpleGraph = H.induce c.supp` is a tree.

For a finite vertex type with `n` vertices every component has between `1` and `n` vertices.
Hence no component has `0` vertices or more than `n` vertices, the number of components is
`∑_{k=1}^{n} componentCountOfSize H k`, and counting vertices component by component gives
`∑_{k=1}^{n} k * componentCountOfSize H k = n`.

A vertex set `S` is the vertex set of a connected component exactly when the induced graph
`H.induce S` is connected (in particular `S` is nonempty) and no edge of `H` leaves `S`.
Consequently, `c ↦ c.supp` identifies the components with exactly `k` vertices with the
`k`-element vertex finsets `S` such that `H.induce S` is connected and no edge leaves `S`; the
tree components correspond to those `S` for which `H.induce S` is a tree. A general counting lemma
`ncard_connectedComponent_supp_eq_card_filter` handles an arbitrary extra predicate on the vertex
set of the component; `nonTreeComponentCountOfSize H k` counts the components with exactly `k`
vertices whose induced graph is not a tree.

Since the vertex sets of the components are disjoint, a graph on `n` vertices has at most
`n / (K + 1)` components with more than `K` vertices and at most one component with more than
`n / 2` vertices; hence its number of components is at most one plus the number of components
with at most `n / 2` vertices.
-/

namespace TDA.Simplicial.Graph

variable {V : Type*}

/-- The number of connected components of `H` with exactly `k` vertices, that is, the cardinality
of the set of components `c` with `c.supp.ncard = k`. The value is the junk value `0` when this
set is infinite; for `k = 0` it is `0` on a finite vertex type. -/
noncomputable def componentCountOfSize (H : SimpleGraph V) (k : ℕ) : ℕ :=
  {c : H.ConnectedComponent | c.supp.ncard = k}.ncard

/-- The number of connected components of `H` with exactly `k` vertices whose induced graph
`c.toSimpleGraph` is a tree (connected and acyclic). It is at most `componentCountOfSize H k` on a
finite vertex type. -/
noncomputable def treeComponentCountOfSize (H : SimpleGraph V) (k : ℕ) : ℕ :=
  {c : H.ConnectedComponent | c.supp.ncard = k ∧ c.toSimpleGraph.IsTree}.ncard

private theorem one_le_ncard_supp [Finite V] {H : SimpleGraph V} (c : H.ConnectedComponent) :
    1 ≤ c.supp.ncard :=
  (Set.ncard_pos (Set.toFinite _)).2 c.nonempty_supp

private theorem ncard_supp_le_card [Fintype V] {H : SimpleGraph V} (c : H.ConnectedComponent) :
    c.supp.ncard ≤ Fintype.card V :=
  (Set.ncard_le_card _).trans_eq Nat.card_eq_fintype_card

/-- On a finite vertex type, tree components with `k` vertices are among the components with `k`
vertices. -/
theorem treeComponentCountOfSize_le_componentCountOfSize [Finite V] (H : SimpleGraph V) (k : ℕ) :
    treeComponentCountOfSize H k ≤ componentCountOfSize H k :=
  Set.ncard_le_ncard (fun _ hc => hc.1) (Set.toFinite _)

/-- On a finite vertex type, no connected component has `0` vertices. -/
theorem componentCountOfSize_zero [Finite V] (H : SimpleGraph V) :
    componentCountOfSize H 0 = 0 := by
  have h : {c : H.ConnectedComponent | c.supp.ncard = 0} = ∅ :=
    Set.eq_empty_of_forall_notMem fun c hc => by
      have := one_le_ncard_supp c
      simp only [Set.mem_ofPred_eq] at hc
      omega
  rw [componentCountOfSize, h, Set.ncard_empty]

/-- On a finite vertex type with `Fintype.card V` vertices, no connected component has more than
`Fintype.card V` vertices. -/
theorem componentCountOfSize_eq_zero_of_lt [Fintype V] (H : SimpleGraph V) {k : ℕ}
    (hk : Fintype.card V < k) : componentCountOfSize H k = 0 := by
  have h : {c : H.ConnectedComponent | c.supp.ncard = k} = ∅ :=
    Set.eq_empty_of_forall_notMem fun c hc => by
      have := ncard_supp_le_card c
      simp only [Set.mem_ofPred_eq] at hc
      omega
  rw [componentCountOfSize, h, Set.ncard_empty]

/-- On a finite vertex type, the number of connected components of `H` is the sum over the
possible component sizes `1, …, Fintype.card V` of the number of components with that size. -/
theorem card_connectedComponent_eq_sum_componentCountOfSize [Fintype V] (H : SimpleGraph V) :
    Nat.card H.ConnectedComponent =
      ∑ k ∈ Finset.Icc 1 (Fintype.card V), componentCountOfSize H k := by
  classical
  have : Fintype H.ConnectedComponent := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card, ← Finset.card_univ,
    Finset.card_eq_sum_card_fiberwise (f := fun c : H.ConnectedComponent => c.supp.ncard)
      (t := Finset.Icc 1 (Fintype.card V))
      (fun c _ => Finset.mem_Icc.2 ⟨one_le_ncard_supp c, ncard_supp_le_card c⟩)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [componentCountOfSize, ← Set.ncard_coe_finset]
  congr 1
  ext c
  simp

/-- On a finite vertex type, the vertices are counted component by component:
`∑_{k=1}^{Fintype.card V} k * componentCountOfSize H k = Fintype.card V`. -/
theorem sum_mul_componentCountOfSize [Fintype V] (H : SimpleGraph V) :
    ∑ k ∈ Finset.Icc 1 (Fintype.card V), k * componentCountOfSize H k = Fintype.card V := by
  classical
  have : Fintype H.ConnectedComponent := Fintype.ofFinite _
  have hfiber : ∀ k : ℕ, componentCountOfSize H k =
      (Finset.univ.filter fun c : H.ConnectedComponent => c.supp.ncard = k).card := by
    intro k
    rw [componentCountOfSize, ← Set.ncard_coe_finset]
    congr 1
    ext c
    simp
  have hsum : ∑ k ∈ Finset.Icc 1 (Fintype.card V), k * componentCountOfSize H k =
      ∑ c : H.ConnectedComponent, c.supp.ncard := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (g := fun c : H.ConnectedComponent =>
      c.supp.ncard) (t := Finset.Icc 1 (Fintype.card V))
      (fun c _ => Finset.mem_Icc.2 ⟨one_le_ncard_supp c, ncard_supp_le_card c⟩)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hfiber k, mul_comm, ← smul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_congr rfl fun c hc => (Finset.mem_filter.1 hc).2.symm
  rw [hsum]
  have hcard : ∀ c : H.ConnectedComponent,
      c.supp.ncard = (Finset.univ.filter fun v : V => H.connectedComponentMk v = c).card := by
    intro c
    rw [← Set.ncard_coe_finset]
    congr 1
    ext v
    simp
  simp_rw [hcard]
  rw [← Finset.card_eq_sum_card_fiberwise (f := fun v : V => H.connectedComponentMk v)
    (s := Finset.univ) (t := Finset.univ) (fun _ _ => Finset.mem_univ _), Finset.card_univ]

/-- A walk in `H` starting in a vertex set `S` that no edge of `H` leaves stays in `S`. -/
private theorem mem_of_reachable {H : SimpleGraph V} {S : Set V}
    (hS : ∀ u ∈ S, ∀ v, H.Adj u v → v ∈ S) {u v : V} (hu : u ∈ S) (huv : H.Reachable u v) :
    v ∈ S := by
  obtain ⟨p⟩ := huv
  induction p with
  | nil => exact hu
  | cons h _ ih => exact ih (hS _ hu _ h)

/-- A vertex set `S` is the vertex set of a connected component of `H` if and only if the induced
graph `H.induce S` is connected (in particular `S` is nonempty) and no edge of `H` leaves `S`. -/
theorem exists_connectedComponent_supp_eq_iff (H : SimpleGraph V) (S : Set V) :
    (∃ c : H.ConnectedComponent, c.supp = S) ↔
      (H.induce S).Connected ∧ ∀ u ∈ S, ∀ v, H.Adj u v → v ∈ S := by
  constructor
  · rintro ⟨c, rfl⟩
    exact ⟨c.connected_toSimpleGraph, fun u hu v h => c.mem_supp_of_adj_mem_supp hu h⟩
  · rintro ⟨hconn, hS⟩
    obtain ⟨⟨u, hu⟩⟩ := hconn.nonempty
    refine ⟨H.connectedComponentMk u, Set.Subset.antisymm ?_ ?_⟩
    · intro v hv
      exact mem_of_reachable hS hu (SimpleGraph.ConnectedComponent.exact hv).symm
    · intro v hv
      exact SimpleGraph.ConnectedComponent.sound
        ((hconn.preconnected ⟨v, hv⟩ ⟨u, hu⟩).map (SimpleGraph.Embedding.induce S).toHom)

/-- A vertex set `S` is the vertex set of a connected component of `H` whose induced graph is a
tree if and only if the induced graph `H.induce S` is a tree and no edge of `H` leaves `S`. -/
theorem exists_connectedComponent_supp_eq_and_isTree_iff (H : SimpleGraph V) (S : Set V) :
    (∃ c : H.ConnectedComponent, c.supp = S ∧ c.toSimpleGraph.IsTree) ↔
      (H.induce S).IsTree ∧ ∀ u ∈ S, ∀ v, H.Adj u v → v ∈ S := by
  constructor
  · rintro ⟨c, rfl, ht⟩
    exact ⟨ht, fun u hu v h => c.mem_supp_of_adj_mem_supp hu h⟩
  · rintro ⟨ht, hS⟩
    obtain ⟨c, rfl⟩ := (exists_connectedComponent_supp_eq_iff H S).2 ⟨ht.connected, hS⟩
    exact ⟨c, rfl, ht⟩

/-- Let `P` be a predicate on vertex sets. On a finite vertex type, the number of connected
components `c` of `H` with exactly `k` vertices such that `P c.supp` holds equals the number of
`k`-element vertex finsets `S` with `H.induce S` connected, no edge of `H` leaving `S`, and
`P S`. The bijection is `c ↦ c.supp`. -/
theorem ncard_connectedComponent_supp_eq_card_filter [Fintype V] (H : SimpleGraph V) (k : ℕ)
    (P : Set V → Prop)
    [DecidablePred fun S : Finset V =>
      ((H.induce (S : Set V)).Connected ∧ ∀ u ∈ S, ∀ v, H.Adj u v → v ∈ S) ∧ P (S : Set V)] :
    {c : H.ConnectedComponent | c.supp.ncard = k ∧ P c.supp}.ncard =
      (((Finset.univ : Finset V).powersetCard k).filter fun S : Finset V =>
        ((H.induce (S : Set V)).Connected ∧ ∀ u ∈ S, ∀ v, H.Adj u v → v ∈ S) ∧
          P (S : Set V)).card := by
  rw [← Set.ncard_coe_finset]
  refine Set.ncard_congr (fun c _ => (Set.toFinite c.supp).toFinset) ?_ ?_ ?_
  · rintro c ⟨hk, hP⟩
    have hcoe : (((Set.toFinite c.supp).toFinset : Finset V) : Set V) = c.supp :=
      Set.Finite.coe_toFinset _
    have hcl := (exists_connectedComponent_supp_eq_iff H c.supp).1 ⟨c, rfl⟩
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_powersetCard]
    refine ⟨⟨Finset.subset_univ _, ?_⟩, ?_⟩
    · rw [← Set.ncard_eq_toFinset_card c.supp (Set.toFinite _)]
      exact hk
    · rw [hcoe]
      simp only [Set.Finite.mem_toFinset]
      exact ⟨hcl, hP⟩
  · intro a b _ _ hab
    exact SimpleGraph.ConnectedComponent.supp_injective (by simpa using hab)
  · intro S hS
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_powersetCard] at hS
    obtain ⟨⟨-, hcard⟩, hconn, hP⟩ := hS
    obtain ⟨c, hc⟩ := (exists_connectedComponent_supp_eq_iff H (S : Set V)).2 hconn
    refine ⟨c, ⟨?_, hc ▸ hP⟩, Finset.coe_injective (by simpa using hc)⟩
    rw [hc, Set.ncard_coe_finset]
    exact hcard

/-- On a finite vertex type, the number of connected components of `H` with exactly `k` vertices
equals the number of `k`-element vertex finsets `S` with `H.induce S` connected and no edge of `H`
leaving `S`. -/
theorem componentCountOfSize_eq_card_filter [Fintype V] (H : SimpleGraph V) (k : ℕ)
    [DecidablePred fun S : Finset V =>
      (H.induce (S : Set V)).Connected ∧ ∀ u ∈ S, ∀ v, H.Adj u v → v ∈ S] :
    componentCountOfSize H k =
      (((Finset.univ : Finset V).powersetCard k).filter fun S : Finset V =>
        (H.induce (S : Set V)).Connected ∧ ∀ u ∈ S, ∀ v, H.Adj u v → v ∈ S).card := by
  classical
  have h := ncard_connectedComponent_supp_eq_card_filter H k (fun _ => True)
  simp only [and_true] at h
  rw [componentCountOfSize]
  convert h using 2

/-- On a finite vertex type, the number of connected components of `H` with exactly `k` vertices
whose induced graph is a tree equals the number of `k`-element vertex finsets `S` with `H.induce S`
a tree and no edge of `H` leaving `S`. -/
theorem treeComponentCountOfSize_eq_card_filter [Fintype V] (H : SimpleGraph V) (k : ℕ)
    [DecidablePred fun S : Finset V =>
      (H.induce (S : Set V)).IsTree ∧ ∀ u ∈ S, ∀ v, H.Adj u v → v ∈ S] :
    treeComponentCountOfSize H k =
      (((Finset.univ : Finset V).powersetCard k).filter fun S : Finset V =>
        (H.induce (S : Set V)).IsTree ∧ ∀ u ∈ S, ∀ v, H.Adj u v → v ∈ S).card := by
  classical
  have h : treeComponentCountOfSize H k =
      (((Finset.univ : Finset V).powersetCard k).filter fun S : Finset V =>
        ((H.induce (S : Set V)).Connected ∧ ∀ u ∈ S, ∀ v, H.Adj u v → v ∈ S) ∧
          (H.induce (S : Set V)).IsTree).card :=
    ncard_connectedComponent_supp_eq_card_filter H k (fun S : Set V => (H.induce S).IsTree)
  rw [h]
  congr 1
  exact Finset.filter_congr fun S _ =>
    ⟨fun ⟨⟨_, hS⟩, ht⟩ => ⟨ht, hS⟩, fun ⟨ht, hS⟩ => ⟨⟨ht.connected, hS⟩, ht⟩⟩

/-- The number of connected components of `H` with exactly `k` vertices whose induced graph
`c.toSimpleGraph` is not a tree, that is, contains a cycle. On a finite vertex type it is
`componentCountOfSize H k - treeComponentCountOfSize H k`. -/
noncomputable def nonTreeComponentCountOfSize (H : SimpleGraph V) (k : ℕ) : ℕ :=
  {c : H.ConnectedComponent | c.supp.ncard = k ∧ ¬ c.toSimpleGraph.IsTree}.ncard

/-- On a finite vertex type, a connected component with exactly `k` vertices either induces a
tree or does not: the number of such components is the number of tree components plus the
number of non-tree components. -/
theorem componentCountOfSize_eq_treeComponentCountOfSize_add [Finite V] (H : SimpleGraph V)
    (k : ℕ) :
    componentCountOfSize H k =
      treeComponentCountOfSize H k + nonTreeComponentCountOfSize H k := by
  rw [componentCountOfSize, treeComponentCountOfSize, nonTreeComponentCountOfSize,
    ← Set.ncard_union_eq _ (Set.toFinite _) (Set.toFinite _)]
  · congr 1
    ext c
    simp only [Set.mem_ofPred_eq, Set.mem_union]
    tauto
  · rw [Set.disjoint_left]
    rintro c ⟨-, h1⟩ ⟨-, h2⟩
    exact h2 h1

/-- On a finite vertex type, the number of connected components of `H` with exactly `k`
vertices whose induced graph is not a tree equals the number of `k`-element vertex finsets `S`
with `H.induce S` connected, no edge of `H` leaving `S`, and `H.induce S` not a tree. -/
theorem nonTreeComponentCountOfSize_eq_card_filter [Fintype V] (H : SimpleGraph V) (k : ℕ)
    [DecidablePred fun S : Finset V =>
      ((H.induce (S : Set V)).Connected ∧ ∀ u ∈ S, ∀ v, H.Adj u v → v ∈ S) ∧
        ¬ (H.induce (S : Set V)).IsTree] :
    nonTreeComponentCountOfSize H k =
      (((Finset.univ : Finset V).powersetCard k).filter fun S : Finset V =>
        ((H.induce (S : Set V)).Connected ∧ ∀ u ∈ S, ∀ v, H.Adj u v → v ∈ S) ∧
          ¬ (H.induce (S : Set V)).IsTree).card :=
  ncard_connectedComponent_supp_eq_card_filter H k fun S => ¬ (H.induce S).IsTree

/-- On a finite vertex type with `n` vertices and for every `K`, the number of connected
components is the number of components with at most `K` vertices plus the number of components
with more than `K` vertices. For `K ≥ n` the second sum is empty and the extra terms of the
first are zero. -/
theorem card_connectedComponent_eq_sum_Icc_add_sum_Ioc [Fintype V] (H : SimpleGraph V)
    (K : ℕ) :
    Nat.card H.ConnectedComponent =
      ∑ k ∈ Finset.Icc 1 K, componentCountOfSize H k +
        ∑ k ∈ Finset.Ioc K (Fintype.card V), componentCountOfSize H k := by
  rw [card_connectedComponent_eq_sum_componentCountOfSize]
  rcases le_total K (Fintype.card V) with h | h
  · rw [← Finset.sum_union]
    · congr 1
      ext k
      simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]
      omega
    · rw [Finset.disjoint_left]
      intro k hk hk'
      simp only [Finset.mem_Icc, Finset.mem_Ioc] at hk hk'
      omega
  · rw [Finset.Ioc_eq_empty (by omega), Finset.sum_empty, add_zero]
    refine Finset.sum_subset (Finset.Icc_subset_Icc_right h) fun k hk hk' => ?_
    apply componentCountOfSize_eq_zero_of_lt
    simp only [Finset.mem_Icc] at hk hk'
    omega

/-- On a finite vertex type with `n` vertices, the components with more than `K` vertices are
at most `n / (K + 1)` in number: `(K + 1)` times their number is at most `n`, because their
vertex sets are disjoint. -/
theorem succ_mul_sum_Ioc_componentCountOfSize_le [Fintype V] (H : SimpleGraph V) (K : ℕ) :
    (K + 1) * ∑ k ∈ Finset.Ioc K (Fintype.card V), componentCountOfSize H k ≤
      Fintype.card V := by
  calc (K + 1) * ∑ k ∈ Finset.Ioc K (Fintype.card V), componentCountOfSize H k
      = ∑ k ∈ Finset.Ioc K (Fintype.card V), (K + 1) * componentCountOfSize H k :=
        Finset.mul_sum _ _ _
    _ ≤ ∑ k ∈ Finset.Ioc K (Fintype.card V), k * componentCountOfSize H k :=
        Finset.sum_le_sum fun k hk => Nat.mul_le_mul_right _ (Finset.mem_Ioc.1 hk).1
    _ ≤ ∑ k ∈ Finset.Icc 1 (Fintype.card V), k * componentCountOfSize H k :=
        Finset.sum_le_sum_of_subset fun k hk => by
          simp only [Finset.mem_Ioc, Finset.mem_Icc] at hk ⊢
          omega
    _ = Fintype.card V := sum_mul_componentCountOfSize H

/-- On a finite vertex type with `n` vertices, at most one connected component has more than
`n / 2` vertices (that is, `n < 2 * k` for its number `k` of vertices). -/
theorem sum_componentCountOfSize_of_card_lt_two_mul_le_one [Fintype V] (H : SimpleGraph V) :
    ∑ k ∈ (Finset.Icc 1 (Fintype.card V)).filter (fun k => Fintype.card V < 2 * k),
      componentCountOfSize H k ≤ 1 := by
  by_contra hcon
  have h1 : (Fintype.card V + 1) *
      ∑ k ∈ (Finset.Icc 1 (Fintype.card V)).filter (fun k => Fintype.card V < 2 * k),
        componentCountOfSize H k ≤ 2 * Fintype.card V := by
    calc (Fintype.card V + 1) *
        ∑ k ∈ (Finset.Icc 1 (Fintype.card V)).filter (fun k => Fintype.card V < 2 * k),
          componentCountOfSize H k
        = ∑ k ∈ (Finset.Icc 1 (Fintype.card V)).filter (fun k => Fintype.card V < 2 * k),
            (Fintype.card V + 1) * componentCountOfSize H k := Finset.mul_sum _ _ _
      _ ≤ ∑ k ∈ (Finset.Icc 1 (Fintype.card V)).filter (fun k => Fintype.card V < 2 * k),
            2 * (k * componentCountOfSize H k) :=
          Finset.sum_le_sum fun k hk => by
            have hk' := (Finset.mem_filter.1 hk).2
            rw [← mul_assoc]
            exact Nat.mul_le_mul_right _ (by omega)
      _ ≤ ∑ k ∈ Finset.Icc 1 (Fintype.card V), 2 * (k * componentCountOfSize H k) :=
          Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      _ = 2 * Fintype.card V := by
          rw [← Finset.mul_sum, sum_mul_componentCountOfSize]
  have h2 : 2 ≤ ∑ k ∈ (Finset.Icc 1 (Fintype.card V)).filter
      (fun k => Fintype.card V < 2 * k), componentCountOfSize H k := by omega
  have h3 := Nat.mul_le_mul_left (Fintype.card V + 1) h2
  omega

/-- On a finite vertex type with `n` vertices, the number of connected components is at most
one plus the number of components with at most `n / 2` vertices (`2 * k ≤ n`). -/
theorem card_connectedComponent_le_one_add_sum [Fintype V] (H : SimpleGraph V) :
    Nat.card H.ConnectedComponent ≤
      1 + ∑ k ∈ (Finset.Icc 1 (Fintype.card V)).filter (fun k => 2 * k ≤ Fintype.card V),
        componentCountOfSize H k := by
  have h := sum_componentCountOfSize_of_card_lt_two_mul_le_one H
  rw [card_connectedComponent_eq_sum_componentCountOfSize,
    ← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 (Fintype.card V))
      (fun k => 2 * k ≤ Fintype.card V)]
  simp only [not_le]
  omega

end TDA.Simplicial.Graph
