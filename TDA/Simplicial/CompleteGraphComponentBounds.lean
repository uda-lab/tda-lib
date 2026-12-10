import TDA.Simplicial.CompleteGraphTreeComponents

set_option autoImplicit false

/-!
# Union bounds for the components of the threshold graph of a complete graph

Let the edges of the complete graph on a finite vertex type `V` with `n` vertices carry
independent uniform `[0,1]` weights (`uniformWeightMeasure` on the edge subtype of
`⊤ : SimpleGraph V`), let `p ∈ [0,1]`, and let the threshold graph keep all vertices and the
edges of weight `≤ p`. Write `κ` for its number of connected components.

For a set `S` of `k ≥ 1` vertices, `S` is the vertex set of a connected component only if the
`k - 1` edges of some labelled tree on `S` are present and the `k (n - k)` edges with exactly
one endpoint in `S` are absent, and it is the vertex set of a component that is not a tree only
if some `k` edges inside `S` are present. Union bounds over the trees and over the `k`-element
edge sets give the expected numbers of components and of non-tree components with exactly `k`
vertices (`integral_componentCountOfSize_weightThresholdGraph_top_le`,
`integral_nonTreeComponentCountOfSize_weightThresholdGraph_top_le`).

Three consequences for the expected component excess `E[κ - 1]`, with the subtraction of one
kept throughout. By the exact decomposition `integral_thresholdComponentExcess_top_sub_sum_eq`
(non-tree components with at most `K` vertices, plus components with more than `K` vertices,
minus one), it is within
`1 + n / (K + 1) + ∑_{k ≤ K} binom(n, k) binom(binom(k, 2), k) p ^ k` of the sum over
`1 ≤ k ≤ K` of the expected numbers of `k`-vertex tree components
(`abs_integral_thresholdComponentExcess_top_sub_sum_le`), and within the same bound of the
expected number of tree components of all sizes
(`abs_integral_thresholdComponentExcess_top_sub_sum_card_le`); the expected number of tree
components with more than `K` vertices is at most `n / (K + 1)`
(`sum_Ioc_expectedTreeComponentCount_le`); and, since at most one component has more than
`n / 2` vertices, `E[κ - 1]` is at most the union bound for the components with at most `n / 2`
vertices (`integral_thresholdComponentExcess_top_le_sum`).
-/

namespace TDA.Simplicial.Graph

open MeasureTheory

variable {V : Type*}

/-- For a simple graph `G` with a finite edge type and every real `p`, every real function of
the threshold graph `weightThresholdGraph G ω p` (all vertices, edges of weight `≤ p`) is
integrable under `uniformWeightMeasure G.edgeSet`: it is a function of the threshold edge
pattern. -/
theorem integrable_comp_weightThresholdGraph (G : SimpleGraph V) [Fintype G.edgeSet]
    (f : SimpleGraph V → ℝ) (p : ℝ) :
    Integrable (fun ω : G.edgeSet → ℝ => f (weightThresholdGraph G ω p))
      (uniformWeightMeasure G.edgeSet) := by
  simp_rw [weightThresholdGraph_eq_acceptedGraph_thresholdEdgePattern]
  exact integrable_comp_thresholdEdgePattern (fun A => f (acceptedGraph G A)) p

/-- An edge of the complete graph on the vertices of `S` is an edge of the spanning subgraph on
the edge set `B` exactly when it belongs to `B`. -/
theorem val_mem_edgeSet_acceptedGraph_top_iff (S : Finset V)
    (B : Finset (⊤ : SimpleGraph ↥S).edgeSet) (e : (⊤ : SimpleGraph ↥S).edgeSet) :
    e.val ∈ (acceptedGraph ⊤ B).edgeSet ↔ e ∈ B := by
  rw [← completeGraphEdgeSetEquiv_apply, ← mem_completeGraphEdgeSetEquiv_symm,
    Equiv.symm_apply_apply]

/-- Let the edges of the complete graph on a finite vertex type `V` carry independent uniform
`[0,1]` weights, and let `p ∈ [0,1]` (endpoints included). For a nonempty set `S` of `k`
vertices, the probability that the threshold graph (edges of weight `≤ p`) induces a connected
graph on `S` and has no edge leaving `S`, that is, that `S` is the vertex set of a connected
component, is at most `k ^ (k - 2) * p ^ (k - 1) * (1 - p) ^ (k * (|V| - k))`: the induced
graph contains one of the `k ^ (k - 2)` labelled trees on `S`, whose `k - 1` edges are present,
and the `k * (|V| - k)` edges with exactly one endpoint in `S` are absent (union bound over the
trees). -/
theorem uniformWeightMeasure_real_connected_induce_weightThresholdGraph_top_le [Fintype V]
    [Fintype (⊤ : SimpleGraph V).edgeSet] (S : Finset V) (hS : 1 ≤ S.card) {p : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    (uniformWeightMeasure (⊤ : SimpleGraph V).edgeSet).real
        {ω | ((weightThresholdGraph (⊤ : SimpleGraph V) ω p).induce (S : Set V)).Connected ∧
          ∀ u ∈ S, ∀ v, (weightThresholdGraph (⊤ : SimpleGraph V) ω p).Adj u v → v ∈ S} ≤
      ((S.card ^ (S.card - 2) : ℕ) : ℝ) *
        (p ^ (S.card - 1) * (1 - p) ^ (S.card * (Fintype.card V - S.card))) := by
  classical
  have : Fintype (⊤ : SimpleGraph ↥S).edgeSet := Fintype.ofFinite _
  let trees : Finset (Finset (⊤ : SimpleGraph ↥S).edgeSet) :=
    Finset.univ.filter fun B => (acceptedGraph ⊤ B).IsTree
  have htrees : trees.card = S.card ^ (S.card - 2) := by
    rw [← cayleyTree_completeGraphEdgeSet_count S rfl hS, Nat.card_eq_fintype_card,
      Fintype.card_subtype]
  have hsub : {ω : (⊤ : SimpleGraph V).edgeSet → ℝ |
        ((weightThresholdGraph (⊤ : SimpleGraph V) ω p).induce (S : Set V)).Connected ∧
          ∀ u ∈ S, ∀ v, (weightThresholdGraph (⊤ : SimpleGraph V) ω p).Adj u v → v ∈ S} ⊆
      ⋃ B ∈ trees, {ω | B.map (completeGraphEdgeEmbedding S) ⊆ thresholdEdgePattern ω p ∧
        Disjoint (completeGraphCrossEdges S) (thresholdEdgePattern ω p)} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, weightThresholdGraph_eq_acceptedGraph_thresholdEdgePattern,
      induce_acceptedGraph_top, ← disjoint_completeGraphCrossEdges_iff] at hω
    obtain ⟨hconn, hcross⟩ := hω
    obtain ⟨T, hT, htree⟩ := hconn.exists_isTree_le
    refine Set.mem_iUnion₂.2 ⟨(completeGraphEdgeSetEquiv S).symm T, ?_, ?_, hcross⟩
    · simp only [trees, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [← completeGraphEdgeSetEquiv_apply, Equiv.apply_symm_apply]
      exact htree
    · intro e he
      obtain ⟨e', he', rfl⟩ := Finset.mem_map.1 he
      rw [mem_completeGraphEdgeSetEquiv_symm] at he'
      exact (mem_restrictEdgePattern S _ e').1
        ((val_mem_edgeSet_acceptedGraph_top_iff S _ e').1 (SimpleGraph.edgeSet_mono hT he'))
  calc (uniformWeightMeasure (⊤ : SimpleGraph V).edgeSet).real
        {ω | ((weightThresholdGraph (⊤ : SimpleGraph V) ω p).induce (S : Set V)).Connected ∧
          ∀ u ∈ S, ∀ v, (weightThresholdGraph (⊤ : SimpleGraph V) ω p).Adj u v → v ∈ S}
      ≤ (uniformWeightMeasure (⊤ : SimpleGraph V).edgeSet).real
          (⋃ B ∈ trees, {ω | B.map (completeGraphEdgeEmbedding S) ⊆ thresholdEdgePattern ω p ∧
            Disjoint (completeGraphCrossEdges S) (thresholdEdgePattern ω p)}) :=
        measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ ∑ B ∈ trees, (uniformWeightMeasure (⊤ : SimpleGraph V).edgeSet).real
          {ω | B.map (completeGraphEdgeEmbedding S) ⊆ thresholdEdgePattern ω p ∧
            Disjoint (completeGraphCrossEdges S) (thresholdEdgePattern ω p)} :=
        measureReal_biUnion_finset_le _ _
    _ = ∑ _B ∈ trees,
          p ^ (S.card - 1) * (1 - p) ^ (S.card * (Fintype.card V - S.card)) := by
        refine Finset.sum_congr rfl fun B hB => ?_
        have hcard : B.card = S.card - 1 := by
          have := card_of_isTree_acceptedGraph_top S B (Finset.mem_filter.1 hB).2
          omega
        rw [uniformWeightMeasure_real_thresholdEdgePattern_cylinder _ _
          (disjoint_map_completeGraphEdgeEmbedding_crossEdges S B) hp, Finset.card_map,
          card_completeGraphCrossEdges, hcard]
    _ = _ := by rw [Finset.sum_const, htrees, nsmul_eq_mul]

/-- Let the edges of the complete graph on `V` carry independent uniform `[0,1]` weights, and
let `p ∈ [0,1]` (endpoints included). For a set `S` of `k` vertices, the probability that the
threshold graph (edges of weight `≤ p`) induces on `S` a connected graph that is not a tree is
at most `binom(binom(k, 2), k) * p ^ k`: such a graph has at least `k` edges, so some `k` of
the `binom(k, 2)` edges inside `S` are present (union bound over the `k`-element edge sets).
When `binom(k, 2) < k`, that is for `k = 1` and `k = 2`, the bound is `0`. -/
theorem uniformWeightMeasure_real_connected_not_isTree_induce_weightThresholdGraph_top_le
    [Fintype (⊤ : SimpleGraph V).edgeSet] (S : Finset V) {p : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    (uniformWeightMeasure (⊤ : SimpleGraph V).edgeSet).real
        {ω | ((weightThresholdGraph (⊤ : SimpleGraph V) ω p).induce (S : Set V)).Connected ∧
          ¬ ((weightThresholdGraph (⊤ : SimpleGraph V) ω p).induce (S : Set V)).IsTree} ≤
      (((S.card.choose 2).choose S.card : ℕ) : ℝ) * p ^ S.card := by
  classical
  have : Fintype (⊤ : SimpleGraph ↥S).edgeSet := Fintype.ofFinite _
  have hsub : {ω : (⊤ : SimpleGraph V).edgeSet → ℝ |
        ((weightThresholdGraph (⊤ : SimpleGraph V) ω p).induce (S : Set V)).Connected ∧
          ¬ ((weightThresholdGraph (⊤ : SimpleGraph V) ω p).induce (S : Set V)).IsTree} ⊆
      ⋃ B ∈ (Finset.univ : Finset (⊤ : SimpleGraph ↥S).edgeSet).powersetCard S.card,
        {ω | B.map (completeGraphEdgeEmbedding S) ⊆ thresholdEdgePattern ω p ∧
          Disjoint (∅ : Finset (⊤ : SimpleGraph V).edgeSet) (thresholdEdgePattern ω p)} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, weightThresholdGraph_eq_acceptedGraph_thresholdEdgePattern,
      induce_acceptedGraph_top] at hω
    obtain ⟨hconn, hnot⟩ := hω
    have hcard : S.card ≤ (restrictEdgePattern S (thresholdEdgePattern ω p)).card := by
      have h1 : Nat.card ↥S ≤ Nat.card
          (acceptedGraph ⊤ (restrictEdgePattern S (thresholdEdgePattern ω p))).edgeSet + 1 :=
        hconn.card_vert_le_card_edgeSet_add_one
      have h2 : ¬ (Nat.card
          (acceptedGraph ⊤ (restrictEdgePattern S (thresholdEdgePattern ω p))).edgeSet + 1 =
            Nat.card ↥S) :=
        fun h => hnot (SimpleGraph.isTree_iff_connected_and_card.2 ⟨hconn, h⟩)
      rw [acceptedGraph_card_edgeSet, Nat.card_eq_fintype_card, Fintype.card_coe] at h1 h2
      omega
    obtain ⟨B, hBsub, hBcard⟩ := Finset.exists_subset_card_eq hcard
    refine Set.mem_iUnion₂.2 ⟨B, Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, hBcard⟩,
      ?_, Finset.disjoint_empty_left _⟩
    intro e he
    obtain ⟨e', he', rfl⟩ := Finset.mem_map.1 he
    exact (mem_restrictEdgePattern S _ e').1 (hBsub he')
  calc (uniformWeightMeasure (⊤ : SimpleGraph V).edgeSet).real
        {ω | ((weightThresholdGraph (⊤ : SimpleGraph V) ω p).induce (S : Set V)).Connected ∧
          ¬ ((weightThresholdGraph (⊤ : SimpleGraph V) ω p).induce (S : Set V)).IsTree}
      ≤ (uniformWeightMeasure (⊤ : SimpleGraph V).edgeSet).real
          (⋃ B ∈ (Finset.univ : Finset (⊤ : SimpleGraph ↥S).edgeSet).powersetCard S.card,
            {ω | B.map (completeGraphEdgeEmbedding S) ⊆ thresholdEdgePattern ω p ∧
              Disjoint (∅ : Finset (⊤ : SimpleGraph V).edgeSet)
                (thresholdEdgePattern ω p)}) :=
        measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ ∑ B ∈ (Finset.univ : Finset (⊤ : SimpleGraph ↥S).edgeSet).powersetCard S.card,
          (uniformWeightMeasure (⊤ : SimpleGraph V).edgeSet).real
            {ω | B.map (completeGraphEdgeEmbedding S) ⊆ thresholdEdgePattern ω p ∧
              Disjoint (∅ : Finset (⊤ : SimpleGraph V).edgeSet)
                (thresholdEdgePattern ω p)} :=
        measureReal_biUnion_finset_le _ _
    _ = ∑ _B ∈ (Finset.univ : Finset (⊤ : SimpleGraph ↥S).edgeSet).powersetCard S.card,
          p ^ S.card := by
        refine Finset.sum_congr rfl fun B hB => ?_
        rw [uniformWeightMeasure_real_thresholdEdgePattern_cylinder _ _
          (Finset.disjoint_empty_right _) hp, Finset.card_map,
          (Finset.mem_powersetCard.1 hB).2, Finset.card_empty, pow_zero, mul_one]
    _ = _ := by
        rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
          ← Nat.card_eq_fintype_card, natCard_edgeSet_top_coe, nsmul_eq_mul]

/-- Let the edges of the complete graph on a finite vertex type `V` with `n` vertices carry
independent uniform `[0,1]` weights, let `p ∈ [0,1]` (endpoints included) and `k ≥ 1`. The
expected number of connected components with exactly `k` vertices of the threshold graph
(edges of weight `≤ p`) is at most
`binom(n, k) * k ^ (k - 2) * p ^ (k - 1) * (1 - p) ^ (k * (n - k))`. -/
theorem integral_componentCountOfSize_weightThresholdGraph_top_le [Fintype V]
    [Fintype (⊤ : SimpleGraph V).edgeSet] {k : ℕ} (hk : 1 ≤ k) {p : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    ∫ ω, (componentCountOfSize (weightThresholdGraph (⊤ : SimpleGraph V) ω p) k : ℝ)
        ∂uniformWeightMeasure (⊤ : SimpleGraph V).edgeSet ≤
      ((Fintype.card V).choose k : ℝ) * ((k ^ (k - 2) : ℕ) : ℝ) *
        (p ^ (k - 1) * (1 - p) ^ (k * (Fintype.card V - k))) := by
  classical
  have hcount : ∀ ω : (⊤ : SimpleGraph V).edgeSet → ℝ,
      componentCountOfSize (weightThresholdGraph (⊤ : SimpleGraph V) ω p) k =
        (((Finset.univ : Finset V).powersetCard k).filter fun S : Finset V =>
          ((acceptedGraph (⊤ : SimpleGraph V) (thresholdEdgePattern ω p)).induce
              (S : Set V)).Connected ∧
            ∀ u ∈ S, ∀ v,
              (acceptedGraph (⊤ : SimpleGraph V) (thresholdEdgePattern ω p)).Adj u v →
                v ∈ S).card := by
    intro ω
    rw [componentCountOfSize_eq_card_filter,
      weightThresholdGraph_eq_acceptedGraph_thresholdEdgePattern]
  simp_rw [hcount]
  rw [integral_card_filter_thresholdEdgePattern ((Finset.univ : Finset V).powersetCard k)
    (fun S A => ((acceptedGraph (⊤ : SimpleGraph V) A).induce (S : Set V)).Connected ∧
      ∀ u ∈ S, ∀ v, (acceptedGraph (⊤ : SimpleGraph V) A).Adj u v → v ∈ S) p]
  have hterm : ∀ S ∈ (Finset.univ : Finset V).powersetCard k,
      (uniformWeightMeasure (⊤ : SimpleGraph V).edgeSet).real
          {ω | ((acceptedGraph (⊤ : SimpleGraph V) (thresholdEdgePattern ω p)).induce
              (S : Set V)).Connected ∧
            ∀ u ∈ S, ∀ v,
              (acceptedGraph (⊤ : SimpleGraph V) (thresholdEdgePattern ω p)).Adj u v →
                v ∈ S} ≤
        ((k ^ (k - 2) : ℕ) : ℝ) *
          (p ^ (k - 1) * (1 - p) ^ (k * (Fintype.card V - k))) := by
    intro S hS
    have hcard : S.card = k := (Finset.mem_powersetCard.1 hS).2
    have h := uniformWeightMeasure_real_connected_induce_weightThresholdGraph_top_le S
      (hcard ▸ hk) hp
    simp_rw [weightThresholdGraph_eq_acceptedGraph_thresholdEdgePattern, hcard] at h
    exact h
  refine (Finset.sum_le_sum hterm).trans_eq ?_
  rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, nsmul_eq_mul, mul_assoc]

/-- Let the edges of the complete graph on a finite vertex type `V` with `n` vertices carry
independent uniform `[0,1]` weights and let `p ∈ [0,1]` (endpoints included). For every `k`,
the expected number of connected components with exactly `k` vertices of the threshold graph
(edges of weight `≤ p`) whose induced graph is not a tree is at most
`binom(n, k) * binom(binom(k, 2), k) * p ^ k`. -/
theorem integral_nonTreeComponentCountOfSize_weightThresholdGraph_top_le [Fintype V]
    [Fintype (⊤ : SimpleGraph V).edgeSet] (k : ℕ) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    ∫ ω, (nonTreeComponentCountOfSize (weightThresholdGraph (⊤ : SimpleGraph V) ω p) k : ℝ)
        ∂uniformWeightMeasure (⊤ : SimpleGraph V).edgeSet ≤
      ((Fintype.card V).choose k : ℝ) * (((k.choose 2).choose k : ℕ) : ℝ) * p ^ k := by
  classical
  have hcount : ∀ ω : (⊤ : SimpleGraph V).edgeSet → ℝ,
      nonTreeComponentCountOfSize (weightThresholdGraph (⊤ : SimpleGraph V) ω p) k =
        (((Finset.univ : Finset V).powersetCard k).filter fun S : Finset V =>
          (((acceptedGraph (⊤ : SimpleGraph V) (thresholdEdgePattern ω p)).induce
              (S : Set V)).Connected ∧
            ∀ u ∈ S, ∀ v,
              (acceptedGraph (⊤ : SimpleGraph V) (thresholdEdgePattern ω p)).Adj u v →
                v ∈ S) ∧
            ¬ ((acceptedGraph (⊤ : SimpleGraph V) (thresholdEdgePattern ω p)).induce
              (S : Set V)).IsTree).card := by
    intro ω
    rw [nonTreeComponentCountOfSize_eq_card_filter,
      weightThresholdGraph_eq_acceptedGraph_thresholdEdgePattern]
  simp_rw [hcount]
  rw [integral_card_filter_thresholdEdgePattern ((Finset.univ : Finset V).powersetCard k)
    (fun S A => (((acceptedGraph (⊤ : SimpleGraph V) A).induce (S : Set V)).Connected ∧
      ∀ u ∈ S, ∀ v, (acceptedGraph (⊤ : SimpleGraph V) A).Adj u v → v ∈ S) ∧
        ¬ ((acceptedGraph (⊤ : SimpleGraph V) A).induce (S : Set V)).IsTree) p]
  have hterm : ∀ S ∈ (Finset.univ : Finset V).powersetCard k,
      (uniformWeightMeasure (⊤ : SimpleGraph V).edgeSet).real
          {ω | (((acceptedGraph (⊤ : SimpleGraph V) (thresholdEdgePattern ω p)).induce
              (S : Set V)).Connected ∧
            ∀ u ∈ S, ∀ v,
              (acceptedGraph (⊤ : SimpleGraph V) (thresholdEdgePattern ω p)).Adj u v →
                v ∈ S) ∧
            ¬ ((acceptedGraph (⊤ : SimpleGraph V) (thresholdEdgePattern ω p)).induce
              (S : Set V)).IsTree} ≤
        (((k.choose 2).choose k : ℕ) : ℝ) * p ^ k := by
    intro S hS
    have hcard : S.card = k := (Finset.mem_powersetCard.1 hS).2
    have h := uniformWeightMeasure_real_connected_not_isTree_induce_weightThresholdGraph_top_le
      S hp
    simp_rw [weightThresholdGraph_eq_acceptedGraph_thresholdEdgePattern, hcard] at h
    refine (measureReal_mono ?_ (measure_ne_top _ _)).trans h
    rintro ω ⟨⟨hconn, -⟩, hnot⟩
    exact ⟨hconn, hnot⟩
  refine (Finset.sum_le_sum hterm).trans_eq ?_
  rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, nsmul_eq_mul, mul_assoc]

/-- On a finite vertex type with `n` vertices, the number of connected components with more
than `K` vertices is at most `n / (K + 1)`, as real numbers. -/
theorem sum_Ioc_componentCountOfSize_le_div [Fintype V] (H : SimpleGraph V) (K : ℕ) :
    ((∑ k ∈ Finset.Ioc K (Fintype.card V), componentCountOfSize H k : ℕ) : ℝ) ≤
      (Fintype.card V : ℝ) / ((K : ℝ) + 1) := by
  rw [le_div_iff₀ (by positivity)]
  have h := succ_mul_sum_Ioc_componentCountOfSize_le H K
  have h' : ((K + 1 : ℕ) : ℝ) *
      ((∑ k ∈ Finset.Ioc K (Fintype.card V), componentCountOfSize H k : ℕ) : ℝ) ≤
        (Fintype.card V : ℝ) := by exact_mod_cast h
  push_cast at h' ⊢
  linarith

/-- For a simple graph on a nonempty finite vertex type with independent uniform `[0,1]` edge
weights and every real `p`, the expected threshold component excess (number of connected
components of the threshold graph minus one) is nonnegative. -/
theorem integral_thresholdComponentExcess_nonneg [Fintype V] [Nonempty V] (G : SimpleGraph V)
    [Fintype G.edgeSet] (p : ℝ) :
    0 ≤ ∫ ω, thresholdComponentExcess G ω p ∂uniformWeightMeasure G.edgeSet :=
  integral_nonneg fun ω => thresholdComponentExcess_nonneg G ω p

/-- **Exact decomposition of the expected component excess.** Let the edges of the complete
graph on a finite vertex type `V` with `n` vertices carry independent uniform `[0,1]` weights,
let `p ∈ [0,1]` (endpoints included) and let `K` be a natural number. The expected threshold
component excess `E[κ - 1]` (number of connected components of the threshold graph, edges of
weight `≤ p`, minus one) minus `∑_{1 ≤ k ≤ K} expectedTreeComponentCount n k p` equals the
expected number of components with at most `K` vertices whose induced graph is not a tree,
plus the expected number of components with more than `K` vertices, minus one. For `K ≥ n`
the second term vanishes and the right-hand side is the expected number of non-tree
components minus one. -/
theorem integral_thresholdComponentExcess_top_sub_sum_eq [Fintype V]
    [Fintype (⊤ : SimpleGraph V).edgeSet] (K : ℕ) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    ∫ ω, thresholdComponentExcess (⊤ : SimpleGraph V) ω p
        ∂uniformWeightMeasure (⊤ : SimpleGraph V).edgeSet -
      ∑ k ∈ Finset.Icc 1 K, expectedTreeComponentCount (Fintype.card V) k p =
      ∑ k ∈ Finset.Icc 1 K,
          ∫ ω, (nonTreeComponentCountOfSize
            (weightThresholdGraph (⊤ : SimpleGraph V) ω p) k : ℝ)
            ∂uniformWeightMeasure (⊤ : SimpleGraph V).edgeSet +
        ∫ ω, ((∑ k ∈ Finset.Ioc K (Fintype.card V),
          componentCountOfSize (weightThresholdGraph (⊤ : SimpleGraph V) ω p) k : ℕ) : ℝ)
          ∂uniformWeightMeasure (⊤ : SimpleGraph V).edgeSet - 1 := by
  have hpoint : ∀ ω : (⊤ : SimpleGraph V).edgeSet → ℝ,
      thresholdComponentExcess (⊤ : SimpleGraph V) ω p =
        ∑ k ∈ Finset.Icc 1 K,
            (treeComponentCountOfSize (weightThresholdGraph (⊤ : SimpleGraph V) ω p) k : ℝ) +
          (∑ k ∈ Finset.Icc 1 K,
              (nonTreeComponentCountOfSize (weightThresholdGraph (⊤ : SimpleGraph V) ω p) k : ℝ) +
            ((∑ k ∈ Finset.Ioc K (Fintype.card V),
              componentCountOfSize (weightThresholdGraph (⊤ : SimpleGraph V) ω p) k : ℕ) : ℝ)) -
          1 := by
    intro ω
    have hN : Nat.card (weightThresholdGraph (⊤ : SimpleGraph V) ω p).ConnectedComponent =
        ∑ k ∈ Finset.Icc 1 K,
            treeComponentCountOfSize (weightThresholdGraph (⊤ : SimpleGraph V) ω p) k +
          (∑ k ∈ Finset.Icc 1 K,
              nonTreeComponentCountOfSize (weightThresholdGraph (⊤ : SimpleGraph V) ω p) k +
            ∑ k ∈ Finset.Ioc K (Fintype.card V),
              componentCountOfSize (weightThresholdGraph (⊤ : SimpleGraph V) ω p) k) := by
      rw [card_connectedComponent_eq_sum_Icc_add_sum_Ioc _ K, ← add_assoc,
        ← Finset.sum_add_distrib]
      congr 1
      exact Finset.sum_congr rfl fun k _ =>
        componentCountOfSize_eq_treeComponentCountOfSize_add _ k
    rw [thresholdComponentExcess, hN]
    push_cast
    ring
  have hτ : ∀ k ∈ Finset.Icc 1 K,
      ∫ ω, (treeComponentCountOfSize (weightThresholdGraph (⊤ : SimpleGraph V) ω p) k : ℝ)
          ∂uniformWeightMeasure (⊤ : SimpleGraph V).edgeSet =
        expectedTreeComponentCount (Fintype.card V) k p := fun k hk =>
    integral_treeComponentCountOfSize_weightThresholdGraph_top (Finset.mem_Icc.1 hk).1 hp
  have hiτ : ∀ k : ℕ, Integrable (fun ω : (⊤ : SimpleGraph V).edgeSet → ℝ =>
      (treeComponentCountOfSize (weightThresholdGraph (⊤ : SimpleGraph V) ω p) k : ℝ))
      (uniformWeightMeasure (⊤ : SimpleGraph V).edgeSet) := fun k =>
    integrable_comp_weightThresholdGraph ⊤ (fun H => (treeComponentCountOfSize H k : ℝ)) p
  have hiν : ∀ k : ℕ, Integrable (fun ω : (⊤ : SimpleGraph V).edgeSet → ℝ =>
      (nonTreeComponentCountOfSize (weightThresholdGraph (⊤ : SimpleGraph V) ω p) k : ℝ))
      (uniformWeightMeasure (⊤ : SimpleGraph V).edgeSet) := fun k =>
    integrable_comp_weightThresholdGraph ⊤ (fun H => (nonTreeComponentCountOfSize H k : ℝ)) p
  have hic : Integrable (fun ω : (⊤ : SimpleGraph V).edgeSet → ℝ =>
      ((∑ k ∈ Finset.Ioc K (Fintype.card V),
        componentCountOfSize (weightThresholdGraph (⊤ : SimpleGraph V) ω p) k : ℕ) : ℝ))
      (uniformWeightMeasure (⊤ : SimpleGraph V).edgeSet) :=
    integrable_comp_weightThresholdGraph ⊤
      (fun H => ((∑ k ∈ Finset.Ioc K (Fintype.card V), componentCountOfSize H k : ℕ) : ℝ)) p
  have hsτ := integrable_finsetSum (Finset.Icc 1 K) fun k _ => hiτ k
  have hsν := integrable_finsetSum (Finset.Icc 1 K) fun k _ => hiν k
  have h2 : Integrable (fun ω : (⊤ : SimpleGraph V).edgeSet → ℝ =>
      ∑ k ∈ Finset.Icc 1 K,
          (nonTreeComponentCountOfSize (weightThresholdGraph (⊤ : SimpleGraph V) ω p) k : ℝ) +
        ((∑ k ∈ Finset.Ioc K (Fintype.card V),
          componentCountOfSize (weightThresholdGraph (⊤ : SimpleGraph V) ω p) k : ℕ) : ℝ))
      (uniformWeightMeasure (⊤ : SimpleGraph V).edgeSet) := hsν.add hic
  have h1 : Integrable (fun ω : (⊤ : SimpleGraph V).edgeSet → ℝ =>
      ∑ k ∈ Finset.Icc 1 K,
          (treeComponentCountOfSize (weightThresholdGraph (⊤ : SimpleGraph V) ω p) k : ℝ) +
        (∑ k ∈ Finset.Icc 1 K,
            (nonTreeComponentCountOfSize
              (weightThresholdGraph (⊤ : SimpleGraph V) ω p) k : ℝ) +
          ((∑ k ∈ Finset.Ioc K (Fintype.card V),
            componentCountOfSize (weightThresholdGraph (⊤ : SimpleGraph V) ω p) k : ℕ) : ℝ)))
      (uniformWeightMeasure (⊤ : SimpleGraph V).edgeSet) := hsτ.add h2
  rw [integral_congr_ae (Filter.Eventually.of_forall hpoint),
    integral_sub h1 (integrable_const 1), integral_add hsτ h2, integral_add hsν hic,
    integral_finsetSum _ (fun k _ => hiτ k), integral_finsetSum _ (fun k _ => hiν k),
    Finset.sum_congr rfl hτ, integral_const, probReal_univ, one_smul]
  ring

private theorem integral_thresholdComponentExcess_top_sub_sum_mem_Icc [Fintype V]
    [Fintype (⊤ : SimpleGraph V).edgeSet] (K : ℕ) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    ∫ ω, thresholdComponentExcess (⊤ : SimpleGraph V) ω p
          ∂uniformWeightMeasure (⊤ : SimpleGraph V).edgeSet -
        ∑ k ∈ Finset.Icc 1 K, expectedTreeComponentCount (Fintype.card V) k p ∈
      Set.Icc (-1 : ℝ) ((Fintype.card V : ℝ) / ((K : ℝ) + 1) +
        ∑ k ∈ Finset.Icc 1 K, ((Fintype.card V).choose k : ℝ) *
          (((k.choose 2).choose k : ℕ) : ℝ) * p ^ k - 1) := by
  have heq := integral_thresholdComponentExcess_top_sub_sum_eq (V := V) K hp
  have hic : Integrable (fun ω : (⊤ : SimpleGraph V).edgeSet → ℝ =>
      ((∑ k ∈ Finset.Ioc K (Fintype.card V),
        componentCountOfSize (weightThresholdGraph (⊤ : SimpleGraph V) ω p) k : ℕ) : ℝ))
      (uniformWeightMeasure (⊤ : SimpleGraph V).edgeSet) :=
    integrable_comp_weightThresholdGraph ⊤
      (fun H => ((∑ k ∈ Finset.Ioc K (Fintype.card V), componentCountOfSize H k : ℕ) : ℝ)) p
  have hν_le : ∑ k ∈ Finset.Icc 1 K,
      ∫ ω, (nonTreeComponentCountOfSize
        (weightThresholdGraph (⊤ : SimpleGraph V) ω p) k : ℝ)
        ∂uniformWeightMeasure (⊤ : SimpleGraph V).edgeSet ≤
      ∑ k ∈ Finset.Icc 1 K, ((Fintype.card V).choose k : ℝ) *
        (((k.choose 2).choose k : ℕ) : ℝ) * p ^ k :=
    Finset.sum_le_sum fun k _ =>
      integral_nonTreeComponentCountOfSize_weightThresholdGraph_top_le k hp
  have hν_nonneg : 0 ≤ ∑ k ∈ Finset.Icc 1 K,
      ∫ ω, (nonTreeComponentCountOfSize
        (weightThresholdGraph (⊤ : SimpleGraph V) ω p) k : ℝ)
        ∂uniformWeightMeasure (⊤ : SimpleGraph V).edgeSet :=
    Finset.sum_nonneg fun k _ => integral_nonneg fun ω => Nat.cast_nonneg _
  have hc_le : ∫ ω, ((∑ k ∈ Finset.Ioc K (Fintype.card V),
        componentCountOfSize (weightThresholdGraph (⊤ : SimpleGraph V) ω p) k : ℕ) : ℝ)
        ∂uniformWeightMeasure (⊤ : SimpleGraph V).edgeSet ≤
      (Fintype.card V : ℝ) / ((K : ℝ) + 1) := by
    refine (integral_mono hic (integrable_const _) fun ω =>
      sum_Ioc_componentCountOfSize_le_div _ K).trans_eq ?_
    rw [integral_const, probReal_univ, one_smul]
  have hc_nonneg : 0 ≤ ∫ ω, ((∑ k ∈ Finset.Ioc K (Fintype.card V),
        componentCountOfSize (weightThresholdGraph (⊤ : SimpleGraph V) ω p) k : ℕ) : ℝ)
        ∂uniformWeightMeasure (⊤ : SimpleGraph V).edgeSet :=
    integral_nonneg fun ω => Nat.cast_nonneg _
  have hdiv : (0 : ℝ) ≤ (Fintype.card V : ℝ) / ((K : ℝ) + 1) := by positivity
  have hsum_nonneg : (0 : ℝ) ≤ ∑ k ∈ Finset.Icc 1 K, ((Fintype.card V).choose k : ℝ) *
      (((k.choose 2).choose k : ℕ) : ℝ) * p ^ k :=
    Finset.sum_nonneg fun k _ => by have := hp.1; positivity
  rw [heq]
  constructor <;> linarith

/-- Let the edges of the complete graph on a finite vertex type `V` with `n` vertices carry
independent uniform `[0,1]` weights, let `p ∈ [0,1]` (endpoints included) and let `K` be a
natural number. The expected threshold component excess `E[κ - 1]` (number of connected
components of the threshold graph, edges of weight `≤ p`, minus one) is at least
`∑_{1 ≤ k ≤ K} expectedTreeComponentCount n k p - 1`: every tree component is a component. -/
theorem neg_one_le_integral_thresholdComponentExcess_top_sub_sum [Fintype V]
    [Fintype (⊤ : SimpleGraph V).edgeSet] (K : ℕ) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    -1 ≤ ∫ ω, thresholdComponentExcess (⊤ : SimpleGraph V) ω p
          ∂uniformWeightMeasure (⊤ : SimpleGraph V).edgeSet -
        ∑ k ∈ Finset.Icc 1 K, expectedTreeComponentCount (Fintype.card V) k p :=
  (integral_thresholdComponentExcess_top_sub_sum_mem_Icc K hp).1

/-- Let the edges of the complete graph on a finite vertex type `V` with `n` vertices carry
independent uniform `[0,1]` weights, let `p ∈ [0,1]` (endpoints included) and let `K` be a
natural number. The expected threshold component excess `E[κ - 1]` (number of connected
components of the threshold graph, edges of weight `≤ p`, minus one) exceeds
`∑_{1 ≤ k ≤ K} expectedTreeComponentCount n k p` by at most
`n / (K + 1) + ∑_{1 ≤ k ≤ K} binom(n, k) * binom(binom(k, 2), k) * p ^ k - 1`: the difference
is the expected number of non-tree components with at most `K` vertices, plus the expected
number of components with more than `K` vertices (at most `n / (K + 1)`, deterministically),
minus one. -/
theorem integral_thresholdComponentExcess_top_sub_sum_le [Fintype V]
    [Fintype (⊤ : SimpleGraph V).edgeSet] (K : ℕ) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    ∫ ω, thresholdComponentExcess (⊤ : SimpleGraph V) ω p
          ∂uniformWeightMeasure (⊤ : SimpleGraph V).edgeSet -
        ∑ k ∈ Finset.Icc 1 K, expectedTreeComponentCount (Fintype.card V) k p ≤
      (Fintype.card V : ℝ) / ((K : ℝ) + 1) +
        ∑ k ∈ Finset.Icc 1 K, ((Fintype.card V).choose k : ℝ) *
          (((k.choose 2).choose k : ℕ) : ℝ) * p ^ k - 1 :=
  (integral_thresholdComponentExcess_top_sub_sum_mem_Icc K hp).2

/-- **Truncated tree-count approximation of the expected component excess.** Let the edges of
the complete graph on a finite vertex type `V` with `n` vertices carry independent uniform
`[0,1]` weights, let `p ∈ [0,1]` (endpoints included) and let `K` be a natural number. The
expected threshold component excess `E[κ - 1]` (number of connected components of the
threshold graph, edges of weight `≤ p`, minus one, as a real difference) differs from the sum
over `1 ≤ k ≤ K` of the expected numbers `expectedTreeComponentCount n k p` of `k`-vertex tree
components by at most
`1 + n / (K + 1) + ∑_{1 ≤ k ≤ K} binom(n, k) * binom(binom(k, 2), k) * p ^ k`. -/
theorem abs_integral_thresholdComponentExcess_top_sub_sum_le [Fintype V]
    [Fintype (⊤ : SimpleGraph V).edgeSet] (K : ℕ) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    |∫ ω, thresholdComponentExcess (⊤ : SimpleGraph V) ω p
          ∂uniformWeightMeasure (⊤ : SimpleGraph V).edgeSet -
        ∑ k ∈ Finset.Icc 1 K, expectedTreeComponentCount (Fintype.card V) k p| ≤
      1 + (Fintype.card V : ℝ) / ((K : ℝ) + 1) +
        ∑ k ∈ Finset.Icc 1 K, ((Fintype.card V).choose k : ℝ) *
          (((k.choose 2).choose k : ℕ) : ℝ) * p ^ k := by
  have h1 := neg_one_le_integral_thresholdComponentExcess_top_sub_sum (V := V) K hp
  have h2 := integral_thresholdComponentExcess_top_sub_sum_le (V := V) K hp
  have hdiv : (0 : ℝ) ≤ (Fintype.card V : ℝ) / ((K : ℝ) + 1) := by positivity
  have hsum : (0 : ℝ) ≤ ∑ k ∈ Finset.Icc 1 K, ((Fintype.card V).choose k : ℝ) *
      (((k.choose 2).choose k : ℕ) : ℝ) * p ^ k :=
    Finset.sum_nonneg fun k _ => by have := hp.1; positivity
  rw [abs_le]
  constructor <;> linarith

private theorem sum_Icc_expectedTreeComponentCount_le_sum_Icc (n K : ℕ) {p : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    ∑ k ∈ Finset.Icc 1 K, expectedTreeComponentCount n k p ≤
      ∑ k ∈ Finset.Icc 1 n, expectedTreeComponentCount n k p := by
  rcases le_total K n with h | h
  · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right h)
      fun k _ _ => expectedTreeComponentCount_nonneg n k hp
  · refine le_of_eq (Finset.sum_subset (Finset.Icc_subset_Icc_right h) fun k hk hk' => ?_).symm
    apply expectedTreeComponentCount_eq_zero_of_lt
    simp only [Finset.mem_Icc] at hk hk'
    omega

/-- **Full tree-count approximation of the expected component excess.** Let the edges of the
complete graph on a finite vertex type `V` with `n` vertices carry independent uniform `[0,1]`
weights, let `p ∈ [0,1]` (endpoints included) and let `K` be a natural number. The expected
threshold component excess `E[κ - 1]` (number of connected components of the threshold graph,
edges of weight `≤ p`, minus one) differs from the expected number
`∑_{1 ≤ k ≤ n} expectedTreeComponentCount n k p` of tree components of all sizes by at most
`1 + n / (K + 1) + ∑_{1 ≤ k ≤ K} binom(n, k) * binom(binom(k, 2), k) * p ^ k`, the same bound
as for the sum truncated at `K`: the difference is the expected number of non-tree components
minus one. -/
theorem abs_integral_thresholdComponentExcess_top_sub_sum_card_le [Fintype V]
    [Fintype (⊤ : SimpleGraph V).edgeSet] (K : ℕ) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    |∫ ω, thresholdComponentExcess (⊤ : SimpleGraph V) ω p
          ∂uniformWeightMeasure (⊤ : SimpleGraph V).edgeSet -
        ∑ k ∈ Finset.Icc 1 (Fintype.card V),
          expectedTreeComponentCount (Fintype.card V) k p| ≤
      1 + (Fintype.card V : ℝ) / ((K : ℝ) + 1) +
        ∑ k ∈ Finset.Icc 1 K, ((Fintype.card V).choose k : ℝ) *
          (((k.choose 2).choose k : ℕ) : ℝ) * p ^ k := by
  have h1 := neg_one_le_integral_thresholdComponentExcess_top_sub_sum (V := V)
    (Fintype.card V) hp
  have h2 := integral_thresholdComponentExcess_top_sub_sum_le (V := V) K hp
  have h3 := sum_Icc_expectedTreeComponentCount_le_sum_Icc (Fintype.card V) K hp
  have hdiv : (0 : ℝ) ≤ (Fintype.card V : ℝ) / ((K : ℝ) + 1) := by positivity
  have hsum : (0 : ℝ) ≤ ∑ k ∈ Finset.Icc 1 K, ((Fintype.card V).choose k : ℝ) *
      (((k.choose 2).choose k : ℕ) : ℝ) * p ^ k :=
    Finset.sum_nonneg fun k _ => by have := hp.1; positivity
  rw [abs_le]
  constructor <;> linarith

/-- For natural numbers `n`, `K` and `p ∈ [0,1]` (endpoints included), the expected number of
tree components with more than `K` vertices of the threshold graph of the complete graph on
`n` vertices, `∑_{K < k ≤ n} expectedTreeComponentCount n k p`, is at most `n / (K + 1)`. -/
theorem sum_Ioc_expectedTreeComponentCount_le (n K : ℕ) {p : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    ∑ k ∈ Finset.Ioc K n, expectedTreeComponentCount n k p ≤ (n : ℝ) / ((K : ℝ) + 1) := by
  classical
  have : Fintype (⊤ : SimpleGraph (Fin n)).edgeSet := Fintype.ofFinite _
  have hT : ∀ k ∈ Finset.Ioc K n, expectedTreeComponentCount n k p =
      ∫ ω, (treeComponentCountOfSize
        (weightThresholdGraph (⊤ : SimpleGraph (Fin n)) ω p) k : ℝ)
        ∂uniformWeightMeasure (⊤ : SimpleGraph (Fin n)).edgeSet := by
    intro k hk
    have h := integral_treeComponentCountOfSize_weightThresholdGraph_top (V := Fin n) (k := k)
      (by have := (Finset.mem_Ioc.1 hk).1; omega) hp
    rw [Fintype.card_fin] at h
    exact h.symm
  rw [Finset.sum_congr rfl hT, ← integral_finsetSum _ (fun k _ =>
    integrable_comp_weightThresholdGraph ⊤ (fun H => (treeComponentCountOfSize H k : ℝ)) p)]
  refine (integral_mono (integrable_comp_weightThresholdGraph ⊤
      (fun H => ∑ k ∈ Finset.Ioc K n, (treeComponentCountOfSize H k : ℝ)) p)
    (integrable_const ((n : ℝ) / ((K : ℝ) + 1))) fun ω => ?_).trans_eq ?_
  · have h := sum_Ioc_componentCountOfSize_le_div
      (weightThresholdGraph (⊤ : SimpleGraph (Fin n)) ω p) K
    rw [Fintype.card_fin] at h
    refine le_trans ?_ h
    push_cast
    exact Finset.sum_le_sum fun k _ => by
      exact_mod_cast treeComponentCountOfSize_le_componentCountOfSize _ k
  · rw [integral_const, probReal_univ, one_smul]

/-- Let the edges of the complete graph on a finite vertex type `V` with `n` vertices carry
independent uniform `[0,1]` weights and let `p ∈ [0,1]` (endpoints included). At most one
connected component has more than `n / 2` vertices, so the expected threshold component excess
(number of connected components of the threshold graph, edges of weight `≤ p`, minus one) is
at most the expected number of components with at most `n / 2` vertices, hence at most
`∑_{1 ≤ k, 2 * k ≤ n} binom(n, k) * k ^ (k - 2) * p ^ (k - 1) * (1 - p) ^ (k * (n - k))`. -/
theorem integral_thresholdComponentExcess_top_le_sum [Fintype V]
    [Fintype (⊤ : SimpleGraph V).edgeSet] {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    ∫ ω, thresholdComponentExcess (⊤ : SimpleGraph V) ω p
        ∂uniformWeightMeasure (⊤ : SimpleGraph V).edgeSet ≤
      ∑ k ∈ (Finset.Icc 1 (Fintype.card V)).filter (fun k => 2 * k ≤ Fintype.card V),
        ((Fintype.card V).choose k : ℝ) * ((k ^ (k - 2) : ℕ) : ℝ) *
          (p ^ (k - 1) * (1 - p) ^ (k * (Fintype.card V - k))) := by
  have hic : ∀ k : ℕ, Integrable (fun ω : (⊤ : SimpleGraph V).edgeSet → ℝ =>
      (componentCountOfSize (weightThresholdGraph (⊤ : SimpleGraph V) ω p) k : ℝ))
      (uniformWeightMeasure (⊤ : SimpleGraph V).edgeSet) := fun k =>
    integrable_comp_weightThresholdGraph ⊤ (fun H => (componentCountOfSize H k : ℝ)) p
  calc ∫ ω, thresholdComponentExcess (⊤ : SimpleGraph V) ω p
        ∂uniformWeightMeasure (⊤ : SimpleGraph V).edgeSet
      ≤ ∫ ω, ∑ k ∈ (Finset.Icc 1 (Fintype.card V)).filter (fun k => 2 * k ≤ Fintype.card V),
          (componentCountOfSize (weightThresholdGraph (⊤ : SimpleGraph V) ω p) k : ℝ)
          ∂uniformWeightMeasure (⊤ : SimpleGraph V).edgeSet := by
        refine integral_mono (integrable_comp_weightThresholdGraph ⊤
          (fun H => (Nat.card H.ConnectedComponent : ℝ) - 1) p)
          (integrable_finsetSum _ fun k _ => hic k) fun ω => ?_
        have h := card_connectedComponent_le_one_add_sum
          (weightThresholdGraph (⊤ : SimpleGraph V) ω p)
        have h' : (Nat.card (weightThresholdGraph (⊤ : SimpleGraph V) ω p).ConnectedComponent :
            ℝ) ≤ 1 + ∑ k ∈ (Finset.Icc 1 (Fintype.card V)).filter
              (fun k => 2 * k ≤ Fintype.card V),
            (componentCountOfSize (weightThresholdGraph (⊤ : SimpleGraph V) ω p) k : ℝ) := by
          exact_mod_cast h
        simp only [thresholdComponentExcess]
        linarith
    _ = ∑ k ∈ (Finset.Icc 1 (Fintype.card V)).filter (fun k => 2 * k ≤ Fintype.card V),
          ∫ ω, (componentCountOfSize (weightThresholdGraph (⊤ : SimpleGraph V) ω p) k : ℝ)
            ∂uniformWeightMeasure (⊤ : SimpleGraph V).edgeSet :=
        integral_finsetSum _ fun k _ => hic k
    _ ≤ _ := Finset.sum_le_sum fun k hk =>
        integral_componentCountOfSize_weightThresholdGraph_top_le
          (Finset.mem_Icc.1 (Finset.mem_filter.1 hk).1).1 hp

end TDA.Simplicial.Graph
