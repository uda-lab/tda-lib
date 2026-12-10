import TDA.Simplicial.CayleyTree
import TDA.Simplicial.GraphComponentSize
import TDA.Simplicial.TreeComponentIntegral
import TDA.Simplicial.UniformThresholdComponents
import TDA.Simplicial.UniformThresholdCylinder

set_option autoImplicit false

/-!
# Tree components of the threshold graph of a complete graph under uniform edge weights

Let the edges of the complete graph on a finite vertex type `V` carry independent uniform
`[0,1]` weights (`uniformWeightMeasure` on the edge subtype of `⊤ : SimpleGraph V`), and let
`p ∈ [0,1]`. The threshold graph keeps all vertices and the edges of weight `≤ p`.

For a set `S` of vertices, the edges of the complete graph on `V` are of three kinds: those
with both endpoints in `S`, which are the edges of the complete graph on the vertices of `S`
(`completeGraphEdgeEmbedding`, `restrictEdgePattern`); those with exactly one endpoint in `S`
(`completeGraphCrossEdges`); and those with no endpoint in `S`. `S` is the vertex set of a
connected component that is a tree exactly when the present edges of the first kind form a
tree on `S` and no edge of the second kind is present; the edges of the third kind are
unrestricted. For `|S| = k ≥ 1` this event is the disjoint union, over the `k ^ (k - 2)`
labelled trees on `S`, of cylinder events of probability `p ^ (k - 1) * (1 - p) ^ b` with
`b = k * (|V| - k) + (binom(k, 2) - (k - 1))`
(`uniformWeightMeasure_real_isTree_induce_weightThresholdGraph_top`). Summing over the
`binom(|V|, k)` sets `S` gives the expected number of `k`-vertex tree components,
`integral_treeComponentCountOfSize_weightThresholdGraph_top`.
-/

namespace TDA.Simplicial.Graph

open MeasureTheory

variable {V : Type*}

/-- The inclusion of the edges of the complete graph on the vertices of a finset `S` into the
edges of the complete graph on `V`: the edge `s(u, v)` with `u v : ↥S` goes to `s(↑u, ↑v)`. -/
def completeGraphEdgeEmbedding (S : Finset V) :
    (⊤ : SimpleGraph ↥S).edgeSet ↪ (⊤ : SimpleGraph V).edgeSet where
  toFun e := ⟨Sym2.map Subtype.val e.val, by
    obtain ⟨e, he⟩ := e
    induction e using Sym2.ind with
    | _ u v =>
      rw [SimpleGraph.mem_edgeSet, SimpleGraph.top_adj] at he
      simpa using Subtype.val_injective.ne he⟩
  inj' e f h := Subtype.ext (Sym2.map.injective Subtype.val_injective (congrArg Subtype.val h))

/-- The unordered pair underlying `completeGraphEdgeEmbedding S e` is the image of the pair
underlying `e` under the inclusion `↥S → V`. -/
@[simp] theorem completeGraphEdgeEmbedding_val (S : Finset V)
    (e : (⊤ : SimpleGraph ↥S).edgeSet) :
    (completeGraphEdgeEmbedding S e).val = Sym2.map Subtype.val e.val := rfl

/-- The part of an edge set `A` of the complete graph on `V` with both endpoints in `S`, as a
set of edges of the complete graph on the vertices of `S`: the preimage of `A` under
`completeGraphEdgeEmbedding S`. -/
noncomputable def restrictEdgePattern (S : Finset V) (A : Finset (⊤ : SimpleGraph V).edgeSet) :
    Finset (⊤ : SimpleGraph ↥S).edgeSet :=
  A.preimage (completeGraphEdgeEmbedding S) (completeGraphEdgeEmbedding S).injective.injOn

/-- An edge of the complete graph on the vertices of `S` belongs to `restrictEdgePattern S A`
exactly when its image under `completeGraphEdgeEmbedding S` belongs to `A`. -/
@[simp] theorem mem_restrictEdgePattern (S : Finset V) (A : Finset (⊤ : SimpleGraph V).edgeSet)
    (e : (⊤ : SimpleGraph ↥S).edgeSet) :
    e ∈ restrictEdgePattern S A ↔ completeGraphEdgeEmbedding S e ∈ A := Finset.mem_preimage

/-- The graph induced on `S` by the spanning subgraph of the complete graph on `V` on the edge
set `A` is the spanning subgraph, isolated vertices included, of the complete graph on the
vertices of `S` on the edge set `restrictEdgePattern S A`. -/
theorem induce_acceptedGraph_top (S : Finset V) (A : Finset (⊤ : SimpleGraph V).edgeSet) :
    (acceptedGraph ⊤ A).induce (S : Set V) = acceptedGraph ⊤ (restrictEdgePattern S A) := by
  ext u v
  rw [SimpleGraph.induce_adj, acceptedGraph_adj_iff, acceptedGraph_adj_iff]
  constructor
  · rintro ⟨e, heA, he⟩
    have huv : u ≠ v := by
      rintro rfl
      have := e.property
      rw [he, SimpleGraph.mem_edgeSet] at this
      exact this.ne rfl
    refine ⟨⟨s(u, v), by simpa using huv⟩, ?_, rfl⟩
    rw [mem_restrictEdgePattern]
    convert heA using 1
    exact Subtype.ext (by simp [he])
  · rintro ⟨e', he', hval⟩
    refine ⟨completeGraphEdgeEmbedding S e', (mem_restrictEdgePattern S A e').1 he', ?_⟩
    simp [hval]

/-- The edges of the complete graph on `V` with exactly one endpoint in `S`. -/
noncomputable def completeGraphCrossEdges [Fintype (⊤ : SimpleGraph V).edgeSet] (S : Finset V) :
    Finset (⊤ : SimpleGraph V).edgeSet :=
  open Classical in Finset.univ.filter fun e => ∃ u ∈ S, ∃ v ∉ S, e.val = s(u, v)

/-- An edge of the complete graph on `V` belongs to `completeGraphCrossEdges S` exactly when it
joins a vertex of `S` to a vertex outside `S`. -/
theorem mem_completeGraphCrossEdges [Fintype (⊤ : SimpleGraph V).edgeSet] (S : Finset V)
    (e : (⊤ : SimpleGraph V).edgeSet) :
    e ∈ completeGraphCrossEdges S ↔ ∃ u ∈ S, ∃ v ∉ S, e.val = s(u, v) := by
  classical
  simp [completeGraphCrossEdges]

/-- No edge of `A` has exactly one endpoint in `S` if and only if no edge of the spanning
subgraph of the complete graph on `V` on the edge set `A` leaves `S`. -/
theorem disjoint_completeGraphCrossEdges_iff [Fintype (⊤ : SimpleGraph V).edgeSet]
    (S : Finset V) (A : Finset (⊤ : SimpleGraph V).edgeSet) :
    Disjoint (completeGraphCrossEdges S) A ↔
      ∀ u ∈ S, ∀ v, (acceptedGraph ⊤ A).Adj u v → v ∈ S := by
  rw [Finset.disjoint_left]
  constructor
  · intro h u hu v hadj
    by_contra hv
    obtain ⟨e, heA, he⟩ := (acceptedGraph_adj_iff ⊤ A u v).1 hadj
    exact h ((mem_completeGraphCrossEdges S e).2 ⟨u, hu, v, hv, he⟩) heA
  · intro h e he heA
    obtain ⟨u, hu, v, hv, hval⟩ := (mem_completeGraphCrossEdges S e).1 he
    exact hv (h u hu v ((acceptedGraph_adj_iff ⊤ A u v).2 ⟨e, heA, hval⟩))

/-- The complete graph on a finite vertex type `V` has `|S| * (|V| - |S|)` edges with exactly
one endpoint in `S`, including `S = ∅` and `S = Finset.univ`. -/
theorem card_completeGraphCrossEdges [Fintype V] [Fintype (⊤ : SimpleGraph V).edgeSet]
    (S : Finset V) :
    (completeGraphCrossEdges S).card = S.card * (Fintype.card V - S.card) := by
  classical
  rw [← Finset.card_compl, ← Finset.card_product]
  symm
  refine Finset.card_bij (fun x hx => ⟨s(x.1, x.2), ?_⟩) ?_ ?_ ?_
  · have h := Finset.mem_product.1 hx
    rw [SimpleGraph.mem_edgeSet, SimpleGraph.top_adj]
    rintro heq
    exact (Finset.mem_compl.1 h.2) (heq ▸ h.1)
  · intro x hx
    have h := Finset.mem_product.1 hx
    exact (mem_completeGraphCrossEdges S _).2 ⟨x.1, h.1, x.2, Finset.mem_compl.1 h.2, rfl⟩
  · intro x hx y hy hxy
    have hx' := Finset.mem_product.1 hx
    have hy' := Finset.mem_product.1 hy
    have hval : s(x.1, x.2) = s(y.1, y.2) := congrArg Subtype.val hxy
    rcases Sym2.eq_iff.1 hval with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Prod.ext h1 h2
    · exact absurd (h1 ▸ hx'.1) (Finset.mem_compl.1 hy'.2)
  · intro e he
    obtain ⟨u, hu, v, hv, hval⟩ := (mem_completeGraphCrossEdges S e).1 he
    exact ⟨(u, v), Finset.mem_product.2 ⟨hu, Finset.mem_compl.2 hv⟩, Subtype.ext hval.symm⟩

/-- The edge set `A` of the complete graph on `V` restricts on `S` to exactly `B` if and only if
every edge of `B` lies in `A` and no edge of the complement of `B` among the edges of the
complete graph on the vertices of `S` lies in `A`, the edges being included by
`completeGraphEdgeEmbedding S`. -/
theorem restrictEdgePattern_eq_iff (S : Finset V) (A : Finset (⊤ : SimpleGraph V).edgeSet)
    [Fintype (⊤ : SimpleGraph ↥S).edgeSet] [DecidableEq (⊤ : SimpleGraph ↥S).edgeSet]
    (B : Finset (⊤ : SimpleGraph ↥S).edgeSet) :
    restrictEdgePattern S A = B ↔
      B.map (completeGraphEdgeEmbedding S) ⊆ A ∧
        Disjoint (Bᶜ.map (completeGraphEdgeEmbedding S)) A := by
  constructor
  · rintro rfl
    refine ⟨fun e he => ?_, Finset.disjoint_left.2 fun e he heA => ?_⟩
    · obtain ⟨e', he', rfl⟩ := Finset.mem_map.1 he
      exact (mem_restrictEdgePattern S A e').1 he'
    · obtain ⟨e', he', rfl⟩ := Finset.mem_map.1 he
      exact (Finset.mem_compl.1 he') ((mem_restrictEdgePattern S A e').2 heA)
  · rintro ⟨hsub, hdisj⟩
    ext e'
    rw [mem_restrictEdgePattern]
    constructor
    · intro heA
      by_contra hB
      exact Finset.disjoint_left.1 hdisj
        (Finset.mem_map_of_mem _ (Finset.mem_compl.2 hB)) heA
    · intro hB
      exact hsub (Finset.mem_map_of_mem _ hB)

/-- An edge with both endpoints in `S` is not an edge with exactly one endpoint in `S`. -/
theorem disjoint_map_completeGraphEdgeEmbedding_crossEdges
    [Fintype (⊤ : SimpleGraph V).edgeSet] (S : Finset V)
    (B : Finset (⊤ : SimpleGraph ↥S).edgeSet) :
    Disjoint (B.map (completeGraphEdgeEmbedding S)) (completeGraphCrossEdges S) := by
  rw [Finset.disjoint_left]
  intro e he hcross
  obtain ⟨e', -, rfl⟩ := Finset.mem_map.1 he
  obtain ⟨u, -, v, hv, hval⟩ := (mem_completeGraphCrossEdges S _).1 hcross
  have hmem : v ∈ (completeGraphEdgeEmbedding S e').val := by
    rw [hval]; exact Sym2.mem_mk_right u v
  rw [completeGraphEdgeEmbedding_val, Sym2.mem_map] at hmem
  obtain ⟨a, -, rfl⟩ := hmem
  exact hv a.property

/-- The complete graph on the vertices of a finset `S` has `binom(|S|, 2)` edges, including
`|S| ≤ 1`. -/
theorem natCard_edgeSet_top_coe (S : Finset V) :
    Nat.card (⊤ : SimpleGraph ↥S).edgeSet = S.card.choose 2 := by
  classical
  have h : Nat.card (Sym2.diagSetᶜ : Set (Sym2 ↥S)) = (Fintype.card ↥S).choose 2 :=
    Nat.card_eq_fintype_card.trans Sym2.card_diagSet_compl
  rw [SimpleGraph.edgeSet_top, h, Fintype.card_coe]

/-- An edge set `B` of the complete graph on the vertices of `S` whose spanning subgraph is a
tree has `|S| - 1` edges, stated without subtraction. -/
theorem card_of_isTree_acceptedGraph_top (S : Finset V)
    (B : Finset (⊤ : SimpleGraph ↥S).edgeSet) (hB : (acceptedGraph ⊤ B).IsTree) :
    B.card + 1 = S.card := by
  have h := (SimpleGraph.isTree_iff_connected_and_card.1 hB).2
  rwa [acceptedGraph_card_edgeSet, Nat.card_eq_fintype_card, Fintype.card_coe] at h

/-- Let the edges of the complete graph on a finite vertex type `V` carry independent uniform
`[0,1]` weights, and let `p ∈ [0,1]` (endpoints included). For a set `S` of vertices and a set
`B` of edges of the complete graph on the vertices of `S`, the probability that the edges of
weight `≤ p` with both endpoints in `S` are exactly those of `B` and that no edge of weight
`≤ p` has exactly one endpoint in `S` is
`p ^ |B| * (1 - p) ^ (binom(|S|, 2) - |B| + |S| * (|V| - |S|))`. Edges with no endpoint in `S`
are unrestricted. -/
theorem uniformWeightMeasure_real_restrictEdgePattern_eq [Fintype V]
    [Fintype (⊤ : SimpleGraph V).edgeSet] (S : Finset V)
    (B : Finset (⊤ : SimpleGraph ↥S).edgeSet) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    (uniformWeightMeasure (⊤ : SimpleGraph V).edgeSet).real
        {ω | restrictEdgePattern S (thresholdEdgePattern ω p) = B ∧
          Disjoint (completeGraphCrossEdges S) (thresholdEdgePattern ω p)} =
      p ^ B.card *
        (1 - p) ^ (S.card.choose 2 - B.card + S.card * (Fintype.card V - S.card)) := by
  classical
  have : Fintype (⊤ : SimpleGraph ↥S).edgeSet := Fintype.ofFinite _
  have hset : {ω : (⊤ : SimpleGraph V).edgeSet → ℝ |
        restrictEdgePattern S (thresholdEdgePattern ω p) = B ∧
          Disjoint (completeGraphCrossEdges S) (thresholdEdgePattern ω p)} =
      {ω | B.map (completeGraphEdgeEmbedding S) ⊆ thresholdEdgePattern ω p ∧
        Disjoint (Bᶜ.map (completeGraphEdgeEmbedding S) ∪ completeGraphCrossEdges S)
          (thresholdEdgePattern ω p)} := by
    ext ω
    simp only [Set.mem_ofPred_eq, restrictEdgePattern_eq_iff, Finset.disjoint_union_left,
      and_assoc]
  have hdisj : Disjoint (B.map (completeGraphEdgeEmbedding S))
      (Bᶜ.map (completeGraphEdgeEmbedding S) ∪ completeGraphCrossEdges S) :=
    Finset.disjoint_union_right.2
      ⟨(Finset.disjoint_map (completeGraphEdgeEmbedding S)).2 disjoint_compl_right,
        disjoint_map_completeGraphEdgeEmbedding_crossEdges S B⟩
  have hcard : (Bᶜ.map (completeGraphEdgeEmbedding S) ∪ completeGraphCrossEdges S).card =
      S.card.choose 2 - B.card + S.card * (Fintype.card V - S.card) := by
    rw [Finset.card_union_of_disjoint (disjoint_map_completeGraphEdgeEmbedding_crossEdges S Bᶜ),
      Finset.card_map, Finset.card_compl, card_completeGraphCrossEdges,
      ← Nat.card_eq_fintype_card, natCard_edgeSet_top_coe]
  rw [hset, uniformWeightMeasure_real_thresholdEdgePattern_cylinder _ _ hdisj hp,
    Finset.card_map, hcard]

/-- Let the edges of the complete graph on a finite vertex type `V` carry independent uniform
`[0,1]` weights, and let `p ∈ [0,1]` (endpoints included). For a nonempty set `S` of `k`
vertices, the probability that the threshold graph (edges of weight `≤ p`) induces a tree on
`S` and has no edge leaving `S` is `k ^ (k - 2) * p ^ (k - 1) * (1 - p) ^ b` with
`b = treeComponentAbsentEdgeCount |V| k = k * (|V| - k) + (binom(k, 2) - (k - 1))`: each of the
`k ^ (k - 2)` labelled trees on `S` (`cayleyTree_completeGraphEdgeSet_count`) has `k - 1`
present edges, the other `binom(k, 2) - (k - 1)` edges inside `S` and the `k * (|V| - k)` edges
leaving `S` are absent, and the edges with no endpoint in `S` are unrestricted. For `k = 1`
all exponents except that of `1 - p` are zero. -/
theorem uniformWeightMeasure_real_isTree_induce_weightThresholdGraph_top [Fintype V]
    [Fintype (⊤ : SimpleGraph V).edgeSet] (S : Finset V) (hS : 1 ≤ S.card) {p : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    (uniformWeightMeasure (⊤ : SimpleGraph V).edgeSet).real
        {ω | ((weightThresholdGraph (⊤ : SimpleGraph V) ω p).induce (S : Set V)).IsTree ∧
          ∀ u ∈ S, ∀ v, (weightThresholdGraph (⊤ : SimpleGraph V) ω p).Adj u v → v ∈ S} =
      ((S.card ^ (S.card - 2) : ℕ) : ℝ) *
        (p ^ (S.card - 1) *
          (1 - p) ^ treeComponentAbsentEdgeCount (Fintype.card V) S.card) := by
  classical
  have : Fintype (⊤ : SimpleGraph ↥S).edgeSet := Fintype.ofFinite _
  set μ := uniformWeightMeasure (⊤ : SimpleGraph V).edgeSet
  let trees : Finset (Finset (⊤ : SimpleGraph ↥S).edgeSet) :=
    Finset.univ.filter fun B => (acceptedGraph ⊤ B).IsTree
  have htrees : trees.card = S.card ^ (S.card - 2) := by
    rw [← cayleyTree_completeGraphEdgeSet_count S rfl hS, Nat.card_eq_fintype_card,
      Fintype.card_subtype]
  have hset : {ω : (⊤ : SimpleGraph V).edgeSet → ℝ |
        ((weightThresholdGraph (⊤ : SimpleGraph V) ω p).induce (S : Set V)).IsTree ∧
          ∀ u ∈ S, ∀ v, (weightThresholdGraph (⊤ : SimpleGraph V) ω p).Adj u v → v ∈ S} =
      ⋃ B ∈ trees, {ω | restrictEdgePattern S (thresholdEdgePattern ω p) = B ∧
        Disjoint (completeGraphCrossEdges S) (thresholdEdgePattern ω p)} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop, trees, Finset.mem_filter,
      Finset.mem_univ, true_and, weightThresholdGraph_eq_acceptedGraph_thresholdEdgePattern,
      induce_acceptedGraph_top, ← disjoint_completeGraphCrossEdges_iff]
    constructor
    · rintro ⟨htree, hcross⟩
      exact ⟨_, htree, rfl, hcross⟩
    · rintro ⟨B, htree, rfl, hcross⟩
      exact ⟨htree, hcross⟩
  have hpair : (trees : Set (Finset (⊤ : SimpleGraph ↥S).edgeSet)).PairwiseDisjoint
      fun B => {ω : (⊤ : SimpleGraph V).edgeSet → ℝ |
        restrictEdgePattern S (thresholdEdgePattern ω p) = B ∧
          Disjoint (completeGraphCrossEdges S) (thresholdEdgePattern ω p)} := by
    intro B _ B' _ hne
    rw [Function.onFun, Set.disjoint_left]
    rintro ω ⟨h1, -⟩ ⟨h2, -⟩
    exact hne (h1.symm.trans h2)
  have hmeas : ∀ B ∈ trees, MeasurableSet {ω : (⊤ : SimpleGraph V).edgeSet → ℝ |
      restrictEdgePattern S (thresholdEdgePattern ω p) = B ∧
        Disjoint (completeGraphCrossEdges S) (thresholdEdgePattern ω p)} := fun B _ =>
    measurableSet_thresholdEdgePattern_mem
      {A | restrictEdgePattern S A = B ∧ Disjoint (completeGraphCrossEdges S) A} p
  rw [hset, measureReal_biUnion_finset hpair hmeas]
  have hterm : ∀ B ∈ trees, μ.real {ω | restrictEdgePattern S (thresholdEdgePattern ω p) = B ∧
        Disjoint (completeGraphCrossEdges S) (thresholdEdgePattern ω p)} =
      p ^ (S.card - 1) * (1 - p) ^ treeComponentAbsentEdgeCount (Fintype.card V) S.card := by
    intro B hB
    have hcard : B.card = S.card - 1 := by
      have := card_of_isTree_acceptedGraph_top S B (Finset.mem_filter.1 hB).2
      omega
    rw [uniformWeightMeasure_real_restrictEdgePattern_eq S B hp, hcard,
      treeComponentAbsentEdgeCount, add_comm]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, htrees, nsmul_eq_mul]

/-- Let the edges of the complete graph on a finite vertex type `V` carry independent uniform
`[0,1]` weights, and let `p ∈ [0,1]` (endpoints included). For a nonempty set `S` of `k`
vertices, the probability that `S` is the vertex set of a connected component of the threshold
graph (edges of weight `≤ p`) whose induced graph is a tree is
`k ^ (k - 2) * p ^ (k - 1) * (1 - p) ^ treeComponentAbsentEdgeCount |V| k`. -/
theorem uniformWeightMeasure_real_exists_treeComponent_supp_eq [Fintype V]
    [Fintype (⊤ : SimpleGraph V).edgeSet] (S : Finset V) (hS : 1 ≤ S.card) {p : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    (uniformWeightMeasure (⊤ : SimpleGraph V).edgeSet).real
        {ω | ∃ c : (weightThresholdGraph (⊤ : SimpleGraph V) ω p).ConnectedComponent,
          c.supp = (S : Set V) ∧ c.toSimpleGraph.IsTree} =
      ((S.card ^ (S.card - 2) : ℕ) : ℝ) *
        (p ^ (S.card - 1) *
          (1 - p) ^ treeComponentAbsentEdgeCount (Fintype.card V) S.card) := by
  rw [← uniformWeightMeasure_real_isTree_induce_weightThresholdGraph_top S hS hp]
  congr 1
  ext ω
  simp only [Set.mem_ofPred_eq, exists_connectedComponent_supp_eq_and_isTree_iff,
    Finset.mem_coe]

/-- **Expected number of tree components of a given size.** Let the edges of the complete graph
on a finite vertex type `V` with `n` vertices carry independent uniform `[0,1]` weights, let
`p ∈ [0,1]` (endpoints included) and `k ≥ 1`. The expected number of connected components of
the threshold graph (all vertices, edges of weight `≤ p`) that have exactly `k` vertices and
whose induced graph is a tree is
`expectedTreeComponentCount n k p = binom(n, k) * k ^ (k - 2) * p ^ (k - 1) * (1 - p) ^ b`,
`b = k * (n - k) + (binom(k, 2) - (k - 1))`. For `k > n` both sides are zero. -/
theorem integral_treeComponentCountOfSize_weightThresholdGraph_top [Fintype V]
    [Fintype (⊤ : SimpleGraph V).edgeSet] {k : ℕ} (hk : 1 ≤ k) {p : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    ∫ ω, (treeComponentCountOfSize (weightThresholdGraph (⊤ : SimpleGraph V) ω p) k : ℝ)
        ∂uniformWeightMeasure (⊤ : SimpleGraph V).edgeSet =
      expectedTreeComponentCount (Fintype.card V) k p := by
  classical
  have hcount : ∀ ω : (⊤ : SimpleGraph V).edgeSet → ℝ,
      treeComponentCountOfSize (weightThresholdGraph (⊤ : SimpleGraph V) ω p) k =
        (((Finset.univ : Finset V).powersetCard k).filter fun S : Finset V =>
          ((acceptedGraph (⊤ : SimpleGraph V) (thresholdEdgePattern ω p)).induce
              (S : Set V)).IsTree ∧
            ∀ u ∈ S, ∀ v,
              (acceptedGraph (⊤ : SimpleGraph V) (thresholdEdgePattern ω p)).Adj u v →
                v ∈ S).card := by
    intro ω
    rw [treeComponentCountOfSize_eq_card_filter,
      weightThresholdGraph_eq_acceptedGraph_thresholdEdgePattern]
  simp_rw [hcount]
  rw [integral_card_filter_thresholdEdgePattern ((Finset.univ : Finset V).powersetCard k)
    (fun S A => ((acceptedGraph (⊤ : SimpleGraph V) A).induce (S : Set V)).IsTree ∧
      ∀ u ∈ S, ∀ v, (acceptedGraph (⊤ : SimpleGraph V) A).Adj u v → v ∈ S) p]
  have hterm : ∀ S ∈ (Finset.univ : Finset V).powersetCard k,
      (uniformWeightMeasure (⊤ : SimpleGraph V).edgeSet).real
          {ω | ((acceptedGraph (⊤ : SimpleGraph V) (thresholdEdgePattern ω p)).induce
              (S : Set V)).IsTree ∧
            ∀ u ∈ S, ∀ v,
              (acceptedGraph (⊤ : SimpleGraph V) (thresholdEdgePattern ω p)).Adj u v →
                v ∈ S} =
        ((k ^ (k - 2) : ℕ) : ℝ) *
          (p ^ (k - 1) * (1 - p) ^ treeComponentAbsentEdgeCount (Fintype.card V) k) := by
    intro S hS
    have hcard : S.card = k := (Finset.mem_powersetCard.1 hS).2
    have h := uniformWeightMeasure_real_isTree_induce_weightThresholdGraph_top S (hcard ▸ hk) hp
    simp_rw [weightThresholdGraph_eq_acceptedGraph_thresholdEdgePattern, hcard] at h
    exact h
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_powersetCard,
    Finset.card_univ, nsmul_eq_mul, expectedTreeComponentCount, mul_assoc]

end TDA.Simplicial.Graph
