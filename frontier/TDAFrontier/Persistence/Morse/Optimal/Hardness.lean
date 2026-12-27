import TDA.Persistence.Morse.Optimal.WireRaw
import TDA.Persistence.Morse.Optimal.WireBoundsBase
import TDA.Persistence.Morse.Optimal.WireCounts
import TDA.Persistence.Morse.Optimal.WireRootFacts
import TDA.Persistence.Morse.Optimal.Spokes
import TDA.Persistence.Morse.FiniteInputMatching
import CslibFrontier.Computability.Complexity.Problems.VertexCover
import CslibFrontier.Computability.Complexity.Problems.GraphIsomorphism
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Vertex cover to rooted Morse wires

`reduceVC` sends a vertex-cover instance to a Morse wire. The declared vertices are numbered by
their positions in `Cslib.Complexity.Graph.distinctVertices`, counted from `0`, and `denseEdges`
lists the adjacent pairs of positions in lexicographic order. When the budget `k` is at most the
number of distinct declared vertices, the output is the wire of this dense graph with budget `k`;
otherwise it is the wire of the single-edge graph with budget `0`, a valid wire that is rejected.

`reduceVC_iff` states that the reduction preserves membership. Every output decodes to the
rooted complex of a local graph, which is connected and has dimension exactly two
(`reduceVC_decodes`). For a maximum certified matching of the decoded input, comparing its pair
count with the threshold decides the source instance (`reduceVC_optimal_threshold`), and so does
the equivalent comparison of its critical count (`reduceVC_optimal_critical_threshold`).
-/

set_option autoImplicit false

open TDA.Persistence.Reduction.FiniteInput TDA.Simplicial

namespace TDA.Persistence.Morse.Optimal

/-! ### The dense graph of a source graph -/

/-- The pairs of positions `(i, j)` with `i < j < G.distinctVertices.length` whose declared
vertices are adjacent, in lexicographic order. -/
def denseEdges (G : Cslib.Complexity.Graph) : List (ℕ × ℕ) :=
  (List.range G.distinctVertices.length).flatMap fun i =>
    ((List.range G.distinctVertices.length).filter fun j =>
      decide (i < j) && G.adjIndex i j).map fun j => (i, j)

/-- A pair is a dense edge exactly when it is increasing, in range and adjacent. -/
theorem mem_denseEdges (G : Cslib.Complexity.Graph) (i j : ℕ) :
    (i, j) ∈ denseEdges G ↔
      i < j ∧ j < G.distinctVertices.length ∧ G.adjIndex i j = true := by
  simp only [denseEdges, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter,
    Bool.and_eq_true, decide_eq_true_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨a, -, b, ⟨hb, hab, hadj⟩, rfl, rfl⟩
    exact ⟨hab, hb, hadj⟩
  · rintro ⟨hij, hj, hadj⟩
    exact ⟨i, by omega, j, ⟨hj, hij, hadj⟩, rfl, rfl⟩

/-- No dense edge is listed twice. -/
theorem denseEdges_nodup (G : Cslib.Complexity.Graph) : (denseEdges G).Nodup := by
  unfold denseEdges
  refine List.nodup_flatMap.mpr ⟨fun i _ => ((List.nodup_range).filter _).map ?_, ?_⟩
  · intro a b h
    exact (Prod.mk.inj h).2
  · refine (List.nodup_range).pairwise_of_forall_ne fun a _ b _ hab => ?_
    rw [Function.onFun, List.disjoint_left]
    intro p hpa hpb
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hpa
    obtain ⟨_, _, h⟩ := List.mem_map.mp hpb
    exact hab (Prod.mk.inj h).1.symm

private theorem denseEdge_bounds (G : Cslib.Complexity.Graph) {e : ℕ × ℕ}
    (he : e ∈ denseEdges G) : e.1 < e.2 ∧ e.2 < G.distinctVertices.length := by
  obtain ⟨h1, h2, -⟩ := (mem_denseEdges G e.1 e.2).mp he
  exact ⟨h1, h2⟩

/-- The local graph on the positions of the distinct declared vertices, with the dense edges. -/
def denseGraph (G : Cslib.Complexity.Graph) : Graph where
  n := G.distinctVertices.length
  edges := (denseEdges G).attach.map fun e =>
    (⟨e.1.1, (denseEdge_bounds G e.2).1.trans (denseEdge_bounds G e.2).2⟩,
      ⟨e.1.2, (denseEdge_bounds G e.2).2⟩)
  lt := by
    intro e he
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp he
    exact (denseEdge_bounds G p.2).1
  unique := by
    refine (List.nodup_attach.mpr (denseEdges_nodup G)).map_on ?_
    intro a _ b _ hab
    apply Subtype.ext
    have h1 := congrArg (fun e : Fin _ × Fin _ => e.1.val) hab
    have h2 := congrArg (fun e : Fin _ × Fin _ => e.2.val) hab
    exact Prod.ext h1 h2

/-- The dense graph has one vertex position for each distinct declared vertex. -/
theorem denseGraph_n (G : Cslib.Complexity.Graph) :
    (denseGraph G).n = G.distinctVertices.length := rfl

/-- The edges of the dense graph, read as natural pairs, are the dense edges. -/
theorem denseGraph_edges (G : Cslib.Complexity.Graph) :
    (denseGraph G).edges.map (fun e => (e.1.val, e.2.val)) = denseEdges G := by
  simp only [denseGraph, List.map_map]
  conv_rhs => rw [← List.attach_map_subtype_val (denseEdges G)]
  rfl

/-- The dense graph has as many edges as there are dense edges. -/
theorem denseGraph_edges_length (G : Cslib.Complexity.Graph) :
    (denseGraph G).edges.length = (denseEdges G).length := by
  rw [← denseGraph_edges, List.length_map]

private theorem adjIndex_comm (G : Cslib.Complexity.Graph)
    (i j : Fin G.distinctVertices.length) :
    G.adjIndex i j = G.adjIndex j i := by
  rw [Bool.eq_iff_iff, ← G.induced_adj_vertexEquiv, ← G.induced_adj_vertexEquiv]
  exact SimpleGraph.adj_comm _ _ _

private theorem adjIndex_ne (G : Cslib.Complexity.Graph)
    (i j : Fin G.distinctVertices.length) (h : G.adjIndex i j = true) : i ≠ j := by
  rintro rfl
  exact SimpleGraph.irrefl _ ((G.induced_adj_vertexEquiv i i).mpr h)

/-- An edge of the dense graph joins two positions whose declared vertices are adjacent. -/
theorem mem_denseGraph_edges (G : Cslib.Complexity.Graph) (a b : Fin (denseGraph G).n) :
    (a, b) ∈ (denseGraph G).edges ↔ a < b ∧ G.adjIndex a b = true := by
  have hmap : (a, b) ∈ (denseGraph G).edges ↔
      ((a : ℕ), (b : ℕ)) ∈ (denseGraph G).edges.map (fun e => (e.1.val, e.2.val)) := by
    constructor
    · intro h
      exact List.mem_map.mpr ⟨(a, b), h, rfl⟩
    · intro h
      obtain ⟨e, he, heq⟩ := List.mem_map.mp h
      have : e = (a, b) := Prod.ext (Fin.ext (Prod.mk.inj heq).1) (Fin.ext (Prod.mk.inj heq).2)
      exact this ▸ he
  rw [hmap, denseGraph_edges, mem_denseEdges]
  exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, b.2, h.2⟩⟩

/-- Vertex covers of the declared vertices of at most `k` vertices correspond to vertex covers
of the dense graph of at most `k` positions. -/
theorem exists_cover_denseGraph_iff (G : Cslib.Complexity.Graph) (k : ℕ) :
    (∃ S : Finset (Fin (denseGraph G).n), covers (denseGraph G) S ∧ S.card ≤ k) ↔
      ∃ S : Finset ℕ, (∀ v ∈ S, v ∈ G.vertices) ∧
        (∀ u ∈ G.vertices, ∀ v ∈ G.vertices,
          G.toSimpleGraph.Adj u v → u ∈ S ∨ v ∈ S) ∧ S.card ≤ k := by
  classical
  let f : Fin G.distinctVertices.length → ℕ := fun i => (G.vertexEquiv i : ℕ)
  have hf : Function.Injective f := fun i j h =>
    G.vertexEquiv.injective (Subtype.ext h)
  have hsurj : ∀ u ∈ G.vertices, ∃ i, f i = u := fun u hu =>
    ⟨G.vertexEquiv.symm ⟨u, hu⟩, by simp [f]⟩
  have hadj : ∀ i j, G.toSimpleGraph.Adj (f i) (f j) ↔ G.adjIndex i j = true := fun i j =>
    G.induced_adj_vertexEquiv i j
  constructor
  · rintro ⟨S, hS, hcard⟩
    refine ⟨S.image f, ?_, ?_, (Finset.card_image_le).trans hcard⟩
    · intro v hv
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hv
      exact (G.vertexEquiv i).2
    · intro u hu v hv huv
      obtain ⟨i, rfl⟩ := hsurj u hu
      obtain ⟨j, rfl⟩ := hsurj v hv
      have hij := (hadj i j).mp huv
      rcases lt_trichotomy i j with h | h | h
      · rcases hS (i, j) ((mem_denseGraph_edges G i j).mpr ⟨h, hij⟩) with h' | h'
        · exact Or.inl (Finset.mem_image_of_mem f h')
        · exact Or.inr (Finset.mem_image_of_mem f h')
      · exact absurd h (adjIndex_ne G i j hij)
      · have hji : G.adjIndex j i = true := (adjIndex_comm G j i).trans hij
        rcases hS (j, i) ((mem_denseGraph_edges G j i).mpr ⟨h, hji⟩) with h' | h'
        · exact Or.inr (Finset.mem_image_of_mem f h')
        · exact Or.inl (Finset.mem_image_of_mem f h')
  · rintro ⟨T, -, hT, hcard⟩
    refine ⟨Finset.univ.filter fun i => f i ∈ T, ?_, ?_⟩
    · intro e he
      have h := (mem_denseGraph_edges G e.1 e.2).mp he
      rcases hT (f e.1) (G.vertexEquiv e.1).2 (f e.2) (G.vertexEquiv e.2).2
          ((hadj e.1 e.2).mpr h.2) with h' | h'
      · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h'⟩)
      · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h'⟩)
    · exact le_trans (Finset.card_le_card_of_injOn f
        (fun i hi => (Finset.mem_filter.mp hi).2) hf.injOn) hcard

/-! ### The reduction -/

/-- The single-edge graph on two positions. -/
def singleEdge : Graph where
  n := 2
  edges := [(0, 1)]
  lt := by decide
  unique := by decide

private theorem singleEdge_edges :
    singleEdge.edges.map (fun e => (e.1.val, e.2.val)) = [(0, 1)] := rfl

/-- The vertex-cover reduction. Within the budget guard it emits the wire of the dense graph
with budget `k`; otherwise it emits the wire of the single-edge graph with budget `0`. -/
def reduceVC (x : Cslib.Complexity.VertexCoverInstance) : MorseWire :=
  if x.k ≤ x.graph.vertices.toFinset.card then
    toWireRaw x.graph.distinctVertices.length (denseEdges x.graph) x.k
  else toWireRaw 2 [(0, 1)] 0

/-- Within the budget guard the output is the wire of the dense graph. -/
theorem reduceVC_of_le (x : Cslib.Complexity.VertexCoverInstance)
    (h : x.k ≤ x.graph.vertices.toFinset.card) :
    reduceVC x = toWire (denseGraph x.graph) x.k := by
  rw [reduceVC, ite_eq_left h, ← toWireRaw_eq_toWire, denseGraph_edges, denseGraph_n]

/-- Beyond the budget guard the output is the wire of the single-edge graph with budget `0`. -/
theorem reduceVC_of_lt (x : Cslib.Complexity.VertexCoverInstance)
    (h : x.graph.vertices.toFinset.card < x.k) :
    reduceVC x = toWire singleEdge 0 := by
  have h' := toWireRaw_eq_toWire singleEdge 0
  rw [singleEdge_edges] at h'
  rw [reduceVC, ite_eq_right (by omega)]
  exact h'

/-- The threshold of the output: the capacity of the dense graph minus `k` within the guard,
and the capacity `253` of the single-edge graph otherwise. -/
theorem reduceVC_threshold (x : Cslib.Complexity.VertexCoverInstance) :
    (reduceVC x).2 =
      if x.k ≤ x.graph.vertices.toFinset.card then
        31 * x.graph.distinctVertices.length + 187 * (denseEdges x.graph).length + 4 - x.k
      else 253 := by
  split_ifs with h
  · rw [reduceVC_of_le x h, toWire_threshold, capacity_eq, denseGraph_edges_length]
    rfl
  · rw [reduceVC_of_lt x (by omega), toWire_threshold, capacity_eq]
    rfl

private theorem singleEdge_no : toWire singleEdge 0 ∉ morseYes := by
  rw [toWire_iff]
  rintro ⟨S, hS, hcard⟩
  have hS0 : S = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)
  rcases hS (⟨0, by decide⟩, ⟨1, by decide⟩) (by decide) with h | h <;> simp [hS0] at h

/-- The reduction preserves membership. -/
theorem reduceVC_iff (x : Cslib.Complexity.VertexCoverInstance) :
    x ∈ Cslib.Complexity.VertexCover ↔ reduceVC x ∈ morseYes := by
  rw [Cslib.Complexity.mem_VertexCover_iff_exists_card_le]
  by_cases h : x.k ≤ x.graph.vertices.toFinset.card
  · rw [reduceVC_of_le x h, toWire_iff, exists_cover_denseGraph_iff]
    exact ⟨fun h' => h'.2, fun h' => ⟨h, h'⟩⟩
  · rw [reduceVC_of_lt x (by omega)]
    exact ⟨fun h' => absurd h'.1 h, fun h' => absurd h' singleEdge_no⟩

/-! ### The emitted complex -/

/-- The graph of edges of the rooted port complex. -/
def targetOneSkeleton (G : Graph) :
    SimpleGraph (Fin (Patch.size (ports G) + 1)) where
  Adj u v := u ≠ v ∧ ({u, v} : Finset _) ∈ (target G).faces
  symm := ⟨fun u v h => ⟨h.1.symm, Finset.pair_comm u v ▸ h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- The rooted port complex has a connected graph of edges, faces of at most three vertices and
a face of exactly three vertices. -/
def rootedTwoDimensional (G : Graph) : Prop :=
  (targetOneSkeleton G).Connected ∧
    (∀ s ∈ (target G).faces, s.card ≤ 3) ∧
      ∃ s, s ∈ (target G).faces ∧ s.card = 3

/-- Every rooted port complex is connected of dimension exactly two. -/
theorem rootedTwoDimensional_target (G : Graph) : rootedTwoDimensional G := by
  set N := Patch.size (ports G)
  refine ⟨?_, ?_, ?_⟩
  · have hspoke : ∀ i : Fin N, (targetOneSkeleton G).Adj (Fin.castSucc i) (Fin.last N) :=
      fun i => ⟨Fin.castSucc_ne_last i,
        (mem_rooted_faces (Patch.complex (ports G)) _).mpr (Or.inr (Or.inr ⟨i, rfl⟩))⟩
    refine SimpleGraph.connected_iff_exists_forall_reachable _ |>.mpr ⟨Fin.last N, fun v => ?_⟩
    rcases Fin.eq_castSucc_or_eq_last v with ⟨i, rfl⟩ | rfl
    · exact (hspoke i).symm.reachable
    · exact SimpleGraph.Reachable.refl _
  · exact rooted_card_le _ fun s hs => Patch.card_le_three_of_mem (ports G) hs
  · refine ⟨(Patch.tri (ports G) (Sum.inr ())).map Fin.castSuccEmb, ?_, ?_⟩
    · exact (mem_rooted_faces (Patch.complex (ports G)) _).mpr
        (Or.inl ⟨_, Patch.tri_mem (ports G) (Sum.inr ()), rfl⟩)
    · rw [Finset.card_map, Patch.tri_card]

/-- Every output decodes to the rooted port complex of a local graph, which is connected of
dimension exactly two, and its threshold is the capacity minus a budget. -/
theorem reduceVC_decodes (x : Cslib.Complexity.VertexCoverInstance) :
    ∃ G : Graph, ∃ k : ℕ,
      decodeFaces (reduceVC x).1 = some (input G) ∧
        (reduceVC x).2 = capacity G - k ∧ rootedTwoDimensional G := by
  by_cases h : x.k ≤ x.graph.vertices.toFinset.card
  · rw [reduceVC_of_le x h]
    exact ⟨denseGraph x.graph, x.k, decodeFaces_toWire _ _, toWire_threshold _ _,
      rootedTwoDimensional_target _⟩
  · rw [reduceVC_of_lt x (by omega)]
    exact ⟨singleEdge, 0, decodeFaces_toWire _ _, toWire_threshold _ _,
      rootedTwoDimensional_target _⟩

/-! ### Maximum matchings -/

private theorem certified_of_check {xs : Input}
    (ps : TDA.Persistence.Morse.MatchingInput.Pairs xs) (rank : Fin xs.length → ℕ)
    (h : TDA.Persistence.Morse.MatchingInput.check xs ps rank = true) :
    ∃ c : TDA.Persistence.Morse.MatchingInput.CertifiedMatching xs, c.pairs = ps := by
  have hc := (TDA.Persistence.Morse.MatchingInput.check_eq_true_iff xs ps rank).mp h
  exact ⟨⟨ps, rank, hc.1, hc.2⟩, rfl⟩

/-- For a wire that decodes to `xs` and a maximum certified matching `c` of `xs`, the wire is
accepted exactly when its threshold is at most the pair count of `c`. -/
theorem mem_morseYes_iff_le_of_max {w : MorseWire} {xs : Input}
    (hdecode : decodeFaces w.1 = some xs)
    (c : TDA.Persistence.Morse.MatchingInput.CertifiedMatching xs)
    (hmax : ∀ d : TDA.Persistence.Morse.MatchingInput.CertifiedMatching xs,
      d.pairs.length ≤ c.pairs.length) :
    w ∈ morseYes ↔ w.2 ≤ c.pairs.length := by
  constructor
  · rintro ⟨ys, hys, ps, hle, rank, hcheck⟩
    rw [hdecode] at hys
    cases Option.some.inj hys
    obtain ⟨d, rfl⟩ := certified_of_check ps rank hcheck
    exact hle.trans (hmax d)
  · intro hle
    refine ⟨xs, hdecode, c.pairs, hle, c.rank, ?_⟩
    exact (TDA.Persistence.Morse.MatchingInput.check_eq_true_iff xs c.pairs c.rank).mpr
      ⟨c.isMatching, c.isTopologicalRank⟩

/-- The input of every local graph has a maximum certified matching. -/
theorem exists_max_certifiedMatching (G : Graph) :
    ∃ c : TDA.Persistence.Morse.MatchingInput.CertifiedMatching (input G),
      ∀ d : TDA.Persistence.Morse.MatchingInput.CertifiedMatching (input G),
        d.pairs.length ≤ c.pairs.length := by
  obtain ⟨R, hR, hbest⟩ := exists_optimal_matching G
  obtain ⟨ps, hps, rank, hcheck⟩ :=
    (reaches_iff_checked G (pairs (target G) R)).mp ⟨R, hR, le_rfl⟩
  obtain ⟨c, rfl⟩ := certified_of_check ps rank hcheck
  refine ⟨c, fun d => ?_⟩
  have hd := (TDA.Persistence.Morse.MatchingInput.check_eq_true_iff _ d.pairs d.rank).mpr
    ⟨d.isMatching, d.isTopologicalRank⟩
  obtain ⟨Q, hQ, hle⟩ :=
    (reaches_iff_checked G d.pairs.length).mpr ⟨d.pairs, le_rfl, d.rank, hd⟩
  exact hle.trans ((hbest Q hQ).trans hps)

/-- Every output decodes to an input with a maximum certified matching. -/
theorem reduceVC_exists_optimal (x : Cslib.Complexity.VertexCoverInstance) :
    ∃ xs : TDA.Persistence.Reduction.FiniteInput.Input,
      decodeFaces (reduceVC x).1 = some xs ∧
        ∃ c : TDA.Persistence.Morse.MatchingInput.CertifiedMatching xs,
          ∀ d : TDA.Persistence.Morse.MatchingInput.CertifiedMatching xs,
            d.pairs.length ≤ c.pairs.length := by
  obtain ⟨G, -, hdecode, -, -⟩ := reduceVC_decodes x
  exact ⟨input G, hdecode, exists_max_certifiedMatching G⟩

/-- A source instance is a yes-instance exactly when the threshold of its output is at most the
pair count of a maximum certified matching of the decoded input. -/
theorem reduceVC_optimal_threshold
    (x : Cslib.Complexity.VertexCoverInstance)
    {xs : TDA.Persistence.Reduction.FiniteInput.Input}
    (hdecode : decodeFaces (reduceVC x).1 = some xs)
    (c : TDA.Persistence.Morse.MatchingInput.CertifiedMatching xs)
    (hmax : ∀ d : TDA.Persistence.Morse.MatchingInput.CertifiedMatching xs,
      d.pairs.length ≤ c.pairs.length) :
    x ∈ Cslib.Complexity.VertexCover ↔ (reduceVC x).2 ≤ c.pairs.length := by
  rw [reduceVC_iff, mem_morseYes_iff_le_of_max hdecode c hmax]

/-- Twice the threshold of an output is at most the number of faces of the decoded input. -/
theorem reduceVC_two_mul_threshold_le (x : Cslib.Complexity.VertexCoverInstance)
    {xs : TDA.Persistence.Reduction.FiniteInput.Input}
    (hdecode : decodeFaces (reduceVC x).1 = some xs) :
    2 * (reduceVC x).2 ≤ xs.length := by
  obtain ⟨G, k, hG, hthreshold, -⟩ := reduceVC_decodes x
  rw [hdecode] at hG
  cases Option.some.inj hG
  have hlen : (input G).length = (toWire G k).1.length := by
    rw [toWire_faces, List.length_map]
  rw [hthreshold, hlen, toWire_record_count, capacity_eq]
  omega

/-- A source instance is a yes-instance exactly when a maximum certified matching of the decoded
input leaves at most the face count minus twice the threshold of the output critical. -/
theorem reduceVC_optimal_critical_threshold
    (x : Cslib.Complexity.VertexCoverInstance)
    {xs : TDA.Persistence.Reduction.FiniteInput.Input}
    (hdecode : decodeFaces (reduceVC x).1 = some xs)
    (c : TDA.Persistence.Morse.MatchingInput.CertifiedMatching xs)
    (hmax : ∀ d : TDA.Persistence.Morse.MatchingInput.CertifiedMatching xs,
      d.pairs.length ≤ c.pairs.length) :
    x ∈ Cslib.Complexity.VertexCover ↔
      c.critical.length ≤ xs.length - 2 * (reduceVC x).2 := by
  rw [reduceVC_optimal_threshold x hdecode c hmax]
  have hcount := c.critical_length_add
  have hbound := reduceVC_two_mul_threshold_le x hdecode
  omega

end TDA.Persistence.Morse.Optimal
