import TDAFrontier.Persistence.Morse.Optimal.Hardness
import TDAFrontier.Persistence.Morse.Optimal.HardnessEncoding
import TDAFrontier.Persistence.Morse.Optimal.HardnessReduction
import TDA.Persistence.Morse.FiniteInputMatching

/-!
# Fixtures for the vertex-cover reduction

A sparse source graph with repeated declarations, a reversed duplicate edge, a repeated edge, a
loop and an edge to an undeclared vertex normalizes to two positions and one edge. At budget `0`
the empty source graph gives the rooted padding triangle alone. The raw port columns of the sparse
graph agree with the columns of `ports singleEdge`. The certified emitter `emitVC` is evaluated on
both graphs.
-/

set_option autoImplicit false

namespace TDA.Persistence.Morse.Optimal

open Cslib.Complexity TDA.Persistence.Reduction.FiniteInput
open TDA.Persistence.Morse.MatchingInput

/-- Two declared vertices, one of them listed twice; five declared edges, of which only the
edges between `9` and `1000000` count. -/
private def sparse : Cslib.Complexity.Graph :=
  ⟨[1000000, 9, 1000000], [(9, 1000000), (1000000, 9), (9, 1000000), (9, 9), (9, 42)]⟩

private def empty : Cslib.Complexity.Graph := ⟨[], []⟩

example : sparse.distinctVertices = [1000000, 9] := by decide

example : denseEdges sparse = [(0, 1)] := by decide

private theorem sparse_card : sparse.vertices.toFinset.card = 2 := by decide

private theorem sparse_adj : sparse.toSimpleGraph.Adj 9 1000000 :=
  Cslib.Complexity.Graph.toSimpleGraph_adj.mpr ⟨by decide, Or.inl (by decide)⟩

private theorem sparse_mem {u : ℕ} (hu : u ∈ sparse.vertices) : u = 1000000 ∨ u = 9 := by
  simp only [sparse, List.mem_cons, List.not_mem_nil, or_false] at hu
  tauto

/-! ### The sparse graph at the budgets `0` to `3` -/

example : (reduceVC ⟨sparse, 0⟩).2 = 253 := by rw [reduceVC_threshold]; decide

example : (reduceVC ⟨sparse, 1⟩).2 = 252 := by rw [reduceVC_threshold]; decide

example : (reduceVC ⟨sparse, 2⟩).2 = 251 := by rw [reduceVC_threshold]; decide

example : (reduceVC ⟨sparse, 3⟩).2 = 253 := by rw [reduceVC_threshold]; decide

/-- No declared vertex is spent, so the edge between `9` and `1000000` is not covered. -/
example : reduceVC ⟨sparse, 0⟩ ∉ morseYes := by
  rw [← reduceVC_iff, mem_VertexCover_iff_mk]
  rintro ⟨S, -, hS, hcard⟩
  rw [Finset.card_eq_zero.mp hcard] at hS
  simpa using hS 9 (by decide) 1000000 (by decide) sparse_adj

example : reduceVC ⟨sparse, 1⟩ ∈ morseYes := by
  rw [← reduceVC_iff, mem_VertexCover_iff_mk]
  refine ⟨{9}, by decide, fun u hu v hv huv => ?_, rfl⟩
  rcases sparse_mem hu with rfl | rfl <;> rcases sparse_mem hv with rfl | rfl
  · exact absurd rfl huv.ne
  · simp
  · simp
  · exact absurd rfl huv.ne

example : reduceVC ⟨sparse, 2⟩ ∈ morseYes := by
  rw [← reduceVC_iff, mem_VertexCover_iff_mk]
  refine ⟨{1000000, 9}, by decide, fun u hu _ _ _ => Or.inl ?_, rfl⟩
  rcases sparse_mem hu with rfl | rfl <;> simp

/-- The budget `3` exceeds the two declared vertices: the output is the fixed single-edge wire
with budget `0`, which is rejected. -/
example :
    reduceVC ⟨sparse, 3⟩ = toWire singleEdge 0 ∧ reduceVC ⟨sparse, 3⟩ ∉ morseYes := by
  refine ⟨reduceVC_of_lt _ (by rw [sparse_card]; decide), ?_⟩
  rw [← reduceVC_iff, mem_VertexCover_iff_exists_card_le]
  rintro ⟨h, -⟩
  rw [sparse_card] at h
  exact absurd h (by decide)

/-! ### The empty graph -/

private theorem empty_zero : reduceVC ⟨empty, 0⟩ = toWire (denseGraph empty) 0 :=
  reduceVC_of_le _ (by decide)

example : (reduceVC ⟨empty, 0⟩).2 = 4 := by rw [reduceVC_threshold]; decide

example : reduceVC ⟨empty, 0⟩ ∈ morseYes := by
  rw [← reduceVC_iff, mem_VertexCover_iff_mk]
  exact ⟨∅, by simp, by simp [empty], rfl⟩

private theorem empty_n : (denseGraph empty).n = 0 := rfl

private theorem empty_edges : (denseGraph empty).edges.length = 0 := by
  rw [denseGraph_edges_length]
  decide

private theorem empty_capacity : capacity (denseGraph empty) = 4 := by
  rw [capacity_eq, empty_edges]
  rfl

/-- The output lists eleven faces: four vertices, six edges and the padding triangle. -/
example : (reduceVC ⟨empty, 0⟩).1.length = 11 ∧
    ((reduceVC ⟨empty, 0⟩).1.filter (fun face => decide (face.length = 3))).length = 1 := by
  rw [empty_zero, toWire_record_count, toWire_triangles_count, empty_edges]
  exact ⟨rfl, rfl⟩

/-- A maximum certified matching of the decoded input has four pairs, the threshold. -/
example {xs : Input} (hdecode : decodeFaces (reduceVC ⟨empty, 0⟩).1 = some xs)
    (c : CertifiedMatching xs) (hmax : ∀ d : CertifiedMatching xs,
      d.pairs.length ≤ c.pairs.length) :
    c.pairs.length = 4 := by
  have hyes := (reduceVC_optimal_threshold ⟨empty, 0⟩ hdecode c hmax).mp (by
    rw [mem_VertexCover_iff_mk]
    exact ⟨∅, by simp, by simp [empty], rfl⟩)
  have hthreshold : (reduceVC ⟨empty, 0⟩).2 = 4 := by rw [reduceVC_threshold]; decide
  rw [empty_zero, decodeFaces_toWire] at hdecode
  cases Option.some.inj hdecode
  have hcheck := (check_eq_true_iff _ c.pairs c.rank).mpr ⟨c.isMatching, c.isTopologicalRank⟩
  obtain ⟨Q, hQ, hle⟩ :=
    (reaches_iff_checked _ c.pairs.length).mpr ⟨c.pairs, le_rfl, c.rank, hcheck⟩
  obtain ⟨R, hR, hbest⟩ := exists_optimal_matching (denseGraph empty)
  obtain ⟨S, -, hcount, -⟩ := optimal_pair_count (denseGraph empty) R hR hbest
  have hcap := empty_capacity
  have := hbest Q hQ
  omega

/-- The budget `1` exceeds the empty vertex list: the fixed single-edge wire, rejected. -/
example : reduceVC ⟨empty, 1⟩ = toWire singleEdge 0 ∧ (reduceVC ⟨empty, 1⟩).2 = 253 ∧
    reduceVC ⟨empty, 1⟩ ∉ morseYes := by
  refine ⟨reduceVC_of_lt _ (by decide), by rw [reduceVC_threshold]; decide, ?_⟩
  rw [← reduceVC_iff, mem_VertexCover_iff_exists_card_le]
  rintro ⟨h, -⟩
  exact absurd h (by decide)

/-! ### Face counts, root labels and maximum pair counts -/

private theorem sparse_n : (denseGraph sparse).n = 2 := by
  rw [denseGraph_n]
  decide

private theorem sparse_edges : (denseGraph sparse).edges.length = 1 := by
  rw [denseGraph_edges_length]
  decide

/-- The sparse output at budget `2` has root label `78` and `79 + 336 + 175 = 590` faces. -/
example : rootId (denseGraph sparse) = 78 ∧
    ((reduceVC ⟨sparse, 2⟩).1.filter (fun face => decide (face.length = 1))).length = 79 ∧
    ((reduceVC ⟨sparse, 2⟩).1.filter (fun face => decide (face.length = 2))).length = 336 ∧
    ((reduceVC ⟨sparse, 2⟩).1.filter (fun face => decide (face.length = 3))).length = 175 ∧
    (reduceVC ⟨sparse, 2⟩).1.length = 590 := by
  rw [reduceVC_of_le _ (by rw [sparse_card]), rootId_eq, toWire_vertices_count,
    toWire_edges_count, toWire_triangles_count, toWire_record_count]
  simp [sparse_n, sparse_edges]

/-- The empty output at budget `0` has root label `3` and `4 + 6 + 1` faces. -/
example : rootId (denseGraph empty) = 3 ∧
    ((reduceVC ⟨empty, 0⟩).1.filter (fun face => decide (face.length = 1))).length = 4 ∧
    ((reduceVC ⟨empty, 0⟩).1.filter (fun face => decide (face.length = 2))).length = 6 := by
  rw [empty_zero, rootId_eq, toWire_vertices_count, toWire_edges_count, empty_edges]
  exact ⟨rfl, rfl, rfl⟩

/-- A maximum certified matching has at most the capacity minus a lower bound on cover sizes. -/
private theorem max_pairs_add_le (G : Graph) (b : ℕ)
    (hb : ∀ S : Finset (Fin G.n), covers G S → b ≤ S.card)
    (c : CertifiedMatching (input G)) :
    c.pairs.length + b ≤ capacity G := by
  have hcheck := (check_eq_true_iff _ c.pairs c.rank).mpr ⟨c.isMatching, c.isTopologicalRank⟩
  obtain ⟨Q, hQ, hle⟩ :=
    (reaches_iff_checked G c.pairs.length).mpr ⟨c.pairs, le_rfl, c.rank, hcheck⟩
  obtain ⟨R, hR, hbest⟩ := exists_optimal_matching G
  obtain ⟨S, hS, hcount, -⟩ := optimal_pair_count G R hR hbest
  have := hbest Q hQ
  have := hb S hS
  omega

/-- A maximum certified matching reaches the threshold of every budget admitting a cover. -/
private theorem le_max_pairs (G : Graph) (k : ℕ)
    (hk : ∃ S : Finset (Fin G.n), covers G S ∧ S.card ≤ k)
    (c : CertifiedMatching (input G))
    (hmax : ∀ d : CertifiedMatching (input G), d.pairs.length ≤ c.pairs.length) :
    capacity G - k ≤ c.pairs.length :=
  (mem_morseYes_iff_le_of_max (decodeFaces_toWire G k) c hmax).mp ((toWire_iff G k).mpr hk)

/-- A single edge needs one vertex in each cover, and one endpoint covers it. -/
private theorem max_pairs_of_edge (G : Graph) (hcap : capacity G = 253)
    (hb : ∀ S : Finset (Fin G.n), covers G S → 1 ≤ S.card)
    (hk : ∃ S : Finset (Fin G.n), covers G S ∧ S.card ≤ 1)
    (c : CertifiedMatching (input G))
    (hmax : ∀ d : CertifiedMatching (input G), d.pairs.length ≤ c.pairs.length) :
    c.pairs.length = 252 := by
  have h1 := max_pairs_add_le G 1 hb c
  have h2 := le_max_pairs G 1 hk c hmax
  omega

/-- The fixed output, for the sparse graph at budget `3` and the empty graph at budget `1`, has
root label `78` and `590` faces. -/
example : rootId singleEdge = 78 ∧ (toWire singleEdge 0).1.length = 590 := by
  rw [rootId_eq, toWire_record_count]
  exact ⟨rfl, rfl⟩

/-- The fixed output decodes to the single-edge input, whose maximum certified matchings have
`252` pairs; this covers the sparse graph at budget `3` and the empty graph at budget `1`. -/
example (c : CertifiedMatching (input singleEdge))
    (hmax : ∀ d : CertifiedMatching (input singleEdge), d.pairs.length ≤ c.pairs.length) :
    c.pairs.length = 252 := by
  refine max_pairs_of_edge singleEdge (by rw [capacity_eq]; rfl) (fun S hS => ?_)
    ⟨{⟨0, by decide⟩}, fun e he => ?_, by simp⟩ c hmax
  · rcases hS (⟨0, by decide⟩, ⟨1, by decide⟩) (by decide) with h | h <;>
      exact Finset.card_pos.mpr ⟨_, h⟩
  · have : e = (⟨0, by decide⟩, ⟨1, by decide⟩) := List.mem_singleton.mp he
    subst this
    simp

/-- The sparse output at budget `2` decodes to an input whose maximum certified matchings have
`252` pairs. -/
example (c : CertifiedMatching (input (denseGraph sparse)))
    (hmax : ∀ d : CertifiedMatching (input (denseGraph sparse)),
      d.pairs.length ≤ c.pairs.length) :
    c.pairs.length = 252 := by
  have hedge : ((⟨0, by rw [sparse_n]; decide⟩ : Fin (denseGraph sparse).n),
      (⟨1, by rw [sparse_n]; decide⟩ : Fin (denseGraph sparse).n)) ∈
      (denseGraph sparse).edges :=
    (mem_denseGraph_edges sparse _ _).mpr ⟨Fin.mk_lt_mk.mpr (by decide), by decide⟩
  refine max_pairs_of_edge (denseGraph sparse)
    (by rw [capacity_eq, sparse_edges]; simp only [sparse_n]) (fun S hS => ?_)
    ⟨{⟨0, by rw [sparse_n]; decide⟩}, fun e he => ?_, by simp⟩ c hmax
  · rcases hS _ hedge with h | h <;> exact Finset.card_pos.mpr ⟨_, h⟩
  · have hlen := sparse_edges
    have he' : e = (⟨0, by rw [sparse_n]; decide⟩, ⟨1, by rw [sparse_n]; decide⟩) := by
      obtain ⟨l, hl⟩ : ∃ a, (denseGraph sparse).edges = [a] :=
        List.length_eq_one_iff.mp hlen
      rw [hl] at he hedge
      exact (List.mem_singleton.mp he).trans (List.mem_singleton.mp hedge).symm
    subst he'
    simp

end TDA.Persistence.Morse.Optimal

namespace TDA.Persistence.Morse.Optimal

/-! ### Raw port columns -/

/-- The sparse graph's dense port columns: the vertex columns of positions `0` and `1`, then the
column of its one edge, whose endpoint rows are `2` and `3`. -/
example : rawPortColumns sparse.distinctVertices.length (denseEdges sparse) =
    [[0, 2, 2], [1, 3, 3], [2, 3, 0, 0, 1, 1]] := by decide

/-- The same columns, read from `ports` of the single-edge graph. -/
example : (List.ofFn (ports singleEdge).rows).map (List.map Fin.val) =
    [[0, 2, 2], [1, 3, 3], [2, 3, 0, 0, 1, 1]] := by decide

/-- The empty source graph has no port columns. -/
example : rawPortColumns empty.distinctVertices.length (denseEdges empty) = [] := by decide

/-- A path `1 - 0 - 2`: vertex `0` is the first endpoint of both edges, so its column lists rows
`3` and `5`, each twice, in edge order. -/
example : rawPortColumns 3 [(0, 1), (0, 2)] =
    [[0, 3, 3, 5, 5], [1, 4, 4], [2, 6, 6], [3, 4, 0, 0, 1, 1], [5, 6, 0, 0, 2, 2]] := by decide

/-- A path `0 - 1 - 2`: vertex `1` is the second endpoint of edge `0` and the first endpoint of
edge `1`, and its column lists the first-endpoint rows before the second-endpoint rows. -/
example : rawPortColumns 3 [(0, 1), (1, 2)] =
    [[0, 3, 3], [1, 5, 5, 4, 4], [2, 6, 6], [3, 4, 0, 0, 1, 1], [5, 6, 1, 1, 2, 2]] := by decide

/-! ### The certified emitter -/

/-- The emitter evaluated on the sparse graph: thresholds at the budgets `0` to `3`, the last one
from the fixed branch. -/
example : (emitVC ⟨sparse, 0⟩).2 = 253 ∧ (emitVC ⟨sparse, 1⟩).2 = 252 ∧
    (emitVC ⟨sparse, 2⟩).2 = 251 ∧ (emitVC ⟨sparse, 3⟩).2 = 253 := by decide

/-- The emitted faces of the sparse graph at budget `2`: `79` vertices, `336` edges and `175`
triangles. -/
example : (emitVC ⟨sparse, 2⟩).1.length = 590 ∧
    (rawBucket (emitVC ⟨sparse, 2⟩).1 1).length = 79 ∧
    (rawBucket (emitVC ⟨sparse, 2⟩).1 2).length = 336 ∧
    (rawBucket (emitVC ⟨sparse, 2⟩).1 3).length = 175 := by decide +kernel

/-- Beyond the budget guard the emitter returns the fixed single-edge wire, for the sparse graph at
budget `3` and for the empty graph at budget `1`. -/
example : emitVC ⟨sparse, 3⟩ = toWire singleEdge 0 ∧ emitVC ⟨empty, 1⟩ = toWire singleEdge 0 := by
  rw [emitVC_eq_reduceVC, emitVC_eq_reduceVC]
  exact ⟨reduceVC_of_lt _ (by decide), reduceVC_of_lt _ (by decide)⟩

/-- The complete wire of the empty graph at budget `0`: the padding triangle on `0`, `1`, `2`, the
root `3` with its three spokes, and threshold `4`. -/
example : emitVC ⟨empty, 0⟩ =
    ([[0], [1], [2], [3], [0, 1], [0, 2], [1, 2], [0, 3], [1, 3], [2, 3], [0, 1, 2]], 4) := by
  decide

/-- The emitted wires are accepted exactly on the source instances with a vertex cover, so the
decisions above hold for the emitter. -/
example (x : Cslib.Complexity.VertexCoverInstance) :
    x ∈ Cslib.Complexity.VertexCover ↔ emitVC x ∈ morseYes := by
  rw [emitVC_eq_reduceVC, reduceVC_iff]

example (c : TDA.Persistence.Morse.MatchingInput.CertifiedMatching
      (input (denseGraph empty)))
    (hmax : ∀ d : TDA.Persistence.Morse.MatchingInput.CertifiedMatching
      (input (denseGraph empty)),
      d.pairs.length ≤ c.pairs.length) :
    c.pairs.length = 4 ∧ c.critical.length = 3 ∧
      (⟨empty, 0⟩ : Cslib.Complexity.VertexCoverInstance) ∈ Cslib.Complexity.VertexCover ∧
      ((⟨empty, 0⟩ : Cslib.Complexity.VertexCoverInstance) ∈ Cslib.Complexity.VertexCover ↔
        c.critical.length ≤ 3) := by
  let x : Cslib.Complexity.VertexCoverInstance := ⟨empty, 0⟩
  have hdecode : decodeFaces (reduceVC x).1 = some (input (denseGraph empty)) := by
    rw [show x = ⟨empty, 0⟩ by rfl, empty_zero]
    exact decodeFaces_toWire (denseGraph empty) 0
  have hcover : x ∈ Cslib.Complexity.VertexCover := by
    rw [Cslib.Complexity.mem_VertexCover_iff_mk]
    exact ⟨∅, by simp, by simp [empty], rfl⟩
  have hthreshold : (reduceVC x).2 = 4 := by
    rw [reduceVC_threshold]
    decide
  have hpairLower := (reduceVC_optimal_threshold x hdecode c hmax).mp hcover
  rw [hthreshold] at hpairLower
  have hpairUpper : c.pairs.length ≤ 4 := by
    have h := max_pairs_add_le (denseGraph empty) 0 (by intro S hS; omega) c
    rw [empty_capacity] at h
    omega
  have hpair : c.pairs.length = 4 := by omega
  have hlen : (input (denseGraph empty)).length = 11 := by decide +kernel
  have hcritical : c.critical.length = 3 := by
    have hsum := c.critical_length_add
    omega
  have hdecision := reduceVC_optimal_critical_threshold x hdecode c hmax
  have hdecision' : x ∈ Cslib.Complexity.VertexCover ↔ c.critical.length ≤ 3 := by
    simpa [hlen, hthreshold] using hdecision
  exact ⟨hpair, hcritical, hcover, hdecision'⟩

example (c : TDA.Persistence.Morse.MatchingInput.CertifiedMatching (input singleEdge))
    (hmax : ∀ d : TDA.Persistence.Morse.MatchingInput.CertifiedMatching
      (input singleEdge), d.pairs.length ≤ c.pairs.length) :
    c.pairs.length = 252 ∧ c.critical.length = 86 ∧
      (⟨empty, 1⟩ : Cslib.Complexity.VertexCoverInstance) ∉ Cslib.Complexity.VertexCover ∧
      ((⟨empty, 1⟩ : Cslib.Complexity.VertexCoverInstance) ∈ Cslib.Complexity.VertexCover ↔
        c.critical.length ≤ 84) := by
  let x : Cslib.Complexity.VertexCoverInstance := ⟨empty, 1⟩
  have hdecode : decodeFaces (reduceVC x).1 = some (input singleEdge) := by
    rw [show x = ⟨empty, 1⟩ by rfl, reduceVC_of_lt _ (by decide)]
    exact decodeFaces_toWire singleEdge 0
  have hpair : c.pairs.length = 252 := by
    refine max_pairs_of_edge singleEdge (by rw [capacity_eq]; rfl) (fun S hS => ?_)
      ⟨{⟨0, by decide⟩}, fun e he => ?_, by simp⟩ c hmax
    · rcases hS (⟨0, by decide⟩, ⟨1, by decide⟩) (by decide) with h | h <;>
        exact Finset.card_pos.mpr ⟨_, h⟩
    · have he' : e = (⟨0, by decide⟩, ⟨1, by decide⟩) :=
        List.mem_singleton.mp he
      subst he'
      simp
  have hlen : (input singleEdge).length = 590 := by decide +kernel
  have hcritical : c.critical.length = 86 := by
    have hsum := c.critical_length_add
    omega
  have hthreshold : (reduceVC x).2 = 253 := by
    rw [reduceVC_threshold]
    decide
  have hdecision := reduceVC_optimal_critical_threshold x hdecode c hmax
  have hdecision' : x ∈ Cslib.Complexity.VertexCover ↔ c.critical.length ≤ 84 := by
    simpa [hlen, hthreshold] using hdecision
  have hnot : x ∉ Cslib.Complexity.VertexCover := by
    intro hx
    have := hdecision'.mp hx
    omega
  exact ⟨hpair, hcritical, hnot, hdecision'⟩

end TDA.Persistence.Morse.Optimal
