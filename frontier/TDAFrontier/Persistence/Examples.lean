import TDAFrontier.Persistence.Morse.Optimal.Hardness
import TDAFrontier.Persistence.Morse.Optimal.HardnessEncoding

/-!
# Fixtures for the vertex-cover reduction

A sparse source graph with repeated declarations, a reversed duplicate edge, a repeated edge, a
loop and an edge to an undeclared vertex normalizes to two positions and one edge. The empty
source graph gives the rooted padding triangle alone. The raw port columns of the sparse graph
agree with the columns of `ports singleEdge`.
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
example : reduceVC ⟨sparse, 3⟩ = toWire singleEdge 0 ∧ reduceVC ⟨sparse, 3⟩ ∉ morseYes := by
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
  obtain ⟨Q, hQ, hle⟩ := (reaches_iff_checked _ c.pairs.length).mpr ⟨c.pairs, le_rfl, c.rank, hcheck⟩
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

end TDA.Persistence.Morse.Optimal

/-! ### Raw port columns -/

namespace TDA.Persistence.Morse.Optimal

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

end TDA.Persistence.Morse.Optimal
