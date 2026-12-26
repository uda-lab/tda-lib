import TDA.Persistence.Morse.Optimal.Wire
import TDA.Persistence.Morse.Optimal.PortGraphExamples
import TDA.Persistence.Morse.Optimal.ThresholdExamples

set_option autoImplicit false

namespace TDA.Persistence.Morse.Optimal.WireGraphExamples

open TDA.Persistence.Morse.Optimal
open TDA.Simplicial

private theorem empty_edges_cover_empty (G : Graph) (hedges : G.edges = []) :
    covers G ∅ := by
  intro e he
  rw [hedges] at he
  simp at he

theorem empty_graph_wire_sizes :
    ((toWire PortGraphExamples.emptyGraph 0).1.filter
      (fun face => decide (face.length = 1))).length = 4 ∧
    ((toWire PortGraphExamples.emptyGraph 0).1.filter
      (fun face => decide (face.length = 2))).length = 6 ∧
    ((toWire PortGraphExamples.emptyGraph 0).1.filter
      (fun face => decide (face.length = 3))).length = 1 ∧
    (toWire PortGraphExamples.emptyGraph 0).2 = 4 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [PortGraphExamples.emptyGraph] using
      toWire_vertices_count PortGraphExamples.emptyGraph 0
  · simpa [PortGraphExamples.emptyGraph] using
      toWire_edges_count PortGraphExamples.emptyGraph 0
  · simpa [PortGraphExamples.emptyGraph] using
      toWire_triangles_count PortGraphExamples.emptyGraph 0
  · rw [toWire_threshold]
    rw [ThresholdExamples.accepted_graph_capacities.1]

theorem isolated_vertex_wire_sizes :
    ((toWire PortGraphExamples.isolatedVertexGraph 0).1.filter
      (fun face => decide (face.length = 1))).length = 16 ∧
    ((toWire PortGraphExamples.isolatedVertexGraph 0).1.filter
      (fun face => decide (face.length = 2))).length = 48 ∧
    ((toWire PortGraphExamples.isolatedVertexGraph 0).1.filter
      (fun face => decide (face.length = 3))).length = 20 ∧
    (toWire PortGraphExamples.isolatedVertexGraph 0).2 = 35 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [PortGraphExamples.isolatedVertexGraph] using
      toWire_vertices_count PortGraphExamples.isolatedVertexGraph 0
  · simpa [PortGraphExamples.isolatedVertexGraph] using
      toWire_edges_count PortGraphExamples.isolatedVertexGraph 0
  · simpa [PortGraphExamples.isolatedVertexGraph] using
      toWire_triangles_count PortGraphExamples.isolatedVertexGraph 0
  · rw [toWire_threshold]
    have hcap : capacity PortGraphExamples.isolatedVertexGraph = 35 := by
      unfold capacity Patch.size
      simp only [PortGraphExamples.isolated_vertex_shape.1,
        PortGraphExamples.isolated_vertex_shape.2.1,
        PortGraphExamples.isolated_vertex_shape.2.2]
    rw [hcap]

theorem edgeless_graphs_accept_zero :
    toWire PortGraphExamples.emptyGraph 0 ∈ morseYes ∧
      toWire PortGraphExamples.isolatedVertexGraph 0 ∈ morseYes := by
  constructor
  · apply (toWire_iff PortGraphExamples.emptyGraph 0).2
    exact ⟨∅, empty_edges_cover_empty _ rfl, by simp⟩
  · apply (toWire_iff PortGraphExamples.isolatedVertexGraph 0).2
    exact ⟨∅, empty_edges_cover_empty _ rfl, by simp⟩

theorem single_edge_wire_sizes :
    ((toWire PortGraphExamples.singleEdgeGraph 0).1.filter
      (fun face => decide (face.length = 1))).length = 79 ∧
    ((toWire PortGraphExamples.singleEdgeGraph 0).1.filter
      (fun face => decide (face.length = 2))).length = 336 ∧
    ((toWire PortGraphExamples.singleEdgeGraph 0).1.filter
      (fun face => decide (face.length = 3))).length = 175 ∧
    (toWire PortGraphExamples.singleEdgeGraph 0).2 = 253 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [PortGraphExamples.singleEdgeGraph] using
      toWire_vertices_count PortGraphExamples.singleEdgeGraph 0
  · simpa [PortGraphExamples.singleEdgeGraph] using
      toWire_edges_count PortGraphExamples.singleEdgeGraph 0
  · simpa [PortGraphExamples.singleEdgeGraph] using
      toWire_triangles_count PortGraphExamples.singleEdgeGraph 0
  · rw [toWire_threshold]
    rw [ThresholdExamples.accepted_graph_capacities.2.1]

private def singleEdgeVertex0 : Fin PortGraphExamples.singleEdgeGraph.n :=
  ⟨0, by simp [PortGraphExamples.singleEdgeGraph]⟩

private theorem singleEdgeVertex0_covers :
    covers PortGraphExamples.singleEdgeGraph {singleEdgeVertex0} := by
  intro e he
  change e ∈ [((0 : Fin 2), (1 : Fin 2))] at he
  have he' : e = ((0 : Fin 2), (1 : Fin 2)) := List.mem_singleton.mp he
  subst e
  apply Or.inl
  apply Finset.mem_singleton.mpr
  apply Fin.ext
  rfl

theorem single_edge_thresholds_and_answers :
    (toWire PortGraphExamples.singleEdgeGraph 0).2 = 253 ∧
    (toWire PortGraphExamples.singleEdgeGraph 1).2 = 252 ∧
    (toWire PortGraphExamples.singleEdgeGraph 3).2 = 250 ∧
    toWire PortGraphExamples.singleEdgeGraph 0 ∉ morseYes ∧
    toWire PortGraphExamples.singleEdgeGraph 1 ∈ morseYes ∧
    toWire PortGraphExamples.singleEdgeGraph 3 ∈ morseYes := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [toWire_threshold]
    rw [ThresholdExamples.accepted_graph_capacities.2.1]
  · rw [toWire_threshold]
    rw [ThresholdExamples.accepted_graph_capacities.2.1]
  · rw [toWire_threshold]
    rw [ThresholdExamples.accepted_graph_capacities.2.1]
  · rw [toWire_iff]
    rintro ⟨S, hcover, hcard⟩
    have hcard0 : S.card = 0 := by omega
    have hS : S = ∅ := Finset.card_eq_zero.mp hcard0
    have hedge : ((0 : Fin 2), (1 : Fin 2)) ∈ PortGraphExamples.singleEdgeGraph.edges := by
      change ((0 : Fin 2), (1 : Fin 2)) ∈ [((0 : Fin 2), (1 : Fin 2))]
      exact List.mem_singleton.mpr rfl
    have hcovered := hcover _ hedge
    rw [hS] at hcovered
    rcases hcovered with h0 | h1
    · exact Finset.notMem_empty _ h0
    · exact Finset.notMem_empty _ h1
  · exact (toWire_iff PortGraphExamples.singleEdgeGraph 1).2
      ⟨{singleEdgeVertex0}, singleEdgeVertex0_covers, by simp [singleEdgeVertex0]⟩
  · exact (toWire_iff PortGraphExamples.singleEdgeGraph 3).2
      ⟨{singleEdgeVertex0}, singleEdgeVertex0_covers, by simp [singleEdgeVertex0]⟩

theorem single_edge_raw_wire_bridge :
    toWireRaw 2 [((0, 1) : ℕ × ℕ)] 1 = toWire PortGraphExamples.singleEdgeGraph 1 := by
  simpa [PortGraphExamples.singleEdgeGraph] using
    toWireRaw_eq_toWire PortGraphExamples.singleEdgeGraph 1

theorem single_edge_rooted_face_facts :
    padFace PortGraphExamples.singleEdgeGraph ∈
        (TDA.Persistence.Reduction.FiniteInput.faces
          (input PortGraphExamples.singleEdgeGraph)).toFinset ∧
      (padFace PortGraphExamples.singleEdgeGraph).card = 3 ∧
      ∀ v : Fin (Patch.size (ports PortGraphExamples.singleEdgeGraph)),
        spokeFace PortGraphExamples.singleEdgeGraph v ∈
            (TDA.Persistence.Reduction.FiniteInput.faces
              (input PortGraphExamples.singleEdgeGraph)).toFinset ∧
          ∀ face ∈ (TDA.Persistence.Reduction.FiniteInput.faces
            (input PortGraphExamples.singleEdgeGraph)).toFinset,
            spokeFace PortGraphExamples.singleEdgeGraph v ⊆ face →
              face = spokeFace PortGraphExamples.singleEdgeGraph v := by
  exact ⟨(input_pad_is_triangle PortGraphExamples.singleEdgeGraph).1,
    (input_pad_is_triangle PortGraphExamples.singleEdgeGraph).2,
    fun v => input_spoke_is_maximal PortGraphExamples.singleEdgeGraph v⟩

end TDA.Persistence.Morse.Optimal.WireGraphExamples
