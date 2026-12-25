import TDA.Persistence.Morse.Optimal.PortGraph

open TDA.Simplicial

namespace TDA.Persistence.Morse.Optimal.PortGraphExamples

open TDA.Persistence.Morse.Optimal

/-- The empty graph has no vertex or edge positions. -/
def emptyGraph : Graph where
  n := 0
  edges := []
  lt := by simp
  unique := by simp

/-- A graph with one isolated vertex. -/
def isolatedVertexGraph : Graph where
  n := 1
  edges := []
  lt := by simp
  unique := by simp

/-- The graph with the single edge from vertex 0 to vertex 1. -/
def singleEdgeGraph : Graph where
  n := 2
  edges := [((0 : Fin 2), (1 : Fin 2))]
  lt := by
    intro e he
    simp only [List.mem_singleton] at he
    subst e
    decide
  unique := by decide

/-- The 3-cycle, with all edges in increasing endpoint order. -/
def triangleGraph : Graph where
  n := 3
  edges := [((0 : Fin 3), (1 : Fin 3)), ((0 : Fin 3), (2 : Fin 3)),
    ((1 : Fin 3), (2 : Fin 3))]
  lt := by
    intro e he
    simp only [List.mem_cons] at he
    rcases he with he | he | he | hnil
    · subst e
      decide
    · subst e
      decide
    · subst e
      decide
    · simp at hnil
  unique := by decide

/-- The empty instance has zero row positions, columns and port occurrences. -/
theorem empty_graph_shape :
    emptyGraph.n + 2 * emptyGraph.edges.length = 0 ∧
      emptyGraph.n + emptyGraph.edges.length = 0 ∧
      Patch.mass (ports emptyGraph) = 0 := by
  simp [emptyGraph, mass_ports]

/-- A single isolated vertex remains a column with one occurrence. -/
theorem isolated_vertex_shape :
    isolatedVertexGraph.n + 2 * isolatedVertexGraph.edges.length = 1 ∧
      isolatedVertexGraph.n + isolatedVertexGraph.edges.length = 1 ∧
      Patch.mass (ports isolatedVertexGraph) = 1 := by
  simp [isolatedVertexGraph, mass_ports]

/-- Every boundary side of the isolated vertex row has exactly one triangle in its column. -/
theorem isolated_vertex_boundary_hit (h : Fin 3) :
    Nat.card {t : Patch.PatchTri (ports isolatedVertexGraph)
      (vertexCol isolatedVertexGraph ⟨0, by simp [isolatedVertexGraph]⟩) //
        Patch.incident (ports isolatedVertexGraph)
          (.inl (vertexRow isolatedVertexGraph
            ⟨0, by simp [isolatedVertexGraph]⟩, h))
          (.inl ⟨vertexCol isolatedVertexGraph
            ⟨0, by simp [isolatedVertexGraph]⟩, t⟩)} = 1 := by
  unfold isolatedVertexGraph
  rw [rowHits_card, vertexRow_count_vertexCol]
  simp

/-- The one-edge graph has four rows, three columns and twelve occurrences. -/
theorem single_edge_shape :
    singleEdgeGraph.n + 2 * singleEdgeGraph.edges.length = 4 ∧
      singleEdgeGraph.n + singleEdgeGraph.edges.length = 3 ∧
      Patch.mass (ports singleEdgeGraph) = 12 := by
  simp [singleEdgeGraph, mass_ports]

/-- The first vertex column of the one-edge instance is `[0, 2, 2]`. -/
theorem single_edge_vertex0_ports :
    (ports singleEdgeGraph).rows
      (vertexCol singleEdgeGraph ⟨0, by simp [singleEdgeGraph]⟩) =
      [(⟨0, by simp [singleEdgeGraph]⟩ :
        Fin (singleEdgeGraph.n + 2 * singleEdgeGraph.edges.length)),
        ⟨2, by simp [singleEdgeGraph]⟩, ⟨2, by simp [singleEdgeGraph]⟩] := by
  unfold singleEdgeGraph
  decide

/-- The second vertex column of the one-edge instance is `[1, 3, 3]`. -/
theorem single_edge_vertex1_ports :
    (ports singleEdgeGraph).rows
      (vertexCol singleEdgeGraph ⟨1, by simp [singleEdgeGraph]⟩) =
      [(⟨1, by simp [singleEdgeGraph]⟩ :
        Fin (singleEdgeGraph.n + 2 * singleEdgeGraph.edges.length)),
        ⟨3, by simp [singleEdgeGraph]⟩, ⟨3, by simp [singleEdgeGraph]⟩] := by
  unfold singleEdgeGraph
  decide

/-- The edge column of the one-edge instance is `[2, 3, 0, 0, 1, 1]`. -/
theorem single_edge_edge_ports :
    (ports singleEdgeGraph).rows
      (edgeCol singleEdgeGraph ⟨0, by simp [singleEdgeGraph]⟩) =
      [(⟨2, by simp [singleEdgeGraph]⟩ :
        Fin (singleEdgeGraph.n + 2 * singleEdgeGraph.edges.length)),
        ⟨3, by simp [singleEdgeGraph]⟩, ⟨0, by simp [singleEdgeGraph]⟩,
        ⟨0, by simp [singleEdgeGraph]⟩, ⟨1, by simp [singleEdgeGraph]⟩,
        ⟨1, by simp [singleEdgeGraph]⟩] := by
  unfold singleEdgeGraph
  decide

/-- The first endpoint's incidence row has two distinct triangle hits in its vertex column
on each boundary side. -/
theorem single_edge_left_incidence_vertex_hits (h : Fin 3) :
    Nat.card {t : Patch.PatchTri (ports singleEdgeGraph)
      (vertexCol singleEdgeGraph ⟨0, by simp [singleEdgeGraph]⟩) //
        Patch.incident (ports singleEdgeGraph)
          (.inl (incidenceRow singleEdgeGraph
            ⟨0, by simp [singleEdgeGraph]⟩ (0 : Fin 2), h))
          (.inl ⟨vertexCol singleEdgeGraph
            ⟨0, by simp [singleEdgeGraph]⟩, t⟩)} = 2 := by
  unfold singleEdgeGraph
  rw [rowHits_card, incidenceRow_count_vertexCol]
  simp [endVertex]

/-- The first endpoint's incidence row has no triangle hit in the other vertex column. -/
theorem single_edge_left_incidence_other_vertex (h : Fin 3) :
    Nat.card {t : Patch.PatchTri (ports singleEdgeGraph)
      (vertexCol singleEdgeGraph ⟨1, by simp [singleEdgeGraph]⟩) //
        Patch.incident (ports singleEdgeGraph)
          (.inl (incidenceRow singleEdgeGraph
            ⟨0, by simp [singleEdgeGraph]⟩ (0 : Fin 2), h))
          (.inl ⟨vertexCol singleEdgeGraph
            ⟨1, by simp [singleEdgeGraph]⟩, t⟩)} = 0 := by
  unfold singleEdgeGraph
  rw [rowHits_card, incidenceRow_count_vertexCol]
  simp [endVertex]

/-- The first endpoint's incidence row has one triangle hit in its edge column. -/
theorem single_edge_left_incidence_edge_hit (h : Fin 3) :
    Nat.card {t : Patch.PatchTri (ports singleEdgeGraph)
      (edgeCol singleEdgeGraph ⟨0, by simp [singleEdgeGraph]⟩) //
        Patch.incident (ports singleEdgeGraph)
          (.inl (incidenceRow singleEdgeGraph
            ⟨0, by simp [singleEdgeGraph]⟩ (0 : Fin 2), h))
          (.inl ⟨edgeCol singleEdgeGraph
            ⟨0, by simp [singleEdgeGraph]⟩, t⟩)} = 1 := by
  unfold singleEdgeGraph
  rw [rowHits_card, incidenceRow_count_edgeCol]
  simp

/-- The second endpoint's incidence row has two distinct triangle hits in its vertex column
on each boundary side. -/
theorem single_edge_right_incidence_vertex_hits (h : Fin 3) :
    Nat.card {t : Patch.PatchTri (ports singleEdgeGraph)
      (vertexCol singleEdgeGraph ⟨1, by simp [singleEdgeGraph]⟩) //
        Patch.incident (ports singleEdgeGraph)
          (.inl (incidenceRow singleEdgeGraph
            ⟨0, by simp [singleEdgeGraph]⟩ (1 : Fin 2), h))
          (.inl ⟨vertexCol singleEdgeGraph
            ⟨1, by simp [singleEdgeGraph]⟩, t⟩)} = 2 := by
  unfold singleEdgeGraph
  rw [rowHits_card, incidenceRow_count_vertexCol]
  simp [endVertex]

/-- The second endpoint's incidence row has no triangle hit in the other vertex column. -/
theorem single_edge_right_incidence_other_vertex (h : Fin 3) :
    Nat.card {t : Patch.PatchTri (ports singleEdgeGraph)
      (vertexCol singleEdgeGraph ⟨0, by simp [singleEdgeGraph]⟩) //
        Patch.incident (ports singleEdgeGraph)
          (.inl (incidenceRow singleEdgeGraph
            ⟨0, by simp [singleEdgeGraph]⟩ (1 : Fin 2), h))
          (.inl ⟨vertexCol singleEdgeGraph
            ⟨0, by simp [singleEdgeGraph]⟩, t⟩)} = 0 := by
  unfold singleEdgeGraph
  rw [rowHits_card, incidenceRow_count_vertexCol]
  simp [endVertex]

/-- The second endpoint's incidence row has one triangle hit in its edge column. -/
theorem single_edge_right_incidence_edge_hit (h : Fin 3) :
    Nat.card {t : Patch.PatchTri (ports singleEdgeGraph)
      (edgeCol singleEdgeGraph ⟨0, by simp [singleEdgeGraph]⟩) //
        Patch.incident (ports singleEdgeGraph)
          (.inl (incidenceRow singleEdgeGraph
            ⟨0, by simp [singleEdgeGraph]⟩ (1 : Fin 2), h))
          (.inl ⟨edgeCol singleEdgeGraph
            ⟨0, by simp [singleEdgeGraph]⟩, t⟩)} = 1 := by
  unfold singleEdgeGraph
  rw [rowHits_card, incidenceRow_count_edgeCol]
  simp

/-- Each endpoint vertex row occurs twice in the one-edge column. -/
theorem single_edge_vertex_row_edge_hit (v : Fin 2) :
    ((ports singleEdgeGraph).rows
      (edgeCol singleEdgeGraph ⟨0, by simp [singleEdgeGraph]⟩)).count
      (vertexRow singleEdgeGraph v) = 2 := by
  unfold singleEdgeGraph
  rw [vertexRow_count_edgeCol]
  fin_cases v <;> simp [endVertex]

/-- The 3-cycle has nine rows, six columns and thirty-three occurrences. -/
theorem triangle_graph_shape :
    triangleGraph.n + 2 * triangleGraph.edges.length = 9 ∧
      triangleGraph.n + triangleGraph.edges.length = 6 ∧
      Patch.mass (ports triangleGraph) = 33 := by
  simp [triangleGraph, mass_ports]

end TDA.Persistence.Morse.Optimal.PortGraphExamples
