import TDA.Persistence.Morse.Optimal.Forward
import TDA.Persistence.Morse.Optimal.PortGraphExamples

set_option autoImplicit false

open TDA.Simplicial TDA.Persistence.Morse

namespace TDA.Persistence.Morse.Optimal.ForwardExamples

open TDA.Persistence.Morse.Optimal
open TDA.Persistence.Morse.Optimal.PortGraphExamples

private theorem cover_case (G : Graph) (S : Finset (Fin G.n)) (h : covers G S)
    (skipCount pairCount : ℕ) (hskip : S.card = skipCount)
    (hcapacity : capacity G = pairCount + skipCount) :
    (∃ p : Peel (Patch.complex (ports G)), skipped p = skipCount) ∧
      (∃ R : Rel (target G), IsAcyclicMatching R ∧ pairs (target G) R = pairCount) := by
  obtain ⟨p, hp⟩ := cover_peel G S h
  obtain ⟨R, hR, hmatching⟩ := cover_matching G S h
  refine ⟨⟨p, hp.trans hskip⟩, ⟨R, hR, ?_⟩⟩
  rw [hskip, hcapacity] at hmatching
  omega

/-- The empty graph's pad is matched, while the empty cover causes no skipped triangle. -/
theorem empty_graph_case :
    (∃ p : Peel (Patch.complex (ports emptyGraph)), skipped p = 0) ∧
      (∃ R : Rel (target emptyGraph), IsAcyclicMatching R ∧
        pairs (target emptyGraph) R = 4) := by
  have hcapacity : capacity emptyGraph = 4 := by
    have hshape := empty_graph_shape
    unfold capacity Patch.size
    simp only [hshape.1, hshape.2.1, hshape.2.2]
  exact cover_case emptyGraph ∅ (by simp [covers, emptyGraph]) 0 4 (by simp) (by omega)

/-- An edgeless graph with one vertex has an order with no skipped triangles. -/
theorem isolated_empty_cover_case :
    (∃ p : Peel (Patch.complex (ports isolatedVertexGraph)), skipped p = 0) ∧
      (∃ R : Rel (target isolatedVertexGraph), IsAcyclicMatching R ∧
        pairs (target isolatedVertexGraph) R = 35) := by
  have hcapacity : capacity isolatedVertexGraph = 35 := by
    have hshape := isolated_vertex_shape
    unfold capacity Patch.size
    simp only [hshape.1, hshape.2.1, hshape.2.2]
  exact cover_case isolatedVertexGraph ∅ (by
      intro e he
      cases he) 0 35
    (by simp) (by omega)

/-- A singleton cover of an isolated vertex gives one skipped triangle and 34 pairs. -/
theorem isolated_singleton_cover_case :
    (∃ p : Peel (Patch.complex (ports isolatedVertexGraph)), skipped p = 1) ∧
      (∃ R : Rel (target isolatedVertexGraph), IsAcyclicMatching R ∧
        pairs (target isolatedVertexGraph) R = 34) := by
  have hcapacity : capacity isolatedVertexGraph = 35 := by
    have hshape := isolated_vertex_shape
    unfold capacity Patch.size
    simp only [hshape.1, hshape.2.1, hshape.2.2]
  let v : Fin isolatedVertexGraph.n := ⟨0, by norm_num [isolatedVertexGraph]⟩
  have hcover : covers isolatedVertexGraph {v} := by
    intro e he
    cases he
  exact cover_case isolatedVertexGraph {v} hcover 1 34 (by simp [v]) (by omega)

/-- The left singleton cover of the one-edge graph gives one skip and 252 pairs. -/
theorem single_edge_left_cover_case :
    (∃ p : Peel (Patch.complex (ports singleEdgeGraph)), skipped p = 1) ∧
      (∃ R : Rel (target singleEdgeGraph), IsAcyclicMatching R ∧
        pairs (target singleEdgeGraph) R = 252) := by
  let left : Fin singleEdgeGraph.n := ⟨0, by norm_num [singleEdgeGraph]⟩
  have hcover : covers singleEdgeGraph {left} := by
    intro e he
    change e ∈ [((0 : Fin 2), (1 : Fin 2))] at he
    have he' : e = ((0 : Fin 2), (1 : Fin 2)) := List.mem_singleton.mp he
    rw [he']
    refine Or.inl (Finset.mem_singleton.mpr ?_)
    apply Fin.ext
    rfl
  have hcapacity : capacity singleEdgeGraph = 253 := by
    have hshape := single_edge_shape
    unfold capacity Patch.size
    simp only [hshape.1, hshape.2.1, hshape.2.2]
  exact cover_case singleEdgeGraph {left} hcover 1 252 (by simp [left]) (by omega)

/-- The right singleton cover of the one-edge graph gives one skip and 252 pairs. -/
theorem single_edge_right_cover_case :
    (∃ p : Peel (Patch.complex (ports singleEdgeGraph)), skipped p = 1) ∧
      (∃ R : Rel (target singleEdgeGraph), IsAcyclicMatching R ∧
        pairs (target singleEdgeGraph) R = 252) := by
  let right : Fin singleEdgeGraph.n := ⟨1, by norm_num [singleEdgeGraph]⟩
  have hcover : covers singleEdgeGraph {right} := by
    intro e he
    change e ∈ [((0 : Fin 2), (1 : Fin 2))] at he
    have he' : e = ((0 : Fin 2), (1 : Fin 2)) := List.mem_singleton.mp he
    rw [he']
    refine Or.inr (Finset.mem_singleton.mpr ?_)
    apply Fin.ext
    rfl
  have hcapacity : capacity singleEdgeGraph = 253 := by
    have hshape := single_edge_shape
    unfold capacity Patch.size
    simp only [hshape.1, hshape.2.1, hshape.2.2]
  exact cover_case singleEdgeGraph {right} hcover 1 252 (by simp [right]) (by omega)

/-- Choosing both vertices of the one-edge graph gives two skips and 251 pairs. -/
theorem single_edge_both_cover_case :
    (∃ p : Peel (Patch.complex (ports singleEdgeGraph)), skipped p = 2) ∧
      (∃ R : Rel (target singleEdgeGraph), IsAcyclicMatching R ∧
        pairs (target singleEdgeGraph) R = 251) := by
  let left : Fin singleEdgeGraph.n := ⟨0, by norm_num [singleEdgeGraph]⟩
  let right : Fin singleEdgeGraph.n := ⟨1, by norm_num [singleEdgeGraph]⟩
  have hcover : covers singleEdgeGraph {left, right} := by
    intro e he
    change e ∈ [((0 : Fin 2), (1 : Fin 2))] at he
    have he' : e = ((0 : Fin 2), (1 : Fin 2)) := List.mem_singleton.mp he
    rw [he']
    refine Or.inl (Finset.mem_insert.mpr (Or.inl ?_))
    apply Fin.ext
    rfl
  have hcapacity : capacity singleEdgeGraph = 253 := by
    have hshape := single_edge_shape
    unfold capacity Patch.size
    simp only [hshape.1, hshape.2.1, hshape.2.2]
  exact cover_case singleEdgeGraph {left, right} hcover 2 251 (by simp [left, right]) (by omega)

/-- A two-vertex cover of the triangle graph gives two skips and 656 pairs. -/
theorem triangle_two_vertex_cover_case :
    (∃ p : Peel (Patch.complex (ports triangleGraph)), skipped p = 2) ∧
      (∃ R : Rel (target triangleGraph), IsAcyclicMatching R ∧
        pairs (target triangleGraph) R = 656) := by
  let v0 : Fin triangleGraph.n := ⟨0, by norm_num [triangleGraph]⟩
  let v1 : Fin triangleGraph.n := ⟨1, by norm_num [triangleGraph]⟩
  have hcover : covers triangleGraph {v0, v1} := by
    intro e he
    change e ∈ [((0 : Fin 3), (1 : Fin 3)), ((0 : Fin 3), (2 : Fin 3)),
      ((1 : Fin 3), (2 : Fin 3))] at he
    rcases List.mem_cons.mp he with he | he
    · subst e
      refine Or.inl (Finset.mem_insert.mpr (Or.inl ?_))
      apply Fin.ext
      rfl
    · rcases List.mem_cons.mp he with he | he
      · subst e
        refine Or.inl (Finset.mem_insert.mpr (Or.inl ?_))
        apply Fin.ext
        rfl
      · rcases List.mem_cons.mp he with he | he
        · subst e
          refine Or.inl (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr ?_)))
          apply Fin.ext
          rfl
        · cases he
  have hcapacity : capacity triangleGraph = 658 := by
    have hrows : triangleGraph.n + 2 * triangleGraph.edges.length = 9 := by decide
    have hcolumns : triangleGraph.n + triangleGraph.edges.length = 6 := by decide
    have hmass : Patch.mass (ports triangleGraph) = 33 := by
      rw [mass_ports]
      decide
    unfold capacity Patch.size
    simp only [hrows, hmass, hcolumns]
  exact cover_case triangleGraph {v0, v1} hcover 2 656 (by simp [v0, v1]) (by omega)

end TDA.Persistence.Morse.Optimal.ForwardExamples
