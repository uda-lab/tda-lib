import TDA.Topology.VertexCover

/-! # The vertex cover of the boundary of a triangle -/

namespace TDA.Topology.VertexCoverExamples

open TDA.Simplicial Realization

/-- The boundary of the triangle on `Fin 3`: every nonempty proper subset is a face. -/
def triangleBoundary : PreAbstractSimplicialComplex (Fin 3) where
  faces := {σ | σ.Nonempty ∧ σ ≠ Finset.univ}
  isRelLowerSet_faces := by
    rintro σ ⟨hne, hσ⟩
    exact ⟨hne, fun ρ hρ hρne =>
      ⟨hρne, fun h => hσ (Finset.univ_subset_iff.mp (h ▸ hρ))⟩⟩

theorem mem_triangleBoundary {σ : Finset (Fin 3)} :
    σ ∈ triangleBoundary ↔ σ.Nonempty ∧ σ ≠ Finset.univ :=
  Iff.rfl

/-- The link of the vertex `0` in the boundary of the triangle consists of the two other
vertices. -/
theorem mem_link_triangleBoundary (σ : Finset (Fin 3)) :
    σ ∈ link triangleBoundary 0 ↔ σ = {1} ∨ σ = {2} := by
  simp only [mem_link, mem_triangleBoundary]
  revert σ
  decide

/-- Deleting the vertex `0` from the boundary of the triangle leaves the opposite edge. -/
theorem mem_deletion_triangleBoundary (σ : Finset (Fin 3)) :
    σ ∈ deletion triangleBoundary {0} ↔ σ = {1} ∨ σ = {2} ∨ σ = {1, 2} := by
  simp only [mem_deletion, mem_triangleBoundary]
  revert σ
  decide

/-- The cover attached to the vertex `0` of the boundary of the triangle, with its three
homotopy types: the opposite edge, a contractible open star and the two-point link. -/
theorem triangleBoundary_vertexCover :
    interior (vertexComplement triangleBoundary 0) ∪
        interior (coordinateStar triangleBoundary 0) = Set.univ ∧
      Nonempty (ContinuousMap.HomotopyEquiv (vertexComplement triangleBoundary 0)
        (Realization (deletion triangleBoundary {0}))) ∧
      ContractibleSpace (coordinateStar triangleBoundary 0) ∧
      Nonempty (ContinuousMap.HomotopyEquiv
        ↥(vertexComplement triangleBoundary 0 ∩ coordinateStar triangleBoundary 0)
        (Realization (link triangleBoundary 0))) :=
  ⟨interior_vertexComplement_union_interior_coordinateStar 0,
    ⟨deletionHomotopyEquiv triangleBoundary 0⟩,
    contractibleSpace_coordinateStar (by rw [mem_triangleBoundary]; decide),
    ⟨linkHomotopyEquiv triangleBoundary 0⟩⟩

end TDA.Topology.VertexCoverExamples
