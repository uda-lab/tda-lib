import TDA.Simplicial.GraphComponentCountExamples
import TDA.Simplicial.GraphUniformExpectation

set_option autoImplicit false

namespace TDA.Simplicial.Graph.Examples

open MeasureTheory TDA.Filtration TDA.Persistence

/-- On the complete graph on one vertex, which has no edges, the expected weight of Kruskal's
minimum spanning tree under independent uniform `[0,1]` edge weights is `0`. -/
theorem integral_mst_weight_completeGraph_fin_one
    [Fintype (⊤ : SimpleGraph (Fin 1)).edgeSet] :
    (∫ ω, spanningTreeWeight (⊤ : SimpleGraph (Fin 1)) ω (kruskalGraph ⊤ ω)
      ∂uniformWeightMeasure (⊤ : SimpleGraph (Fin 1)).edgeSet) = 0 := by
  rw [integral_mst_weight_eq_componentCountOracle _ SimpleGraph.connected_top,
    componentCountOracle_completeGraph_fin_one]
  norm_num

/-- On the complete graph on two vertices, the expected weight of Kruskal's minimum spanning
tree under independent uniform `[0,1]` edge weights is `1 / 2`. -/
theorem integral_mst_weight_completeGraph_fin_two
    [Fintype (⊤ : SimpleGraph (Fin 2)).edgeSet] :
    (∫ ω, spanningTreeWeight (⊤ : SimpleGraph (Fin 2)) ω (kruskalGraph ⊤ ω)
      ∂uniformWeightMeasure (⊤ : SimpleGraph (Fin 2)).edgeSet) = 1 / 2 := by
  rw [integral_mst_weight_eq_componentCountOracle _ SimpleGraph.connected_top,
    componentCountOracle_completeGraph_fin_two]
  norm_num

/-- On the complete graph on three vertices, the expected weight of Kruskal's minimum
spanning tree under independent uniform `[0,1]` edge weights is `3 / 4`. -/
theorem integral_mst_weight_completeGraph_fin_three
    [Fintype (⊤ : SimpleGraph (Fin 3)).edgeSet] :
    (∫ ω, spanningTreeWeight (⊤ : SimpleGraph (Fin 3)) ω (kruskalGraph ⊤ ω)
      ∂uniformWeightMeasure (⊤ : SimpleGraph (Fin 3)).edgeSet) = 3 / 4 := by
  rw [integral_mst_weight_eq_componentCountOracle _ SimpleGraph.connected_top,
    componentCountOracle_completeGraph_fin_three]
  norm_num

/-- On the complete graph on one vertex, the expected sum of the finite degree-zero lifetimes
over a field, under independent uniform `[0,1]` edge weights clamped to `[0,1]`, is `0`. -/
theorem integral_totalPersistence_one_completeGraph_fin_one (k : Type) [Field k]
    [Fintype (⊤ : SimpleGraph (Fin 1)).edgeSet]
    [Fintype (TDA.Simplicial.TotalFace (complex (⊤ : SimpleGraph (Fin 1))))] :
    (∫ ω, Diagram.totalPersistence 1
        (dgm k (edgeSetWeightFilter (⊤ : SimpleGraph (Fin 1)) (clampUnitWeight ω)
          (clampUnitWeight_nonneg ω)) 0)
      ∂uniformWeightMeasure (⊤ : SimpleGraph (Fin 1)).edgeSet) = 0 := by
  rw [integral_totalPersistence_one_eq_componentCountOracle k _ SimpleGraph.connected_top,
    componentCountOracle_completeGraph_fin_one]
  norm_num

/-- On the complete graph on two vertices, the expected sum of the finite degree-zero
lifetimes over a field, under independent uniform `[0,1]` edge weights clamped to `[0,1]`,
is `1 / 2`. -/
theorem integral_totalPersistence_one_completeGraph_fin_two (k : Type) [Field k]
    [Fintype (⊤ : SimpleGraph (Fin 2)).edgeSet]
    [Fintype (TDA.Simplicial.TotalFace (complex (⊤ : SimpleGraph (Fin 2))))] :
    (∫ ω, Diagram.totalPersistence 1
        (dgm k (edgeSetWeightFilter (⊤ : SimpleGraph (Fin 2)) (clampUnitWeight ω)
          (clampUnitWeight_nonneg ω)) 0)
      ∂uniformWeightMeasure (⊤ : SimpleGraph (Fin 2)).edgeSet) = 1 / 2 := by
  rw [integral_totalPersistence_one_eq_componentCountOracle k _ SimpleGraph.connected_top,
    componentCountOracle_completeGraph_fin_two]
  norm_num

/-- On the complete graph on three vertices, the expected sum of the finite degree-zero
lifetimes over a field, under independent uniform `[0,1]` edge weights clamped to `[0,1]`,
is `3 / 4`. -/
theorem integral_totalPersistence_one_completeGraph_fin_three (k : Type) [Field k]
    [Fintype (⊤ : SimpleGraph (Fin 3)).edgeSet]
    [Fintype (TDA.Simplicial.TotalFace (complex (⊤ : SimpleGraph (Fin 3))))] :
    (∫ ω, Diagram.totalPersistence 1
        (dgm k (edgeSetWeightFilter (⊤ : SimpleGraph (Fin 3)) (clampUnitWeight ω)
          (clampUnitWeight_nonneg ω)) 0)
      ∂uniformWeightMeasure (⊤ : SimpleGraph (Fin 3)).edgeSet) = 3 / 4 := by
  rw [integral_totalPersistence_one_eq_componentCountOracle k _ SimpleGraph.connected_top,
    componentCountOracle_completeGraph_fin_three]
  norm_num

end TDA.Simplicial.Graph.Examples
