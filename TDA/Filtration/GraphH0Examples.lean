import TDA.Filtration.GraphEdgeWeight
import TDA.Simplicial.GraphComponentH0Inclusion

set_option autoImplicit false

namespace TDA.Filtration.GraphH0Examples

open TDA.Simplicial

/-- The complete graph on two vertices. -/
def twoVertexGraph : SimpleGraph (Fin 2) := ⊤

/-- The unit weight on the single edge of `twoVertexGraph`. -/
def twoVertexEdgeWeight : twoVertexGraph.edgeSet → ℝ := fun _ => 1

/-- The threshold graph of the unit-weight edge. -/
def twoVertexThresholdGraph (r : ℝ) : SimpleGraph (Fin 2) :=
  TDA.Filtration.thresholdGraph twoVertexGraph
    (edgeSetWeightOnFaces twoVertexGraph twoVertexEdgeWeight) r

/-- The edge-weight filtration on the two-vertex graph. -/
def twoVertexFilter : FilterFunction (TDA.Simplicial.Graph.complex twoVertexGraph) ℝ :=
  edgeSetWeightFilter twoVertexGraph twoVertexEdgeWeight
    (fun _ => by norm_num [twoVertexEdgeWeight])

private theorem twoVertexThresholdGraph_zero_eq_bot :
    twoVertexThresholdGraph 0 = ⊥ := by
  ext x y
  by_cases hxy : x = y
  · subst y
    simp [twoVertexThresholdGraph, TDA.Filtration.thresholdGraph, twoVertexGraph]
  · have hG : twoVertexGraph.Adj x y := by simp [twoVertexGraph, hxy]
    rw [twoVertexThresholdGraph,
      TDA.Filtration.thresholdGraph_adj_iff_edgeSetWeight
        twoVertexGraph twoVertexEdgeWeight 0 hG]
    simp [twoVertexEdgeWeight]

private theorem twoVertexThresholdGraph_one_eq_top :
    twoVertexThresholdGraph 1 = ⊤ := by
  ext x y
  by_cases hxy : x = y
  · subst y
    simp [twoVertexThresholdGraph, TDA.Filtration.thresholdGraph, twoVertexGraph]
  · have hG : twoVertexGraph.Adj x y := by simp [twoVertexGraph, hxy]
    rw [twoVertexThresholdGraph,
      TDA.Filtration.thresholdGraph_adj_iff_edgeSetWeight
        twoVertexGraph twoVertexEdgeWeight 1 hG]
    simp [twoVertexEdgeWeight, hxy]

private theorem twoVertexThresholdGraph_zero_le_one :
    twoVertexThresholdGraph 0 ≤ twoVertexThresholdGraph 1 := by
  rw [twoVertexThresholdGraph_zero_eq_bot, twoVertexThresholdGraph_one_eq_top]
  exact bot_le

private theorem twoVertexThreshold_sublevel (r : ℝ) (hr : 0 ≤ r) :
    TDA.Simplicial.Graph.complex (twoVertexThresholdGraph r) = twoVertexFilter.sublevel r := by
  simpa [twoVertexThresholdGraph, twoVertexFilter, edgeSetWeightFilter] using
    (TDA.Filtration.thresholdGraph_complex_eq_sublevel twoVertexGraph
      (edgeSetWeightOnFaces twoVertexGraph twoVertexEdgeWeight)
      (fun e => by simp [edgeSetWeightOnFaces, twoVertexEdgeWeight]) r hr)

private theorem twoVertexThreshold_zero_component_count :
    Fintype.card (twoVertexThresholdGraph 0).ConnectedComponent = 2 := by
  have hReach (u v : Fin 2) :
      (twoVertexThresholdGraph 0).Reachable u v ↔ u = v := by
    rw [twoVertexThresholdGraph_zero_eq_bot, SimpleGraph.reachable_bot]
  let f : Fin 2 → (twoVertexThresholdGraph 0).ConnectedComponent :=
    fun v => (twoVertexThresholdGraph 0).connectedComponentMk v
  have hbij : Function.Bijective f := by
    constructor
    · intro u v huv
      exact (hReach u v).mp (SimpleGraph.ConnectedComponent.eq.mp (by simpa [f] using huv))
    · intro c
      refine SimpleGraph.ConnectedComponent.ind (G := twoVertexThresholdGraph 0) ?_ c
      intro v
      exact ⟨v, rfl⟩
  let e : Fin 2 ≃ (twoVertexThresholdGraph 0).ConnectedComponent := Equiv.ofBijective f hbij
  calc
    Fintype.card (twoVertexThresholdGraph 0).ConnectedComponent = Fintype.card (Fin 2) :=
      Fintype.card_congr e.symm
    _ = 2 := Fintype.card_fin 2

private theorem twoVertexThreshold_one_component_count :
    Fintype.card (twoVertexThresholdGraph 1).ConnectedComponent = 1 := by
  have hsub : Subsingleton (twoVertexThresholdGraph 1).ConnectedComponent := by
    rw [twoVertexThresholdGraph_one_eq_top]
    exact SimpleGraph.Preconnected.subsingleton_connectedComponent
      (G := (⊤ : SimpleGraph (Fin 2))) SimpleGraph.preconnected_top
  apply Fintype.card_eq_one_iff_nonempty_unique.mpr
  refine ⟨{
    default := (twoVertexThresholdGraph 1).connectedComponentMk 0
    uniq := fun _ => hsub.elim _ _
  }⟩

/-- The unit edge enters at threshold one; its H₀ image has rank one. -/
theorem twoVertexThreshold_example :
    TDA.Simplicial.Graph.complex (twoVertexThresholdGraph 0) = twoVertexFilter.sublevel 0 ∧
    TDA.Simplicial.Graph.complex (twoVertexThresholdGraph 1) = twoVertexFilter.sublevel 1 ∧
    Fintype.card (twoVertexThresholdGraph 0).ConnectedComponent = 2 ∧
    ∃ h : twoVertexThresholdGraph 0 ≤ twoVertexThresholdGraph 1,
      Module.finrank ℚ (LinearMap.range
        (simplicialHomologyIncl ℚ (TDA.Simplicial.Graph.complex_mono h) 0).hom) = 1 := by
  refine ⟨twoVertexThreshold_sublevel 0 (by norm_num),
    twoVertexThreshold_sublevel 1 (by norm_num), ?_, ?_⟩
  · exact twoVertexThreshold_zero_component_count
  · refine ⟨twoVertexThresholdGraph_zero_le_one, ?_⟩
    calc
      Module.finrank ℚ (LinearMap.range
          (simplicialHomologyIncl ℚ
            (TDA.Simplicial.Graph.complex_mono twoVertexThresholdGraph_zero_le_one) 0).hom) =
          Fintype.card (twoVertexThresholdGraph 1).ConnectedComponent :=
        TDA.Simplicial.Graph.finrank_homologyIncl_range_eq_card_connectedComponent
          (k := ℚ) twoVertexThresholdGraph_zero_le_one
      _ = 1 := by
        exact twoVertexThreshold_one_component_count

end TDA.Filtration.GraphH0Examples
