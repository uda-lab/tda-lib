import TDA.Simplicial.GraphKruskalMST

set_option autoImplicit false

universe u

namespace TDA.Simplicial.Graph.Examples.Triangle

open SimpleGraph TDA.Filtration TDA.Persistence

noncomputable section

/-- The complete graph on three vertices. -/
def triangleGraph : SimpleGraph (Fin 3) := SimpleGraph.completeGraph (Fin 3)

private def edge01 : triangleGraph.edgeSet :=
  ⟨s((0 : Fin 3), (1 : Fin 3)), by simp [triangleGraph]⟩

private def edge12 : triangleGraph.edgeSet :=
  ⟨s((1 : Fin 3), (2 : Fin 3)), by simp [triangleGraph]⟩

private def edge02 : triangleGraph.edgeSet :=
  ⟨s((0 : Fin 3), (2 : Fin 3)), by simp [triangleGraph]⟩

/-- Give edges `01` and `12` weight one and the remaining triangle edge weight two. -/
def triangleWeight (e : triangleGraph.edgeSet) : ℝ :=
  if e.val = s((0 : Fin 3), (1 : Fin 3)) then 1
  else if e.val = s((1 : Fin 3), (2 : Fin 3)) then 1 else 2

private theorem triangleWeight_edge01 : triangleWeight edge01 = 1 := by
  simp [triangleWeight, edge01]

private theorem triangleWeight_edge12 : triangleWeight edge12 = 1 := by
  simp [triangleWeight, edge12]

private theorem triangleWeight_edge02 : triangleWeight edge02 = 2 := by
  simp [triangleWeight, edge02]

/-- The triangle edges `01`, `12` and `02` have weights one, one and two. -/
theorem triangle_edge_weights :
    triangleWeight
        ⟨s((0 : Fin 3), (1 : Fin 3)), by simp [triangleGraph]⟩ = 1 ∧
      triangleWeight
        ⟨s((1 : Fin 3), (2 : Fin 3)), by simp [triangleGraph]⟩ = 1 ∧
      triangleWeight
        ⟨s((0 : Fin 3), (2 : Fin 3)), by simp [triangleGraph]⟩ = 2 := by
  refine ⟨?_, ?_, ?_⟩
  · simpa [edge01] using triangleWeight_edge01
  · simpa [edge12] using triangleWeight_edge12
  · simpa [edge02] using triangleWeight_edge02

/-- Every edge in the triangle has nonnegative weight. -/
theorem triangleWeight_nonneg (e : triangleGraph.edgeSet) : 0 ≤ triangleWeight e := by
  unfold triangleWeight
  split_ifs <;> norm_num

private theorem triangleGraph_connected : triangleGraph.Connected := by
  simp [triangleGraph]

private theorem triangleThreshold_connected :
    (weightThresholdGraph triangleGraph triangleWeight 1).Connected := by
  let H := weightThresholdGraph triangleGraph triangleWeight 1
  have h01 : H.Adj 0 1 := by
    apply (weightThresholdGraph_adj_iff triangleGraph triangleWeight 1 0 1).2
    have h01 : triangleGraph.Adj 0 1 := by simp [triangleGraph]
    refine ⟨h01, ?_⟩
    have hweight : triangleWeight
        ⟨s((0 : Fin 3), (1 : Fin 3)), triangleGraph.mem_edgeSet.mpr h01⟩ = 1 := by
      simpa [edge01] using triangleWeight_edge01
    rw [hweight]
  have h12 : H.Adj 1 2 := by
    apply (weightThresholdGraph_adj_iff triangleGraph triangleWeight 1 1 2).2
    have h12 : triangleGraph.Adj 1 2 := by simp [triangleGraph]
    refine ⟨h12, ?_⟩
    have hweight : triangleWeight
        ⟨s((1 : Fin 3), (2 : Fin 3)), triangleGraph.mem_edgeSet.mpr h12⟩ = 1 := by
      simpa [edge12] using triangleWeight_edge12
    rw [hweight]
  have r01 := h01.reachable
  have r12 := h12.reachable
  refine ⟨?_⟩
  intro x y
  fin_cases x <;> fin_cases y
  · exact Reachable.refl _
  · exact r01
  · exact r01.trans r12
  · exact r01.symm
  · exact Reachable.refl _
  · exact r12
  · exact r12.symm.trans r01.symm
  · exact r12.symm
  · exact Reachable.refl _

private theorem triangleAcceptedCard :
    (kruskalAccepted triangleGraph triangleWeight).card = 2 := by
  have hcard := kruskalAccepted_card triangleGraph triangleWeight triangleGraph_connected
  simp at hcard
  omega

private theorem triangleAcceptedWeight (e : triangleGraph.edgeSet)
    (he : e ∈ kruskalAccepted triangleGraph triangleWeight) : triangleWeight e = 1 := by
  have hcomponents := TDA.Simplicial.Graph.connectedComponentNatCardEqOne _
    triangleThreshold_connected
  have hcut :=
    kruskalThreshold_component_count triangleGraph triangleWeight triangleGraph_connected 1
  rw [hcomponents] at hcut
  have hfilter :
      ((kruskalAccepted triangleGraph triangleWeight).filter
        (fun e => 1 < triangleWeight e)).card = 0 := by
    omega
  have hnot : ¬1 < triangleWeight e := by
    intro hgt
    have hefilter :
        e ∈ (kruskalAccepted triangleGraph triangleWeight).filter
          (fun f : triangleGraph.edgeSet => 1 < triangleWeight f) := by
      simp only [Finset.mem_filter]
      exact ⟨he, hgt⟩
    have hpos : 0 <
        ((kruskalAccepted triangleGraph triangleWeight).filter
          (fun e => 1 < triangleWeight e)).card :=
      Finset.card_pos.mpr ⟨e, hefilter⟩
    omega
  have hge : 1 ≤ triangleWeight e := by
    unfold triangleWeight
    split_ifs <;> norm_num
  exact le_antisymm (le_of_not_gt hnot) hge

private theorem triangleAcceptedWeightMultiset :
    (kruskalAccepted triangleGraph triangleWeight).val.map triangleWeight =
      ({1, 1} : Multiset ℝ) := by
  calc
    _ = (kruskalAccepted triangleGraph triangleWeight).val.map (fun _ => (1 : ℝ)) := by
      apply Multiset.map_congr rfl
      intro e he
      exact triangleAcceptedWeight e (Finset.mem_coe.mp he)
    _ = _ := by
      rw [Multiset.map_const']
      change Multiset.replicate
        (kruskalAccepted triangleGraph triangleWeight).card (1 : ℝ) = ({1, 1} : Multiset ℝ)
      rw [triangleAcceptedCard]
      rfl

private theorem triangleKruskalBarcodePoints :
    (kruskalH0Barcode triangleGraph triangleWeight).points =
      {(0, ⊤)} + {(0, (1 : WithTop ℝ))} + {(0, (1 : WithTop ℝ))} := by
  classical
  change {((0 : ℝ), ⊤)} +
      ((kruskalAccepted triangleGraph triangleWeight).filter
        (fun e => 0 < triangleWeight e)).val.map
          (fun e => ((0 : ℝ), (triangleWeight e : WithTop ℝ))) = _
  have hfilter :
      (kruskalAccepted triangleGraph triangleWeight).filter
          (fun e => 0 < triangleWeight e) =
        kruskalAccepted triangleGraph triangleWeight := by
    ext e
    simp only [Finset.mem_filter]
    constructor
    · exact And.left
    · intro he
      exact ⟨he, by rw [triangleAcceptedWeight e he]; norm_num⟩
  rw [hfilter]
  have hmap :
      (kruskalAccepted triangleGraph triangleWeight).val.map
          (fun e => ((0 : ℝ), (triangleWeight e : WithTop ℝ))) =
        ((kruskalAccepted triangleGraph triangleWeight).val.map
          (fun e : triangleGraph.edgeSet => triangleWeight e)).map
          (fun d : ℝ => ((0 : ℝ), (d : WithTop ℝ))) := by
    rw [Multiset.map_map]
    apply Multiset.map_congr rfl
    intro e he
    rfl
  calc
    _ = {((0 : ℝ), ⊤)} +
        ((kruskalAccepted triangleGraph triangleWeight).val.map
          (fun e : triangleGraph.edgeSet => triangleWeight e)).map
          (fun d : ℝ => ((0 : ℝ), (d : WithTop ℝ))) :=
            congrArg (fun s : Multiset (ℝ × WithTop ℝ) => {((0 : ℝ), ⊤)} + s) hmap
    _ = {((0 : ℝ), ⊤)} +
        ({1, 1} : Multiset ℝ).map
          (fun d : ℝ => ((0 : ℝ), (d : WithTop ℝ))) := by
      rw [triangleAcceptedWeightMultiset]
    _ = _ := by simp [add_comm]

/-- The triangle has two death grades at one, and both its finite H₀ persistence and
Kruskal tree weight equal two. -/
theorem triangle_1_1_2
    [Fintype (TDA.Simplicial.TotalFace (TDA.Simplicial.Graph.complex triangleGraph))] :
    (dgm ℝ (edgeSetWeightFilter triangleGraph triangleWeight triangleWeight_nonneg) 0).points =
        {(0, ⊤)} + {(0, (1 : WithTop ℝ))} + {(0, (1 : WithTop ℝ))} ∧
      Diagram.totalPersistence 1
          (dgm ℝ (edgeSetWeightFilter triangleGraph triangleWeight triangleWeight_nonneg) 0) =
        spanningTreeWeight triangleGraph triangleWeight
          (kruskalGraph triangleGraph triangleWeight) ∧
      spanningTreeWeight triangleGraph triangleWeight
        (kruskalGraph triangleGraph triangleWeight) = 2 := by
  refine ⟨?_, totalPersistence_one_eq_mst_weight ℝ triangleGraph triangleWeight
    triangleGraph_connected triangleWeight_nonneg, ?_⟩
  · rw [dgm_edgeSetWeightFilter_eq_kruskalH0Barcode ℝ triangleGraph triangleWeight
      triangleGraph_connected triangleWeight_nonneg]
    exact triangleKruskalBarcodePoints
  · rw [kruskalGraph_weight_eq_accepted_sum, triangleAcceptedWeightMultiset]
    norm_num

example :
    Module.finrank ℚ
      (simplicialHomology
        (Geometry.AbstractSimplicialComplex.ofSimpleGraph
          triangleGraph).toPreAbstractSimplicialComplex ℚ 0) = 1 := by
  rw [← complex_eq_mathlib_ofSimpleGraph, finrank_homology_eq_natCard_connectedComponent]
  exact connectedComponentNatCardEqOne triangleGraph triangleGraph_connected

example :
    letI : Fintype (TotalFace (complex triangleGraph)) := Fintype.ofFinite _
    Diagram.totalPersistence 1
      (dgm ℝ (edgeSetWeightFilter triangleGraph triangleWeight triangleWeight_nonneg) 0) = 2 :=
  letI : Fintype (TotalFace (complex triangleGraph)) := Fintype.ofFinite _
  triangle_1_1_2.2.1.trans triangle_1_1_2.2.2

end
end TDA.Simplicial.Graph.Examples.Triangle

namespace TDA.Simplicial.Graph.Examples.ZeroWeight

open SimpleGraph TDA.Filtration TDA.Persistence

noncomputable section

/-- The complete graph on two vertices with zero edge weights has no finite ordinary H₀ bars. -/
theorem zeroWeight_edges_produce_no_finite_bar
    [Fintype (TDA.Simplicial.TotalFace
      (TDA.Simplicial.Graph.complex (SimpleGraph.completeGraph (Fin 2))))] :
    (dgm ℝ
      (edgeSetWeightFilter (SimpleGraph.completeGraph (Fin 2))
        (fun _ => (0 : ℝ)) (by intro _; norm_num)) 0).points = {(0, ⊤)} := by
  rw [dgm_edgeSetWeightFilter_eq_kruskalH0Barcode ℝ
    (SimpleGraph.completeGraph (Fin 2)) (fun _ => (0 : ℝ))
    (by simp) (by intro _; norm_num)]
  simp [kruskalH0Barcode]

end
end TDA.Simplicial.Graph.Examples.ZeroWeight
