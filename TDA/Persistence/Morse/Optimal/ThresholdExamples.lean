import TDA.Persistence.Morse.Optimal.Threshold
import TDA.Persistence.Morse.Optimal.PortGraphExamples

set_option autoImplicit false

open TDA.Simplicial TDA.Persistence.Morse

namespace TDA.Persistence.Morse.Optimal.ThresholdExamples

open TDA.Persistence.Morse.Optimal
open TDA.Persistence.Morse.Optimal.PortGraphExamples

/-- The three accepted graph instances have capacities 4, 253 and 658. -/
theorem accepted_graph_capacities :
    capacity emptyGraph = 4 ∧ capacity singleEdgeGraph = 253 ∧
      capacity triangleGraph = 658 := by
  have hempty := empty_graph_shape
  have hedge := single_edge_shape
  have htriangle := triangle_graph_shape
  constructor
  · unfold capacity Patch.size
    simp only [hempty.1, hempty.2.1, hempty.2.2]
  constructor
  · unfold capacity Patch.size
    simp only [hedge.1, hedge.2.1, hedge.2.2]
  · unfold capacity Patch.size
    simp only [htriangle.1, htriangle.2.1, htriangle.2.2]

/-- The empty graph's globally maximum matching has all four available pairs. -/
theorem empty_graph_optimal_pair_count :
    ∃ R : Rel (target emptyGraph), IsAcyclicMatching R ∧
      pairs (target emptyGraph) R = 4 := by
  obtain ⟨R, hR, hbest⟩ := exists_optimal_matching emptyGraph
  obtain ⟨S, _hcover, hcount, _hminimum⟩ := optimal_pair_count emptyGraph R hR hbest
  have hS : S = ∅ := by
    ext v
    exact Fin.elim0 v
  have hcapacity := accepted_graph_capacities.1
  refine ⟨R, hR, ?_⟩
  rw [hS, hcapacity] at hcount
  simpa using hcount

/-- Budget zero succeeds for the empty graph, whose vertex cover is empty. -/
theorem empty_graph_threshold_zero :
    reaches (target emptyGraph) (capacity emptyGraph - 0) := by
  apply (cover_iff_reaches emptyGraph 0).mp
  refine ⟨∅, ?_, by simp⟩
  intro e he
  change e ∈ ([] : List (Fin 0 × Fin 0)) at he
  cases he

/-- Budget zero fails for the one-edge graph, whose edge has no endpoint in the empty set. -/
theorem single_edge_threshold_zero :
    ¬ reaches (target singleEdgeGraph) (capacity singleEdgeGraph - 0) := by
  intro hreach
  obtain ⟨S, hcover, hS⟩ := (cover_iff_reaches singleEdgeGraph 0).mpr hreach
  have hScard : S.card = 0 := by omega
  have hSempty : S = ∅ := Finset.card_eq_zero.mp hScard
  have hedge : ((0 : Fin 2), (1 : Fin 2)) ∈ singleEdgeGraph.edges := by
    change ((0 : Fin 2), (1 : Fin 2)) ∈ [((0 : Fin 2), (1 : Fin 2))]
    exact List.mem_singleton.mpr rfl
  have hends := hcover _ hedge
  rw [hSempty] at hends
  rcases hends with h0 | h1
  · exact Finset.notMem_empty _ h0
  · exact Finset.notMem_empty _ h1

/-- A one-vertex cover of the one-edge graph witnesses its threshold at budget one. -/
theorem single_edge_threshold_one :
    reaches (target singleEdgeGraph) (capacity singleEdgeGraph - 1) := by
  let v : Fin singleEdgeGraph.n := ⟨0, by simp [singleEdgeGraph]⟩
  apply (cover_iff_reaches singleEdgeGraph 1).mp
  refine ⟨{v}, ?_, by simp⟩
  intro e he
  change e ∈ [((0 : Fin 2), (1 : Fin 2))] at he
  have he' : e = ((0 : Fin 2), (1 : Fin 2)) := List.mem_singleton.mp he
  subst e
  apply Or.inl
  apply Finset.mem_singleton.mpr
  apply Fin.ext
  rfl

/-- Budget zero fails for the triangle graph. -/
theorem triangle_threshold_zero :
    ¬ reaches (target triangleGraph) (capacity triangleGraph - 0) := by
  intro hreach
  obtain ⟨S, hcover, hS⟩ := (cover_iff_reaches triangleGraph 0).mpr hreach
  have hScard : S.card = 0 := by omega
  have hSempty : S = ∅ := Finset.card_eq_zero.mp hScard
  have hedge : ((0 : Fin 3), (1 : Fin 3)) ∈ triangleGraph.edges := by
    change ((0 : Fin 3), (1 : Fin 3)) ∈
      [((0 : Fin 3), (1 : Fin 3)), ((0 : Fin 3), (2 : Fin 3)),
        ((1 : Fin 3), (2 : Fin 3))]
    exact List.mem_cons.mpr (Or.inl rfl)
  have hends := hcover _ hedge
  rw [hSempty] at hends
  rcases hends with h0 | h1
  · exact Finset.notMem_empty _ h0
  · exact Finset.notMem_empty _ h1

/-- No cover of the triangle graph has size at most one, so budget one fails. -/
theorem triangle_threshold_one :
    ¬ reaches (target triangleGraph) (capacity triangleGraph - 1) := by
  intro hreach
  obtain ⟨S, hcover, hS⟩ := (cover_iff_reaches triangleGraph 1).mpr hreach
  let v0 : Fin triangleGraph.n := ⟨0, by simp [triangleGraph]⟩
  let v1 : Fin triangleGraph.n := ⟨1, by simp [triangleGraph]⟩
  let v2 : Fin triangleGraph.n := ⟨2, by simp [triangleGraph]⟩
  have huniq : ∀ {a b : Fin triangleGraph.n}, a ∈ S → b ∈ S → a = b :=
    Finset.card_le_one_iff.mp hS
  have h01 : v0 ∈ S ∨ v1 ∈ S :=
    hcover (v0, v1) (by
      change ((0 : Fin 3), (1 : Fin 3)) ∈
        [((0 : Fin 3), (1 : Fin 3)), ((0 : Fin 3), (2 : Fin 3)),
          ((1 : Fin 3), (2 : Fin 3))]
      exact List.mem_cons.mpr (Or.inl rfl))
  have h02 : v0 ∈ S ∨ v2 ∈ S :=
    hcover (v0, v2) (by
      change ((0 : Fin 3), (2 : Fin 3)) ∈
        [((0 : Fin 3), (1 : Fin 3)), ((0 : Fin 3), (2 : Fin 3)),
          ((1 : Fin 3), (2 : Fin 3))]
      exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl))))
  have h12 : v1 ∈ S ∨ v2 ∈ S :=
    hcover (v1, v2) (by
      change ((1 : Fin 3), (2 : Fin 3)) ∈
        [((0 : Fin 3), (1 : Fin 3)), ((0 : Fin 3), (2 : Fin 3)),
          ((1 : Fin 3), (2 : Fin 3))]
      exact List.mem_cons.mpr
        (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_singleton.mpr rfl)))))
  by_cases h0 : v0 ∈ S
  · rcases h12 with h1 | h2
    · have hne : v0 ≠ v1 := by
        intro h
        have hv := congrArg Fin.val h
        norm_num [v0, v1, triangleGraph] at hv
      exact hne (huniq h0 h1)
    · have hne : v0 ≠ v2 := by
        intro h
        have hv := congrArg Fin.val h
        norm_num [v0, v2, triangleGraph] at hv
      exact hne (huniq h0 h2)
  · rcases h01 with h0' | h1
    · exact h0 h0'
    · have h2 : v2 ∈ S := h02.resolve_left h0
      have hne : v1 ≠ v2 := by
        intro h
        have hv := congrArg Fin.val h
        norm_num [v1, v2, triangleGraph] at hv
      exact hne (huniq h1 h2)

/-- Two vertices cover the triangle graph, so budget two reaches the exact threshold. -/
theorem triangle_threshold_two :
    reaches (target triangleGraph) (capacity triangleGraph - 2) := by
  let v0 : Fin triangleGraph.n := ⟨0, by simp [triangleGraph]⟩
  let v1 : Fin triangleGraph.n := ⟨1, by simp [triangleGraph]⟩
  apply (cover_iff_reaches triangleGraph 2).mp
  refine ⟨{v0, v1}, ?_, ?_⟩
  · intro e he
    change e ∈ [((0 : Fin 3), (1 : Fin 3)), ((0 : Fin 3), (2 : Fin 3)),
      ((1 : Fin 3), (2 : Fin 3))] at he
    rcases List.mem_cons.mp he with he | he
    · subst e
      exact Or.inl (Finset.mem_insert.mpr (Or.inl (by apply Fin.ext; rfl)))
    · rcases List.mem_cons.mp he with he | he
      · subst e
        exact Or.inl (Finset.mem_insert.mpr (Or.inl (by apply Fin.ext; rfl)))
      · have he' : e = ((1 : Fin 3), (2 : Fin 3)) := List.mem_singleton.mp he
        subst e
        exact Or.inl (Finset.mem_insert.mpr
          (Or.inr (Finset.mem_singleton.mpr (by apply Fin.ext; rfl))))
  · have hne : v0 ≠ v1 := by
      intro h
      have hv := congrArg Fin.val h
      norm_num [v0, v1, triangleGraph] at hv
    have hnot : v0 ∉ ({v1} : Finset (Fin triangleGraph.n)) := by
      simp [hne]
    rw [Finset.card_insert_of_notMem hnot]
    simp

private theorem full_cover_at_budget (G : Graph) (k : ℕ) (hn : G.n ≤ k) :
    ∃ S : Finset (Fin G.n), covers G S ∧ S.card ≤ k := by
  refine ⟨Finset.univ, ?_, ?_⟩
  · intro e he
    exact Or.inl (Finset.mem_univ e.1)
  · simpa using hn

/-- At capacity and above capacity, all three accepted graphs reach the zero-pair threshold. -/
theorem named_graph_capacity_boundaries :
    (reaches (target emptyGraph) (capacity emptyGraph - capacity emptyGraph) ∧
      reaches (target emptyGraph) (capacity emptyGraph - (capacity emptyGraph + 1))) ∧
    (reaches (target singleEdgeGraph)
        (capacity singleEdgeGraph - capacity singleEdgeGraph) ∧
      reaches (target singleEdgeGraph)
        (capacity singleEdgeGraph - (capacity singleEdgeGraph + 1))) ∧
    (reaches (target triangleGraph) (capacity triangleGraph - capacity triangleGraph) ∧
      reaches (target triangleGraph) (capacity triangleGraph - (capacity triangleGraph + 1))) := by
  have hcapacities := accepted_graph_capacities
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · apply (cover_iff_reaches emptyGraph (capacity emptyGraph)).mp
    exact full_cover_at_budget emptyGraph _ (by rw [hcapacities.1]; simp [emptyGraph])
  · apply (cover_iff_reaches emptyGraph (capacity emptyGraph + 1)).mp
    exact full_cover_at_budget emptyGraph _ (by rw [hcapacities.1]; simp [emptyGraph])
  · apply (cover_iff_reaches singleEdgeGraph (capacity singleEdgeGraph)).mp
    exact full_cover_at_budget singleEdgeGraph _ (by rw [hcapacities.2.1]; simp [singleEdgeGraph])
  · apply (cover_iff_reaches singleEdgeGraph (capacity singleEdgeGraph + 1)).mp
    exact full_cover_at_budget singleEdgeGraph _ (by rw [hcapacities.2.1]; simp [singleEdgeGraph])
  · apply (cover_iff_reaches triangleGraph (capacity triangleGraph)).mp
    exact full_cover_at_budget triangleGraph _ (by rw [hcapacities.2.2]; simp [triangleGraph])
  · apply (cover_iff_reaches triangleGraph (capacity triangleGraph + 1)).mp
    exact full_cover_at_budget triangleGraph _ (by rw [hcapacities.2.2]; simp [triangleGraph])

end TDA.Persistence.Morse.Optimal.ThresholdExamples
