import TDA.Persistence.Morse.AcyclicMatching
import TDA.Persistence.Morse.Optimal.Count
import TDA.Persistence.Morse.Optimal.PortGraphExamples
import TDA.Persistence.Morse.Optimal.Reverse
import TDA.Persistence.Morse.Optimal.Spokes

set_option autoImplicit false

open TDA.Simplicial

namespace TDA.Persistence.Morse.Optimal.ReverseExamples

open TDA.Persistence.Morse.Optimal

/-- The path on vertex positions 0, 1 and 2, with edges `(0,1)` and `(1,2)`. -/
def pathGraph : Graph where
  n := 3
  edges := [((0 : Fin 3), (1 : Fin 3)), ((1 : Fin 3), (2 : Fin 3))]
  lt := by
    intro e he
    simp only [List.mem_cons] at he
    rcases he with he | he | hnil
    · subst e
      decide
    · subst e
      decide
    · simp at hnil
  unique := by decide

/-- Vertex position 0 of `pathGraph`. -/
def pathVertex0 : Fin pathGraph.n := ⟨0, by simp [pathGraph]⟩

/-- The middle vertex position 1 of `pathGraph`. -/
def pathVertex1 : Fin pathGraph.n := ⟨1, by simp [pathGraph]⟩

/-- Edge position 0, joining vertex positions 0 and 1. -/
def pathEdge01 : Fin pathGraph.edges.length := ⟨0, by simp [pathGraph]⟩

/-- Edge position 1, joining vertex positions 1 and 2. -/
def pathEdge12 : Fin pathGraph.edges.length := ⟨1, by simp [pathGraph]⟩

/-- The incidence row at edge position 1 hits two triangles in the middle vertex column, and
none in vertex position 0 or edge position 0. -/
theorem path_middle_incidence_hits (h : Fin 3) :
    (Nat.card {t : Patch.PatchTri (ports pathGraph) (vertexCol pathGraph pathVertex1) //
      Patch.incident (ports pathGraph)
        (.inl (incidenceRow pathGraph pathEdge12 0, h))
        (.inl ⟨vertexCol pathGraph pathVertex1, t⟩)} = 2) ∧
    (Nat.card {t : Patch.PatchTri (ports pathGraph) (vertexCol pathGraph pathVertex0) //
      Patch.incident (ports pathGraph)
        (.inl (incidenceRow pathGraph pathEdge12 0, h))
        (.inl ⟨vertexCol pathGraph pathVertex0, t⟩)} = 0) ∧
    (Nat.card {t : Patch.PatchTri (ports pathGraph) (edgeCol pathGraph pathEdge01) //
      Patch.incident (ports pathGraph)
        (.inl (incidenceRow pathGraph pathEdge12 0, h))
        (.inl ⟨edgeCol pathGraph pathEdge01, t⟩)} = 0) := by
  constructor
  · rw [rowHits_card, incidenceRow_count_vertexCol]
    simp [pathGraph, pathVertex1, pathEdge12, endVertex]
  constructor
  · rw [rowHits_card, incidenceRow_count_vertexCol]
    simp [pathGraph, pathVertex0, pathEdge12, endVertex]
  · rw [rowHits_card, incidenceRow_count_edgeCol]
    simp [pathGraph, pathEdge01, pathEdge12]

/-- Each endpoint-incidence row of edge position 0 has three hits across its endpoint vertex
column and edge column. -/
theorem path_edge01_incidence_three_hits (s : Fin 2) (h : Fin 3) :
    Nat.card {t : Patch.PatchTri (ports pathGraph)
      (vertexCol pathGraph (endVertex pathGraph pathEdge01 s)) //
        Patch.incident (ports pathGraph)
          (.inl (incidenceRow pathGraph pathEdge01 s, h))
          (.inl ⟨vertexCol pathGraph (endVertex pathGraph pathEdge01 s), t⟩)} +
    Nat.card {t : Patch.PatchTri (ports pathGraph) (edgeCol pathGraph pathEdge01) //
      Patch.incident (ports pathGraph)
        (.inl (incidenceRow pathGraph pathEdge01 s, h))
        (.inl ⟨edgeCol pathGraph pathEdge01, t⟩)} = 3 := by
  fin_cases s <;>
    rw [rowHits_card, incidenceRow_count_vertexCol, rowHits_card,
      incidenceRow_count_edgeCol] <;>
    simp [pathGraph, pathEdge01, endVertex]

/-- The empty matching on `pathGraph` gets a cover from `cover_of_matching`. -/
theorem path_empty_matching_has_cover :
    ∃ S : Finset (Fin pathGraph.n), covers pathGraph S ∧
      S.card ≤ missed (rooted (Patch.complex (ports pathGraph))) (fun _ _ => False) := by
  simpa using cover_of_matching pathGraph (fun _ _ => False) isAcyclicMatching_empty

/-- Every vertex cover of the 3-cycle has at least two vertices. -/
private theorem triangle_cover_card (S : Finset (Fin 3))
    (hcover : covers PortGraphExamples.triangleGraph S) : 2 ≤ S.card := by
  by_contra hnot
  have hcard : S.card ≤ 1 := by omega
  have huniq : ∀ {a b : Fin 3}, a ∈ S → b ∈ S → a = b :=
    Finset.card_le_one_iff.mp hcard
  have h01 : (0 : Fin 3) ∈ S ∨ (1 : Fin 3) ∈ S :=
    hcover ((0 : Fin 3), (1 : Fin 3)) (by decide)
  have h02 : (0 : Fin 3) ∈ S ∨ (2 : Fin 3) ∈ S :=
    hcover ((0 : Fin 3), (2 : Fin 3)) (by decide)
  have h12 : (1 : Fin 3) ∈ S ∨ (2 : Fin 3) ∈ S :=
    hcover ((1 : Fin 3), (2 : Fin 3)) (by decide)
  rcases h01 with h0 | h1
  · rcases h02 with h0' | h2
    · rcases h12 with h1' | h2'
      · exact (by decide : (0 : Fin 3) ≠ 1) (huniq (a := 0) (b := 1) h0 h1')
      · exact (by decide : (0 : Fin 3) ≠ 2) (huniq (a := 0) (b := 2) h0 h2')
    · exact (by decide : (0 : Fin 3) ≠ 2) (huniq (a := 0) (b := 2) h0 h2)
  · rcases h02 with h0 | h2
    · exact (by decide : (1 : Fin 3) ≠ 0) (huniq (a := 1) (b := 0) h1 h0)
    · exact (by decide : (1 : Fin 3) ≠ 2) (huniq (a := 1) (b := 2) h1 h2)

/-- Every acyclic matching on the 3-cycle's rooted port complex misses at least two triangles. -/
theorem triangle_cycle_two_misses
    (R : Rel (rooted (Patch.complex (ports PortGraphExamples.triangleGraph))))
    (hR : IsAcyclicMatching R) :
    2 ≤ missed (rooted (Patch.complex (ports PortGraphExamples.triangleGraph))) R := by
  obtain ⟨S, hcover, hbound⟩ := cover_of_matching PortGraphExamples.triangleGraph R hR
  exact (triangle_cover_card S hcover).trans hbound

/-- The empty graph has only the padding triangle label. -/
theorem emptyGraph_only_pad_triangle
    (t : Patch.Tri (ports PortGraphExamples.emptyGraph)) :
    t = Sum.inr () := by
  cases t with
  | inl z => exact Fin.elim0 z.1
  | inr u => cases u; rfl

/-- For the empty graph, the empty matching returns the empty cover and misses only the pad. -/
theorem emptyGraph_empty_matching_returns_empty_cover :
    ∃ S : Finset (Fin PortGraphExamples.emptyGraph.n),
      covers PortGraphExamples.emptyGraph S ∧ S = ∅ ∧
        missed (rooted (Patch.complex (ports PortGraphExamples.emptyGraph)))
          (fun _ _ => False) = 1 := by
  obtain ⟨S, hcover, _hbound⟩ :=
    cover_of_matching PortGraphExamples.emptyGraph (fun _ _ => False) isAcyclicMatching_empty
  have hS : S = ∅ := by
    ext v
    exact Fin.elim0 v
  let P := ports PortGraphExamples.emptyGraph
  let C := Patch.complex P
  let trianglesToUnit : Patch.Tri P ≃ Unit :=
    { toFun := fun _ => ()
      invFun := fun _ => Sum.inr ()
      left_inv := fun t => (emptyGraph_only_pad_triangle t).symm
      right_inv := fun _ => rfl }
  have htriangleCount : Nat.card (Face (rooted C).toPre 2) = 1 := by
    calc
      Nat.card (Face (rooted C).toPre 2) = Nat.card (Face C.toPre 2) :=
        Nat.card_congr (rootedTriEquiv C).symm
      _ = Nat.card (Patch.Tri P) := Nat.card_congr (Patch.triEquiv P).symm
      _ = Nat.card Unit := Nat.card_congr trianglesToUnit
      _ = 1 := by simp
  have hmiss : missed (rooted C) (fun _ _ => False) = 1 := by
    change missed (rooted C) (fun _ _ : FaceOf (rooted C) => False) = 1
    unfold missed
    let forget :
        {t : Face (rooted C).toPre 2 // ¬ ∃ e : FaceOf (rooted C),
          (fun _ _ : FaceOf (rooted C) => False) e
            (⟨t.val, t.property.1⟩ : FaceOf (rooted C))} ≃ Face (rooted C).toPre 2 :=
      { toFun := Subtype.val
        invFun := fun (t : Face (rooted C).toPre 2) => ⟨t, by simp⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Nat.card_congr forget, htriangleCount]
  refine ⟨S, hcover, hS, ?_⟩
  exact hmiss

/-- Every edge-column triangle charges the first endpoint of that edge. -/
theorem edgeColumn_charge_first_endpoint (G : Graph) (e : Fin G.edges.length)
    (t : Patch.PatchTri (ports G) (edgeCol G e)) :
    chargeVertex G ⟨edgeCol G e, t⟩ = (G.edges.get e).1 := by
  simp [chargeVertex, edgeCol, endVertex_zero]

end TDA.Persistence.Morse.Optimal.ReverseExamples
