import TDA.Filtration.GraphFilter

set_option autoImplicit false

/-!
# Edge-set weights on graph filtrations

Weights on the edge set of a finite simple graph induce the existing face-weight
filtration. Vertices are born at zero, and an edge is present at exactly its weight.
-/

universe u

namespace TDA.Filtration

open TDA.Simplicial

variable {V : Type u} [LinearOrder V]

/-- The unordered pair formed by the ordered endpoints of an edge face. -/
private theorem graphEdgeEnds_finset (G : SimpleGraph V)
    (e : Face (TDA.Simplicial.Graph.complex G) 1) :
    ({TDA.Simplicial.Graph.edgeEnds G e 0,
      TDA.Simplicial.Graph.edgeEnds G e 1} : Finset V) = e.1 := by
  calc
    _ = Finset.univ.image (TDA.Simplicial.Graph.edgeEnds G e) := by
      ext z
      simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
        Finset.mem_univ, true_and]
      constructor
      · rintro (hz | hz)
        · exact ⟨0, hz.symm⟩
        · exact ⟨1, hz.symm⟩
      · rintro ⟨i, hi⟩
        fin_cases i
        · exact Or.inl hi.symm
        · exact Or.inr hi.symm
    _ = e.1 := TDA.Simplicial.Graph.edgeEnds_range G e

/-- The edge of `G` represented by the two endpoints of an edge face. -/
def edgeOfFace (G : SimpleGraph V) (e : Face (TDA.Simplicial.Graph.complex G) 1) :
    G.edgeSet :=
  ⟨Sym2.mk (TDA.Simplicial.Graph.edgeEnds G e 0)
    (TDA.Simplicial.Graph.edgeEnds G e 1),
    G.mem_edgeSet.mpr (TDA.Simplicial.Graph.edgeEnds_adj G e)⟩

/-- The endpoints chosen for a face give exactly that face as an unordered pair. -/
theorem edgeOfFace_toFinset (G : SimpleGraph V)
    (e : Face (TDA.Simplicial.Graph.complex G) 1) :
    (edgeOfFace G e : Sym2 V).toFinset = e.1 := by
  change (Sym2.mk (TDA.Simplicial.Graph.edgeEnds G e 0)
    (TDA.Simplicial.Graph.edgeEnds G e 1)).toFinset = e.1
  rw [Sym2.toFinset_mk_eq]
  exact graphEdgeEnds_finset G e

private theorem sym2_eq_of_toFinset_eq {a b : Sym2 V}
    (h : a.toFinset = b.toFinset) : a = b := by
  apply Sym2.ext
  intro z
  rw [← Sym2.mem_toFinset, ← Sym2.mem_toFinset, h]

/-- The edge map sends the edge face of an adjacency to that same graph edge. -/
theorem edgeOfFace_edgeFace (G : SimpleGraph V) {x y : V} (hxy : G.Adj x y) :
    edgeOfFace G (edgeFace G hxy) = ⟨Sym2.mk x y, G.mem_edgeSet.mpr hxy⟩ := by
  apply Subtype.ext
  apply sym2_eq_of_toFinset_eq
  rw [edgeOfFace_toFinset]
  simp [edgeFace, Sym2.toFinset_mk_eq]

/-- The face weight induced by a weight on the graph's edge set. -/
def edgeSetWeightOnFaces (G : SimpleGraph V) (w : G.edgeSet → ℝ) :
    Face (TDA.Simplicial.Graph.complex G) 1 → ℝ :=
  fun e => w (edgeOfFace G e)

variable [Fintype V]

/-- The face filtration induced by nonnegative edge-set weights. -/
def edgeSetWeightFilter (G : SimpleGraph V) (w : G.edgeSet → ℝ)
    (hw : ∀ e, 0 ≤ w e) :
    FilterFunction (TDA.Simplicial.Graph.complex G) ℝ :=
  graphFilter G (edgeSetWeightOnFaces G w) (fun e => hw (edgeOfFace G e))

omit [Fintype V] in
/-- The lifted filter gives every edge face its original edge-set weight. -/
theorem edgeSetWeightFilter_edge (G : SimpleGraph V) (w : G.edgeSet → ℝ)
    (hw : ∀ e, 0 ≤ w e) (e : Face (TDA.Simplicial.Graph.complex G) 1) :
    (edgeSetWeightFilter G w hw).value ⟨e.1, e.2.1⟩ = w (edgeOfFace G e) := by
  exact graphFilter_edge G (edgeSetWeightOnFaces G w)
    (fun e => hw (edgeOfFace G e)) e

omit [Fintype V] in
/-- Every vertex is born at zero in the edge-set weight filtration. -/
theorem edgeSetWeightFilter_vertex (G : SimpleGraph V) (w : G.edgeSet → ℝ)
    (hw : ∀ e, 0 ≤ w e) (v : V) :
    (edgeSetWeightFilter G w hw).value
      ⟨(TDA.Simplicial.Graph.vertex G v).1,
        (TDA.Simplicial.Graph.vertex G v).2.1⟩ = 0 := by
  exact graphFilter_vertex G (edgeSetWeightOnFaces G w)
    (fun e => hw (edgeOfFace G e)) v

/-- Nonnegative edge weights give a finite face type for persistence APIs. -/
@[instance_reducible]
noncomputable def graphComplexFintype (G : SimpleGraph V) :
    Fintype (TDA.Simplicial.TotalFace (TDA.Simplicial.Graph.complex G)) := by
  letI : Finite (TDA.Simplicial.TotalFace (TDA.Simplicial.Graph.complex G)) :=
    Finite.of_injective Subtype.val Subtype.val_injective
  exact Fintype.ofFinite _

omit [Fintype V] in
/-- Threshold adjacency for the lifted filter is exactly the original edge bound. -/
theorem thresholdGraph_adj_iff_edgeSetWeight (G : SimpleGraph V)
    (w : G.edgeSet → ℝ) (r : ℝ) {x y : V} (hxy : G.Adj x y) :
    (thresholdGraph G (edgeSetWeightOnFaces G w) r).Adj x y ↔
      w ⟨Sym2.mk x y, G.mem_edgeSet.mpr hxy⟩ ≤ r := by
  rw [thresholdGraph_adj_iff]
  constructor
  · rintro ⟨hxy', hweight⟩
    have hproof : hxy' = hxy := Subsingleton.elim _ _
    subst hxy'
    simpa [edgeSetWeightOnFaces, edgeOfFace_edgeFace] using hweight
  · intro hweight
    refine ⟨hxy, ?_⟩
    simpa [edgeSetWeightOnFaces, edgeOfFace_edgeFace] using hweight

end TDA.Filtration
