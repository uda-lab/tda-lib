import TDA.Simplicial.H0Augmentation
import TDA.Simplicial.H0EdgePaths
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite

set_option autoImplicit false

/-!
# Degree-zero simplicial homology of finite graphs

The one-dimensional simplicial complex of a simple graph has the graph's vertices
and edges as its nonempty faces. Its ordinary degree-zero homology is described by
the connected components of the graph.
-/

universe u

namespace TDA.Simplicial.Graph

open TDA.Simplicial

variable {V : Type u}

/-- The one-dimensional simplicial complex of a simple graph. -/
def complex (G : SimpleGraph V) : PreAbstractSimplicialComplex V where
  faces := {s | s.Nonempty ∧ s.card ≤ 2 ∧
    ∀ u ∈ s, ∀ v ∈ s, u ≠ v → G.Adj u v}
  isRelLowerSet_faces := by
    intro s hs
    rcases hs with ⟨hsne, hscard, hadj⟩
    constructor
    · exact hsne
    · intro t hts ht
      exact ⟨ht, (Finset.card_le_card hts).trans hscard,
        fun u hu v hv huv => hadj u (hts hu) v (hts hv) huv⟩

/-- A graph inclusion induces an inclusion of the corresponding graph complexes. -/
theorem complex_mono {G H : SimpleGraph V} (h : G ≤ H) : complex G ≤ complex H := by
  intro s hs
  change s.Nonempty ∧ s.card ≤ 2 ∧
    ∀ u ∈ s, ∀ v ∈ s, u ≠ v → G.Adj u v at hs
  change s.Nonempty ∧ s.card ≤ 2 ∧
    ∀ u ∈ s, ∀ v ∈ s, u ≠ v → H.Adj u v
  exact ⟨hs.1, hs.2.1, fun u hu v hv huv => h (hs.2.2 u hu v hv huv)⟩

/-- The singleton face of a graph vertex. -/
def vertex (G : SimpleGraph V) (v : V) : Face (complex G) 0 :=
  ⟨({v} : Finset V), by
    change ({v} : Finset V).Nonempty ∧ ({v} : Finset V).card ≤ 2 ∧
      ∀ u ∈ ({v} : Finset V), ∀ w ∈ ({v} : Finset V), u ≠ w → G.Adj u w
    constructor
    · simp
    · constructor
      · simp
      · intro u hu w hw huw
        simp_all,
    by simp⟩

/-- The ordered endpoints of a graph edge face. -/
def edgeEnds [LinearOrder V] (G : SimpleGraph V) (e : Face (complex G) 1) : Fin 2 → V :=
  e.1.orderEmbOfFin e.2.2

theorem edgeEnds_range [LinearOrder V] (G : SimpleGraph V) (e : Face (complex G) 1) :
    Finset.univ.image (edgeEnds G e) = e.1 := by
  simp [edgeEnds]

/-- The ordered endpoints of an edge face form its underlying unordered pair. -/
theorem edgeEnds_pair [LinearOrder V] (G : SimpleGraph V) (e : Face (complex G) 1) :
    ({edgeEnds G e 0, edgeEnds G e 1} : Finset V) = e.1 := by
  simpa [TDA.Simplicial.edgeEnds, edgeEnds] using TDA.Simplicial.face_eq_endpoints e

theorem edgeEnds_mem [LinearOrder V] (G : SimpleGraph V) (e : Face (complex G) 1)
    (i : Fin 2) : edgeEnds G e i ∈ e.1 := by
  have hi : edgeEnds G e i ∈ Finset.univ.image (edgeEnds G e) :=
    Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
  rw [edgeEnds_range] at hi
  exact hi

theorem edgeEnds_ne [LinearOrder V] (G : SimpleGraph V) (e : Face (complex G) 1) :
    edgeEnds G e 0 ≠ edgeEnds G e 1 := by
  exact (e.1.orderEmbOfFin e.2.2).injective.ne (by decide)

theorem edgeEnds_adj [LinearOrder V] (G : SimpleGraph V) (e : Face (complex G) 1) :
    G.Adj (edgeEnds G e 0) (edgeEnds G e 1) := by
  exact e.2.1.2.2 _ (edgeEnds_mem G e 0) _ (edgeEnds_mem G e 1)
    (edgeEnds_ne G e)

end TDA.Simplicial.Graph
