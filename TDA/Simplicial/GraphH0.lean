import TDA.Simplicial.H0Augmentation
import TDA.Simplicial.H0EdgePaths
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Analysis.Convex.SimplicialComplex.AffineIndependentUnion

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

/-- The graph complex agrees with Mathlib's abstract graph complex. -/
theorem complex_eq_mathlib_ofSimpleGraph [DecidableEq V] (G : SimpleGraph V) :
    complex G =
      (Geometry.AbstractSimplicialComplex.ofSimpleGraph G).toPreAbstractSimplicialComplex := by
  classical
  ext s
  change (s.Nonempty ∧ s.card ≤ 2 ∧
      ∀ u ∈ s, ∀ v ∈ s, u ≠ v → G.Adj u v) ↔
    ((∃ v, s = {v}) ∨ ∃ e ∈ G.edgeSet, Sym2.toFinset e = s)
  constructor
  · rintro ⟨hne, hcard, hadj⟩
    by_cases hcard1 : s.card = 1
    · left
      obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hcard1
      exact ⟨v, hv⟩
    · have hcard2 : s.card = 2 := by
        have hpos : 0 < s.card := Finset.card_pos.mpr hne
        omega
      obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hcard2
      right
      refine ⟨Sym2.mk u v, G.mem_edgeSet.mpr (hadj u (by simp) v (by simp) huv), ?_⟩
      exact Sym2.toFinset_mk_eq
  · rintro (⟨v, rfl⟩ | ⟨e, he, hse⟩)
    · simp
    · subst s
      have hedges : Sym2.mk e.out.1 e.out.2 ∈ G.edgeSet := by
        rw [Sym2.mk_fst_out_snd_out]
        exact he
      have hadj : G.Adj e.out.1 e.out.2 := G.mem_edgeSet.mp hedges
      refine ⟨Finset.nonempty_iff_ne_empty.mpr (Sym2.toFinset_ne_empty e), ?_, ?_⟩
      · rw [Sym2.card_toFinset]
        split_ifs <;> omega
      · intro u hu v hv huv
        have hu' : u = e.out.1 ∨ u = e.out.2 := by
          have hu'' : u ∈ e := Sym2.mem_toFinset.mp hu
          rw [← Sym2.mk_fst_out_snd_out e] at hu''
          simpa only [Sym2.mem_iff] using hu''
        have hv' : v = e.out.1 ∨ v = e.out.2 := by
          have hv'' : v ∈ e := Sym2.mem_toFinset.mp hv
          rw [← Sym2.mk_fst_out_snd_out e] at hv''
          simpa only [Sym2.mem_iff] using hv''
        rcases hu' with rfl | rfl <;> rcases hv' with rfl | rfl
        · exact (huv rfl).elim
        · exact hadj
        · exact hadj.symm
        · exact (huv rfl).elim

/-- An adjacent pair of vertices is a face of the graph complex. -/
theorem edge_pair_mem (G : SimpleGraph V) [DecidableEq V] {x y : V} (hxy : G.Adj x y) :
    ({x, y} : Finset V) ∈ complex G := by
  change ({x, y} : Finset V).Nonempty ∧ ({x, y} : Finset V).card ≤ 2 ∧ _
  refine ⟨by simp, ?_, ?_⟩
  · simp [hxy.ne]
  · intro u hu v hv huv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact (huv rfl).elim
    · exact hxy
    · exact hxy.symm
    · exact (huv rfl).elim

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
  TDA.Simplicial.edgeEnds e

theorem edgeEnds_range [LinearOrder V] (G : SimpleGraph V) (e : Face (complex G) 1) :
    Finset.univ.image (edgeEnds G e) = e.1 := by
  simp [edgeEnds, TDA.Simplicial.edgeEnds]

/-- The ordered endpoints of an edge face form its underlying unordered pair. -/
theorem edgeEnds_pair [LinearOrder V] (G : SimpleGraph V) (e : Face (complex G) 1) :
    ({edgeEnds G e 0, edgeEnds G e 1} : Finset V) = e.1 := by
  simpa [TDA.Simplicial.edgeEnds, edgeEnds] using TDA.Simplicial.face_eq_endpoints e

theorem edgeEnds_mem [LinearOrder V] (G : SimpleGraph V) (e : Face (complex G) 1)
    (i : Fin 2) : edgeEnds G e i ∈ e.1 := by
  exact Finset.orderEmbOfFin_mem e.1 e.2.2 i

theorem edgeEnds_ne [LinearOrder V] (G : SimpleGraph V) (e : Face (complex G) 1) :
    edgeEnds G e 0 ≠ edgeEnds G e 1 := by
  exact (e.1.orderEmbOfFin e.2.2).injective.ne (by decide)

theorem edgeEnds_adj [LinearOrder V] (G : SimpleGraph V) (e : Face (complex G) 1) :
    G.Adj (edgeEnds G e 0) (edgeEnds G e 1) := by
  exact e.2.1.2.2 _ (edgeEnds_mem G e 0) _ (edgeEnds_mem G e 1)
    (edgeEnds_ne G e)

end TDA.Simplicial.Graph
