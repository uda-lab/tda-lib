import TDA.Simplicial.GraphKruskal
import TDA.Simplicial.GraphComponentH0Inclusion
import TDA.Filtration.GraphEdgeWeight

set_option autoImplicit false

universe u

namespace TDA.Simplicial.Graph

variable {V : Type u}

/-- On an edge, the threshold graph agrees with the face-weight graph filtration. -/
theorem weightThresholdGraph_eq_thresholdGraph [LinearOrder V]
    (G : SimpleGraph V) (w : G.edgeSet → ℝ) (t : ℝ) :
    weightThresholdGraph G w t =
      TDA.Filtration.thresholdGraph G (TDA.Filtration.edgeSetWeightOnFaces G w) t := by
  ext x y
  constructor
  · rintro ⟨hxy, hweight⟩
    exact (TDA.Filtration.thresholdGraph_adj_iff_edgeSetWeight G w t hxy).2 hweight
  · intro h
    rcases (TDA.Filtration.thresholdGraph_adj_iff G
      (TDA.Filtration.edgeSetWeightOnFaces G w) t x y).1 h with ⟨hxy, _⟩
    refine ⟨hxy, ?_⟩
    exact (TDA.Filtration.thresholdGraph_adj_iff_edgeSetWeight G w t hxy).1 h

/-- Nonnegative edge weights realize threshold graphs as simplicial sublevels. -/
theorem weightThresholdGraph_complex_eq_sublevel [LinearOrder V]
    (G : SimpleGraph V) (w : G.edgeSet → ℝ) (hw : ∀ e, 0 ≤ w e)
    (t : ℝ) (ht : 0 ≤ t) :
    complex (weightThresholdGraph G w t) =
      (TDA.Filtration.edgeSetWeightFilter G w hw).sublevel t := by
  rw [weightThresholdGraph_eq_thresholdGraph]
  simpa [TDA.Filtration.edgeSetWeightFilter] using
    (TDA.Filtration.thresholdGraph_complex_eq_sublevel G
      (TDA.Filtration.edgeSetWeightOnFaces G w)
      (fun e => hw (TDA.Filtration.edgeOfFace G e)) t ht)

/-- The ordinary degree-zero sublevel map rank is the target threshold component count. -/
theorem thresholdSublevelH0Rank_eq_card [Fintype V] [LinearOrder V]
    (k : Type*) [Field k] (G : SimpleGraph V) (w : G.edgeSet → ℝ)
    (f : TDA.Filtration.FilterFunction (TDA.Simplicial.Graph.complex G) ℝ)
    (t s : ℝ) (hts : t ≤ s)
    (hGraph : weightThresholdGraph G w t ≤ weightThresholdGraph G w s)
    (htComplex : TDA.Simplicial.Graph.complex (weightThresholdGraph G w t) = f.sublevel t)
    (hsComplex : TDA.Simplicial.Graph.complex (weightThresholdGraph G w s) = f.sublevel s) :
    Module.finrank k (LinearMap.range
      (TDA.Simplicial.simplicialHomologyIncl k (f.sublevel_mono hts) 0).hom) =
      Fintype.card (weightThresholdGraph G w s).ConnectedComponent := by
  have fromGraph (P Q : SimpleGraph V) (hPQ : P ≤ Q)
      (A B : PreAbstractSimplicialComplex V)
      (hA : TDA.Simplicial.Graph.complex P = A)
      (hB : TDA.Simplicial.Graph.complex Q = B) (i : A ≤ B) :
      Module.finrank k (LinearMap.range
        (TDA.Simplicial.simplicialHomologyIncl k (K := A) (L := B) i 0).hom) =
        Fintype.card Q.ConnectedComponent := by
    subst A
    subst B
    exact TDA.Simplicial.Graph.finrank_homologyIncl_range_eq_card_connectedComponent
      k (G := P) (H := Q) hPQ
  exact fromGraph (weightThresholdGraph G w t) (weightThresholdGraph G w s)
    hGraph (f.sublevel t) (f.sublevel s) htComplex hsComplex (f.sublevel_mono hts)

/-- For nonnegative edge weights, the H₀ sublevel rank at `t ≤ s` counts the
components at `s`, provided both thresholds are nonnegative. -/
theorem edgeSetWeightFilter_sublevelH0Rank_eq_card [Fintype V] [LinearOrder V]
    (k : Type*) [Field k] (G : SimpleGraph V) (w : G.edgeSet → ℝ)
    (hw : ∀ e, 0 ≤ w e) (t s : ℝ) (ht : 0 ≤ t) (hts : t ≤ s) :
    Module.finrank k (LinearMap.range
      (TDA.Simplicial.simplicialHomologyIncl k
        ((TDA.Filtration.edgeSetWeightFilter G w hw).sublevel_mono hts) 0).hom) =
      Fintype.card (weightThresholdGraph G w s).ConnectedComponent := by
  have hs : 0 ≤ s := ht.trans hts
  have hGraph : weightThresholdGraph G w t ≤ weightThresholdGraph G w s := by
    intro x y hxy
    rcases (weightThresholdGraph_adj_iff G w t x y).1 hxy with ⟨hxy, hwt⟩
    exact (weightThresholdGraph_adj_iff G w s x y).2 ⟨hxy, hwt.trans hts⟩
  exact thresholdSublevelH0Rank_eq_card k G w
    (TDA.Filtration.edgeSetWeightFilter G w hw) t s hts hGraph
    (weightThresholdGraph_complex_eq_sublevel G w hw t ht)
    (weightThresholdGraph_complex_eq_sublevel G w hw s hs)

end TDA.Simplicial.Graph
