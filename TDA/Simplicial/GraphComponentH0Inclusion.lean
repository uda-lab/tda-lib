import TDA.Simplicial.GraphComponentH0

set_option autoImplicit false

/-! Rank of the ordinary degree-zero homology map induced by a graph inclusion. -/

namespace TDA.Simplicial.Graph

open TDA.Simplicial

universe u v

variable {V : Type u} [LinearOrder V] [Fintype V]
variable (k : Type v) [Field k]

omit [LinearOrder V] [Fintype V] in
private theorem faceIncl_zero_surjective {G H : SimpleGraph V} (h : G ≤ H) :
    Function.Surjective (faceIncl (complex_mono h) 0) := by
  intro σ
  obtain ⟨v, hv⟩ := Finset.card_eq_one.mp σ.2.2
  refine ⟨vertex G v, ?_⟩
  apply Subtype.ext
  change ({v} : Finset V) = σ.1
  exact hv.symm

omit [Fintype V] in
private theorem cycleIncl_zero_surjective {G H : SimpleGraph V} (h : G ≤ H) :
    Function.Surjective (simplicialCycleIncl k (complex_mono h) 0) := by
  have hchain : Function.Surjective (chainIncl k (complex_mono h) 0) := by
    change Function.Surjective (Finsupp.mapDomain (faceIncl (complex_mono h) 0))
    exact Finsupp.mapDomain_surjective (faceIncl_zero_surjective h)
  intro z
  obtain ⟨c, hc⟩ := hchain (z : Chain (complex H) k 0)
  refine ⟨⟨c, ?_⟩, ?_⟩
  · rw [simplicialCycles_zero]
    exact Submodule.mem_top
  · apply Subtype.ext
    rw [simplicialCycleIncl_coe]
    exact hc

omit [Fintype V] in
private theorem quotientIncl_zero_surjective {G H : SimpleGraph V} (h : G ≤ H) :
    Function.Surjective (simplicialQuotientIncl k (complex_mono h) 0) := by
  intro x
  induction x using Quotient.inductionOn' with
  | _ z =>
    obtain ⟨y, hy⟩ := cycleIncl_zero_surjective (k := k) h z
    refine ⟨Submodule.mkQ _ y, ?_⟩
    rw [simplicialQuotientIncl_mkQ, hy, Submodule.mkQ_apply]
    exact (Submodule.Quotient.mk''_eq_mk z).symm

/-- The degree-zero homology inclusion has rank equal to the number of target
connected components. All singleton faces occur in both graph complexes, so
the induced map is surjective even when the graph inclusion merges components.
-/
theorem finrank_homologyIncl_range_eq_card_connectedComponent
    {G H : SimpleGraph V} (h : G ≤ H) :
    Module.finrank k (LinearMap.range
      (simplicialHomologyIncl k (complex_mono h) 0).hom) =
      Fintype.card H.ConnectedComponent := by
  calc
    Module.finrank k (LinearMap.range
        (simplicialHomologyIncl k (complex_mono h) 0).hom) =
        Module.finrank k (LinearMap.range
          (simplicialQuotientIncl k (complex_mono h) 0)) :=
      finrank_homologyIncl_range_eq_quotientIncl_range
        (K := complex G) (k := k) (complex_mono h)
    _ = Module.finrank k
        (simplicialCycles (complex H) k 0 ⧸ simplicialBoundaries (complex H) k 0) := by
      rw [LinearMap.range_eq_top.mpr (quotientIncl_zero_surjective (k := k) h), finrank_top]
    _ = Module.finrank k (simplicialHomology (complex H) k 0) :=
      ((homologyKernelQuotient.{v,u,v} k
        (simplicialChainComplex (complex H) k) 0).toLinearEquiv).finrank_eq.symm
    _ = Fintype.card H.ConnectedComponent :=
      finrank_homology_eq_card_connectedComponent H k

end TDA.Simplicial.Graph
