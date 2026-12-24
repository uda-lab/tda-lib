import TDA.Filtration.SparseRips.LogDiagramStability
import TDA.Persistence.LogScaleDiagramOrderFree

set_option autoImplicit false

/-!
# Sparse Rips approximation without a vertex order

The sparse Rips construction (`sparseFiltration`, `sparseFilter`) takes no order on the vertices;
the order enters only through the ordered simplicial homology of the bounds
`sparseRipsLogDistance_le` and `sparseLogDiagram_bottleneck_le`.  Their companions here are
stated for the order-free homology module `simplicialHomologyPModuleOrderFree` and the order-free
log-scale diagram `logDgmOrderFree`, on a finite metric space with no order; the field of the
diagram bound may lie in any universe.
-/

namespace TDA.Filtration.SparseRips

open TDA.Simplicial TDA.Filtration TDA.Persistence CategoryTheory
open scoped NNReal ENNReal

noncomputable section

universe u v

variable {V : Type u} [MetricSpace V] [Fintype V]

/-- **Sparse Rips log-scale approximation, order-free.** For `0 < η ≤ 1/3`, the order-free
homology modules of the sparse filtration and of the diameter-scale Rips filtration, reindexed by
`exp`, are at real interleaving distance at most `log((1−2η)⁻¹)`, over any ring and in every
degree. -/
theorem sparseRipsLogDistanceOrderFree_le (R : Type*) [Ring R] (seed : V) {η : ℝ}
    (hη : 0 < η) (hη' : η ≤ 1 / 3) (n : ℕ) :
    realInterleavingDistance
      (simplicialHomologyPModuleOrderFree R
        (Filtration.reindex expHom (sparseFiltration seed η)) n)
      (simplicialHomologyPModuleOrderFree R
        (Filtration.reindex expHom (Rips.filter (V := V) inferInstance).sublevelFiltration) n) ≤
      ENNReal.ofReal (Real.log (approximationFactor η)) := by
  let : LinearOrder V := IsWellOrder.linearOrder WellOrderingRel
  exact sparseRipsLogDistance_le R seed hη hη' n

/-- **Sparse Rips log-diagram approximation, order-free.** For `0 < η ≤ 1/3` and every degree
`n ≥ 1`, over a field in any universe, the order-free log-scale diagram of the finite sparse
filter is within `log((1−2η)⁻¹)` of the order-free diameter-scale Rips log diagram. -/
theorem sparseLogDiagramOrderFree_bottleneck_le (k : Type v) [Field k] (seed : V) {η : ℝ}
    (hη : 0 < η) (hη' : η ≤ 1 / 3) {n : ℕ} (hn : 1 ≤ n) :
    bottleneck (logDgmOrderFree k (sparseFilter seed η) n)
      (logDgmOrderFree k (Rips.filter (V := V) inferInstance) n) ≤
        ENNReal.ofReal (Real.log (approximationFactor η)) := by
  let : LinearOrder V := IsWellOrder.linearOrder WellOrderingRel
  let f := sparseFilter seed η
  let g := Rips.filter (V := V) inferInstance
  let : ∀ t, FiniteDimensional k ((logModule k f n).obj t) :=
    finiteDimensional_logModule_obj k n f
  let : ∀ t, FiniteDimensional k ((logModule k g n).obj t) :=
    finiteDimensional_logModule_obj k n g
  have hlog : logModule k f n =
      simplicialHomologyPModule k (Filtration.reindex expHom (sparseFiltration seed η)) n := by
    change simplicialHomologyPModule k (Filtration.reindex expHom f.sublevelFiltration) n = _
    rw [sparseFilter_sublevelFiltration_eq seed hη hη']
  have hi : RealInterleaving (logParam (approximationFactor η))
      (logModule k f n) (logModule k g n) := by
    rw [hlog]
    exact sparseRipsLogInterleaving k seed hη hη' n
  have hs := logModule_isConstructible k n hn (sparseFilter_positiveOnEdges seed hη hη')
  have hg := logModule_isConstructible k n hn (positiveOnEdges_rips (V := V) inferInstance)
  have hbound := FiniteConstructible.bottleneck_le_of_interleaving_descend hs hg hi
  have hc := one_le_approximationFactor hη hη'
  rw [← coe_logParam hc, ENNReal.ofReal_coe_nnreal]
  exact hbound

end

end TDA.Filtration.SparseRips
