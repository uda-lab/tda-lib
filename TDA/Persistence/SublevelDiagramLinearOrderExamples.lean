import TDA.Persistence.SublevelDiagramLinearOrder
import TDA.Persistence.LogScaleDiagramOrderFree
import TDA.Persistence.LogScaleDiagramComparisonExamples
import TDA.Persistence.FiniteFilterStability

/-!
# Vertex-order independence fixtures

* **Hollow triangle.** The dimension filter `hollowReal` on the hollow triangle over `Fin 3` has
  the degree-one diagram `{(1, ⊤)}` over `ZMod 2`.  `dgm_congr_linearOrder` equates its diagrams
  for the natural order of `Fin 3` and the reversed order `fin3Reversed`, over `ZMod 2` and over
  `ZMod 3`; the reversed-order diagram over `ZMod 2` is therefore `{(1, ⊤)}` as well.  The
  order-free log-scale diagram of the same filter is `{(0, ⊤)}`.
* **No faces.** On any complex without faces, over any vertex type, the order-free log-scale
  diagram has no points in every degree `n ≥ 1`.
-/

namespace TDA.Persistence.SublevelDiagramLinearOrderExamples

open TDA.Simplicial TDA.Filtration TDA.Persistence
open TDA.Persistence.SublevelConstructibleExamples
open TDA.Persistence.LogScaleDiagramComparisonExamples

noncomputable section

/-- The reversed order on `Fin 3`. -/
abbrev fin3Reversed : LinearOrder (Fin 3) := inferInstanceAs (LinearOrder (Fin 3)ᵒᵈ)

/-- Over `ZMod 2`, the degree-one diagrams of the hollow triangle for the natural and the
reversed vertex order agree. -/
theorem hollowReal_dgm_congr_reversed_zmod2 :
    dgm (ZMod 2) hollowReal 1 = (letI := fin3Reversed; dgm (ZMod 2) hollowReal 1) :=
  dgm_congr_linearOrder inferInstance fin3Reversed (ZMod 2) hollowReal 1

/-- Over `ZMod 3`, the degree-one diagrams of the hollow triangle for the natural and the
reversed vertex order agree. -/
theorem hollowReal_dgm_congr_reversed_zmod3 :
    dgm (ZMod 3) hollowReal 1 = (letI := fin3Reversed; dgm (ZMod 3) hollowReal 1) :=
  dgm_congr_linearOrder inferInstance fin3Reversed (ZMod 3) hollowReal 1

/-- For the reversed vertex order, the degree-one diagram of the hollow triangle over `ZMod 2`
is one essential class born at `1`. -/
theorem hollowReal_dgm_reversed_one :
    (letI := fin3Reversed; dgm (ZMod 2) hollowReal 1).points = {((1 : ℝ), (⊤ : WithTop ℝ))} := by
  rw [← hollowReal_dgm_congr_reversed_zmod2, ← moduleDiagram_sublevelModule]
  exact hollowReal_moduleDiagram_one

/-- The order-free degree-one log-scale diagram of the hollow triangle over `ZMod 2` is one
essential class born at `log 1 = 0`. -/
theorem hollowReal_logDgmOrderFree_one :
    (logDgmOrderFree (ZMod 2) hollowReal 1).points = {((0 : ℝ), (⊤ : WithTop ℝ))} := by
  rw [logDgmOrderFree_eq]
  exact hollowReal_logDgm_one

/-- On a complex without faces, over any vertex type, the order-free log-scale diagram has no
points in every degree `n ≥ 1`. -/
theorem logDgmOrderFree_points_eq_zero_of_isEmpty {V : Type} {K : PreAbstractSimplicialComplex V}
    [Fintype (TotalFace K)] [IsEmpty (TotalFace K)] (k : Type) [Field k]
    (f : FilterFunction K ℝ) {n : ℕ} (hn : 1 ≤ n) :
    (logDgmOrderFree k f n).points = 0 := by
  let : LinearOrder V := IsWellOrder.linearOrder WellOrderingRel
  rw [logDgmOrderFree_eq, logDgm_points_eq_map_log k hn (fun σ => isEmptyElim σ),
    dgm_empty_faces, Multiset.map_zero]

end

end TDA.Persistence.SublevelDiagramLinearOrderExamples
