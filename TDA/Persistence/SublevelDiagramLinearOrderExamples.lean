import TDA.Persistence.SublevelDiagramLinearOrder
import TDA.Persistence.LogScaleDiagramOrderFree
import TDA.Persistence.LogScaleDiagramComparisonExamples
import TDA.Persistence.FiniteFilterStability
import TDA.Persistence.Reduction.HollowTriangleReduction

/-!
# Vertex-order independence fixtures

* **Hollow triangle.** The dimension filter `hollowReal` on the hollow triangle over `Fin 3` has
  the degree-one diagram `{(1, ⊤)}` over `ZMod 2`.  `dgm_congr_linearOrder` equates its diagrams
  for the natural order of `Fin 3` and the reversed order `fin3Reversed`, over `ZMod 2` and over
  `ZMod 3`; the reversed-order diagram over `ZMod 2` is therefore `{(1, ⊤)}` as well.  The
  order-free log-scale diagram of the same filter is `{(0, ⊤)}`.
* **No faces.** On any complex without faces, over any vertex type, the order-free log-scale
  diagram has no points in every degree.
-/

namespace TDA.Persistence.SublevelDiagramLinearOrderExamples

open CategoryTheory CategoryTheory.Limits TDA.Simplicial TDA.Filtration TDA.Persistence
open TDA.Persistence.SublevelConstructibleExamples
open TDA.Persistence.LogScaleDiagramComparisonExamples
open TDA.Persistence.FiniteConstructible

noncomputable section

universe u

/-- The reversed order on `Fin 3`. -/
abbrev fin3Reversed : LinearOrder (Fin 3) := inferInstanceAs (LinearOrder (Fin 3)ᵒᵈ)

namespace HollowTriangleZMod3

open TDA.Persistence.Reduction
open TDA.Persistence.Reduction.Examples.HollowTriangle

private def expected : Matrix (Fin (faceCount C.toPre)) (Fin (faceCount C.toPre)) (ZMod 3) :=
  fun r c =>
    if c.val = 3 then (if r.val = 0 then -1 else if r.val = 1 then 1 else 0)
    else if c.val = 4 then (if r.val = 1 then -1 else if r.val = 2 then 1 else 0)
    else if c.val = 5 then (if r.val = 0 then -1 else if r.val = 2 then 1 else 0)
    else 0

private theorem s01 : ({0, 1} : Finset (Fin 3)).sort (· ≤ ·) = [0, 1] := by
  rw [Finset.sort_insert (· ≤ ·) (by decide) (by decide)]
  simp [Finset.sort_singleton]

private theorem s12 : ({1, 2} : Finset (Fin 3)).sort (· ≤ ·) = [1, 2] := by
  rw [Finset.sort_insert (· ≤ ·) (by decide) (by decide)]
  simp [Finset.sort_singleton]

private theorem s02 : ({0, 2} : Finset (Fin 3)).sort (· ≤ ·) = [0, 2] := by
  rw [Finset.sort_insert (· ≤ ·) (by decide) (by decide)]
  simp [Finset.sort_singleton]

private theorem s012 : ({0, 1, 2} : Finset (Fin 3)).sort (· ≤ ·) = [0, 1, 2] := by
  rw [Finset.sort_insert (· ≤ ·) (by decide) (by decide)]
  simp [s12]

private theorem faceBoundaryMatrix_eq_expected : faceBoundaryMatrix (ZMod 3) e = expected := by
  funext i j
  rw [faceBoundaryMatrix_apply]
  fin_cases i <;> fin_cases j <;>
    norm_num [faceDegree, e, enumFun, expected, indexedFace, deletedFace,
      show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 2 by decide,
      Fin.sum_univ_two, Fin.sum_univ_three, Finset.orderEmbOfFin_apply, s01, s12, s02, s012]
  all_goals decide +kernel

private theorem exact_pairs_one :
    pivotIndexPairs (faceDegree e) (reducedFaceBoundary (ZMod 3) e) 1 = 0 := by
  apply (pivotIndexPairs_nodup _ _ _ |>.ext (by decide +kernel)).mpr
  rintro ⟨i, j⟩
  have hpiv : DistinctPivots (reducedFaceBoundary (ZMod 3) e) :=
    matrixReductionTrace_pivots_distinct _
  rw [mem_pivotIndexPairs_iff (faceDegree e) (reducedFaceBoundary (ZMod 3) e) hpiv]
  rw [reducedFaceBoundary, faceBoundaryMatrix_eq_expected]
  fin_cases i <;> fin_cases j <;> decide +kernel

private theorem hollow_essential (i : Fin (faceCount C.toPre)) :
    IsEssential (reducedFaceBoundary (ZMod 3) e) i ↔ i.val = 0 ∨ i.val = 5 := by
  rw [reducedFaceBoundary, faceBoundaryMatrix_eq_expected]
  unfold IsEssential IsPivot
  fin_cases i <;> decide +kernel

private theorem exact_essential_one :
    pivotEssentialIndices (faceDegree e) (reducedFaceBoundary (ZMod 3) e) 1 =
      {⟨5, by decide⟩} := by
  apply (pivotEssentialIndices_nodup _ _ _ |>.ext (by decide +kernel)).mpr
  intro i
  rw [mem_pivotEssentialIndices_iff, hollow_essential]
  fin_cases i <;> decide +kernel

private theorem diagram_one : (dgm (ZMod 3) f 1).points = {(1, (⊤ : WithTop ℕ))} := by
  rw [← evaluatePivotTemplate_eq_dgm (ZMod 3) e f e.monotone 1]
  simp only [evaluatePivotTemplate]
  rw [exact_pairs_one, exact_essential_one]
  simp [pairValues, birthValue, f, e, enumFun, show (0 : Fin 3) ≠ 2 by decide]

end HollowTriangleZMod3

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

/-- For the reversed vertex order, the degree-one diagram of the hollow triangle over `ZMod 3`
is one essential class born at `1`. -/
theorem hollowReal_dgm_reversed_one_zmod3 :
    (letI := fin3Reversed; dgm (ZMod 3) hollowReal 1).points =
      {((1 : ℝ), (⊤ : WithTop ℝ))} := by
  rw [← hollowReal_dgm_congr_reversed_zmod3]
  rw [hollowReal, dgm_map, Diagram.map_points]
  rw [HollowTriangleZMod3.diagram_one]
  simp

/-- The order-free degree-one log-scale diagram of the hollow triangle over `ZMod 2` is one
essential class born at `log 1 = 0`. -/
theorem hollowReal_logDgmOrderFree_one :
    (logDgmOrderFree (ZMod 2) hollowReal 1).points = {((0 : ℝ), (⊤ : WithTop ℝ))} := by
  rw [logDgmOrderFree_eq]
  exact hollowReal_logDgm_one

/-- On a complex without faces, over any vertex type, the order-free log-scale diagram has no
points in every degree. -/
theorem logDgmOrderFree_points_eq_zero_of_isEmpty {V : Type u}
    {K : PreAbstractSimplicialComplex V} [Fintype (TotalFace K)] [IsEmpty (TotalFace K)]
    (k : Type u) [Field k] (f : FilterFunction K ℝ) (n : ℕ) :
    (logDgmOrderFree k f n).points = 0 := by
  let : LinearOrder V := IsWellOrder.linearOrder WellOrderingRel
  let c : Fin 0 ↪o ℝ :=
    ⟨⟨Fin.elim0, fun i => Fin.elim0 i⟩, fun {i} => Fin.elim0 i⟩
  have hzero (t : ℝ) : IsZero ((logModule k f n).obj t) := by
    change IsZero (simplicialHomology (f.sublevel (Real.exp t)) k n)
    letI : IsEmpty (Face (f.sublevel (Real.exp t)) n) :=
      ⟨fun σ => isEmptyElim
        (⟨σ.1, (f.sublevel_le (Real.exp t)) σ.2.1⟩ : TotalFace K)⟩
    exact isZero_simplicialHomology_of_isEmpty_face k n
  have hM : IsConstructible c (logModule k f n) :=
    (isConstructible_empty_iff c _).2 hzero
  have hr : Refines c (logGrid f) := by
    rintro _ ⟨i, -⟩
    exact Fin.elim0 i
  have h := moduleDiagram_refinement (logModule k f n) hr hM (fun i => Fin.elim0 i)
  rw [logDgmOrderFree_eq]
  simpa only [logDgm] using
    (congrArg Diagram.points h).trans (moduleDiagram_empty_grid c (logModule k f n))

end

end TDA.Persistence.SublevelDiagramLinearOrderExamples
