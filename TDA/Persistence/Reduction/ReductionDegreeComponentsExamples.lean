import TDA.Persistence.Reduction.ReductionDegreeComponents
import TDA.Persistence.Reduction.PersistencePairs
import TDA.Persistence.Reduction.FilledTriangleReduction
import TDA.Persistence.Reduction.HollowTriangleReduction

/-!
# Degree components on triangles

The signed boundary matrices test projections of reductions that mix vertex,
edge and triangle degrees. A tied filtration tests a pair at a single grade.
-/

namespace TDA.Persistence.Reduction.Examples

open TDA.Persistence TDA.Simplicial TDA.Filtration

private abbrev FilledIndex := Fin 7
private abbrev HollowIndex := Fin 6

private def filledVertex : FilledIndex := ⟨0, by decide⟩
private def filledEdge : FilledIndex := ⟨5, by decide⟩
private def filledTriangle : FilledIndex := ⟨6, by decide⟩
private def hollowVertex : HollowIndex := ⟨1, by decide⟩
private def hollowEdge : HollowIndex := ⟨3, by decide⟩
private def hollowCycle : HollowIndex := ⟨5, by decide⟩

private def filledBoundary : Matrix FilledIndex FilledIndex ℚ := fun i j =>
  match j.val with
  | 3 => ![-1, 1, 0, 0, 0, 0, 0] i
  | 4 => ![0, -1, 1, 0, 0, 0, 0] i
  | 5 => ![-1, 0, 1, 0, 0, 0, 0] i
  | 6 => ![0, 0, 0, 1, 1, -1, 0] i
  | _ => 0

private def hollowBoundary : Matrix HollowIndex HollowIndex ℚ := fun i j =>
  match j.val with
  | 3 => ![-1, 1, 0, 0, 0, 0] i
  | 4 => ![0, -1, 1, 0, 0, 0] i
  | 5 => ![-1, 0, 1, 0, 0, 0] i
  | _ => 0

private theorem sort01 : ({0, 1} : Finset (Fin 3)).sort (· ≤ ·) = [0, 1] := by
  rw [Finset.sort_insert (· ≤ ·) (by decide) (by decide)]
  simp [Finset.sort_singleton]

private theorem sort12 : ({1, 2} : Finset (Fin 3)).sort (· ≤ ·) = [1, 2] := by
  rw [Finset.sort_insert (· ≤ ·) (by decide) (by decide)]
  simp [Finset.sort_singleton]

private theorem sort02 : ({0, 2} : Finset (Fin 3)).sort (· ≤ ·) = [0, 2] := by
  rw [Finset.sort_insert (· ≤ ·) (by decide) (by decide)]
  simp [Finset.sort_singleton]

private theorem sort012 : ({0, 1, 2} : Finset (Fin 3)).sort (· ≤ ·) = [0, 1, 2] := by
  rw [Finset.sort_insert (· ≤ ·) (by decide) (by decide)]
  simp [sort12]

private theorem filledBoundary_eq : faceBoundaryMatrix ℚ FilledTriangle.e = filledBoundary := by
  funext i j
  rw [faceBoundaryMatrix_apply]
  change FilledIndex at i j
  fin_cases i <;> fin_cases j <;>
    norm_num [faceDegree, FilledTriangle.e, FilledTriangle.enumFun, filledBoundary, indexedFace,
      deletedFace, show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 2 by decide,
      Fin.sum_univ_two, Fin.sum_univ_three, Finset.orderEmbOfFin_apply,
      sort01, sort12, sort02, sort012]
  all_goals decide +kernel

private theorem hollowBoundary_eq : faceBoundaryMatrix ℚ HollowTriangle.e = hollowBoundary := by
  funext i j
  rw [faceBoundaryMatrix_apply]
  change HollowIndex at i j
  fin_cases i <;> fin_cases j <;>
    norm_num [faceDegree, HollowTriangle.e, HollowTriangle.enumFun, hollowBoundary, indexedFace,
      deletedFace, show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 2 by decide,
      Fin.sum_univ_two, Fin.sum_univ_three, Finset.orderEmbOfFin_apply, sort01, sort12, sort02]
  all_goals decide +kernel

private theorem filledDegrees (i : FilledIndex) :
    faceDegree FilledTriangle.e i = (![0, 0, 0, 1, 1, 1, 2] : FilledIndex → ℕ) i := by
  fin_cases i <;> decide +kernel

private theorem hollowDegrees (i : HollowIndex) :
    faceDegree HollowTriangle.e i = (![0, 0, 0, 1, 1, 1] : HollowIndex → ℕ) i := by
  fin_cases i <;> decide +kernel

private def filledTransvection : Matrix FilledIndex FilledIndex ℚ :=
  Matrix.transvection ⟨3, by decide⟩ filledTriangle 1

private def hollowTransvection : Matrix HollowIndex HollowIndex ℚ :=
  Matrix.transvection ⟨0, by decide⟩ hollowCycle 1

private def filledR : Matrix FilledIndex FilledIndex ℚ :=
  replay filledBoundary (matrixReductionTrace filledBoundary) * filledTransvection

private def filledU : Matrix FilledIndex FilledIndex ℚ :=
  traceChange (matrixReductionTrace filledBoundary) * filledTransvection

private def hollowR : Matrix HollowIndex HollowIndex ℚ :=
  replay hollowBoundary (matrixReductionTrace hollowBoundary) * hollowTransvection

private def hollowU : Matrix HollowIndex HollowIndex ℚ :=
  traceChange (matrixReductionTrace hollowBoundary) * hollowTransvection

section Filled

private theorem filledReduction : IsColumnReduction (faceBoundaryMatrix ℚ FilledTriangle.e)
    filledR filledU := by
  rw [filledBoundary_eq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · change filledR = filledBoundary * filledU
    simp only [filledR, filledU, (matrixReductionTrace_isColumnReduction filledBoundary).eq_mul,
      Matrix.mul_assoc]
  · intro i j
    fin_cases i <;> fin_cases j <;> decide +kernel
  · decide +kernel
  · unfold DistinctPivots
    decide +kernel

private theorem filledColumn :
    filledR.col filledTriangle = ![-1, 1, 0, 1, 1, -1, 0] := by
  funext i
  revert i
  decide +kernel

private theorem filledProjected : faceDegreeComponent FilledTriangle.e 1 (filledR.col filledTriangle)
    = ![0, 0, 0, 1, 1, -1, 0] := by
  rw [filledColumn]
  funext i
  change FilledIndex at i
  simp only [faceDegreeComponent, filledDegrees]
  fin_cases i <;> decide +kernel

example : (faceBoundaryMatrix ℚ FilledTriangle.e).mulVec
    (faceDegreeComponent FilledTriangle.e 2 (filledU.col filledTriangle)) = ![0, 0, 0, 1, 1, -1, 0] :=
  (faceBoundaryMatrix_mulVec_faceDegreeComponent ℚ FilledTriangle.e filledReduction 1
    filledTriangle).trans filledProjected

example : faceDegreeComponent FilledTriangle.e 2 (filledU.col filledTriangle) filledTriangle = 1 := by
  have hd : faceDegree FilledTriangle.e filledTriangle = 2 := filledDegrees filledTriangle
  rw [← hd]
  exact faceDegreeComponent_changeColumn_diag ℚ FilledTriangle.e filledReduction filledTriangle

example : faceDegreeComponent FilledTriangle.e 2 (filledU.col filledTriangle) filledVertex = 0 := by
  have hd : faceDegree FilledTriangle.e filledTriangle = 2 := filledDegrees filledTriangle
  have hv : faceDegree FilledTriangle.e filledVertex = 0 := filledDegrees filledVertex
  rw [← hd]
  exact faceDegreeComponent_changeColumn_eq_zero ℚ FilledTriangle.e filledReduction
    (Or.inr (by rw [hv, hd]; decide))

example : faceDegree FilledTriangle.e filledTriangle = faceDegree FilledTriangle.e filledEdge + 1 ∧
    columnPivot (faceDegreeComponent FilledTriangle.e 1 (filledR.col filledTriangle)) =
      some filledEdge ∧
    faceDegreeComponent FilledTriangle.e 1 (filledR.col filledTriangle) filledEdge = -1 := by
  have hp : columnPivot (filledR.col filledTriangle) = some filledEdge := by decide +kernel
  have hd : faceDegree FilledTriangle.e filledEdge = 1 := filledDegrees filledEdge
  refine ⟨IsColumnReduction.faceDegree_eq_succ_of_columnPivot_eq_some ℚ FilledTriangle.e
    filledReduction hp, ?_, ?_⟩
  · rw [← hd]
    exact faceDegreeComponent_reducedColumn_pivot ℚ FilledTriangle.e filledR hp
  · rw [← hd]
    exact (faceDegreeComponent_apply_same FilledTriangle.e (filledR.col filledTriangle)
      filledEdge).trans (congrFun filledColumn filledEdge |>.trans (by decide +kernel))

example : IsColumnReduction (faceBoundaryMatrix ℚ FilledTriangle.e)
    (degreeRestrictedReduction FilledTriangle.e filledR filledU).1
    (degreeRestrictedReduction FilledTriangle.e filledR filledU).2 :=
  IsColumnReduction.degreeRestricted ℚ FilledTriangle.e filledReduction

private def filledPivotRoster : FilledIndex → Option FilledIndex :=
  ![none, none, none, some ⟨1, by decide⟩, some ⟨2, by decide⟩, none, some filledEdge]

private theorem filledPivots (j : FilledIndex) :
    columnPivot (filledR.col j) = filledPivotRoster j := by
  revert j
  decide +kernel

example (j : FilledIndex) :
    columnPivot ((degreeRestrictedReduction FilledTriangle.e filledR filledU).1.col j) =
      filledPivotRoster j :=
  (IsColumnReduction.degreeRestricted_columnPivot ℚ FilledTriangle.e filledReduction j).trans
    (filledPivots j)

example (i : FilledIndex) :
    IsEssential (degreeRestrictedReduction FilledTriangle.e filledR filledU).1 i ↔ i.val = 0 := by
  apply (IsColumnReduction.degreeRestricted_isEssential_iff ℚ FilledTriangle.e filledReduction i).trans
  unfold IsEssential IsPivot
  revert i
  decide +kernel

end Filled

section Hollow

private theorem hollowReduction : IsColumnReduction (faceBoundaryMatrix ℚ HollowTriangle.e)
    hollowR hollowU := by
  rw [hollowBoundary_eq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · change hollowR = hollowBoundary * hollowU
    simp only [hollowR, hollowU, (matrixReductionTrace_isColumnReduction hollowBoundary).eq_mul,
      Matrix.mul_assoc]
  · intro i j
    fin_cases i <;> fin_cases j <;> decide +kernel
  · decide +kernel
  · unfold DistinctPivots
    decide +kernel

example : hollowR = reducedFaceBoundary ℚ HollowTriangle.e := by
  rw [reducedFaceBoundary, hollowBoundary_eq]
  funext i j
  fin_cases i <;> fin_cases j <;> decide +kernel

private theorem hollowChangeColumn :
    hollowU.col hollowCycle = ![1, 0, 0, -1, -1, 1] := by
  funext i
  revert i
  decide +kernel

private theorem hollowZeroColumn : hollowR.col hollowCycle = 0 := by
  funext i
  revert i
  decide +kernel

example : (faceBoundaryMatrix ℚ HollowTriangle.e).mulVec ![0, 0, 0, -1, -1, 1] = 0 := by
  have hd : faceDegree HollowTriangle.e hollowCycle = 1 := hollowDegrees hollowCycle
  have hcomponent :
      faceDegreeComponent HollowTriangle.e 1 (hollowU.col hollowCycle) = ![0, 0, 0, -1, -1, 1] := by
    rw [hollowChangeColumn]
    funext i
    change HollowIndex at i
    simp only [faceDegreeComponent, hollowDegrees]
    fin_cases i <;> decide +kernel
  have hcycle := faceBoundaryMatrix_mulVec_faceDegreeComponent_of_zero_reducedColumn
    ℚ HollowTriangle.e hollowReduction hollowZeroColumn
  rw [hd] at hcycle
  exact (congrArg ((faceBoundaryMatrix ℚ HollowTriangle.e).mulVec) hcomponent.symm).trans hcycle

example : faceDegreeComponent HollowTriangle.e 1 (hollowU.col hollowCycle) hollowCycle = 1 := by
  have hd : faceDegree HollowTriangle.e hollowCycle = 1 := hollowDegrees hollowCycle
  rw [← hd]
  exact faceDegreeComponent_changeColumn_diag ℚ HollowTriangle.e hollowReduction hollowCycle

example : faceDegree HollowTriangle.e hollowEdge = faceDegree HollowTriangle.e hollowVertex + 1 ∧
    columnPivot (faceDegreeComponent HollowTriangle.e 0 (hollowR.col hollowEdge)) =
      some hollowVertex := by
  have hp : columnPivot (hollowR.col hollowEdge) = some hollowVertex := by decide +kernel
  have hd : faceDegree HollowTriangle.e hollowVertex = 0 := hollowDegrees hollowVertex
  refine ⟨IsColumnReduction.faceDegree_eq_succ_of_columnPivot_eq_some ℚ HollowTriangle.e
    hollowReduction hp, ?_⟩
  rw [← hd]
  exact faceDegreeComponent_reducedColumn_pivot ℚ HollowTriangle.e hollowR hp

example : IsColumnReduction (faceBoundaryMatrix ℚ HollowTriangle.e)
    (degreeRestrictedReduction HollowTriangle.e hollowR hollowU).1
    (degreeRestrictedReduction HollowTriangle.e hollowR hollowU).2 :=
  IsColumnReduction.degreeRestricted ℚ HollowTriangle.e hollowReduction

private def hollowPivotRoster : HollowIndex → Option HollowIndex :=
  ![none, none, none, some hollowVertex, some ⟨2, by decide⟩, none]

private theorem hollowPivots (j : HollowIndex) :
    columnPivot (hollowR.col j) = hollowPivotRoster j := by
  revert j
  decide +kernel

example (j : HollowIndex) :
    columnPivot ((degreeRestrictedReduction HollowTriangle.e hollowR hollowU).1.col j) =
      hollowPivotRoster j :=
  (IsColumnReduction.degreeRestricted_columnPivot ℚ HollowTriangle.e hollowReduction j).trans
    (hollowPivots j)

example (i : HollowIndex) :
    IsEssential (degreeRestrictedReduction HollowTriangle.e hollowR hollowU).1 i ↔
      i.val = 0 ∨ i.val = 5 := by
  apply (IsColumnReduction.degreeRestricted_isEssential_iff ℚ HollowTriangle.e hollowReduction i).trans
  unfold IsEssential IsPivot
  revert i
  decide +kernel

end Hollow

section DegreeZero

example :
    faceDegreeComponent FilledTriangle.e 0 (filledU.col filledVertex) filledVertex = 1 ∧
    (faceBoundaryMatrix ℚ FilledTriangle.e).mulVec
      (faceDegreeComponent FilledTriangle.e 0 (filledU.col filledVertex)) = 0 ∧
    (∀ q, faceDegreeComponent FilledTriangle.e q (filledR.col filledVertex) = 0) := by
  have hd : faceDegree FilledTriangle.e filledVertex = 0 := filledDegrees filledVertex
  have hz : filledR.col filledVertex = 0 := by
    funext i
    revert i
    decide +kernel
  refine ⟨?_, faceBoundaryMatrix_mulVec_faceDegreeComponent_zero ℚ FilledTriangle.e _, ?_⟩
  · rw [← hd]
    exact faceDegreeComponent_changeColumn_diag ℚ FilledTriangle.e filledReduction filledVertex
  · intro q
    exact (congrArg (faceDegreeComponent FilledTriangle.e q) hz).trans
      (faceDegreeComponent_zero FilledTriangle.e q)

example :
    IsColumnReduction (faceBoundaryMatrix ℚ FilledTriangle.e)
      (degreeRestrictedReduction FilledTriangle.e filledR filledU).1
      (degreeRestrictedReduction FilledTriangle.e filledR filledU).2 ∧
    columnPivot ((degreeRestrictedReduction FilledTriangle.e filledR filledU).1.col filledVertex) =
      none ∧ IsEssential (degreeRestrictedReduction FilledTriangle.e filledR filledU).1 filledVertex :=
  ⟨IsColumnReduction.degreeRestricted ℚ FilledTriangle.e filledReduction,
    (IsColumnReduction.degreeRestricted_columnPivot ℚ FilledTriangle.e filledReduction
      filledVertex).trans (by decide +kernel),
    (IsColumnReduction.degreeRestricted_isEssential_iff ℚ FilledTriangle.e filledReduction
      filledVertex).mpr (by unfold IsEssential IsPivot; decide +kernel)⟩

end DegreeZero

section Tied

private theorem tiedBirthDegree : faceDegree FilledTriangle.tiedOrder filledEdge = 1 :=
  filledDegrees filledEdge

private theorem tiedDeathDegree : faceDegree FilledTriangle.tiedOrder filledTriangle = 2 :=
  filledDegrees filledTriangle

private noncomputable def tiedBirth : Face FilledTriangle.C.toPre 1 :=
  indexedFace FilledTriangle.tiedOrder filledEdge 1 tiedBirthDegree

private noncomputable def tiedDeath : Face FilledTriangle.C.toPre 2 :=
  indexedFace FilledTriangle.tiedOrder filledTriangle 2 tiedDeathDegree

private noncomputable abbrev tiedR := reducedFaceBoundary ℚ FilledTriangle.tiedOrder
private noncomputable abbrev tiedU := faceReductionChange ℚ FilledTriangle.tiedOrder

private theorem tiedReduction : IsColumnReduction (faceBoundaryMatrix ℚ FilledTriangle.tiedOrder)
    tiedR tiedU :=
  matrixReductionTrace_isColumnReduction (faceBoundaryMatrix ℚ FilledTriangle.tiedOrder)

private theorem tiedBoundary_eq : faceBoundaryMatrix ℚ FilledTriangle.tiedOrder = filledBoundary :=
  (show faceBoundaryMatrix ℚ FilledTriangle.tiedOrder = faceBoundaryMatrix ℚ FilledTriangle.e
    from rfl).trans filledBoundary_eq

private theorem tiedBirthIndex : degreewiseFaceIndex FilledTriangle.tiedOrder 1 tiedBirth =
    filledEdge :=
  degreewiseFaceIndex_indexedFace FilledTriangle.tiedOrder _ _ _

private theorem tiedDeathIndex : degreewiseFaceIndex FilledTriangle.tiedOrder 2 tiedDeath =
    filledTriangle :=
  degreewiseFaceIndex_indexedFace FilledTriangle.tiedOrder _ _ _

private theorem tiedPair : IsPersistencePair ℚ FilledTriangle.tiedOrder tiedBirth tiedDeath := by
  apply (isPersistencePair_iff_columnPivot_of_isColumnReduction ℚ FilledTriangle.tiedOrder
    tiedReduction tiedBirth tiedDeath).mpr
  have hp : columnPivot (tiedR.col filledTriangle) = some filledEdge := by
    unfold tiedR reducedFaceBoundary
    rw [tiedBoundary_eq]
    exact (by decide +kernel :
      columnPivot ((replay filledBoundary (matrixReductionTrace filledBoundary)).col
        filledTriangle) = some filledEdge)
  exact (congrArg (fun j => columnPivot (tiedR.col j)) tiedDeathIndex).trans
    (hp.trans (congrArg some tiedBirthIndex.symm))

private theorem tiedPivot : columnPivot (tiedR.col filledTriangle) = some filledEdge := by
  have hp := (isPersistencePair_iff_columnPivot_of_isColumnReduction ℚ FilledTriangle.tiedOrder
    tiedReduction tiedBirth tiedDeath).mp tiedPair
  exact (congrArg (fun j => columnPivot (tiedR.col j)) tiedDeathIndex.symm).trans
    (hp.trans (congrArg some tiedBirthIndex))

example : FilledTriangle.tiedFilter.value (FilledTriangle.tiedOrder.enum filledEdge) =
    FilledTriangle.tiedFilter.value (FilledTriangle.tiedOrder.enum filledTriangle) := by
  decide +kernel

example :
    columnPivot (faceDegreeComponent FilledTriangle.tiedOrder 1 (tiedR.col filledTriangle)) =
      some filledEdge ∧
    faceDegreeComponent FilledTriangle.tiedOrder 1 (tiedR.col filledTriangle) filledEdge =
      tiedR filledEdge filledTriangle ∧
    (∀ l : FilledIndex, filledEdge < l →
      faceDegreeComponent FilledTriangle.tiedOrder 1 (tiedR.col filledTriangle) l = 0) := by
  have hp : columnPivot (faceDegreeComponent FilledTriangle.tiedOrder 1 (tiedR.col filledTriangle)) =
      some filledEdge := by
    rw [← tiedBirthDegree]
    exact faceDegreeComponent_reducedColumn_pivot ℚ FilledTriangle.tiedOrder tiedR tiedPivot
  refine ⟨hp, ?_, (columnPivot_some_iff _ _).mp hp |>.2⟩
  rw [← tiedBirthDegree]
  exact faceDegreeComponent_apply_same FilledTriangle.tiedOrder (tiedR.col filledTriangle) filledEdge

example : IsColumnReduction (faceBoundaryMatrix ℚ FilledTriangle.tiedOrder)
    (degreeRestrictedReduction FilledTriangle.tiedOrder tiedR tiedU).1
    (degreeRestrictedReduction FilledTriangle.tiedOrder tiedR tiedU).2 ∧
    columnPivot ((degreeRestrictedReduction FilledTriangle.tiedOrder tiedR tiedU).1.col
      filledTriangle) = some filledEdge :=
  ⟨IsColumnReduction.degreeRestricted ℚ FilledTriangle.tiedOrder tiedReduction,
    (IsColumnReduction.degreeRestricted_columnPivot ℚ FilledTriangle.tiedOrder tiedReduction
      filledTriangle).trans tiedPivot⟩

end Tied

end TDA.Persistence.Reduction.Examples
