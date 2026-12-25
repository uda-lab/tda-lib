import TDA.Persistence.Reduction.SimplicialReductionBasis
import TDA.Persistence.Reduction.FilledTriangleReduction
import TDA.Persistence.Reduction.HollowTriangleReduction

/-!
# Signed reductions of two triangles

Right transvections mix degrees in the reductions for a filled and a hollow triangle.
-/

namespace TDA.Persistence.Reduction.Examples

open TDA.Simplicial TDA.Filtration

private def filledEdge : Fin 7 := ⟨5, by decide⟩
private def filledTriangle : Fin 7 := ⟨6, by decide⟩
private def hollowCycle : Fin 6 := ⟨5, by decide⟩

private def signedBoundary {n : ℕ} : Matrix (Fin n) (Fin n) ℚ := fun i j =>
  match i.val, j.val with
  | 0, 3 | 1, 4 | 0, 5 | 5, 6 => -1
  | 1, 3 | 2, 4 | 2, 5 | 3, 6 | 4, 6 => 1
  | _, _ => 0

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

private theorem filledBoundary_eq : faceBoundaryMatrix ℚ FilledTriangle.e = @signedBoundary 7 := by
  funext i j
  rw [faceBoundaryMatrix_apply]
  change Fin 7 at i j
  fin_cases i <;> fin_cases j <;>
    norm_num [faceDegree, FilledTriangle.e, FilledTriangle.enumFun, signedBoundary, indexedFace,
      deletedFace, show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 2 by decide,
      Fin.sum_univ_two, Fin.sum_univ_three, Finset.orderEmbOfFin_apply,
      sort01, sort12, sort02, sort012]
  all_goals decide +kernel

private theorem hollowBoundary_eq : faceBoundaryMatrix ℚ HollowTriangle.e = @signedBoundary 6 := by
  funext i j
  rw [faceBoundaryMatrix_apply]
  change Fin 6 at i j
  fin_cases i <;> fin_cases j <;>
    norm_num [faceDegree, HollowTriangle.e, HollowTriangle.enumFun, signedBoundary, indexedFace,
      deletedFace, show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 2 by decide,
      Fin.sum_univ_two, Fin.sum_univ_three, Finset.orderEmbOfFin_apply, sort01, sort12, sort02]
  all_goals decide +kernel

private def filledTransvection : Matrix (Fin 7) (Fin 7) ℚ :=
  Matrix.transvection ⟨3, by decide⟩ filledTriangle 1

private def hollowTransvection : Matrix (Fin 6) (Fin 6) ℚ :=
  Matrix.transvection ⟨0, by decide⟩ hollowCycle 1

private def filledR : Matrix (Fin 7) (Fin 7) ℚ :=
  replay (@signedBoundary 7) (matrixReductionTrace (@signedBoundary 7)) * filledTransvection

private def filledU : Matrix (Fin 7) (Fin 7) ℚ :=
  traceChange (matrixReductionTrace (@signedBoundary 7)) * filledTransvection

private def hollowR : Matrix (Fin 6) (Fin 6) ℚ :=
  replay (@signedBoundary 6) (matrixReductionTrace (@signedBoundary 6)) * hollowTransvection

private def hollowU : Matrix (Fin 6) (Fin 6) ℚ :=
  traceChange (matrixReductionTrace (@signedBoundary 6)) * hollowTransvection

private theorem filledReduction : IsColumnReduction (faceBoundaryMatrix ℚ FilledTriangle.e)
    filledR filledU := by
  rw [filledBoundary_eq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · change filledR = @signedBoundary 7 * filledU
    simp only [filledR, filledU, (matrixReductionTrace_isColumnReduction (@signedBoundary 7)).eq_mul,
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

private theorem hollowReduction : IsColumnReduction (faceBoundaryMatrix ℚ HollowTriangle.e)
    hollowR hollowU := by
  rw [hollowBoundary_eq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · change hollowR = @signedBoundary 6 * hollowU
    simp only [hollowR, hollowU, (matrixReductionTrace_isColumnReduction (@signedBoundary 6)).eq_mul,
      Matrix.mul_assoc]
  · intro i j
    fin_cases i <;> fin_cases j <;> decide +kernel
  · decide +kernel
  · unfold DistinctPivots
    decide +kernel

private theorem hollowR_eq : hollowR = reducedFaceBoundary ℚ HollowTriangle.e := by
  rw [reducedFaceBoundary, hollowBoundary_eq]
  funext i j
  fin_cases i <;> fin_cases j <;> decide +kernel

private theorem hollowChangeColumn :
    hollowU.col hollowCycle = ![1, 0, 0, -1, -1, 1] := by
  funext i
  revert i
  decide +kernel

private noncomputable def mixedPair : AliveFaceIndex ℚ FilledTriangle.e filledR 1 6 := by
  have hb : faceDegree FilledTriangle.e filledEdge = 1 := rfl
  have hd : faceDegree FilledTriangle.e filledTriangle = 2 := rfl
  let b := indexedFace FilledTriangle.e filledEdge 1 hb
  let d := indexedFace FilledTriangle.e filledTriangle 2 hd
  have hbi : degreewiseFaceIndex FilledTriangle.e 1 b = filledEdge :=
    degreewiseFaceIndex_indexedFace _ _ _ hb
  have hdi : degreewiseFaceIndex FilledTriangle.e 2 d = filledTriangle :=
    degreewiseFaceIndex_indexedFace _ _ _ hd
  have hp : columnPivot (filledR.col filledTriangle) = some filledEdge := by
    rw [filledColumn]
    decide +kernel
  refine Sum.inl ⟨(b, d), ?_, by rw [hbi]; decide, by rw [hdi]; decide⟩
  apply (isPersistencePair_iff_columnPivot_of_isColumnReduction ℚ _ filledReduction b d).mpr
  exact (congrArg₂ (fun j i : Fin 7 => columnPivot (filledR.col j) = some i) hdi hbi).mpr hp

private noncomputable def mixedEssential : AliveFaceIndex ℚ HollowTriangle.e hollowR 1 6 := by
  have hd : faceDegree HollowTriangle.e hollowCycle = 1 := rfl
  let b := indexedFace HollowTriangle.e hollowCycle 1 hd
  have hbi : degreewiseFaceIndex HollowTriangle.e 1 b = hollowCycle :=
    degreewiseFaceIndex_indexedFace _ _ _ hd
  have he : IsEssential hollowR hollowCycle := by
    unfold IsEssential IsPivot
    decide +kernel
  exact Sum.inr ⟨b, (congrArg (IsEssential hollowR) hbi).mpr he, by rw [hbi]; decide⟩

end TDA.Persistence.Reduction.Examples
