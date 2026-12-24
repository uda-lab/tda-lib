import TDA.Persistence.Reduction.PivotInvariance

/-!
# Column reductions of small rational matrices

Different reductions of one matrix with the same pivots, the reducer output compared with
another reduction, matrices showing that each hypothesis of `IsColumnReduction` is needed for
the uniqueness of pivots, columns indexed by a subtype, and the empty cases.
-/

namespace TDA.Persistence.Reduction

/-! ### Two reductions of a rectangular matrix

The entry `(0, 0)` of the input is nonzero, so the input is not strictly upper triangular. -/

private def rect : Matrix (Fin 2) (Fin 3) ℚ := !![1, 1, 1; 0, 1, 2]
private def rectR : Matrix (Fin 2) (Fin 3) ℚ := !![1, 1, 0; 0, 1, 0]
private def rectV : Matrix (Fin 3) (Fin 3) ℚ := !![1, 0, 1; 0, 1, -2; 0, 0, 1]
private def rectR' : Matrix (Fin 2) (Fin 3) ℚ := !![1, 0, 0; 0, 1, 0]
private def rectV' : Matrix (Fin 3) (Fin 3) ℚ := !![1, -1, 1; 0, 1, -2; 0, 0, 1]

private theorem rect_reduction : IsColumnReduction rect rectR rectV where
  eq_mul := by decide +kernel
  upper := by
    intro i j h
    fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h (by decide)
  diag := by decide +kernel
  distinct := by unfold DistinctPivots; decide +kernel

private theorem rect_reduction' : IsColumnReduction rect rectR' rectV' where
  eq_mul := by decide +kernel
  upper := by
    intro i j h
    fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h (by decide)
  diag := by decide +kernel
  distinct := by unfold DistinctPivots; decide +kernel

private theorem rect_not_strict : rect 0 0 = 1 := by decide +kernel

private theorem rectR_ne : rectR ≠ rectR' := by decide +kernel

private theorem rectR_pivots :
    ∀ j, columnPivot (rectR.col j) = ![some 0, some 1, none] j := by decide +kernel

private theorem rectR'_pivots (j : Fin 3) :
    columnPivot (rectR'.col j) = ![some 0, some 1, none] j :=
  (rect_reduction'.columnPivot_eq rect_reduction j).trans (rectR_pivots j)

private theorem rectR'_pivotPairs :
    {q : Fin 2 × Fin 3 | columnPivot (rectR'.col q.2) = some q.1} = {(0, 0), (1, 1)} := by
  rw [rect_reduction'.pivotPairs_eq rect_reduction]
  ext ⟨i, j⟩
  revert i j
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  decide +kernel

/-! ### The reducer against another reduction -/

private def square : Matrix (Fin 3) (Fin 3) ℚ := !![1, 1, 1; 0, 1, 2; 0, 0, 0]
private def squareR : Matrix (Fin 3) (Fin 3) ℚ := !![1, 0, 0; 0, 1, 0; 0, 0, 0]

private theorem square_reduction : IsColumnReduction square squareR rectV' where
  eq_mul := by decide +kernel
  upper := rect_reduction'.upper
  diag := rect_reduction'.diag
  distinct := by unfold DistinctPivots; decide +kernel

private theorem reducer_pivots (j : Fin 3) :
    columnPivot ((replay square (matrixReductionTrace square)).col j) =
      columnPivot (squareR.col j) :=
  (matrixReductionTrace_isColumnReduction square).columnPivot_eq square_reduction j

private theorem reducer_output :
    replay square (matrixReductionTrace square) = !![1, 1, 0; 0, 1, 0; 0, 0, 0] := by
  decide +kernel

private theorem reducer_ne : replay square (matrixReductionTrace square) ≠ squareR := by
  decide +kernel

/-! ### Each hypothesis is needed

For the row `[1, 1]`, the reduction below has its pivot in column `0`. A lower triangular change
of columns moves the pivot to column `1`, the matrix itself has two equal pivots, and a zero
diagonal allows the zero matrix. -/

private def row : Matrix (Fin 1) (Fin 2) ℚ := !![1, 1]
private def rowR : Matrix (Fin 1) (Fin 2) ℚ := !![1, 0]
private def lower : Matrix (Fin 2) (Fin 2) ℚ := !![1, 0; -1, 1]

private theorem row_reduction : IsColumnReduction row rowR !![1, -1; 0, 1] where
  eq_mul := by decide +kernel
  upper := by
    intro i j h
    fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h (by decide)
  diag := by decide +kernel
  distinct := by unfold DistinctPivots; decide +kernel

private theorem rowR_pivots :
    columnPivot (rowR.col 0) = some 0 ∧ columnPivot (rowR.col 1) = none := by
  decide +kernel

private theorem lower_not_upper : ¬ lower.IsUpperTriangular := fun h =>
  absurd (h (i := 1) (j := 0) (by decide)) (by decide +kernel)

private theorem lower_other_fields :
    row * lower = !![0, 1] ∧ (∀ j, lower j j = 1) ∧ DistinctPivots (row * lower) := by
  unfold DistinctPivots
  decide +kernel

private theorem lower_pivots :
    columnPivot ((row * lower).col 0) = none ∧
      columnPivot ((row * lower).col 1) = some 0 := by
  decide +kernel

private theorem row_not_distinct : ¬ DistinctPivots row := by
  unfold DistinctPivots
  decide +kernel

private theorem row_other_fields :
    row = row * (1 : Matrix (Fin 2) (Fin 2) ℚ) ∧
      (1 : Matrix (Fin 2) (Fin 2) ℚ).IsUpperTriangular ∧
      ∀ j, (1 : Matrix (Fin 2) (Fin 2) ℚ) j j = 1 :=
  ⟨by simp, Matrix.blockTriangular_one, by simp⟩

private theorem zero_diag_other_fields :
    (0 : Matrix (Fin 1) (Fin 2) ℚ) = row * (0 : Matrix (Fin 2) (Fin 2) ℚ) ∧
      (0 : Matrix (Fin 2) (Fin 2) ℚ).IsUpperTriangular ∧
      DistinctPivots (0 : Matrix (Fin 1) (Fin 2) ℚ) :=
  ⟨by simp, fun _ _ _ => rfl, by unfold DistinctPivots; decide +kernel⟩

private theorem zero_diag_pivot :
    columnPivot ((0 : Matrix (Fin 1) (Fin 2) ℚ).col 0) = none := by
  decide +kernel

/-! ### Columns indexed by a subtype

Columns `0` and `2` of the rectangular matrix, with the order inherited from `Fin 3`. -/

private abbrev Col := {j : Fin 3 // j ≠ 1}

private def sub : Matrix (Fin 2) Col ℚ := rect.submatrix id Subtype.val

/-- Subtract column `0` from column `2`. -/
private def subV : Matrix Col Col ℚ := fun i j =>
  if i = j then 1 else if i.1 = 0 ∧ j.1 = 2 then -1 else 0

private theorem sub_reduction : IsColumnReduction sub sub 1 where
  eq_mul := by simp
  upper := Matrix.blockTriangular_one
  diag := by simp
  distinct := by unfold DistinctPivots; decide +kernel

private theorem sub_reduction' : IsColumnReduction sub (sub * subV) subV where
  eq_mul := rfl
  upper := by
    intro i j h
    fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h (by decide)
  diag := by decide +kernel
  distinct := by unfold DistinctPivots; decide +kernel

private theorem sub_columns :
    sub.col ⟨0, by decide⟩ = ![1, 0] ∧ sub.col ⟨2, by decide⟩ = ![1, 2] := by
  decide +kernel

private theorem sub_ne : sub ≠ sub * subV := by decide +kernel

private theorem sub_pivots :
    columnPivot (sub.col ⟨0, by decide⟩) = some 0 ∧
      columnPivot (sub.col ⟨2, by decide⟩) = some 1 := by
  decide +kernel

private theorem sub_pivots' :
    columnPivot ((sub * subV).col ⟨0, by decide⟩) = some 0 ∧
      columnPivot ((sub * subV).col ⟨2, by decide⟩) = some 1 := by
  simpa only [sub_reduction'.columnPivot_eq sub_reduction] using sub_pivots

/-! ### Empty cases -/

private theorem no_columns (D : Matrix (Fin 2) (Fin 0) ℚ) : IsColumnReduction D D 1 where
  eq_mul := by simp
  upper := Matrix.blockTriangular_one
  diag := by simp
  distinct := fun i => i.elim0

private theorem no_rows (D : Matrix (Fin 0) (Fin 2) ℚ) : IsColumnReduction D D 1 where
  eq_mul := by simp
  upper := Matrix.blockTriangular_one
  diag := by simp
  distinct := fun _ _ p => p.elim0

end TDA.Persistence.Reduction
