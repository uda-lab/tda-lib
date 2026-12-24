import TDA.Persistence.Reduction.ReductionSpec

/-!
# The pivots of a column reduction depend only on the matrix

Any two column reductions of the same matrix have the same pivot in every column, and hence
the same set of pivot pairs (`IsColumnReduction.columnPivot_eq` and
`IsColumnReduction.pivotPairs_eq`). The reduced matrices and the changes of columns can differ.

If the pivots of `R` are distinct, then `R.mulVec x` reaches at least as high as every column of
`R` that `x` uses, because the highest pivot among these columns cannot cancel. For two
reductions `R = D * V` and `R' = D * V'` we have `R' = R * (V⁻¹ * V')`, and `V⁻¹ * V'` is upper
triangular with ones on the diagonal, so column `j` of `R'` uses column `j` of `R`. This bounds
the pivot height in one direction, and exchanging the two reductions gives the other.
-/

namespace TDA.Persistence.Reduction

variable {m : ℕ} {κ k : Type*} [Field k] [DecidableEq k] [Fintype κ] [LinearOrder κ]

private theorem pivotHeight_injective :
    Function.Injective (pivotHeight : Option (Fin m) → ℕ) := by
  intro a b h
  cases a <;> cases b <;> simp [pivotHeight, Fin.ext_iff] at h ⊢
  exact h

omit [LinearOrder κ] in
/-- If the pivots of `R` are distinct, a combination of its columns has at least the pivot height
of every column that occurs in it with nonzero coefficient. -/
private theorem pivotHeight_le_mulVec {R : Matrix (Fin m) κ k} (hR : DistinctPivots R)
    (x : κ → k) (j : κ) (hj : x j ≠ 0) :
    pivotHeight (columnPivot (R.col j)) ≤ pivotHeight (columnPivot (R.mulVec x)) := by
  classical
  obtain ⟨q, hqS, hmax⟩ := Finset.exists_max_image (Finset.univ.filter fun l => x l ≠ 0)
    (fun l => pivotHeight (columnPivot (R.col l))) ⟨j, by simp [hj]⟩
  have hxq : x q ≠ 0 := by simpa using hqS
  refine (hmax j (by simp [hj])).trans ?_
  cases hq : columnPivot (R.col q) with
  | none => simp
  | some p =>
    -- In row `p` only column `q` contributes to the combination.
    have hsum : R.mulVec x p = R p q * x q := by
      rw [Matrix.mulVec_apply_eq_sum]
      refine Finset.sum_eq_single q (fun l _ hlq => ?_) (by simp)
      by_cases hl : x l = 0
      · simp [hl]
      have hle := hmax l (by simp [hl])
      cases hr : columnPivot (R.col l) with
      | none => simp [show R p l = 0 from (columnPivot_none_iff _).1 hr p]
      | some r =>
        simp only [hr, hq, pivotHeight_some] at hle
        rcases (show r ≤ p from by rw [Fin.le_def]; omega).eq_or_lt with h | h
        · exact (hlq (hR l q p (h ▸ hr) hq)).elim
        · simp [show R p l = 0 from ((columnPivot_some_iff _ _).1 hr).2 p h]
    have hne : R.mulVec x p ≠ 0 := by
      rw [hsum]
      exact mul_ne_zero ((columnPivot_some_iff _ _).1 hq).1 hxq
    cases hs : columnPivot (R.mulVec x) with
    | none => exact (hne ((columnPivot_none_iff _).1 hs p)).elim
    | some s =>
      have hps : p ≤ s := le_of_not_gt fun h => hne (((columnPivot_some_iff _ _).1 hs).2 p h)
      rw [Fin.le_def] at hps
      simp only [pivotHeight_some]
      omega

omit [DecidableEq k] in
private theorem mul_apply_diag {A B : Matrix κ κ k} (hA : A.IsUpperTriangular)
    (hB : B.IsUpperTriangular) (j : κ) : (A * B) j j = A j j * B j j := by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_single j (fun l _ hl => ?_) (by simp)
  rcases lt_or_gt_of_ne hl with h | h
  · simp [hA h]
  · simp [hB h]

private theorem IsColumnReduction.pivotHeight_le
    {D R R' : Matrix (Fin m) κ k} {V V' : Matrix κ κ k}
    (h : IsColumnReduction D R V) (h' : IsColumnReduction D R' V') (j : κ) :
    pivotHeight (columnPivot (R.col j)) ≤ pivotHeight (columnPivot (R'.col j)) := by
  have hunit : IsUnit V.det := by
    rw [Matrix.det_of_isUpperTriangular h.upper]
    simp [h.diag]
  let _ : Invertible V := Matrix.invertibleOfIsUnitDet V hunit
  have hinv : V⁻¹.IsUpperTriangular := Matrix.blockTriangular_inv_of_blockTriangular h.upper
  have hdiag : V⁻¹ j j = 1 := by
    have hj := mul_apply_diag h.upper hinv j
    rw [Matrix.mul_nonsing_inv V hunit, h.diag] at hj
    simpa using hj.symm
  have hR' : R' = R * (V⁻¹ * V') := by
    rw [h.eq_mul, h'.eq_mul, Matrix.mul_assoc, ← Matrix.mul_assoc V,
      Matrix.mul_nonsing_inv V hunit, Matrix.one_mul]
  have hj : (V⁻¹ * V').col j j ≠ 0 := by
    rw [Matrix.col_apply, mul_apply_diag hinv h'.upper, hdiag, h'.diag, one_mul]
    exact one_ne_zero
  have hle := pivotHeight_le_mulVec h.distinct ((V⁻¹ * V').col j) j hj
  rwa [← Matrix.col_mul_eq_mulVec_col, ← hR'] at hle

/-- Two column reductions of the same matrix have the same pivot in every column. In particular,
they have the same zero columns, where both sides are `none`. -/
theorem IsColumnReduction.columnPivot_eq
    {D R R' : Matrix (Fin m) κ k} {V V' : Matrix κ κ k}
    (h : IsColumnReduction D R V) (h' : IsColumnReduction D R' V') (j : κ) :
    columnPivot (R.col j) = columnPivot (R'.col j) :=
  pivotHeight_injective ((h.pivotHeight_le h' j).antisymm (h'.pivotHeight_le h j))

/-- The set of pivot pairs `(i, j)`, where `i` is the pivot of column `j`, is the same for every
column reduction of a given matrix. -/
theorem IsColumnReduction.pivotPairs_eq
    {D R R' : Matrix (Fin m) κ k} {V V' : Matrix κ κ k}
    (h : IsColumnReduction D R V) (h' : IsColumnReduction D R' V') :
    {q : Fin m × κ | columnPivot (R.col q.2) = some q.1} =
      {q : Fin m × κ | columnPivot (R'.col q.2) = some q.1} := by
  ext q
  simp only [Set.mem_ofPred_eq, h.columnPivot_eq h' q.2]

end TDA.Persistence.Reduction
