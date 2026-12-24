import TDA.Persistence.Reduction.FilteredNormalForm.NormalMatrix

/-!
# Specification of a column reduction

`IsColumnReduction D R V` states what it means for `R` to be a column reduction of `D` with
change of columns `V`, without reference to an algorithm: `R = D * V`, the matrix `V` is upper
triangular with ones on the diagonal, and different nonzero columns of `R` have different
pivots. The rows are indexed by `Fin m`, as `columnPivot` requires, and the columns by any
finite linear order.

The all-column reducer `matrixReductionTrace` satisfies the specification on every square
matrix.
-/

namespace TDA.Persistence.Reduction

variable {m : ℕ} {κ k : Type*} [Field k] [DecidableEq k]

/-- `R` is a column reduction of `D` with change of columns `V`: each column of `R` is the same
column of `D` plus a combination of earlier columns of `D`, and different nonzero columns of `R`
have different pivots. Neither `R` nor `V` is determined by `D`. -/
structure IsColumnReduction [Fintype κ] [LinearOrder κ]
    (D R : Matrix (Fin m) κ k) (V : Matrix κ κ k) : Prop where
  /-- The reduced matrix is the input multiplied on the right by the change of columns. -/
  eq_mul : R = D * V
  /-- Only earlier columns are added to a column. -/
  upper : V.IsUpperTriangular
  /-- Every column enters its own reduction with coefficient one. -/
  diag : ∀ j, V j j = 1
  /-- Different nonzero columns of the reduced matrix have different pivots. -/
  distinct : DistinctPivots R

/-- The matrix obtained by replaying the trace of the all-column reducer is a column reduction
of the input, and the product of the trace is its change of columns. -/
theorem matrixReductionTrace_isColumnReduction (M : Matrix (Fin m) (Fin m) k) :
    IsColumnReduction M (replay M (matrixReductionTrace M))
      (traceChange (matrixReductionTrace M)) := by
  obtain ⟨hmul, _, _, hupper, hdiag, _⟩ := matrixReductionTrace_certificate M
  exact ⟨hmul, hupper, hdiag, matrixReductionTrace_pivots_distinct M⟩

end TDA.Persistence.Reduction
