import TDA.Persistence.Reduction.SimplicialAdapter
import TDA.Persistence.Reduction.PivotInvariance

/-!
# Degree components of a column reduction

The boundary carries each positive-degree component of a change column to the
component one degree lower in the reduced column. Keeping each change column's
own degree yields a reduction with the same pivots and essential indices.
-/

universe u w

namespace TDA.Persistence.Reduction

open TDA.Simplicial TDA.Filtration

variable {V : Type u} [LinearOrder V]
variable {K : PreAbstractSimplicialComplex V} [Fintype (TotalFace K)]
variable {α : Type w} [LinearOrder α] {f : FilterFunction K α}

/-- Keep the coordinates of degree `q` in the all-face vector. -/
def faceDegreeComponent {k : Type*} [Zero k] (e : CompatibleOrder f) (q : ℕ)
    (x : Fin (faceCount K) → k) : Fin (faceCount K) → k :=
  fun i => if faceDegree e i = q then x i else 0

/-- Keep the adjacent-degree entries of `R` and the equal-degree entries of `U`. -/
def degreeRestrictedReduction {k : Type*} [Zero k] (e : CompatibleOrder f)
    (R U : Matrix (Fin (faceCount K)) (Fin (faceCount K)) k) :
    Matrix (Fin (faceCount K)) (Fin (faceCount K)) k ×
      Matrix (Fin (faceCount K)) (Fin (faceCount K)) k :=
  (fun i j => if faceDegree e j = faceDegree e i + 1 then R i j else 0,
    fun i j => faceDegreeComponent e (faceDegree e j) (U.col j) i)

omit [LinearOrder V] in
/-- The component of the degree of a coordinate keeps that coordinate. -/
theorem faceDegreeComponent_apply_same {k : Type*} [Zero k] (e : CompatibleOrder f)
    (x : Fin (faceCount K) → k) (i : Fin (faceCount K)) :
    faceDegreeComponent e (faceDegree e i) x i = x i := by
  simp [faceDegreeComponent]

omit [LinearOrder V] in
/-- Every degree component of the zero vector is zero. -/
theorem faceDegreeComponent_zero {k : Type*} [Zero k] (e : CompatibleOrder f) (q : ℕ) :
    faceDegreeComponent e q (0 : Fin (faceCount K) → k) = 0 := by
  funext i
  simp [faceDegreeComponent]

variable (k : Type u) [Field k] [DecidableEq k]

/-- The boundary of the degree-`q + 1` change component is the degree-`q` reduced component. -/
theorem faceBoundaryMatrix_mulVec_faceDegreeComponent (e : CompatibleOrder f)
    {R U : Matrix (Fin (faceCount K)) (Fin (faceCount K)) k}
    (h : IsColumnReduction (faceBoundaryMatrix k e) R U)
    (q : ℕ) (j : Fin (faceCount K)) :
    (faceBoundaryMatrix k e).mulVec (faceDegreeComponent e (q + 1) (U.col j)) =
      faceDegreeComponent e q (R.col j) := by
  rw [h.eq_mul, Matrix.col_mul_eq_mulVec_col]
  funext i
  unfold Matrix.mulVec dotProduct faceDegreeComponent
  by_cases hi : faceDegree e i = q
  · rw [ite_eq_left hi]
    apply Finset.sum_congr rfl
    intro l _
    by_cases hz : faceBoundaryMatrix k e i l = 0
    · simp [hz]
    · simp [faceBoundaryMatrix_degree k e i l hz, hi]
  · rw [ite_eq_right hi]
    apply Finset.sum_eq_zero
    intro l _
    by_cases hz : faceBoundaryMatrix k e i l = 0
    · simp [hz]
    · have hl : faceDegree e l ≠ q + 1 := by
        rw [faceBoundaryMatrix_degree k e i l hz]
        exact fun he => hi (Nat.add_right_cancel he)
      simp [hl]

omit [DecidableEq k] in
/-- The boundary of the degree-zero component is zero. -/
theorem faceBoundaryMatrix_mulVec_faceDegreeComponent_zero (e : CompatibleOrder f)
    (x : Fin (faceCount K) → k) :
    (faceBoundaryMatrix k e).mulVec (faceDegreeComponent e 0 x) = 0 := by
  classical
  funext i
  change (∑ l, faceBoundaryMatrix k e i l * (if faceDegree e l = 0 then x l else 0)) = 0
  apply Finset.sum_eq_zero
  intro l _
  by_cases hl : faceDegree e l = 0
  · have hz : faceBoundaryMatrix k e i l = 0 :=
      congrFun (faceBoundaryMatrix_vertex k e l hl) i
    simp [hz]
  · simp [hl]

/-- The component of a change column in its own degree has diagonal coefficient one. -/
theorem faceDegreeComponent_changeColumn_diag (e : CompatibleOrder f)
    {R U : Matrix (Fin (faceCount K)) (Fin (faceCount K)) k}
    (h : IsColumnReduction (faceBoundaryMatrix k e) R U) (j : Fin (faceCount K)) :
    faceDegreeComponent e (faceDegree e j) (U.col j) j = 1 := by
  rw [faceDegreeComponent_apply_same]
  exact h.diag j

/-- The component in a change column's own degree vanishes at later indices and at other degrees. -/
theorem faceDegreeComponent_changeColumn_eq_zero (e : CompatibleOrder f)
    {R U : Matrix (Fin (faceCount K)) (Fin (faceCount K)) k}
    (h : IsColumnReduction (faceBoundaryMatrix k e) R U) {i j : Fin (faceCount K)}
    (hi : j < i ∨ faceDegree e i ≠ faceDegree e j) :
    faceDegreeComponent e (faceDegree e j) (U.col j) i = 0 := by
  rcases hi with hij | hd
  · simp [faceDegreeComponent, h.upper hij]
  · simp [faceDegreeComponent, hd]

/-- The degree of a reduced column's index is one more than the degree of its pivot. -/
theorem IsColumnReduction.faceDegree_eq_succ_of_columnPivot_eq_some (e : CompatibleOrder f)
    {R U : Matrix (Fin (faceCount K)) (Fin (faceCount K)) k}
    (h : IsColumnReduction (faceBoundaryMatrix k e) R U)
    {i j : Fin (faceCount K)} (hp : columnPivot (R.col j) = some i) :
    faceDegree e j = faceDegree e i + 1 := by
  have hp' : columnPivot ((reducedFaceBoundary k e).col j) = some i :=
    (h.columnPivot_eq (matrixReductionTrace_isColumnReduction (faceBoundaryMatrix k e)) j).symm.trans
      hp
  exact (faceReduction_normalForm k e).2.2.1 i j ((columnPivot_some_iff _ _).mp hp').1

omit [LinearOrder V] in
/-- Projecting a reduced column onto its pivot's degree preserves the pivot. -/
theorem faceDegreeComponent_reducedColumn_pivot (e : CompatibleOrder f)
    (R : Matrix (Fin (faceCount K)) (Fin (faceCount K)) k)
    {i j : Fin (faceCount K)} (hp : columnPivot (R.col j) = some i) :
    columnPivot (faceDegreeComponent e (faceDegree e i) (R.col j)) = some i := by
  obtain ⟨hne, hz⟩ := (columnPivot_some_iff _ _).mp hp
  refine (columnPivot_some_iff _ _).mpr ⟨?_, ?_⟩
  · rwa [faceDegreeComponent_apply_same]
  · intro l hl
    unfold faceDegreeComponent
    rw [hz l hl, ite_self]

/-- At a zero reduced column, the change component of the column's own degree is a cycle. -/
theorem faceBoundaryMatrix_mulVec_faceDegreeComponent_of_zero_reducedColumn
    (e : CompatibleOrder f)
    {R U : Matrix (Fin (faceCount K)) (Fin (faceCount K)) k}
    (h : IsColumnReduction (faceBoundaryMatrix k e) R U)
    {j : Fin (faceCount K)} (hz : R.col j = 0) :
    (faceBoundaryMatrix k e).mulVec
      (faceDegreeComponent e (faceDegree e j) (U.col j)) = 0 := by
  cases hd : faceDegree e j with
  | zero => exact faceBoundaryMatrix_mulVec_faceDegreeComponent_zero k e _
  | succ q =>
    rw [faceBoundaryMatrix_mulVec_faceDegreeComponent k e h q j, hz,
      faceDegreeComponent_zero]

omit [LinearOrder V] [DecidableEq k] in
private theorem restrictedReducedColumn_succ (e : CompatibleOrder f)
    (R U : Matrix (Fin (faceCount K)) (Fin (faceCount K)) k)
    (j : Fin (faceCount K)) (q : ℕ) (hd : faceDegree e j = q + 1) :
    (degreeRestrictedReduction e R U).1.col j = faceDegreeComponent e q (R.col j) := by
  funext i
  change (if faceDegree e j = faceDegree e i + 1 then R i j else 0) =
    (if faceDegree e i = q then R i j else 0)
  simp [hd, eq_comm]

private theorem degreeRestricted_pivot_eq (e : CompatibleOrder f)
    {R U : Matrix (Fin (faceCount K)) (Fin (faceCount K)) k}
    (h : IsColumnReduction (faceBoundaryMatrix k e) R U) (j : Fin (faceCount K)) :
    columnPivot ((degreeRestrictedReduction e R U).1.col j) = columnPivot (R.col j) := by
  cases hp : columnPivot (R.col j) with
  | none =>
    apply (columnPivot_none_iff _).mpr
    intro i
    have hi : R i j = 0 := (columnPivot_none_iff _).mp hp i
    change (if faceDegree e j = faceDegree e i + 1 then R i j else 0) = 0
    simp [hi]
  | some i =>
    rw [restrictedReducedColumn_succ k e R U j _ (h.faceDegree_eq_succ_of_columnPivot_eq_some k e hp)]
    exact faceDegreeComponent_reducedColumn_pivot k e R hp

/-- Restricting to adjacent-degree reduced entries and equal-degree change entries
gives a column reduction of the same boundary. -/
theorem IsColumnReduction.degreeRestricted (e : CompatibleOrder f)
    {R U : Matrix (Fin (faceCount K)) (Fin (faceCount K)) k}
    (h : IsColumnReduction (faceBoundaryMatrix k e) R U) :
    IsColumnReduction (faceBoundaryMatrix k e)
      (degreeRestrictedReduction e R U).1 (degreeRestrictedReduction e R U).2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i j
    suffices hc : (degreeRestrictedReduction e R U).1.col j =
        (faceBoundaryMatrix k e *
          (degreeRestrictedReduction e R U).2).col j from congrFun hc i
    rw [Matrix.col_mul_eq_mulVec_col]
    change (degreeRestrictedReduction e R U).1.col j =
      (faceBoundaryMatrix k e).mulVec (faceDegreeComponent e (faceDegree e j) (U.col j))
    cases hd : faceDegree e j with
    | zero =>
      rw [faceBoundaryMatrix_mulVec_faceDegreeComponent_zero]
      funext l
      change (if faceDegree e j = faceDegree e l + 1 then R l j else 0) = 0
      simp [hd]
    | succ q =>
      rw [restrictedReducedColumn_succ k e R U j q hd,
        faceBoundaryMatrix_mulVec_faceDegreeComponent k e h q j]
  · intro i j hij
    exact faceDegreeComponent_changeColumn_eq_zero k e h (Or.inl hij)
  · intro j
    exact faceDegreeComponent_changeColumn_diag k e h j
  · intro a b i ha hb
    rw [degreeRestricted_pivot_eq k e h] at ha hb
    exact h.distinct a b i ha hb

/-- Degree restriction preserves the pivot option of every column. -/
theorem IsColumnReduction.degreeRestricted_columnPivot (e : CompatibleOrder f)
    {R U : Matrix (Fin (faceCount K)) (Fin (faceCount K)) k}
    (h : IsColumnReduction (faceBoundaryMatrix k e) R U) (j : Fin (faceCount K)) :
    columnPivot ((degreeRestrictedReduction e R U).1.col j) = columnPivot (R.col j) :=
  degreeRestricted_pivot_eq k e h j

/-- Degree restriction preserves precisely the essential indices. -/
theorem IsColumnReduction.degreeRestricted_isEssential_iff (e : CompatibleOrder f)
    {R U : Matrix (Fin (faceCount K)) (Fin (faceCount K)) k}
    (h : IsColumnReduction (faceBoundaryMatrix k e) R U) (i : Fin (faceCount K)) :
    IsEssential (degreeRestrictedReduction e R U).1 i ↔ IsEssential R i := by
  simp only [IsEssential, IsPivot, IsColumnReduction.degreeRestricted_columnPivot k e h]

end TDA.Persistence.Reduction
