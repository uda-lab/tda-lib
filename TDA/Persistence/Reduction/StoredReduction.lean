import TDA.Persistence.Reduction.StoredRows
import TDA.Persistence.Morse.ReducerDiagram

set_option autoImplicit false

namespace TDA.Persistence.Reduction

open Morse.ReducerDiagram

variable {m : ℕ} {k : Type*}

variable [Field k] [DecidableEq k]

/-- The stored column pivot is the same last nonzero index as `columnPivot`. -/
theorem columnPivotStored_eq (c : Fin m → k) : columnPivotStored c = columnPivot c := by
  let support := (List.finRange m).filter fun i => decide (c i ≠ 0)
  have hm : ∀ i, i ∈ support ↔ c i ≠ 0 := by simp [support]
  change support.argmax id = _
  symm
  cases h : support.argmax id with
  | none =>
    apply (columnPivot_none_iff _).mpr
    intro i
    by_contra hi
    exact List.ne_nil_of_mem ((hm i).mpr hi) (List.argmax_eq_none.mp h)
  | some p =>
    refine (columnPivot_some_iff _ _).mpr ⟨(hm _).mp (List.argmax_mem h), ?_⟩
    intro i hi
    by_contra hne
    exact (not_le_of_gt hi) (List.le_of_mem_argmax ((hm i).mpr hne) h)

omit [DecidableEq k] in
private theorem read_addColumn (d : Rows m k) (i j : Fin m) (a : k) :
    readRows (addColumn d i j a) = readRows d * Matrix.transvection i j a := by
  ext r c
  by_cases h : c = j
  · subst c
    simp [readRows, addColumn, Fin.getElem_fin]
  · simp [readRows, addColumn, Fin.getElem_fin, h]

private theorem read_reduceColumn (d : Rows m k) (j : Fin m) :
    readRows (reduceColumn d j) = replay (readRows d) (columnReductionTrace (readRows d) j) := by
  rw [replay_columnReductionTrace_eq_iterate, reduceColumn, columnPivotStored_eq]
  have hh (x : Option (Fin m)) : x.elim 0 (·.val + 1) = pivotHeight x := by cases x <;> rfl
  rw [hh]
  refine Function.Semiconj.iterate_right ?_ _ d
  intro t
  simp only [cancelStep, columnPivotStored_eq]
  cases columnPivot ((readRows t).col j) with
  | none => rfl
  | some p =>
    simp only
    cases ((List.finRange m).filter fun i =>
        decide (i < j ∧ columnPivot ((readRows t).col i) = some p)).argmin id with
    | none => rfl
    | some i => exact read_addColumn t i j _

/-- Reading the stored row reduction gives the matrix reducer's result. -/
theorem reduceRows_eq (d : Rows m k) : readRows (reduceRows d) = reduced (readRows d) := by
  rw [reduceRows, reduced, replay_matrixReductionTrace_eq_foldl]
  generalize List.finRange m = js
  induction js generalizing d with
  | nil => rfl
  | cons j js ih => rw [List.foldl_cons, List.foldl_cons, ih, read_reduceColumn]

/-- Stored pivot pairs agree with pivot pairs of the represented matrix. -/
theorem pivotPairsStored_eq (d : Rows m k) : (pivotDataStored d).1 = pivotPairs (readRows d) := by
  simp [pivotDataStored, reduceRows_eq, columnPivotStored_eq, pivotPairs, Fin.getElem_fin]

/-- Stored essential positions agree with essential indices of the represented matrix. -/
theorem essentialIndicesStored_eq (d : Rows m k) :
    (pivotDataStored d).2 = essentialIndices (readRows d) := by
  simp [pivotDataStored, reduceRows_eq, columnPivotStored_eq, essentialIndices, pivotPairs,
    Fin.getElem_fin]

end TDA.Persistence.Reduction
