import TDA.Persistence.Morse.ReducerDiagram

set_option autoImplicit false

namespace TDA.Persistence.Reduction

open Morse.ReducerDiagram

variable {m : ℕ} {k : Type*}

/-- A square matrix stored as a vector of its rows. -/
abbrev Rows (m : ℕ) (k : Type*) := Vector (Vector k m) m

/-- Read the matrix represented by stored rows. -/
def readRows (d : Rows m k) : Matrix (Fin m) (Fin m) k :=
  fun i j => d[i][j]

variable [Field k] [DecidableEq k]

/-- The last nonzero row of a finite column, or none for the zero column. -/
def columnPivotStored (c : Fin m → k) : Option (Fin m) :=
  ((List.finRange m).filter fun i => decide (c i ≠ 0)).argmax id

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

/-- Apply a column addition to the stored rows, changing just the target entry per row. -/
private def addColumn (d : Rows m k) (i j : Fin m) (a : k) : Rows m k :=
  Vector.ofFn fun r => Vector.ofFn fun c =>
    if c = j then d[r][c] + a * d[r][i] else d[r][c]

omit [DecidableEq k] in
private theorem read_addColumn (d : Rows m k) (i j : Fin m) (a : k) :
    readRows (addColumn d i j a) = readRows d * Matrix.transvection i j a := by
  ext r c
  by_cases h : c = j
  · subst c
    simp [readRows, addColumn, Fin.getElem_fin]
  · simp [readRows, addColumn, Fin.getElem_fin, h]

private def cancelStep (j : Fin m) (d : Rows m k) : Rows m k :=
  match columnPivotStored ((readRows d).col j) with
  | none => d
  | some p =>
    match ((List.finRange m).filter fun i =>
      decide (i < j ∧ columnPivotStored ((readRows d).col i) = some p)).argmin id with
    | none => d
    | some i => addColumn d i j (-(d[p][j] / d[p][i]))

private def reduceColumn (d : Rows m k) (j : Fin m) : Rows m k :=
  (cancelStep j)^[pivotHeight (columnPivotStored ((readRows d).col j))] d

private theorem read_reduceColumn (d : Rows m k) (j : Fin m) :
    readRows (reduceColumn d j) = replay (readRows d) (columnReductionTrace (readRows d) j) := by
  rw [replay_columnReductionTrace_eq_iterate, reduceColumn, columnPivotStored_eq]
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

/-- Reduce the stored matrix by chronological cancellation on its rows. -/
def reduceRows (d : Rows m k) : Rows m k :=
  (List.finRange m).foldl reduceColumn d

theorem reduceRows_eq (d : Rows m k) : readRows (reduceRows d) = reduced (readRows d) := by
  rw [reduceRows, reduced, replay_matrixReductionTrace_eq_foldl]
  generalize List.finRange m = js
  induction js generalizing d with
  | nil => rfl
  | cons j js ih => rw [List.foldl_cons, List.foldl_cons, ih, read_reduceColumn]

/-- Pivot pairs and essential positions from one table of final column pivots. -/
def pivotDataStored (d : Rows m k) : List (Fin m × Fin m) × List (Fin m) :=
  let r := reduceRows d
  let pivots := Vector.ofFn fun j => columnPivotStored ((readRows r).col j)
  let pairs := (List.finRange m).filterMap fun j => pivots[j].map fun i => (i, j)
  (pairs, (List.finRange m).filter fun i =>
    pivots[i].isNone && !pairs.any (fun q => q.1 == i))

theorem pivotPairsStored_eq (d : Rows m k) : (pivotDataStored d).1 = pivotPairs (readRows d) := by
  simp [pivotDataStored, reduceRows_eq, columnPivotStored_eq, pivotPairs, Fin.getElem_fin]

theorem essentialIndicesStored_eq (d : Rows m k) :
    (pivotDataStored d).2 = essentialIndices (readRows d) := by
  simp [pivotDataStored, reduceRows_eq, columnPivotStored_eq, essentialIndices, pivotPairs,
    Fin.getElem_fin]

end TDA.Persistence.Reduction
