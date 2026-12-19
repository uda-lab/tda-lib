import TDA.Persistence.Reduction.Pivot
import TDA.Persistence.Reduction.StoredRows
import Mathlib.Data.List.FinRange

set_option autoImplicit false

/-!
# Counted column-local matrix reduction

The evaluator stores a square matrix by columns and records the unique earlier column owning
each pivot row. Each counted loop iteration, field operation, and stored-table read or write
adds one to the returned counter. Each `Array` or `Vector` access is one operation by explicit
assumption of this cost model. This model counts abstract field and index operations; it makes
no claim about Lean execution time or memory use.
-/

namespace TDA.Persistence.Reduction.Counted

variable {m : ℕ} {k : Type*} [Field k] [DecidableEq k]

/-- A square matrix stored as its columns. -/
abbrev Columns (m : ℕ) (k : Type*) := Vector (Vector k m) m

/-- Read a square matrix stored by columns. -/
def readColumns (d : Columns m k) : Matrix (Fin m) (Fin m) k :=
  fun i j => (d.get j).get i

/-- Store the columns of a square matrix. -/
def storeColumns (M : Matrix (Fin m) (Fin m) k) : Columns m k :=
  Vector.ofFn fun j => Vector.ofFn fun i => M i j

/-- Consider one row and return its greatest-nonzero candidate and comparison counter. -/
def scanColumnPivotStep (c : Vector k m) (i : Fin m) (p : Option (Fin m)) :
    Option (Fin m) × ℕ :=
  if c.get i ≠ 0 then
    (List.argAux (fun (a b : Fin m) => b < a) p i, p.elim 0 (fun _ => 1))
  else (p, 0)

/-- Scan a row list from low to high index, retaining the greatest nonzero row and count. -/
def scanColumnPivotAux (c : Vector k m) : List (Fin m) → Option (Fin m) →
    Option (Fin m) × ℕ
  | [], p => (p, 0)
  | i :: is, p =>
      let (p', compareCount) := scanColumnPivotStep c i p
      let (q, n) := scanColumnPivotAux c is p'
      (q, n + 3 + compareCount)

/-- Return the greatest nonzero row and the scan's loop/read/equality count. -/
def scanColumnPivot (c : Vector k m) : Option (Fin m) × ℕ :=
  let (pivot, count) := scanColumnPivotAux c (List.finRange m) none
  (pivot, count + m)

/-- Add a scalar multiple of `source` into `target`, returning the updated column and count. -/
def addScaledColumn (target source : Vector k m) (a : k) : Vector k m × ℕ :=
  (Vector.ofFn fun i => target.get i + a * source.get i, 6 * m)

/-- Stored pivot-row owners for the current reduced-column prefix. -/
abbrev PivotOwners (m : ℕ) := Vector (Option (Fin m)) m

/-- Run the fuel-bounded pivot-owner loop on one column and return its counter. -/
def reduceOwnedColumn (j : Fin m) :
    ℕ → Columns m k → PivotOwners m → Vector k m → Option (Fin m) →
      Columns m k × PivotOwners m × ℕ
  | 0, d, owner, _, _ => (d, owner, 0)
  | fuel + 1, d, owner, col, pivot =>
      match pivot with
      | none => (d, owner, 1)
      | some p =>
          match owner.get p with
          | none => (d, owner.set p (some j), 3)
          | some i =>
              let source := d.get i
              let factor := -((col.get p) / (source.get p))
              let scaled := addScaledColumn col source factor
              let nextCol := scaled.1
              let updateCount := scaled.2
              let nextData := d.set j nextCol
              let nextScan := scanColumnPivot nextCol
              let nextPivot := nextScan.1
              let scanCount := nextScan.2
              let rest := reduceOwnedColumn j fuel nextData owner nextCol nextPivot
              (rest.1, rest.2.1, rest.2.2 + scanCount + updateCount + 8)

/-- Reduce the first `t` columns in index order, threading owners and the counter. -/
def reduceColumnsPrefix (d : Columns m k) (owner : PivotOwners m) :
    (t : ℕ) → t ≤ m → Columns m k × PivotOwners m × ℕ
  | 0, _ => (d, owner, 0)
  | t + 1, ht =>
      let beforeState := reduceColumnsPrefix d owner t (by omega)
      let before := beforeState.1
      let beforeOwner := beforeState.2.1
      let beforeCount := beforeState.2.2
      let j : Fin m := ⟨t, by omega⟩
      let col := before.get j
      let pivotScan := scanColumnPivot col
      let pivot := pivotScan.1
      let scanCount := pivotScan.2
      let inner := reduceOwnedColumn j (pivotHeight pivot) before beforeOwner col pivot
      (inner.1, inner.2.1, beforeCount + inner.2.2 + scanCount + 2)

/-- Reduce columns in order using the unique owner of each already reduced pivot. -/
def countedReduceColumns (d : Columns m k) : Columns m k × ℕ :=
  let initialOwner : PivotOwners m := Vector.replicate m none
  let state := reduceColumnsPrefix d initialOwner m (le_refl m)
  (state.1, state.2.2 + 2 * m)

/-- The uncounted entry point is the result projection of the counted evaluator. -/
def reduceColumns (d : Columns m k) : Columns m k :=
  (countedReduceColumns d).1

/-- Convert stored column pivots to pivot pairs and essential indices. -/
def pivotDataFromPivots (pivots : Vector (Option (Fin m)) m) :
    List (Fin m × Fin m) × List (Fin m) :=
  let pairs := (List.finRange m).filterMap fun j => pivots[j].map fun i => (i, j)
  (pairs, (List.finRange m).filter fun i =>
    pivots[i].isNone && !(pairs.any fun q => q.1 == i))

/-- Pivot pairs and essential positions after counted column reduction. -/
def countedPivotData (d : Columns m k) :
    (List (Fin m × Fin m) × List (Fin m)) × ℕ := by
  let reduction := countedReduceColumns d
  let reduced := reduction.1
  let pivots := Vector.ofFn fun j => (scanColumnPivot reduced[j]).1
  let scanCount := (List.finRange m).foldl
    (fun n j => n + (scanColumnPivot reduced[j]).2) 0
  exact (pivotDataFromPivots pivots,
    reduction.2 + 2 * scanCount + 6 * m * m + 20 * m)

/-- The uncounted reducer equals the result projection of the counted reducer. -/
theorem reduceColumns_eq_counted_projection (d : Columns m k) :
    reduceColumns d = (countedReduceColumns d).1 := rfl

end TDA.Persistence.Reduction.Counted
