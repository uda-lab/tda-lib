import Mathlib.Algebra.Field.Defs
import Mathlib.Data.List.MinMax
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Sort
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Order.Prod.Lex.Basic

set_option autoImplicit false

namespace TDA.Persistence.Reduction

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

/-- Apply a column addition to the stored rows, changing just the target entry per row. -/
def addColumn (d : Rows m k) (i j : Fin m) (a : k) : Rows m k :=
  Vector.ofFn fun r => Vector.ofFn fun c =>
    if c = j then d[r][c] + a * d[r][i] else d[r][c]

/-- Cancel column `j` against the earliest previous column with its pivot, when one exists. -/
def cancelStep (j : Fin m) (d : Rows m k) : Rows m k :=
  match columnPivotStored ((readRows d).col j) with
  | none => d
  | some p =>
    match ((List.finRange m).filter fun i =>
      decide (i < j ∧ columnPivotStored ((readRows d).col i) = some p)).argmin id with
    | none => d
    | some i => addColumn d i j (-(d[p][j] / d[p][i]))

/-- Repeatedly apply `cancelStep` to column `j` according to its initial pivot height. -/
def reduceColumn (d : Rows m k) (j : Fin m) : Rows m k :=
  (cancelStep j)^[(columnPivotStored ((readRows d).col j)).elim 0 (·.val + 1)] d

/-- Reduce the stored matrix by chronological cancellation on its rows. -/
def reduceRows (d : Rows m k) : Rows m k :=
  (List.finRange m).foldl reduceColumn d

/-- Pivot pairs and essential positions from one table of final column pivots. -/
def pivotDataStored (d : Rows m k) : List (Fin m × Fin m) × List (Fin m) :=
  let r := reduceRows d
  let pivots := Vector.ofFn fun j => columnPivotStored ((readRows r).col j)
  let pairs := (List.finRange m).filterMap fun j => pivots[j].map fun i => (i, j)
  (pairs, (List.finRange m).filter fun i =>
    pivots[i].isNone && !pairs.any (fun q => q.1 == i))

namespace PresentationBarcode

/-- A generator or relation occurrence label. -/
abbrev Label (g r : ℕ) := Fin g ⊕ Fin r

variable {g r : ℕ} {k : Type*}

/-- A lexicographically ordered pair of rational event height and occurrence index. -/
abbrev StoredKey (g r : ℕ) := ℚ ×ₗ Fin (g + r)

/-- Sort all generator and relation occurrences by height and then event index. -/
def sortedKeys (hg : Fin g → ℚ) (hr : Fin r → ℚ) : List (StoredKey g r) :=
  ((List.finRange (g + r)).map fun p =>
    toLex (Sum.elim hg hr (finSumFinEquiv.symm p), p)).insertionSort (· ≤ ·)

/-- Materialize `g + r` event labels, using the standard label at missing positions. -/
def eventVector (l : List (Label g r)) : Vector (Label g r) (g + r) :=
  Vector.ofFn fun p => l[p.val]?.getD (finSumFinEquiv.symm p)

/-- Pass the event labels decoded from a stored key list to a continuation. -/
def withOrder {α : Type*} : List (StoredKey g r) → (List (Label g r) → α) → α
  | [], f => f []
  | x :: xs, f =>
    match ofLex x with
    | (_, p) => withOrder xs fun es => f (finSumFinEquiv.symm p :: es)

/-- Events in insertion-sorted height and occurrence order, indexed by reducer position. -/
def eventOrderStored (hg : Fin g → ℚ) (hr : Fin r → ℚ) : Vector (Label g r) (g + r) :=
  withOrder (sortedKeys hg hr) eventVector

variable [Field k]

/-- Materialize the generator-row and relation-column block in the supplied event order. -/
def blockRows (A : Matrix (Fin r) (Fin g) k) (events : Vector (Label g r) (g + r)) :
    Rows (g + r) k :=
  Vector.ofFn fun p => Vector.ofFn fun q =>
    match events[p], events[q] with
    | .inl j, .inr i => A i j
    | _, _ => 0

variable (A : Matrix (Fin r) (Fin g) k) (hg : Fin g → ℚ) (hr : Fin r → ℚ)

variable [DecidableEq k]

/-- Finite bars and essential generator births from one event vector and one stored reduction. -/
def barcodeOutputStored : List (ℚ × ℚ) × List ℚ :=
  withOrder (sortedKeys hg hr) fun labels =>
  let es := eventVector labels
  let data := pivotDataStored (blockRows A es)
  (data.1.filterMap (fun q =>
    match es[q.1], es[q.2] with
    | .inl j, .inr i => if hg j < hr i then some (hg j, hr i) else none
    | _, _ => none),
   data.2.filterMap (fun p =>
    match es[p] with
    | .inl j => some (hg j)
    | .inr _ => none))


end PresentationBarcode

end TDA.Persistence.Reduction
