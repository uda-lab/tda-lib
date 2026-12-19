import TDA.Persistence.Reduction.CountedReduction
import TDA.Persistence.Reduction.StoredRows
import TDA.Persistence.Reduction.StoredEvents
import Mathlib.Tactic

set_option autoImplicit false

/-!
# Counted presentation event order and barcode input

The event counter charges each ordered comparison, list loop/read/write, and vector table
access. Vector accesses are one operation by the stated model assumption. Building the initial
key list, converting its sorted keys to labels, and materializing the event vector are included.
The block-table counter charges each cell for event reads, constructor tests, a write and its
loop iteration, with room for the two input-matrix reads when the cell is nonzero.
-/

namespace TDA.Persistence.Reduction.Counted.PresentationBarcode

open TDA.Persistence.Reduction.PresentationBarcode

variable {g r : ℕ} {k : Type*} [Field k] [DecidableEq k]

/-- A rectangular presentation matrix stored by its generator columns. -/
abbrev RectColumns (g r : ℕ) (k : Type*) := Vector (Vector k r) g

/-- Read a rectangular presentation matrix stored by columns. -/
def readRectColumns (A : RectColumns g r k) : Matrix (Fin r) (Fin g) k :=
  fun i j => (A.get j).get i

/-- Store the columns of a rectangular presentation matrix. -/
def storeRectColumns (A : Matrix (Fin r) (Fin g) k) : RectColumns g r k :=
  Vector.ofFn fun j => Vector.ofFn fun i => A i j

private def countedOrderedInsert (a : StoredKey g r) :
    List (StoredKey g r) → List (StoredKey g r) × ℕ
  | [] => ([a], 1)
  | b :: bs =>
      if a ≤ b then (a :: b :: bs, 5)
      else
        let tail := countedOrderedInsert a bs
        (b :: tail.1, tail.2 + 4)

private def countedInsertionSort :
    List (StoredKey g r) → List (StoredKey g r) × ℕ
  | [] => ([], 0)
  | a :: as =>
      let tail := countedInsertionSort as
      let inserted := countedOrderedInsert a tail.1
      (inserted.1, tail.2 + inserted.2 + 2)

private theorem countedOrderedInsert_fst (a : StoredKey g r) (xs : List (StoredKey g r)) :
    (countedOrderedInsert a xs).1 = List.orderedInsert (· ≤ ·) a xs := by
  induction xs with
  | nil => rfl
  | cons b bs ih =>
      simp only [countedOrderedInsert, List.orderedInsert_cons]
      split_ifs with h
      · rfl
      · simp [ih]

private theorem countedInsertionSort_fst (xs : List (StoredKey g r)) :
    (countedInsertionSort xs).1 = List.insertionSort (· ≤ ·) xs := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
      simp only [countedInsertionSort, List.insertionSort_cons]
      rw [countedOrderedInsert_fst, ih]

private theorem countedOrderedInsert_length (a : StoredKey g r) :
    ∀ xs : List (StoredKey g r), (countedOrderedInsert a xs).1.length = xs.length + 1 := by
  intro xs
  induction xs with
  | nil => rfl
  | cons b bs ih =>
      simp only [countedOrderedInsert, List.length_cons]
      split_ifs <;> simp [ih]

private theorem countedOrderedInsert_count_le (a : StoredKey g r) :
    ∀ xs : List (StoredKey g r),
      (countedOrderedInsert a xs).2 ≤ 5 * (xs.length + 1) := by
  intro xs
  induction xs with
  | nil => norm_num [countedOrderedInsert]
  | cons b bs ih =>
      simp only [countedOrderedInsert, List.length_cons]
      split_ifs <;> nlinarith [ih]

private theorem countedInsertionSort_length (xs : List (StoredKey g r)) :
    (countedInsertionSort xs).1.length = xs.length := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
      simp only [countedInsertionSort, List.length_cons]
      rw [countedOrderedInsert_length, ih]

private theorem countedInsertionSort_count_le (xs : List (StoredKey g r)) :
    (countedInsertionSort xs).2 ≤ 8 * (xs.length + 1) ^ 2 := by
  induction xs with
  | nil => norm_num [countedInsertionSort]
  | cons a as ih =>
      simp only [countedInsertionSort, List.length_cons]
      have hinsert := countedOrderedInsert_count_le a (countedInsertionSort as).1
      rw [countedInsertionSort_length] at hinsert
      nlinarith [ih, hinsert]

/-- Insertion-sort the presentation events and return their reducer-position vector and count. -/
def countedEventOrder (hg : Fin g → ℚ) (hr : Fin r → ℚ) :
    Vector (TDA.Persistence.Reduction.PresentationBarcode.Label g r) (g + r) × ℕ :=
  let n := g + r
  let keys := (List.finRange n).map fun p =>
    toLex (Sum.elim hg hr (finSumFinEquiv.symm p), p)
  let sorted := countedInsertionSort keys
  let labels := withOrder sorted.1 id
  (eventVector labels, sorted.2 + n * n + 12 * n)

/-- The counted insertion sort preserves the reference event order. -/
theorem countedEventOrder_eq (hg : Fin g → ℚ) (hr : Fin r → ℚ) :
    (countedEventOrder hg hr).1 = eventOrderStored hg hr := by
  unfold countedEventOrder eventOrderStored
  dsimp only
  rw [countedInsertionSort_fst]
  rw [withOrder_eq]
  rw [withOrder_eq]
  simp only [id_eq, sortedKeys]

/-- The event sort and its vector conversion use at most a quadratic counter. -/
theorem countedEventOrder_count_le (hg : Fin g → ℚ) (hr : Fin r → ℚ) :
    (countedEventOrder hg hr).2 ≤ 32 * (g + r + 1) ^ 2 := by
  let n := g + r
  let keys := (List.finRange n).map fun p =>
    toLex (Sum.elim hg hr (finSumFinEquiv.symm p), p)
  have hlen : keys.length = n := by simp [keys]
  have hsort := countedInsertionSort_count_le keys
  rw [hlen] at hsort
  change (countedInsertionSort keys).2 + n * n + 12 * n ≤ 32 * (n + 1) ^ 2
  nlinarith [hsort]

/-- Build the presentation block matrix once, stored by its ordered-event columns. -/
def countedBlockTable (A : RectColumns g r k)
    (events : Vector (TDA.Persistence.Reduction.PresentationBarcode.Label g r) (g + r)) :
    TDA.Persistence.Reduction.Counted.Columns (g + r) k × ℕ :=
  let n := g + r
  let table := Vector.ofFn fun q => Vector.ofFn fun p =>
    match events.get p, events.get q with
    | .inl _, .inl _ => 0
    | .inl j, .inr i => (A.get j).get i
    | .inr _, .inl _ => 0
    | .inr _, .inr _ => 0
  (table, 8 * n * n + 2 * n)

omit [DecidableEq k] in
/-- The one-pass block-table fill has a quadratic counter. -/
theorem countedBlockTable_count_le (A : RectColumns g r k)
    (events : Vector (TDA.Persistence.Reduction.PresentationBarcode.Label g r) (g + r)) :
    (countedBlockTable A events).2 ≤ 32 * (g + r + 1) ^ 2 := by
  unfold countedBlockTable
  dsimp only
  nlinarith

/-- Evaluate the stored reducer and format its pivot data as finite and essential bars. -/
def countedBarcodeOutput (A : RectColumns g r k) (hg : Fin g → ℚ) (hr : Fin r → ℚ) :
    (List (ℚ × ℚ) × List ℚ) × ℕ :=
  let eventResult := countedEventOrder hg hr
  let events := eventResult.1
  let blockResult := countedBlockTable A events
  let dataResult := TDA.Persistence.Reduction.Counted.countedPivotData blockResult.1
  let pairs := dataResult.1.1
  let essential := dataResult.1.2
  let finiteBars := pairs.filterMap fun q =>
    match events.get q.1, events.get q.2 with
    | .inl j, .inr i => if hg j < hr i then some (hg j, hr i) else none
    | _, _ => none
  let essentialBirths := essential.filterMap fun p =>
    match events.get p with
    | .inl j => some (hg j)
    | .inr _ => none
  ((finiteBars, essentialBirths), eventResult.2 + blockResult.2 + dataResult.2 +
    16 * (g + r))

end TDA.Persistence.Reduction.Counted.PresentationBarcode
