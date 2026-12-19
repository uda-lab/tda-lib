import TDA.Persistence.Reduction.StoredReduction
import TDA.Persistence.Reduction.PresentationBarcode

set_option autoImplicit false

namespace TDA.Persistence.Reduction.PresentationBarcode

variable {g r : ℕ} {k : Type*}

private abbrev Key (g r : ℕ) := ℚ ×ₗ Fin (g + r)

private def sortedKeys (hg : Fin g → ℚ) (hr : Fin r → ℚ) : List (Key g r) :=
  ((List.finRange (g + r)).map fun p =>
    toLex (eventHeight hg hr (finSumFinEquiv.symm p), p)).insertionSort (· ≤ ·)

private def eventVector (l : List (Event g r)) : Vector (Event g r) (g + r) :=
  Vector.ofFn fun p => l[p.val]?.getD (finSumFinEquiv.symm p)

private def withOrder {α : Type*} : List (Key g r) → (List (Event g r) → α) → α
  | [], f => f []
  | x :: xs, f =>
    match ofLex x with
    | (_, p) => withOrder xs fun es => f (finSumFinEquiv.symm p :: es)

private theorem withOrder_eq {α : Type*} (xs : List (Key g r)) (f : List (Event g r) → α) :
    withOrder xs f = f (xs.map fun q => finSumFinEquiv.symm (ofLex q).2) := by
  induction xs generalizing f with
  | nil => rfl
  | cons x xs ih =>
    rw [withOrder, List.map_cons]
    cases ofLex x
    exact ih _

/-- Events in insertion-sorted height and occurrence order, indexed by reducer position. -/
def eventOrderStored (hg : Fin g → ℚ) (hr : Fin r → ℚ) : Vector (Event g r) (g + r) :=
  withOrder (sortedKeys hg hr) eventVector

theorem eventOrderStored_get (hg : Fin g → ℚ) (hr : Fin r → ℚ) (p : Fin (g + r)) :
    (eventOrderStored hg hr)[p] = (eventPositionEquiv hg hr).symm p := by
  have h : p.val < (sortedKeys hg hr).length := by
    simp [sortedKeys, List.length_insertionSort]
  simp only [eventOrderStored, withOrder_eq, eventVector, Fin.getElem_fin, Vector.getElem_ofFn,
    List.getElem?_map, List.getElem?_eq_getElem h, Option.map_some, Option.getD_some]
  rfl

variable [Field k]

/-- Materialize the generator-row and relation-column block in the supplied event order. -/
def blockRows (A : Matrix (Fin r) (Fin g) k) (events : Vector (Event g r) (g + r)) :
    Rows (g + r) k :=
  Vector.ofFn fun p => Vector.ofFn fun q =>
    match events[p], events[q] with
    | .inl j, .inr i => A i j
    | _, _ => 0

variable (A : Matrix (Fin r) (Fin g) k) (hg : Fin g → ℚ) (hr : Fin r → ℚ)

theorem blockRows_eq :
    readRows (blockRows A (eventOrderStored hg hr)) = blockDifferential A hg hr := by
  ext p q
  simp only [readRows, blockRows, Fin.getElem_fin, Vector.getElem_ofFn]
  have hp := eventOrderStored_get hg hr p
  have hq := eventOrderStored_get hg hr q
  simp only [Fin.getElem_fin] at hp hq
  simp only [hp, hq]
  rfl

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

theorem barcodeOutputStored_eq : barcodeOutputStored A hg hr = barcodeOutput A hg hr := by
  rw [barcodeOutputStored, withOrder_eq]
  have he : eventVector ((sortedKeys hg hr).map fun q => finSumFinEquiv.symm (ofLex q).2) =
      eventOrderStored hg hr := (withOrder_eq _ _).symm
  simp only [he]
  apply Prod.ext
  · simp only [pivotPairsStored_eq, blockRows_eq, eventOrderStored_get,
      barcodeOutput_fst, finiteBars_eq_pivotPairs]
    rfl
  · simp only [essentialIndicesStored_eq, blockRows_eq,
      eventOrderStored_get, barcodeOutput_snd, essentialBirths_eq_essentialIndices]
    rfl

end TDA.Persistence.Reduction.PresentationBarcode
