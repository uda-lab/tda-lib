import TDA.Persistence.Reduction.StoredReduction
import TDA.Persistence.Reduction.PresentationBarcode

set_option autoImplicit false

namespace TDA.Persistence.Reduction.PresentationBarcode

variable {g r : ℕ} {k : Type*}

/-- Events in insertion-sorted height and occurrence order, indexed by reducer position. -/
def eventOrderStored (hg : Fin g → ℚ) (hr : Fin r → ℚ) : Vector (Event g r) (g + r) :=
  let keys : List (ℚ ×ₗ Fin (g + r)) := (List.finRange (g + r)).map fun p =>
    toLex (eventHeight hg hr (finSumFinEquiv.symm p), p)
  let sorted := keys.insertionSort (· ≤ ·)
  ⟨(sorted.map fun q => finSumFinEquiv.symm (ofLex q).2).toArray,
    by simp [sorted, keys, List.length_insertionSort]⟩

theorem eventOrderStored_get (hg : Fin g → ℚ) (hr : Fin r → ℚ) (p : Fin (g + r)) :
    (eventOrderStored hg hr)[p] = (eventPositionEquiv hg hr).symm p := by
  simp only [eventOrderStored, Fin.getElem_fin, Vector.getElem_mk, List.getElem_toArray,
    List.getElem_map]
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
  let es := eventOrderStored hg hr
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
  apply Prod.ext
  · simp only [barcodeOutputStored, pivotPairsStored_eq, blockRows_eq, eventOrderStored_get,
      barcodeOutput_fst, finiteBars_eq_pivotPairs]
    rfl
  · simp only [barcodeOutputStored, essentialIndicesStored_eq, blockRows_eq,
      eventOrderStored_get, barcodeOutput_snd, essentialBirths_eq_essentialIndices]
    rfl

end TDA.Persistence.Reduction.PresentationBarcode
