import TDA.Persistence.Reduction.StoredRows
import TDA.Persistence.Reduction.PresentationBarcodeEvents

set_option autoImplicit false

namespace TDA.Persistence.Reduction.PresentationBarcode

variable {g r : ℕ} {k : Type*}

/-- `withOrder` applies `f` to the events decoded from each key in `xs`. -/
theorem withOrder_eq {α : Type*} (xs : List (StoredKey g r)) (f : List (Event g r) → α) :
    withOrder xs f = f (xs.map fun q => finSumFinEquiv.symm (ofLex q).2) := by
  induction xs generalizing f with
  | nil => rfl
  | cons x xs ih =>
    rw [withOrder, List.map_cons]
    cases ofLex x
    exact ih _

/-- At each position, the stored event vector agrees with `eventPositionEquiv`. -/
theorem eventOrderStored_get (hg : Fin g → ℚ) (hr : Fin r → ℚ) (p : Fin (g + r)) :
    (eventOrderStored hg hr)[p] = (eventPositionEquiv hg hr).symm p := by
  have h : p.val < (sortedKeys hg hr).length := by
    simp [sortedKeys, List.length_insertionSort]
  simp only [eventOrderStored, withOrder_eq, eventVector, Fin.getElem_fin, Vector.getElem_ofFn,
    List.getElem?_map, List.getElem?_eq_getElem h, Option.map_some, Option.getD_some]
  rfl

variable [Field k]

variable (A : Matrix (Fin r) (Fin g) k) (hg : Fin g → ℚ) (hr : Fin r → ℚ)

/-- Reading stored block rows gives the block differential in the same event order. -/
theorem blockRows_eq :
    readRows (blockRows A (eventOrderStored hg hr)) = blockDifferential A hg hr := by
  ext p q
  simp only [readRows, blockRows, Fin.getElem_fin, Vector.getElem_ofFn]
  have hp := eventOrderStored_get hg hr p
  have hq := eventOrderStored_get hg hr q
  simp only [Fin.getElem_fin] at hp hq
  simp only [hp, hq]
  rfl

end TDA.Persistence.Reduction.PresentationBarcode
