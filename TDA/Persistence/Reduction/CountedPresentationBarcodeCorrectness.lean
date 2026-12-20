import TDA.Persistence.Reduction.CountedPresentationBarcode
import TDA.Persistence.Reduction.CountedReductionCorrectness
import TDA.Persistence.Reduction.StoredPresentationBarcode
import TDA.Persistence.Reduction.StoredEvents

set_option autoImplicit false

namespace TDA.Persistence.Reduction.Counted.PresentationBarcode

open TDA.Persistence.Reduction

variable {g r : ℕ} {k : Type*} [Field k] [DecidableEq k]

private theorem vector_get_ofFn_local {n : ℕ} {α : Type*} (f : Fin n → α) (i : Fin n) :
    (Vector.ofFn f).get i = f i := by
  simp [Vector.get, Fin.cast]

private theorem vector_get_eq_getElem_local {n : ℕ} {α : Type*} (v : Vector α n)
    (i : Fin n) : v.get i = v[i.val] := rfl

omit [DecidableEq k] in
/-- Reading the counted column table gives the stored presentation block rows. -/
theorem countedBlockTable_read_eq (A : RectColumns g r k)
    (events : Vector (TDA.Persistence.Reduction.PresentationBarcode.Label g r) (g + r)) :
    TDA.Persistence.Reduction.Counted.readColumns (countedBlockTable A events).1 =
      TDA.Persistence.Reduction.readRows
        (TDA.Persistence.Reduction.PresentationBarcode.blockRows (readRectColumns A) events) := by
  ext p q
  simp only [countedBlockTable, TDA.Persistence.Reduction.Counted.readColumns,
    TDA.Persistence.Reduction.readRows, vector_get_ofFn_local,
    TDA.Persistence.Reduction.PresentationBarcode.blockRows, readRectColumns]
  cases hp : events.get p <;> cases hq : events.get q <;>
    simp [← vector_get_eq_getElem_local, vector_get_ofFn_local, hp, hq]

/-- The counted block reduction yields the stored pivot data for its one materialized table. -/
theorem countedBlockPivotData_eq_stored (A : RectColumns g r k)
    (events : Vector (TDA.Persistence.Reduction.PresentationBarcode.Label g r) (g + r)) :
    (TDA.Persistence.Reduction.Counted.countedPivotData (countedBlockTable A events).1).1 =
      TDA.Persistence.Reduction.pivotDataStored
        (TDA.Persistence.Reduction.PresentationBarcode.blockRows (readRectColumns A) events) := by
  have hc := TDA.Persistence.Reduction.Counted.countedPivotData_eq_reference
    (countedBlockTable A events).1
  rw [countedBlockTable_read_eq] at hc
  have hs :
      TDA.Persistence.Reduction.pivotDataStored
          (TDA.Persistence.Reduction.PresentationBarcode.blockRows (readRectColumns A) events) =
        (TDA.Persistence.Morse.ReducerDiagram.pivotPairs
            (TDA.Persistence.Reduction.readRows
              (TDA.Persistence.Reduction.PresentationBarcode.blockRows (readRectColumns A) events)),
          TDA.Persistence.Morse.ReducerDiagram.essentialIndices
            (TDA.Persistence.Reduction.readRows
              (TDA.Persistence.Reduction.PresentationBarcode.blockRows
                (readRectColumns A) events))) := by
    apply Prod.ext
    · exact TDA.Persistence.Reduction.pivotPairsStored_eq _
    · exact TDA.Persistence.Reduction.essentialIndicesStored_eq _
  exact hc.trans hs.symm

omit [Field k] [DecidableEq k] in
private theorem readRectColumns_storeRectColumns (A : Matrix (Fin r) (Fin g) k) :
    readRectColumns (storeRectColumns A) = A := by
  ext i j
  simp [readRectColumns, storeRectColumns, vector_get_ofFn_local]

/-- The counted presentation path agrees with the stored barcode construction. -/
theorem countedBarcodeOutput_eq_stored (A : Matrix (Fin r) (Fin g) k)
    (hg : Fin g → ℚ) (hr : Fin r → ℚ) :
    (countedBarcodeOutput (storeRectColumns A) hg hr).1 =
      TDA.Persistence.Reduction.PresentationBarcode.barcodeOutputStored A hg hr := by
  dsimp only [countedBarcodeOutput]
  rw [countedEventOrder_eq, countedBlockPivotData_eq_stored,
    readRectColumns_storeRectColumns]
  rw [TDA.Persistence.Reduction.PresentationBarcode.barcodeOutputStored,
    TDA.Persistence.Reduction.PresentationBarcode.withOrder_eq]
  rw [TDA.Persistence.Reduction.PresentationBarcode.eventOrderStored,
    TDA.Persistence.Reduction.PresentationBarcode.withOrder_eq]
  rfl

/-- The counted presentation barcode agrees with the reference on every input matrix. -/
theorem countedBarcodeOutput_eq (A : Matrix (Fin r) (Fin g) k)
    (hg : Fin g → ℚ) (hr : Fin r → ℚ) :
    (countedBarcodeOutput (storeRectColumns A) hg hr).1 =
      TDA.Persistence.Reduction.PresentationBarcode.barcodeOutput A hg hr := by
  rw [countedBarcodeOutput_eq_stored, ←
    TDA.Persistence.Reduction.PresentationBarcode.barcodeOutputStored_eq]

end TDA.Persistence.Reduction.Counted.PresentationBarcode
