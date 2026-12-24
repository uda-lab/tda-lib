import TDA.Persistence.Reduction.StoredEvents
import TDA.Persistence.Reduction.StoredReduction
import TDA.Persistence.Reduction.PresentationBarcode

set_option autoImplicit false

namespace TDA.Persistence.Reduction.PresentationBarcode

variable {g r : ℕ} {k : Type*}

variable [Field k] [DecidableEq k]
variable (A : Matrix (Fin r) (Fin g) k) (hg : Fin g → ℚ) (hr : Fin r → ℚ)

/-- The stored row reduction produces the same barcode lists as `barcodeOutput`. -/
theorem barcodeOutputStored_eq : barcodeOutputStored A hg hr = barcodeOutput A hg hr := by
  rw [barcodeOutputStored, withOrder_eq]
  have he : eventVector ((sortedKeys hg hr).map fun q => finSumFinEquiv.symm (ofLex q).2) =
      eventOrderStored hg hr := (withOrder_eq _ _).symm
  simp only [he, pivotPairsStored_eq, essentialIndicesStored_eq, blockRows_eq,
    eventOrderStored_get]
  apply Prod.ext
  · rw [barcodeOutput_fst, finiteBars_eq_pivotPairs]
    rfl
  · rw [barcodeOutput_snd, essentialBirths_eq_essentialIndices]
    rfl

end TDA.Persistence.Reduction.PresentationBarcode
