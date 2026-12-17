import TDA.Persistence.MatrixPresentation
import TDA.Persistence.FinitePresentationReindex
import TDA.Persistence.CoordinateRealBridge
import TDA.Persistence.RankSignedBarcodeOneDimensional

set_option autoImplicit false

/-!
# Ordinary barcodes of matrix presentations on the real line

The actual one-dimensional barcode is the existing finite-presentation barcode
of the module presented by the matrix.
-/

universe u

namespace TDA.Persistence

variable {k : Type u} [Field k] {g r : ℕ}

namespace MatrixPresentation

/-- The presented module remains finitely presented after identifying `ℝ` with `Fin 1 → ℝ`. -/
theorem finitelyPresented_fromReal (X : MatrixPresentation k ℝ g r) :
    GradedFree.FinitelyPresented.{u,0,0}
      (CoordinateRealBridge.fromReal X.toPresentation.presented) := by
  apply GradedFree.finitelyPresented_reindex_of_galoisConnection
    CoordinateRealBridge.evaluate CoordinateRealBridge.diagonal
  · intro t a
    change (∀ i : Fin 1, t ≤ a i) ↔ t ≤ a 0
    simp only [Fin.forall_fin_one]
  · exact X.finitelyPresented

/-- The actual ordinary barcode of the real module presented by the matrix. -/
noncomputable def ordinaryBarcode (X : MatrixPresentation k ℝ g r) : Diagram ℝ :=
  finitelyPresentedOneDimensionalBarcodeDiagram X.toPresentation.presented
    X.finitelyPresented_fromReal

/-- The matrix-presented module is realized by its ordinary barcode. -/
noncomputable def ordinaryBarcode_realizationIso (X : MatrixPresentation k ℝ g r) :
    X.toPresentation.presented ≅
      RealBarcode.realize (k := k) X.ordinaryBarcode :=
  finitelyPresentedOneDimensionalBarcodeRealizationIso X.toPresentation.presented
    X.finitelyPresented_fromReal

end MatrixPresentation

end TDA.Persistence
