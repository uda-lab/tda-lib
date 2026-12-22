import TDA.Persistence.MatrixPresentationEssentialCountDiagram
import TDA.Persistence.MatrixPresentationReindex
import TDA.Persistence.AffineSliceMatching

set_option autoImplicit false

universe u

namespace TDA.Persistence

open scoped NNReal ENNReal

variable {k : Type u} [Field k] {g r g' r' : ℕ}

namespace PositiveAffineLine

/-- Every positive affine slice of a matrix presentation has essential
multiplicity equal to the dimension of the full coefficient cokernel. -/
theorem ordinarySliceBarcode_essential_count
    (L : PositiveAffineLine 2)
    (X : MatrixPresentation k (Fin 2 → ℝ) g r) :
    (essentialPart
      (L.ordinarySliceBarcode X.toPresentation.presented X.finitelyPresented).points).card =
      Module.finrank k X.coefficientCokernel := by
  let X' := X.regrade L.entranceOrderHom L.entranceOrderHom.monotone
  rw [L.ordinarySliceBarcode_eq_matrixRegradeBarcode X]
  change (essentialPart X'.ordinaryBarcode.points).card =
    Module.finrank k X.coefficientCokernel
  calc
    _ = Module.finrank k X'.coefficientCokernel := X'.ordinaryBarcode_essential_count
    _ = Module.finrank k X.coefficientCokernel := rfl

/-- Different full coefficient-cokernel dimensions force infinite weighted
bottleneck distance on every positive affine slice. -/
theorem weightedSliceBottleneck_eq_top_of_coefficientCokernel_finrank_ne
    (L : PositiveAffineLine 2)
    (X : MatrixPresentation k (Fin 2 → ℝ) g r)
    (Y : MatrixPresentation k (Fin 2 → ℝ) g' r')
    (hne : Module.finrank k X.coefficientCokernel ≠
      Module.finrank k Y.coefficientCokernel) :
    L.weightedSliceBottleneck X.toPresentation.presented Y.toPresentation.presented
      X.finitelyPresented Y.finitelyPresented = ⊤ := by
  have hessential :
      (essentialPart
        (L.ordinarySliceBarcode X.toPresentation.presented X.finitelyPresented).points).card ≠
      (essentialPart
        (L.ordinarySliceBarcode Y.toPresentation.presented Y.finitelyPresented).points).card := by
    simpa only [ordinarySliceBarcode_essential_count] using hne
  have hbottleneck :
      bottleneck (L.ordinarySliceBarcode X.toPresentation.presented X.finitelyPresented)
        (L.ordinarySliceBarcode Y.toPresentation.presented Y.finitelyPresented) = ⊤ :=
    (bottleneck_eq_top_iff _ _).2 hessential
  have hminSlope : (L.minSlope : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (L.minSlope_pos).ne'
  unfold weightedSliceBottleneck
  rw [hbottleneck]
  exact ENNReal.mul_top hminSlope

end PositiveAffineLine

end TDA.Persistence
