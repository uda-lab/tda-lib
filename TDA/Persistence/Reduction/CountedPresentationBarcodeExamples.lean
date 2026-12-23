import TDA.Persistence.Reduction.CountedPresentationBarcodeCorrectness
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.ZMod.Basic

set_option autoImplicit false

namespace TDA.Persistence.Reduction.Counted.PresentationBarcode.Examples

open TDA.Persistence.Reduction.Counted.PresentationBarcode
open TDA.Persistence.Reduction.Counted
open TDA.Persistence.Reduction.PresentationBarcode

private abbrev F2 := ZMod 2

/-- One generator and two relations, each relation having the generator as its boundary. -/
def sharedRelationMatrix : Matrix (Fin 2) (Fin 1) F2 := fun _ _ => 1

/-- The generator has grade zero at the chart centre. -/
def sharedRelationGeneratorGrade (_ : Fin 1) : ℚ := 0

/-- Both shared relations have grade one half at the chart centre. -/
def sharedRelationRelationGrade (_ : Fin 2) : ℚ := 1 / 2

/-- Kernel evaluation checks the finite bar, empty essential output, and exact count. -/
theorem sharedRelationFixture_evaluates :
    let output := countedBarcodeOutput (storeRectColumns sharedRelationMatrix)
      sharedRelationGeneratorGrade sharedRelationRelationGrade
    output.1 = ([(0, (1 / 2 : ℚ))], []) ∧ output.2 = 463 := by
  decide +kernel

private def nonunitCancellationMatrix : Matrix (Fin 2) (Fin 2) ℚ := !![1, 2; 2, 3]

private def nonunitCancellationGeneratorGrade (_ : Fin 2) : ℚ := 0

private def nonunitCancellationRelationGrade (_ : Fin 2) : ℚ := 1

private def nonunitCancellationBlock : Matrix (Fin 4) (Fin 4) ℚ :=
  blockDifferential nonunitCancellationMatrix nonunitCancellationGeneratorGrade
    nonunitCancellationRelationGrade

private theorem nonunitCancellationArithmetic :
    let factor := -(nonunitCancellationMatrix (1 : Fin 2) (1 : Fin 2) /
      nonunitCancellationMatrix (0 : Fin 2) (1 : Fin 2))
    factor = -(3 / 2 : ℚ) ∧ factor ≠ 1 ∧ factor ≠ -1 ∧
      nonunitCancellationMatrix (1 : Fin 2) (0 : Fin 2) +
        factor * nonunitCancellationMatrix (0 : Fin 2) (0 : Fin 2) = 1 / 2 := by
  norm_num [nonunitCancellationMatrix]

/-- A rational fixture checks non-unit cancellation arithmetic, its barcode, and reducer
equality. -/
theorem nonunitCancellationFixture_evaluates :
    let A : Matrix (Fin 2) (Fin 2) ℚ := !![1, 2; 2, 3]
    let hg : Fin 2 → ℚ := fun _ => 0
    let hr : Fin 2 → ℚ := fun _ => 1
    let block : Matrix (Fin 4) (Fin 4) ℚ := blockDifferential A hg hr
    let output := countedBarcodeOutput (storeRectColumns A) hg hr
    output.1 = ([(0, 1), (0, 1)], []) ∧
      (let factor := -(A (1 : Fin 2) (1 : Fin 2) / A (0 : Fin 2) (1 : Fin 2))
       factor = -(3 / 2 : ℚ) ∧ factor ≠ 1 ∧ factor ≠ -1 ∧
         A (1 : Fin 2) (0 : Fin 2) + factor * A (0 : Fin 2) (0 : Fin 2) = 1 / 2) ∧
      (readColumns (countedReduceColumns (storeColumns block)).1)
          (0 : Fin 4) (3 : Fin 4) = 1 / 2 ∧
      readColumns (countedReduceColumns (storeColumns block)).1 =
        TDA.Persistence.Morse.ReducerDiagram.reduced block ∧
      output.1 = barcodeOutput A hg hr := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · exact nonunitCancellationArithmetic
  · decide +kernel
  · exact countedReduceColumns_read_eq_reduced nonunitCancellationBlock
  · exact countedBarcodeOutput_eq _ _ _

end TDA.Persistence.Reduction.Counted.PresentationBarcode.Examples
