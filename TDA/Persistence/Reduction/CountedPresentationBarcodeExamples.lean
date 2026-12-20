import TDA.Persistence.Reduction.CountedPresentationBarcode
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.ZMod.Basic

set_option autoImplicit false

namespace TDA.Persistence.Reduction.Counted.PresentationBarcode.Examples

private instance : Fact (Nat.Prime 2) := ⟨by decide⟩

open TDA.Persistence.Reduction.Counted.PresentationBarcode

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

end TDA.Persistence.Reduction.Counted.PresentationBarcode.Examples
