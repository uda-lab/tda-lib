import TDA.Persistence.Reduction.CountedPresentationBarcodeCorrectness
import TDA.Persistence.Reduction.CountedPresentationBarcodeExamples

set_option autoImplicit false

namespace TDA.Persistence.Reduction.Counted.PresentationBarcode.Examples

open TDA.Persistence.Reduction.Counted.PresentationBarcode
open TDA.Persistence.Reduction.PresentationBarcode

example : (countedBarcodeOutput (storeRectColumns sharedRelationMatrix)
    sharedRelationGeneratorGrade sharedRelationRelationGrade).1 =
      barcodeOutput sharedRelationMatrix sharedRelationGeneratorGrade sharedRelationRelationGrade :=
  countedBarcodeOutput_eq sharedRelationMatrix
    sharedRelationGeneratorGrade sharedRelationRelationGrade

example : barcodeOutput sharedRelationMatrix
    sharedRelationGeneratorGrade sharedRelationRelationGrade =
      ([(0, (1 / 2 : ℚ))], []) := by
  have he := sharedRelationFixture_evaluates
  change (countedBarcodeOutput (storeRectColumns sharedRelationMatrix)
    sharedRelationGeneratorGrade sharedRelationRelationGrade).1 =
      ([(0, (1 / 2 : ℚ))], []) ∧ _ at he
  calc
    barcodeOutput sharedRelationMatrix
        sharedRelationGeneratorGrade sharedRelationRelationGrade =
          (countedBarcodeOutput (storeRectColumns sharedRelationMatrix)
            sharedRelationGeneratorGrade sharedRelationRelationGrade).1 :=
      (countedBarcodeOutput_eq sharedRelationMatrix
        sharedRelationGeneratorGrade sharedRelationRelationGrade).symm
    _ = ([(0, (1 / 2 : ℚ))], []) := he.1

end TDA.Persistence.Reduction.Counted.PresentationBarcode.Examples
