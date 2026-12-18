import TDA.Persistence.Reduction.PresentationBarcodeExampleData

set_option autoImplicit false

namespace TDA.Persistence.Reduction.PresentationBarcode

open TDA.Persistence.Reduction.PresentationBarcode.Examples

/-- A rectangular zero matrix leaves every generator essential. -/
theorem zero_rectangular_output :
    barcodeOutput zeroRectangular threeBirths twoRelations = ([], [0, 1, 2]) := by
  decide +kernel

/-- A relation-only presentation has no degree-zero barcode output. -/
theorem no_generator_output :
    barcodeOutput noGenerators (Fin.elim0) (fun _ : Fin 1 => (0 : ℚ)) = ([], []) := by
  decide +kernel

/-- A generator-only presentation retains both noninteger essential births. -/
theorem no_relation_output :
    barcodeOutput noRelations twoNonintegerBirths (Fin.elim0) =
      ([], [1 / 3, 5 / 4]) := by
  decide +kernel

end TDA.Persistence.Reduction.PresentationBarcode
