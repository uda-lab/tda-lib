import TDA.Persistence.Reduction.PresentationBarcodeExampleData

set_option autoImplicit false

namespace TDA.Persistence.Reduction.PresentationBarcode

open TDA.Persistence.Reduction.PresentationBarcode.Examples

/-- A relation at its generator's height has zero lifetime and is omitted. -/
theorem tied_relation_has_no_bar :
    barcodeOutput tiedMatrix oneBirth tiedRelation = ([], []) := by
  decide +kernel

end TDA.Persistence.Reduction.PresentationBarcode
