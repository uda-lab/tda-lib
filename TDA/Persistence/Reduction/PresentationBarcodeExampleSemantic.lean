import TDA.Persistence.Reduction.PresentationBarcodeCorrectness
import TDA.Persistence.Reduction.PresentationBarcodeExampleData

set_option autoImplicit false

namespace TDA.Persistence.Reduction.PresentationBarcode

open TDA.Persistence.Reduction.PresentationBarcode.Examples

private theorem tiedSupport :
    ∀ i j, tiedMatrix i j ≠ 0 → oneBirth j ≤ tiedRelation i := by
  intro i j hij
  norm_num [oneBirth, tiedRelation]

private def tiedPresentation : MatrixPresentation (ZMod 2) ℚ 1 1 where
  generatorGrade := oneBirth
  relationGrade := tiedRelation
  coefficients := tiedMatrix
  support := tiedSupport

/-- The executable tie fixture instantiates the general semantic barcode theorem. -/
theorem tied_relation_semantic_barcode :
    barcodeOutputDiagram tiedPresentation.coefficients oneBirth tiedRelation =
      (tiedPresentation.regradeLabels (fun j => (oneBirth j : ℝ))
        (fun i => (tiedRelation i : ℝ))
        (fun i j hij => by exact_mod_cast tiedSupport i j hij)).ordinaryBarcode := by
  exact barcodeOutputDiagram_eq_ordinaryBarcode tiedPresentation oneBirth tiedRelation
    tiedSupport

end TDA.Persistence.Reduction.PresentationBarcode
