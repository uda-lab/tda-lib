import TDA.Persistence.MatrixPresentation
import TDA.Persistence.Reduction.CountedPresentationBarcodeCorrectness
import TDA.Persistence.Reduction.CountedReductionBounds
import TDA.Persistence.Reduction.PresentationBarcodeCorrectness

set_option autoImplicit false

namespace TDA.Persistence.CountedResourceBarcodeClientExamples

open TDA.Persistence.Reduction

private def clientCoefficients : Matrix (Fin 1) (Fin 2) ℚ := fun _ j =>
  if j = 0 then 1 else 0

private def clientGeneratorGrade : Fin 2 → ℚ := fun _ => 0

private def clientRelationGrade : Fin 1 → ℚ := fun _ => 0

private def clientUnsupportedGeneratorGrade : Fin 2 → ℚ := fun _ => 1

private def clientPresentation : MatrixPresentation ℚ ℚ 2 1 where
  generatorGrade := clientGeneratorGrade
  relationGrade := clientRelationGrade
  coefficients := clientCoefficients
  support := by
    intro i j hij
    exact le_of_eq rfl

private theorem client_counted_output_eq_reference :
    (Counted.PresentationBarcode.countedBarcodeOutput
      (Counted.PresentationBarcode.storeRectColumns clientCoefficients)
      clientGeneratorGrade clientRelationGrade).1 =
      PresentationBarcode.barcodeOutput clientCoefficients
        clientGeneratorGrade clientRelationGrade := by
  exact Counted.PresentationBarcode.countedBarcodeOutput_eq clientCoefficients
    clientGeneratorGrade clientRelationGrade

private theorem client_count_bound :
    (Counted.PresentationBarcode.countedBarcodeOutput
      (Counted.PresentationBarcode.storeRectColumns clientCoefficients)
      clientGeneratorGrade clientRelationGrade).2 ≤
      256 * (2 + 1 + 1) ^ 3 := by
  simpa using Counted.PresentationBarcode.countedBarcodeOutput_count_le
    (Counted.PresentationBarcode.storeRectColumns clientCoefficients)
    clientGeneratorGrade clientRelationGrade

private theorem client_output_matches_ordinary_barcode :
    PresentationBarcode.barcodeOutputDiagram clientCoefficients
      clientGeneratorGrade clientRelationGrade =
      (clientPresentation.regradeLabels (fun j => (clientGeneratorGrade j : ℝ))
        (fun i => (clientRelationGrade i : ℝ))
        (fun i j hij => by exact_mod_cast clientPresentation.support i j hij)).ordinaryBarcode := by
  exact PresentationBarcode.barcodeOutputDiagram_eq_ordinaryBarcode clientPresentation
    clientGeneratorGrade clientRelationGrade clientPresentation.support

private theorem client_counted_output_has_ordinary_barcode :
    PresentationBarcode.barcodeOutputListsDiagram
        (Counted.PresentationBarcode.countedBarcodeOutput
          (Counted.PresentationBarcode.storeRectColumns clientCoefficients)
          clientGeneratorGrade clientRelationGrade).1
        (by
          intro q hq
          rw [client_counted_output_eq_reference] at hq
          exact PresentationBarcode.barcodeOutput_birth_lt_death
            clientCoefficients clientGeneratorGrade clientRelationGrade q hq) =
      (clientPresentation.regradeLabels (fun j => (clientGeneratorGrade j : ℝ))
        (fun i => (clientRelationGrade i : ℝ))
        (fun i j hij => by exact_mod_cast clientPresentation.support i j hij)).ordinaryBarcode := by
  calc
    PresentationBarcode.barcodeOutputListsDiagram
        (Counted.PresentationBarcode.countedBarcodeOutput
          (Counted.PresentationBarcode.storeRectColumns clientCoefficients)
          clientGeneratorGrade clientRelationGrade).1
        (by
          intro q hq
          rw [client_counted_output_eq_reference] at hq
          exact PresentationBarcode.barcodeOutput_birth_lt_death
            clientCoefficients clientGeneratorGrade clientRelationGrade q hq) =
      PresentationBarcode.barcodeOutputDiagram clientCoefficients
        clientGeneratorGrade clientRelationGrade :=
          PresentationBarcode.barcodeOutputListsDiagram_eq_of_eq
            clientCoefficients clientGeneratorGrade clientRelationGrade _
            client_counted_output_eq_reference (by
              intro q hq
              rw [client_counted_output_eq_reference] at hq
              exact PresentationBarcode.barcodeOutput_birth_lt_death
                clientCoefficients clientGeneratorGrade clientRelationGrade q hq)
    _ = (clientPresentation.regradeLabels (fun j => (clientGeneratorGrade j : ℝ))
          (fun i => (clientRelationGrade i : ℝ))
          (fun i j hij => by exact_mod_cast clientPresentation.support i j hij)).ordinaryBarcode :=
      client_output_matches_ordinary_barcode

#eval (Counted.PresentationBarcode.countedBarcodeOutput
  (Counted.PresentationBarcode.storeRectColumns clientCoefficients)
  clientGeneratorGrade clientRelationGrade).2

#eval (Counted.PresentationBarcode.countedBarcodeOutput
  (Counted.PresentationBarcode.storeRectColumns clientCoefficients)
  clientUnsupportedGeneratorGrade clientRelationGrade).2

end TDA.Persistence.CountedResourceBarcodeClientExamples
