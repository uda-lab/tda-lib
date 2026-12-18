import TDA.Persistence.Reduction.PresentationBarcodeExampleData

set_option autoImplicit false

namespace TDA.Persistence.Reduction.PresentationBarcode

open TDA.Persistence.Reduction.PresentationBarcode.Examples

/-- Two equal rows reduce the later relation column to zero; the generator dies at
the earlier relation and the zero reduced column contributes no second bar. -/
theorem duplicated_rows_output :
    barcodeOutput duplicatedRows oneBirth twoDeaths = ([(0, 1)], []) := by
  decide +kernel

theorem duplicated_rows_second_column_zero :
    (TDA.Persistence.Morse.ReducerDiagram.reduced
      (blockDifferential duplicatedRows oneBirth twoDeaths)).col 2 = 0 := by
  decide +kernel

/-- Two equal columns retain one finite occurrence and one essential occurrence. -/
theorem duplicated_columns_output :
    barcodeOutput duplicatedColumns twoBirths oneDeath = ([(0, 1)], [0]) := by
  decide +kernel

/-- A finite bar keeps its exact noninteger rational endpoints. -/
theorem noninteger_finite_bar_output :
    barcodeOutput oneRelation oneThirdBirth fiveQuarterDeath =
      ([(1 / 3, 5 / 4)], []) := by
  decide +kernel

end TDA.Persistence.Reduction.PresentationBarcode
