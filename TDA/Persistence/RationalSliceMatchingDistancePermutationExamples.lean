import TDA.Persistence.RationalSliceMatchingDistanceFixtures
import TDA.Persistence.RationalSliceMatchingDistanceCorrectness

set_option autoImplicit false

namespace TDA.Persistence.RationalSliceMatching

open TDA.Persistence.RationalPresentationInput
open TDA.Persistence.RationalBottleneck

example :
    (chartDiagram permutationRowsSwapped.raw (1 / 2, 0)).finiteBars =
        (chartDiagram permutationRawPresentation (1 / 2, 0)).finiteBars ∧
      (chartDiagram permutationRowsSwapped.raw (1 / 2, 0)).essentialBirths =
        (chartDiagram permutationRawPresentation (1 / 2, 0)).essentialBirths := by
  decide +kernel

example :
    (chartDiagram permutationColumnsSwapped.raw (1 / 2, 0)).finiteBars =
        (chartDiagram permutationRawPresentation (1 / 2, 0)).finiteBars ∧
      (chartDiagram permutationColumnsSwapped.raw (1 / 2, 0)).essentialBirths =
        (chartDiagram permutationRawPresentation (1 / 2, 0)).essentialBirths := by
  decide +kernel

example :
    RationalBottleneck.embedValue
        (run ⟨permutationValidatedPresentation, permutationValidatedPresentation⟩).value =
      RationalBottleneck.embedValue
        (run ⟨permutationRowsSwapped, permutationColumnsSwapped⟩).value := by
  exact run_embedded_permuteRowsColumns
    permutationValidatedPresentation permutationValidatedPresentation
    (Equiv.swap (0 : Fin 2) (1 : Fin 2)) (Equiv.refl _)
    (Equiv.refl _) (Equiv.swap (0 : Fin 2) (1 : Fin 2))

end TDA.Persistence.RationalSliceMatching
