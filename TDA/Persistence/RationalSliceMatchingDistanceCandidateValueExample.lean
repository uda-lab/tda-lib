import TDA.Persistence.RationalSliceMatchingDistanceFixtures
import TDA.Persistence.RationalSliceCandidateBarcode

set_option autoImplicit false

namespace TDA.Persistence.RationalSliceMatching

open TDA.Persistence.RationalPresentationInput

example : (chartDiagram sharedRelationRawPresentation (1 / 2, 0)).finiteBars.length = 1 := by
  decide +kernel

example : candidateValue sharedAgainstEmpty (1 / 2, 0) = (↑(1 / 2 : ℚ) : WithTop ℚ) := by
  decide +kernel

end TDA.Persistence.RationalSliceMatching
