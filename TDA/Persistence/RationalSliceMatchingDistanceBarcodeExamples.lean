import TDA.Persistence.RationalSliceMatchingDistanceFixtures
import TDA.Persistence.RationalSliceCandidateBarcode

set_option autoImplicit false

namespace TDA.Persistence.RationalSliceMatching

open TDA.Persistence.RationalPresentationInput

example : (chartDiagram collapsedGradeRawPresentation (1 / 2, 0)).finiteBars = [] := by
  decide +kernel

example : (chartDiagram repeatedFiniteRawPresentation (1 / 2, 0)).finiteBars.length = 2 := by
  decide +kernel

example : (chartDiagram repeatedEssentialRawPresentation (1 / 2, 0)).essentialBirths = [0, 0] := by
  decide +kernel

end TDA.Persistence.RationalSliceMatching
