import TDA.Persistence.RationalSliceMatchingDistanceFixtures
import TDA.Persistence.RationalSliceCandidateBarcode

set_option autoImplicit false

namespace TDA.Persistence.RationalSliceMatching

open TDA.Persistence.RationalPresentationInput
open TDA.Persistence.RationalBottleneck

example : candidateValue boundaryAgainstEmpty (0, 0) = 1 := by
  decide +kernel

example : candidateValue swappedBoundaryAgainstEmpty (1, 0) = 1 := by
  decide +kernel

example : (RationalBottleneck.run
    (chartDiagram (boundaryDeletionRawPresentation false) (0, 0))
    (chartDiagram emptyRawPresentation (0, 0))).matching.isSome := by
  decide +kernel

end TDA.Persistence.RationalSliceMatching
