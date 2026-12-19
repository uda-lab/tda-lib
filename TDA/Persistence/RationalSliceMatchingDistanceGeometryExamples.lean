import TDA.Persistence.RationalSliceMatchingDistanceFixtures
import TDA.Persistence.RationalSliceCandidateGeometry

set_option autoImplicit false

namespace TDA.Persistence.RationalSliceMatching

open TDA.Persistence.RationalPresentationInput

example : (candidateForms noGradeAgainstItself).length = 6 := by
  decide +kernel

example : candidatePoints noGradeAgainstItself ≠ [] := by
  decide +kernel

end TDA.Persistence.RationalSliceMatching
