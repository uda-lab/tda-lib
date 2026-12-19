import TDA.Persistence.RationalSliceMatchingDistanceFixtures
import TDA.Persistence.RationalSliceMatchingDistance

set_option autoImplicit false

namespace TDA.Persistence.RationalSliceMatching

open TDA.Persistence.RationalPresentationInput

example : (compute noGradeAgainstItself).map Result.value = .ok 0 := by
  decide +kernel

end TDA.Persistence.RationalSliceMatching
