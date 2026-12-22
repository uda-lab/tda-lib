import TDA.Persistence.RationalSliceMatchingDistanceFixtures
import TDA.Persistence.RationalSliceMatchingDistance

set_option autoImplicit false

namespace TDA.Persistence.RationalSliceMatching

open TDA.Persistence.RationalPresentationInput

example : (compute invalidSupportInput).map (fun _ => true) = .error .gradedSupportViolation := by
  decide +kernel

end TDA.Persistence.RationalSliceMatching
