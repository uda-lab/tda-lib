import TDA.Persistence.RationalSliceStoredFixtures

set_option autoImplicit false

namespace TDA.Persistence.RationalSliceMatching.Stored

theorem boundary_eval : (compute boundary).map Entry.report =
    some (1, .lowerSlopeLimit, (0, 0), true) := by
  decide +kernel

end TDA.Persistence.RationalSliceMatching.Stored
