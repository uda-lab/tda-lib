import TDA.Persistence.RationalSliceStoredFixtures

set_option autoImplicit false

namespace TDA.Persistence.RationalSliceMatching.Stored

theorem twoGenerator_eval : (compute twoGenerator).map Entry.report =
    some (↑(1 / 2 : ℚ), .lowerSlopeLimit, (0, 0), true) := by
  decide +kernel

end TDA.Persistence.RationalSliceMatching.Stored
