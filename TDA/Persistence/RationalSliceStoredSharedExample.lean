import TDA.Persistence.RationalSliceStoredFixtures

set_option autoImplicit false

namespace TDA.Persistence.RationalSliceMatching.Stored

theorem shared_eval : (compute shared).map Entry.report =
    some (↑(1 / 2 : ℚ), .positiveLine, (1 / 2, 0), true) := by
  decide +kernel

end TDA.Persistence.RationalSliceMatching.Stored
