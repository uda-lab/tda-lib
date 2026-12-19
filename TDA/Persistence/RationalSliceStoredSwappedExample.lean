import TDA.Persistence.RationalSliceStoredFixtures

set_option autoImplicit false

namespace TDA.Persistence.RationalSliceMatching.Stored

theorem swapped_eval : (compute swapped).map Entry.report =
    some (1, .upperSlopeLimit, (1, 0), true) := by
  decide +kernel

end TDA.Persistence.RationalSliceMatching.Stored
