import TDAFrontier.Persistence.InterleavingComplexity.MembershipFixtures

set_option autoImplicit false

namespace TDA.Persistence.InterleavingComplexity

/-- The parser reconstructs the raw input of the repeated-generator fixture. -/
theorem parse_repeated_generator_membership_code :
    parse repeatedGeneratorMembershipCode = some repeatedGeneratorMembershipInput := by
  rfl

end TDA.Persistence.InterleavingComplexity
