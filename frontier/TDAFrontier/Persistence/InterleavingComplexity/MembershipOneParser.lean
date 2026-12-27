import TDAFrontier.Persistence.InterleavingComplexity.MembershipFixtures

set_option autoImplicit false

namespace TDA.Persistence.InterleavingComplexity

/-- The parser reconstructs the raw input of the one-generator fixture. -/
theorem parse_one_generator_membership_code :
    parse oneGeneratorMembershipCode = some oneGeneratorMembershipInput := by
  rfl

end TDA.Persistence.InterleavingComplexity
