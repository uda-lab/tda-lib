import TDAFrontier.Persistence.InterleavingComplexity.MembershipFixtures

set_option autoImplicit false

namespace TDA.Persistence.InterleavingComplexity

/-- The repeated-generator fixture's two identity blocks are accepted by `checkOne`. -/
theorem repeated_generator_prefix_accepted :
    checkOne repeatedGeneratorMembershipInput
      [true, false, false, true, true, false, false, true] = true := by decide +kernel

end TDA.Persistence.InterleavingComplexity
