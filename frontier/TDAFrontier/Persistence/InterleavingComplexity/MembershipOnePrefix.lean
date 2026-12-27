import TDAFrontier.Persistence.InterleavingComplexity.MembershipFixtures

set_option autoImplicit false

namespace TDA.Persistence.InterleavingComplexity

/-- The one-generator fixture's exact two-bit identity certificate is accepted by `checkOne`. -/
theorem one_generator_prefix_accepted :
    checkOne oneGeneratorMembershipInput [true, true] = true := by decide +kernel

end TDA.Persistence.InterleavingComplexity
