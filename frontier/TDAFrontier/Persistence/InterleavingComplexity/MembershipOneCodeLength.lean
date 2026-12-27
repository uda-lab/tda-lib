import TDAFrontier.Persistence.InterleavingComplexity.MembershipFixtures

set_option autoImplicit false

namespace TDA.Persistence.InterleavingComplexity

/-- The coded pair in the one-generator fixture has exactly 349 bits. -/
theorem one_generator_code_length :
    (encPair oneGeneratorMembershipCode).length = 349 := by
  have hneg : (encPointCode negativeHalfCode).length = 28 := by decide +kernel
  have hpos : (encPointCode positiveHalfCode).length = 28 := by decide +kernel
  simp [encPair, oneGeneratorMembershipCode, oneGeneratorPresentationCode, encPresCode, hneg, hpos]

end TDA.Persistence.InterleavingComplexity
