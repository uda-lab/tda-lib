import TDAFrontier.Persistence.InterleavingComplexity.MembershipFixtures

set_option autoImplicit false

namespace TDA.Persistence.InterleavingComplexity

/-- The coded pair in the repeated-generator fixture has exactly 691 bits. -/
theorem repeated_generator_code_length :
    (encPair repeatedGeneratorMembershipCode).length = 691 := by
  have hneg : (encPointCode negativeHalfCode).length = 28 := by decide +kernel
  have hpos : (encPointCode positiveHalfCode).length = 28 := by decide +kernel
  simp [encPair, repeatedGeneratorMembershipCode, twoGeneratorPresentationCode,
    encPresCode, hneg, hpos]

end TDA.Persistence.InterleavingComplexity
