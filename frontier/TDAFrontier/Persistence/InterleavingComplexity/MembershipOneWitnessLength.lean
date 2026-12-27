import TDAFrontier.Persistence.InterleavingComplexity.MembershipFixtures

set_option autoImplicit false

namespace TDA.Persistence.InterleavingComplexity

/-- The one-generator padded witness has exactly 245000 bits. -/
theorem one_generator_witness_length :
    oneGeneratorMembershipWitness.length = 245000 := by
  calc
    oneGeneratorMembershipWitness.length = [true, true].length + 244998 := by
      rw [oneGeneratorMembershipWitness, List.length_append, List.length_replicate]
    _ = 245000 := by norm_num

end TDA.Persistence.InterleavingComplexity
