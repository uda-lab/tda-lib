import TDAFrontier.Persistence.InterleavingComplexity.MembershipFixtures

set_option autoImplicit false

namespace TDA.Persistence.InterleavingComplexity

/-- The repeated-generator padded witness has exactly 957728 bits. -/
theorem repeated_generator_witness_length :
    repeatedGeneratorMembershipWitness.length = 957728 := by
  calc
    repeatedGeneratorMembershipWitness.length =
        [true, false, false, true, true, false, false, true].length + 957720 := by
      rw [repeatedGeneratorMembershipWitness, List.length_append, List.length_replicate]
    _ = 957728 := by norm_num

end TDA.Persistence.InterleavingComplexity
