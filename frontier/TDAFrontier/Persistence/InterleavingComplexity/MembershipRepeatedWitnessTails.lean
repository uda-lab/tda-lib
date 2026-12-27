import TDAFrontier.Persistence.InterleavingComplexity.MembershipFixtures

set_option autoImplicit false

namespace TDA.Persistence.InterleavingComplexity

/-- The repeated-generator witness has the two identity blocks and false padding. -/
theorem repeated_generator_witness_tails :
    repeatedGeneratorMembershipWitness.take 8 =
        [true, false, false, true, true, false, false, true] ∧
      repeatedGeneratorMembershipWitness.drop 8 = List.replicate 957720 false ∧
      repeatedGeneratorMembershipFlippedWitness.drop 8 =
        List.replicate 957719 false ++ [true] := by
  constructor
  · rw [repeatedGeneratorMembershipWitness]
    rw [List.take_append_of_le_length (l₁ :=
      [true, false, false, true, true, false, false, true])
      (by decide : 8 ≤ [true, false, false, true, true, false, false, true].length)]
    rfl
  constructor
  · rw [repeatedGeneratorMembershipWitness]
    rw [List.drop_append_of_le_length (l₁ :=
      [true, false, false, true, true, false, false, true])
      (by decide : 8 ≤ [true, false, false, true, true, false, false, true].length)]
    rfl
  · rw [repeatedGeneratorMembershipFlippedWitness, List.append_assoc]
    rw [List.drop_append_of_le_length (l₁ :=
      [true, false, false, true, true, false, false, true])
      (by decide : 8 ≤ [true, false, false, true, true, false, false, true].length)]
    rfl

end TDA.Persistence.InterleavingComplexity
