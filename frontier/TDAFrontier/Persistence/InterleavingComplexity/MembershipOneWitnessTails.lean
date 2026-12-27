import TDAFrontier.Persistence.InterleavingComplexity.MembershipFixtures

set_option autoImplicit false

namespace TDA.Persistence.InterleavingComplexity

/-- The one-generator witness has the required identity prefix and false suffix. -/
theorem one_generator_witness_tails :
    oneGeneratorMembershipWitness.take 2 = [true, true] ∧
      oneGeneratorMembershipWitness.drop 2 = List.replicate 244998 false ∧
      oneGeneratorMembershipFlippedWitness.drop 2 =
        List.replicate 244997 false ++ [true] := by
  constructor
  · rw [oneGeneratorMembershipWitness]
    rw [List.take_append_of_le_length (l₁ := [true, true])
      (by decide : 2 ≤ [true, true].length)]
    rfl
  constructor
  · rw [oneGeneratorMembershipWitness]
    rw [List.drop_append_of_le_length (l₁ := [true, true])
      (by decide : 2 ≤ [true, true].length)]
    rfl
  · rw [oneGeneratorMembershipFlippedWitness, List.append_assoc]
    rw [List.drop_append_of_le_length (l₁ := [true, true])
      (by decide : 2 ≤ [true, true].length)]
    rfl

end TDA.Persistence.InterleavingComplexity
