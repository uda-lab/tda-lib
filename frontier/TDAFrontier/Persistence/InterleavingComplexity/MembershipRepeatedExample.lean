import TDAFrontier.Persistence.InterleavingComplexity.MembershipRepeatedCodeLength
import TDAFrontier.Persistence.InterleavingComplexity.MembershipRepeatedParser
import TDAFrontier.Persistence.InterleavingComplexity.MembershipRepeatedPrefix
import TDAFrontier.Persistence.InterleavingComplexity.MembershipRepeatedWitnessLength
import TDAFrontier.Persistence.InterleavingComplexity.MembershipRepeatedWitnessTails

set_option autoImplicit false

namespace TDA.Persistence.InterleavingComplexity

private theorem repeatedGeneratorMembershipAccepted :
    verify (repeatedGeneratorMembershipCode, repeatedGeneratorMembershipWitness) = true := by
  have htails := repeated_generator_witness_tails
  have hbits : wireBits repeatedGeneratorMembershipCode = 8 := by
    norm_num [wireBits, repeatedGeneratorMembershipCode, twoGeneratorPresentationCode]
  apply (verify_iff repeatedGeneratorMembershipCode repeatedGeneratorMembershipWitness).2
  refine ⟨repeatedGeneratorMembershipInput, parse_repeated_generator_membership_code,
    ?_, ?_, ?_⟩
  · rw [hbits, repeated_generator_witness_length]
    omega
  · rw [hbits, htails.1]
    exact repeated_generator_prefix_accepted
  · rw [hbits, htails.2.1]
    rw [List.all_replicate]
    rfl

private theorem repeatedGeneratorMembershipFlippedRejected :
    verify (repeatedGeneratorMembershipCode,
      repeatedGeneratorMembershipFlippedWitness) = false := by
  have htails := repeated_generator_witness_tails
  have hnot :
      verify (repeatedGeneratorMembershipCode,
        repeatedGeneratorMembershipFlippedWitness) ≠ true := by
    intro hv
    obtain ⟨_, _, _, _, htail⟩ :=
      (verify_iff repeatedGeneratorMembershipCode repeatedGeneratorMembershipFlippedWitness).mp hv
    have hbits : wireBits repeatedGeneratorMembershipCode = 8 := by
      norm_num [wireBits, repeatedGeneratorMembershipCode, twoGeneratorPresentationCode]
    have hbad :
        (repeatedGeneratorMembershipFlippedWitness.drop
          (wireBits repeatedGeneratorMembershipCode)).all (fun b => !b) = false := by
      rw [hbits, htails.2.2]
      rw [List.all_append, List.all_replicate]
      norm_num
    rw [hbad] at htail
    cases htail
  cases hv : verify (repeatedGeneratorMembershipCode,
      repeatedGeneratorMembershipFlippedWitness) with
  | false => rfl
  | true => exact False.elim (hnot hv)

/-- Input length 691, prefix length 8, exact witness length 957728, acceptance and flipped-tail
rejection for two repeated generators per side. -/
theorem repeated_generator_membership_fixture :
    (encPair repeatedGeneratorMembershipCode).length = 691 ∧
      wireBits repeatedGeneratorMembershipCode = 8 ∧
      repeatedGeneratorMembershipWitness.length =
        membershipPolynomial.eval (encPair repeatedGeneratorMembershipCode).length ∧
      verify (repeatedGeneratorMembershipCode, repeatedGeneratorMembershipWitness) = true ∧
      verify (repeatedGeneratorMembershipCode,
        repeatedGeneratorMembershipFlippedWitness) = false := by
  refine ⟨repeated_generator_code_length, ?_, ?_, repeatedGeneratorMembershipAccepted,
    repeatedGeneratorMembershipFlippedRejected⟩
  · norm_num [wireBits, repeatedGeneratorMembershipCode, twoGeneratorPresentationCode]
  · rw [repeated_generator_code_length, repeated_generator_witness_length]
    norm_num [membershipPolynomial]

end TDA.Persistence.InterleavingComplexity
