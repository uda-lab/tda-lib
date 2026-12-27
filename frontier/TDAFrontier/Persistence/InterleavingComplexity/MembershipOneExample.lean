import TDAFrontier.Persistence.InterleavingComplexity.MembershipOneCodeLength
import TDAFrontier.Persistence.InterleavingComplexity.MembershipOneParser
import TDAFrontier.Persistence.InterleavingComplexity.MembershipOnePrefix
import TDAFrontier.Persistence.InterleavingComplexity.MembershipOneWitnessLength
import TDAFrontier.Persistence.InterleavingComplexity.MembershipOneWitnessTails

set_option autoImplicit false

namespace TDA.Persistence.InterleavingComplexity

private theorem oneGeneratorMembershipAccepted :
    verify (oneGeneratorMembershipCode, oneGeneratorMembershipWitness) = true := by
  have htails := one_generator_witness_tails
  have hbits : wireBits oneGeneratorMembershipCode = 2 := by
    norm_num [wireBits, oneGeneratorMembershipCode, oneGeneratorPresentationCode]
  apply (verify_iff oneGeneratorMembershipCode oneGeneratorMembershipWitness).2
  refine ⟨oneGeneratorMembershipInput, parse_one_generator_membership_code, ?_, ?_, ?_⟩
  · rw [hbits, one_generator_witness_length]
    omega
  · rw [hbits, htails.1]
    exact one_generator_prefix_accepted
  · rw [hbits, htails.2.1]
    rw [List.all_replicate]
    rfl

private theorem oneGeneratorMembershipFlippedRejected :
    verify (oneGeneratorMembershipCode, oneGeneratorMembershipFlippedWitness) = false := by
  have htails := one_generator_witness_tails
  have hnot :
      verify (oneGeneratorMembershipCode, oneGeneratorMembershipFlippedWitness) ≠ true := by
    intro hv
    obtain ⟨_, _, _, _, htail⟩ :=
      (verify_iff oneGeneratorMembershipCode oneGeneratorMembershipFlippedWitness).mp hv
    have hbits : wireBits oneGeneratorMembershipCode = 2 := by
      norm_num [wireBits, oneGeneratorMembershipCode, oneGeneratorPresentationCode]
    have hbad :
        (oneGeneratorMembershipFlippedWitness.drop
          (wireBits oneGeneratorMembershipCode)).all (fun b => !b) = false := by
      rw [hbits, htails.2.2]
      rw [List.all_append, List.all_replicate]
      norm_num
    rw [hbad] at htail
    cases htail
  cases hv : verify (oneGeneratorMembershipCode, oneGeneratorMembershipFlippedWitness) with
  | false => rfl
  | true => exact False.elim (hnot hv)

/-- Input length 349, prefix length 2, exact witness length 245000, acceptance and flipped-tail
rejection for the one-generator pair. -/
theorem one_generator_membership_fixture :
    (encPair oneGeneratorMembershipCode).length = 349 ∧
      wireBits oneGeneratorMembershipCode = 2 ∧
      oneGeneratorMembershipWitness.length =
        membershipPolynomial.eval (encPair oneGeneratorMembershipCode).length ∧
      verify (oneGeneratorMembershipCode, oneGeneratorMembershipWitness) = true ∧
      verify (oneGeneratorMembershipCode, oneGeneratorMembershipFlippedWitness) = false := by
  refine ⟨one_generator_code_length, ?_, ?_, oneGeneratorMembershipAccepted,
    oneGeneratorMembershipFlippedRejected⟩
  · norm_num [wireBits, oneGeneratorMembershipCode, oneGeneratorPresentationCode]
  · rw [one_generator_code_length, one_generator_witness_length]
    norm_num [membershipPolynomial]

end TDA.Persistence.InterleavingComplexity
