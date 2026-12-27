import TDAFrontier.Persistence.InterleavingComplexity.MembershipFixtures

set_option autoImplicit false

namespace TDA.Persistence.InterleavingComplexity

private theorem emptyMembershipCode_length : (encPair emptyMembershipCode).length = 7 := by
  decide +kernel

/-- Input length 7, empty prefix, exact witness length 128, acceptance and flipped-tail rejection.
-/
theorem empty_membership_fixture :
    (encPair emptyMembershipCode).length = 7 ∧ wireBits emptyMembershipCode = 0 ∧
      (List.replicate 128 false).length =
        membershipPolynomial.eval (encPair emptyMembershipCode).length ∧
      verify (emptyMembershipCode, List.replicate 128 false) = true ∧
      verify (emptyMembershipCode, List.replicate 127 false ++ [true]) = false := by
  refine ⟨emptyMembershipCode_length, ?_, ?_, ?_, ?_⟩
  · norm_num [wireBits, emptyMembershipCode, emptyPresentationCode]
  · rw [emptyMembershipCode_length]
    norm_num [membershipPolynomial]
  · decide +kernel
  · decide +kernel

end TDA.Persistence.InterleavingComplexity
