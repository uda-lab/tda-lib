import TDAFrontier.Persistence.InterleavingComplexity.MembershipFixtures
import TDAFrontier.Persistence.InterleavingComplexity.Membership
import TDAFrontier.Persistence.InterleavingComplexity.Encoding

set_option autoImplicit false

namespace TDA.Persistence.InterleavingComplexity

private def boundaryPresentationCode : PresCode :=
  ([defaultPointCode], ([((false, 0, 1), (false, 2, 1))], [[true]]))

/-- One generator and one relation against the empty presentation, with its one-bit H witness. -/
def boundaryAgainstEmptyMembershipCode : PairCode :=
  (boundaryPresentationCode, emptyPresentationCode)

/-- A one-generator, one-relation input with a coefficient row of the wrong width. -/
def raggedMembershipCode : PairCode :=
  (([defaultPointCode], ([defaultPointCode], [[]])), emptyPresentationCode)

/-- A presentation with a zero denominator in its generator grade. -/
def zeroDenominatorMembershipCode : PairCode :=
  (([((false, 0, 0), (false, 0, 1))], ([], [])), emptyPresentationCode)

/-- A shaped positive-denominator pair with a nonzero coefficient unsupported by its grades. -/
def unsupportedMembershipCode : PairCode :=
  (([((false, 1, 1), (false, 0, 1))],
      ([((false, 0, 1), (false, 0, 1))], [[true]])), emptyPresentationCode)

/-- The boundary-against-empty H prefix is accepted, and the empty witness is too short. -/
theorem boundary_against_empty_membership_fixture :
    wireBits boundaryAgainstEmptyMembershipCode = 1 ∧
      verify (boundaryAgainstEmptyMembershipCode, [true]) = true ∧
      verify (boundaryAgainstEmptyMembershipCode, []) = false := by
  constructor
  · norm_num [wireBits, boundaryAgainstEmptyMembershipCode, boundaryPresentationCode,
      emptyPresentationCode]
  · constructor <;> decide +kernel

/-- A ragged row is rejected by the total verifier. -/
theorem ragged_membership_fixture :
    wireBits raggedMembershipCode = 1 ∧ verify (raggedMembershipCode, [false]) = false := by
  constructor
  · norm_num [wireBits, raggedMembershipCode, emptyPresentationCode]
  · decide +kernel

/-- A zero denominator is rejected by the total verifier. -/
theorem zero_denominator_membership_fixture :
    wireBits zeroDenominatorMembershipCode = 0 ∧
      verify (zeroDenominatorMembershipCode, []) = false := by
  constructor
  · norm_num [wireBits, zeroDenominatorMembershipCode, emptyPresentationCode]
  · decide +kernel

/-- An unsupported nonzero coefficient fails support validation for either one-bit witness. -/
theorem unsupported_membership_fixture :
    wireBits unsupportedMembershipCode = 1 ∧
      verify (unsupportedMembershipCode, [false]) = false ∧
      verify (unsupportedMembershipCode, [true]) = false := by
  constructor
  · norm_num [wireBits, unsupportedMembershipCode, emptyPresentationCode]
  constructor <;> decide +kernel

private def asymmetricMembershipPair : PairCode :=
  (([defaultPointCode],
      ([defaultPointCode, defaultPointCode, defaultPointCode], [[false], [false], [false]])),
    ([defaultPointCode, defaultPointCode],
      ([defaultPointCode, defaultPointCode, defaultPointCode, defaultPointCode],
        [[false, true], [false, false], [false, false], [false, false]])))

example : (asymmetricMembershipPair.1.1.length, asymmetricMembershipPair.2.1.length,
    asymmetricMembershipPair.1.2.1.length, asymmetricMembershipPair.2.2.1.length) =
      (1, 2, 3, 4) := by
  decide

example : asymmetricMembershipPair ∈ problem ↔
    ∃ w : List Bool,
      w.length = membershipPolynomial.eval (encPair asymmetricMembershipPair).length ∧
        verify (asymmetricMembershipPair, w) = true :=
  verify_exactLength_iff asymmetricMembershipPair

example : problem ∈ Cslib.Complexity.NP encPair := one_mem_NP

end TDA.Persistence.InterleavingComplexity
