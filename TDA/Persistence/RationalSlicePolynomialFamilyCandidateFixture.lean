import TDA.Persistence.RationalSlicePolynomialFamilyFormsFixture

set_option autoImplicit false

namespace TDA.Persistence.RationalSliceMatching.PolynomialFamilyFixture

theorem family_two_score :
    polynomialCandidateScoreCounted (polynomialFamilyInput 2) (0, 0) =
      (↑(1 / 2 : ℚ), 545) := by
  decide +kernel

end TDA.Persistence.RationalSliceMatching.PolynomialFamilyFixture
