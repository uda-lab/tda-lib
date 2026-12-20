import TDA.Persistence.RationalSlicePolynomialTwoGeneratorFixture

set_option autoImplicit false

namespace TDA.Persistence.RationalSliceMatching.PolynomialTwoGeneratorFixture

theorem two_generator_candidate_score :
    polynomialCandidateScoreCounted input (0, 0) = (↑(1 / 2 : ℚ), 907) := by
  decide +kernel

end TDA.Persistence.RationalSliceMatching.PolynomialTwoGeneratorFixture
