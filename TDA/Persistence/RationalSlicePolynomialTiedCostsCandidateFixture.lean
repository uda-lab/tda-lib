import TDA.Persistence.RationalSlicePolynomialTiedCostsFixture

set_option autoImplicit false

namespace TDA.Persistence.RationalSliceMatching.PolynomialTiedCostsFixture

theorem tied_costs_candidate_score :
    polynomialCandidateScoreCounted input (1 / 2, 0) = (↑(0 : ℚ), 653) := by
  decide +kernel

end TDA.Persistence.RationalSliceMatching.PolynomialTiedCostsFixture
