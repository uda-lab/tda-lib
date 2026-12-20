import TDA.Persistence.RationalSlicePolynomialSharedFormsFixture

set_option autoImplicit false

namespace TDA.Persistence.RationalSliceMatching.PolynomialSharedFixture

theorem shared_candidate_score :
    polynomialCandidateScoreCounted input (1 / 2, 0) = (↑(1 / 2 : ℚ), 809) := by
  decide +kernel

end TDA.Persistence.RationalSliceMatching.PolynomialSharedFixture
