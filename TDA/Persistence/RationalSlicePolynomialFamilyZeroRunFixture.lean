import TDA.Persistence.RationalSlicePolynomialFamily

set_option autoImplicit false

namespace TDA.Persistence.RationalSliceMatching.PolynomialFamilyFixture

theorem family_zero_run_evaluates :
    polynomialRunCounted (polynomialFamilyInput 0) =
      (PolynomialResult.mk (0 : WithTop ℚ) (1, 1), 333) := by
  decide +kernel

end TDA.Persistence.RationalSliceMatching.PolynomialFamilyFixture
