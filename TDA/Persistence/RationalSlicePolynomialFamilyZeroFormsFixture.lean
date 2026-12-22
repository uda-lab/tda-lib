import TDA.Persistence.RationalSlicePolynomialFamily

set_option autoImplicit false

namespace TDA.Persistence.RationalSliceMatching.PolynomialFamilyFixture

theorem family_zero_forms_counter :
    (polynomialFormsCounted (polynomialFamilyInput 0)).2 = 83 := by
  decide +kernel

end TDA.Persistence.RationalSliceMatching.PolynomialFamilyFixture
