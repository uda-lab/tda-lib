import TDA.Persistence.RationalSlicePolynomialFamily

set_option autoImplicit false

namespace TDA.Persistence.RationalSliceMatching.PolynomialFamilyFixture

theorem family_two_forms_counter :
    (polynomialFormsCounted (polynomialFamilyInput 2)).2 = 15990 := by
  decide +kernel

end TDA.Persistence.RationalSliceMatching.PolynomialFamilyFixture
