import TDA.Persistence.RationalSlicePolynomialFamily

set_option autoImplicit false

namespace TDA.Persistence.RationalSliceMatching.PolynomialFamilyFixture

theorem family_zero_forms_counter :
    (polynomialFormsCounted (polynomialFamilyInput 0)).2 = 1004 := by
  rw [polynomialFormsCounted_count_decomposition]
  have hbound : (polynomialBoundCounted (polynomialFamilyInput 0)).2 = 13 := by
    decide +kernel
  have hgl : (polynomialFamilyInput 0).1.g = 0 := rfl
  have hrl : (polynomialFamilyInput 0).1.r = 1 := rfl
  have hgr : (polynomialFamilyInput 0).2.g = 0 := rfl
  have hrr : (polynomialFamilyInput 0).2.r = 0 := rfl
  rw [polynomialRawFormsStage_count_eq, polynomialFamily_inputSize,
    polynomialFamily_lineCount, hbound]
  rw [hgl, hrl, hgr, hrr]
  norm_num

end TDA.Persistence.RationalSliceMatching.PolynomialFamilyFixture
