import TDA.Persistence.RationalSlicePolynomial

set_option autoImplicit false

namespace TDA.Persistence.RationalSliceMatching.PolynomialTwoGeneratorFixture

def input : Stored.Input :=
  (⟨2, 1, fun _ _ => 0, fun _ _ => 1, fun _ j => if j = 0 then 1 else 0⟩,
    ⟨1, 0, fun _ _ => 0, Fin.elim0, Fin.elim0⟩)

theorem two_generator_forms_counter : (polynomialFormsCounted input).2 = 247865 := by
  rw [polynomialFormsCounted_count_decomposition]
  have hbound : (polynomialBoundCounted input).2 = 40 := by decide +kernel
  have hsize : polynomialInputSize input = 4 := by
    norm_num [polynomialInputSize, input]
  have hlength : (polynomialRawForms input).length = 16394 := by
    rw [polynomialRawForms_length, hsize]
    norm_num
  rw [polynomialRawFormsStage_count_eq, hsize, hlength, hbound]
  norm_num [input, polynomialInputSize]

end TDA.Persistence.RationalSliceMatching.PolynomialTwoGeneratorFixture
