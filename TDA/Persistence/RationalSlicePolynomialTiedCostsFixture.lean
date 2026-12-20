import TDA.Persistence.RationalSlicePolynomial

set_option autoImplicit false

namespace TDA.Persistence.RationalSliceMatching.PolynomialTiedCostsFixture

private def repeatedEssentials : Stored.Presentation :=
  ⟨2, 0, fun _ _ => 0, Fin.elim0, Fin.elim0⟩

def input : Stored.Input := (repeatedEssentials, repeatedEssentials)

theorem tied_costs_forms_counter : (polynomialFormsCounted input).2 = 214519 := by
  rw [polynomialFormsCounted_count_decomposition]
  have hbound : (polynomialBoundCounted input).2 = 40 := by decide +kernel
  have hsize : polynomialInputSize input = 4 := by
    norm_num [polynomialInputSize, input, repeatedEssentials]
  have hlength : (polynomialRawForms input).length = 16394 := by
    rw [polynomialRawForms_length, hsize]
    norm_num
  rw [polynomialRawFormsStage_count_eq, hsize, hlength, hbound]
  norm_num [input, repeatedEssentials, polynomialInputSize]

end TDA.Persistence.RationalSliceMatching.PolynomialTiedCostsFixture
