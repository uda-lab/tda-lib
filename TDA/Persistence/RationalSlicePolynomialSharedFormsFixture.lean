import TDA.Persistence.RationalSlicePolynomial

set_option autoImplicit false

namespace TDA.Persistence.RationalSliceMatching.PolynomialSharedFixture

private def empty : Stored.Presentation := ⟨0, 0, Fin.elim0, Fin.elim0, Fin.elim0⟩

def input : Stored.Input :=
  (⟨1, 2, fun _ _ => 0, fun i c =>
    if i = 0 then (if c = 0 then 1 else 0) else (if c = 0 then 0 else 1),
    fun _ _ => 1⟩, empty)

theorem shared_forms_counter : (polynomialFormsCounted input).2 = 68299 := by
  rw [polynomialFormsCounted_count_decomposition]
  have hbound : (polynomialBoundCounted input).2 = 31 := by decide +kernel
  have hsize : polynomialInputSize input = 3 := by
    norm_num [polynomialInputSize, input, empty]
  have hlength : (polynomialRawForms input).length = 5193 := by
    rw [polynomialRawForms_length, hsize]
    norm_num
  rw [polynomialRawFormsStage_count_eq, hsize, hlength, hbound]
  norm_num [input, empty]

end TDA.Persistence.RationalSliceMatching.PolynomialSharedFixture
