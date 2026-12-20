import TDA.Persistence.RationalSlicePolynomial

set_option autoImplicit false

namespace TDA.Persistence.RationalSliceMatching

private def polynomialFamilyEmpty : Stored.Presentation :=
  ⟨0, 0, Fin.elim0, Fin.elim0, Fin.elim0⟩

private def polynomialFamilyLeft (k : ℕ) : Stored.Presentation :=
  ⟨k, 1, fun j _ => (j.1 : ℚ), fun _ _ => 0, fun _ _ => 0⟩

def polynomialFamilyInput (k : ℕ) : Stored.Input :=
  (polynomialFamilyLeft k, polynomialFamilyEmpty)

theorem polynomialFamily_inputSize (k : ℕ) :
    polynomialInputSize (polynomialFamilyInput k) = k + 1 := by
  simp [polynomialInputSize, polynomialFamilyInput, polynomialFamilyLeft,
    polynomialFamilyEmpty]

theorem polynomialFamily_lineCount (k : ℕ) :
    (polynomialRawForms (polynomialFamilyInput k)).length =
      64 * (k + 1) ^ 4 + (k + 1) + 6 := by
  rw [polynomialRawForms_length, polynomialFamily_inputSize]

theorem polynomialFamily_pairCount (k : ℕ) :
    polynomialPairCount (polynomialFamilyInput k) =
      ((64 * (k + 1) ^ 4 + (k + 1) + 6) *
        (64 * (k + 1) ^ 4 + (k + 1) + 5)) / 2 := by
  change (polynomialRawForms (polynomialFamilyInput k)).length *
      ((polynomialRawForms (polynomialFamilyInput k)).length - 1) / 2 = _
  rw [polynomialFamily_lineCount]
  have hpos : 1 ≤ 64 * (k + 1) ^ 4 + (k + 1) + 6 := by omega
  have hsub : 64 * (k + 1) ^ 4 + (k + 1) + 6 - 1 =
      64 * (k + 1) ^ 4 + (k + 1) + 5 := by omega
  rw [hsub]

end TDA.Persistence.RationalSliceMatching
