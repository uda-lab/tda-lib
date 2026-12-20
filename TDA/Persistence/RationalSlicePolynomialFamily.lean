import TDA.Persistence.RationalSlicePolynomial

set_option autoImplicit false

namespace TDA.Persistence.RationalSliceMatching

private def polynomialFamilyEmpty : Stored.Presentation :=
  ⟨0, 0, Fin.elim0, Fin.elim0, Fin.elim0⟩

private def polynomialFamilyLeft (n : ℕ) : Stored.Presentation :=
  ⟨n / 2, (n + 1) / 2,
    (fun j c => if c = 0 then (j.1 : ℚ) else 0),
    (fun i c => if c = 0 then (i.1 : ℚ) else 1),
    (fun i j => if i.1 = j.1 then 1 else 0)⟩

/-- The indexed family has `n / 2` generators and `(n + 1) / 2` relations on the left. -/
def polynomialFamilyInput (n : ℕ) : Stored.Input :=
  (polynomialFamilyLeft n, polynomialFamilyEmpty)

theorem polynomialFamily_inputSize (n : ℕ) :
    polynomialInputSize (polynomialFamilyInput n) = n := by
  simp [polynomialInputSize, polynomialFamilyInput, polynomialFamilyLeft,
    polynomialFamilyEmpty]
  omega

/-- The raw form stream has its exact quartic size on every family member. -/
theorem polynomialFamily_lineCount (n : ℕ) :
    (polynomialRawForms (polynomialFamilyInput n)).length = 64 * n ^ 4 + n + 6 := by
  rw [polynomialRawForms_length, polynomialFamily_inputSize]

/-- The streamed unordered form-pair count has its exact closed form. -/
theorem polynomialFamily_pairCount (n : ℕ) :
    polynomialPairCount (polynomialFamilyInput n) =
      ((64 * n ^ 4 + n + 6) * (64 * n ^ 4 + n + 5)) / 2 := by
  change (polynomialRawForms (polynomialFamilyInput n)).length *
      ((polynomialRawForms (polynomialFamilyInput n)).length - 1) / 2 = _
  rw [polynomialFamily_lineCount]
  have hpos : 1 ≤ 64 * n ^ 4 + n + 6 := by omega
  have hsub : 64 * n ^ 4 + n + 6 - 1 = 64 * n ^ 4 + n + 5 := by omega
  rw [hsub]

/-- The counted pair fold attempts every unordered position pair exactly once. -/
theorem polynomialFamily_pairAttempts (n : ℕ) :
    (polynomialPairsCountedWithAttempts (polynomialFamilyInput n)
      (polynomialFormsCounted (polynomialFamilyInput n)).1.1
      (polynomialFormsCounted (polynomialFamilyInput n)).1.2).2.2.2 =
      ((64 * n ^ 4 + n + 6) * (64 * n ^ 4 + n + 5)) / 2 := by
  rw [polynomialPairsCounted_attempt_count_eq]
  have hlen :
      (polynomialFormsCounted (polynomialFamilyInput n)).1.2.length =
        64 * n ^ 4 + n + 6 := by
    rw [polynomialFormsCounted_forms_eq, List.length_map, polynomialFamily_lineCount]
  rw [hlen]
  have hsub : 64 * n ^ 4 + n + 6 - 1 = 64 * n ^ 4 + n + 5 := by omega
  rw [hsub]

end TDA.Persistence.RationalSliceMatching
