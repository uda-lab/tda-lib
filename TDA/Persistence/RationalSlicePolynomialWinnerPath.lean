import TDA.Persistence.RationalSlicePolynomialBits

set_option autoImplicit false

/-!
# The winning score of the polynomial evaluator lies on its rational path

`polynomialRun (encode I)` returns the largest candidate score together with the chart point
where it is attained. This file identifies that chart point as a candidate point of the
construction path and the returned value as the counted candidate score there, for every raw
input `I`. A finite returned value is therefore a rational number on the path, and the path
bound on numerators and denominators applies to it.
-/

namespace TDA.Persistence.RationalSliceMatching

open TDA.Persistence.RationalPresentationInput

/-- The chart point returned by the polynomial evaluator is a candidate point on the
construction path, and the returned value is the counted candidate score at that point. -/
theorem polynomialRun_winner_onPath (I : RawInput) :
    polynomialCandidatePointOnPath (encode I) (polynomialRun (encode I)).chartPoint ∧
      (polynomialRun (encode I)).value =
        (polynomialCandidateScoreCounted (encode I)
          (polynomialRun (encode I)).chartPoint).1 := by
  obtain ⟨z₀, hz₀⟩ := List.exists_mem_of_ne_nil _ (candidatePoints_nonempty I)
  obtain ⟨f₀, hf₀, g₀, hg₀, hmeet₀⟩ := (polynomialStream_member_iff_candidatePoints I z₀).mpr hz₀
  obtain ⟨f, hf, g, hg, z, hmeet, hpoint, hvalue⟩ :=
    polynomialPairsCounted_winner_spec (encode I) (polynomialFormsCounted (encode I)).1.1
      (polynomialFormsCounted (encode I)).1.2 (polynomialStoredMeet_swap _)
      ⟨f₀, hf₀, g₀, hg₀, z₀, hmeet₀⟩
  have hrun : polynomialRun (encode I) =
      (polynomialPairsCounted (encode I) (polynomialFormsCounted (encode I)).1.1
        (polynomialFormsCounted (encode I)).1.2).1 := rfl
  rw [hrun, hpoint]
  exact ⟨⟨f, hf, g, hg, hmeet⟩, hvalue⟩

/-- A finite value returned by the polynomial evaluator is a rational number on the
construction path. -/
theorem polynomialRationalOnPath_covers_runValue (I : RawInput) (t : ℚ)
    (ht : (polynomialRun (encode I)).value = (t : WithTop ℚ)) :
    polynomialRationalOnPath (encode I) t := by
  obtain ⟨hpoint, hvalue⟩ := polynomialRun_winner_onPath I
  exact polynomialPath_covers_runningComparisonScore (encode I) _ t hpoint (hvalue.symm.trans ht)

/-- If every stored grade has height at most `H`, with `2 ≤ H`, then a finite value returned by
the polynomial evaluator is a rational number `t` on the construction path whose numerator and
denominator have base-two logarithm at most `1542 * (Nat.log2 H + 1)`. -/
theorem polynomialRun_value_num_den_log2_le (I : RawInput) (H : ℕ) (hH : 2 ≤ H)
    (hI : storedGradeHeightBound (encode I) H)
    (hfinite : (polynomialRun (encode I)).value ≠ ⊤) :
    ∃ t : ℚ, (polynomialRun (encode I)).value = (t : WithTop ℚ) ∧
      polynomialRationalOnPath (encode I) t ∧
      Nat.log2 t.num.natAbs ≤ 1542 * (Nat.log2 H + 1) ∧
      Nat.log2 t.den ≤ 1542 * (Nat.log2 H + 1) := by
  obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp hfinite
  have hpath := polynomialRationalOnPath_covers_runValue I t ht.symm
  exact ⟨t, ht.symm, hpath, polynomialPath_num_den_log2_le (encode I) H hH hI t hpath⟩

end TDA.Persistence.RationalSliceMatching
