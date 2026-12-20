import TDA.Persistence.RationalSliceHeightBound

set_option autoImplicit false

namespace TDA.Persistence.RationalSliceMatching

open TDA.Persistence

private theorem storedCutIntersection_height_le
    (H : ℕ) (hH : 2 ≤ H) (a b : Stored.Cut)
    (ha : rationalCutHeightBound a H 38) (hb : rationalCutHeightBound b H 38) :
    rationalPointHeightBound
      ((a.qCoeff * b.const - b.qCoeff * a.const) /
          (a.pCoeff * b.qCoeff - a.qCoeff * b.pCoeff),
        (b.pCoeff * a.const - a.pCoeff * b.const) /
          (a.pCoeff * b.qCoeff - a.qCoeff * b.pCoeff)) H 306 := by
  rcases ha with ⟨hap, haq, hac⟩
  rcases hb with ⟨hbp, hbq, hbc⟩
  have hdet : rationalHeight (a.pCoeff * b.qCoeff - a.qCoeff * b.pCoeff) ≤ H ^ 153 := by
    apply rationalHeight_sub_pow_le H 76 76 hH
    · exact rationalHeight_mul_pow_le H 38 38 a.pCoeff b.qCoeff hap hbq
    · exact rationalHeight_mul_pow_le H 38 38 a.qCoeff b.pCoeff haq hbp
  have hnum₁ : rationalHeight (a.qCoeff * b.const - b.qCoeff * a.const) ≤ H ^ 153 := by
    apply rationalHeight_sub_pow_le H 76 76 hH
    · exact rationalHeight_mul_pow_le H 38 38 a.qCoeff b.const haq hbc
    · exact rationalHeight_mul_pow_le H 38 38 b.qCoeff a.const hbq hac
  have hnum₂ : rationalHeight (b.pCoeff * a.const - a.pCoeff * b.const) ≤ H ^ 153 := by
    apply rationalHeight_sub_pow_le H 76 76 hH
    · exact rationalHeight_mul_pow_le H 38 38 b.pCoeff a.const hbp hac
    · exact rationalHeight_mul_pow_le H 38 38 a.pCoeff b.const hap hbc
  constructor
  · exact rationalHeight_div_pow_le H 153 153 _ _ hnum₁ hdet
  · exact rationalHeight_div_pow_le H 153 153 _ _ hnum₂ hdet

/-- Every successful stored meet of two stored cuts whose coefficients meet the stated
height bounds has both coordinates bounded by the corresponding input-height power. -/
theorem storedMeet_height_le
    (H : ℕ) (hH : 2 ≤ H) (B : ℚ)
    (a b : Stored.Cut) (ha : rationalCutHeightBound a H 38)
    (hb : rationalCutHeightBound b H 38) {z : Stored.Point}
    (hmeet : Stored.meet B a b = some z) :
    rationalPointHeightBound z H 306 := by
  unfold Stored.meet at hmeet
  simp only [StoredRational.withRat_eq] at hmeet
  split_ifs at hmeet with hdet hfirst hsecond
  · cases Option.some.inj hmeet
    exact storedCutIntersection_height_le H hH a b ha hb

end TDA.Persistence.RationalSliceMatching
