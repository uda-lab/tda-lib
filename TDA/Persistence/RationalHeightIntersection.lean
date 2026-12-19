import Mathlib.Tactic.Ring
import TDA.Persistence.RationalHeight
import TDA.Persistence.RationalSliceCandidateIntersection

namespace TDA.Persistence.RationalSliceMatching

private theorem rationalHeight_difference_of_products_le
    (B : ℕ) (a b c d : ℚ)
    (ha : TDA.Persistence.rationalHeight a ≤ B)
    (hb : TDA.Persistence.rationalHeight b ≤ B)
    (hc : TDA.Persistence.rationalHeight c ≤ B)
    (hd : TDA.Persistence.rationalHeight d ≤ B) :
    TDA.Persistence.rationalHeight (a * b - c * d) ≤ 2 * B ^ 4 := by
  have hab : TDA.Persistence.rationalHeight (a * b) ≤ B ^ 2 := by
    calc
      TDA.Persistence.rationalHeight (a * b) ≤
          TDA.Persistence.rationalHeight a * TDA.Persistence.rationalHeight b :=
        TDA.Persistence.rationalHeight_mul_le a b
      _ ≤ B * B := Nat.mul_le_mul ha hb
      _ = B ^ 2 := by rw [pow_two]
  have hcd : TDA.Persistence.rationalHeight (c * d) ≤ B ^ 2 := by
    calc
      TDA.Persistence.rationalHeight (c * d) ≤
          TDA.Persistence.rationalHeight c * TDA.Persistence.rationalHeight d :=
        TDA.Persistence.rationalHeight_mul_le c d
      _ ≤ B * B := Nat.mul_le_mul hc hd
      _ = B ^ 2 := by rw [pow_two]
  have hpow : B ^ 4 = B ^ 2 * B ^ 2 := by
    calc
      B ^ 4 = B ^ (2 + 2) := by norm_num
      _ = B ^ 2 * B ^ 2 := Nat.pow_add B 2 2
  calc
    TDA.Persistence.rationalHeight (a * b - c * d) ≤
        2 * TDA.Persistence.rationalHeight (a * b) *
          TDA.Persistence.rationalHeight (c * d) :=
      TDA.Persistence.rationalHeight_sub_le (a * b) (c * d)
    _ = 2 * (TDA.Persistence.rationalHeight (a * b) *
        TDA.Persistence.rationalHeight (c * d)) := by rw [Nat.mul_assoc]
    _ ≤ 2 * (B ^ 2 * B ^ 2) :=
      Nat.mul_le_mul_left 2 (Nat.mul_le_mul hab hcd)
    _ = 2 * B ^ 4 := by rw [← hpow]

/-- If all six coefficients of two rational affine forms have height at most B,
both coordinates of their public Cramer intersection have height at most 4 * B^8.
The bound holds with no determinant hypothesis, including the zero-determinant case. -/
theorem candidateIntersection_height_le
    (B : ℕ) (f g : RationalAffineForm)
    (hfp : TDA.Persistence.rationalHeight f.pCoeff ≤ B)
    (hfq : TDA.Persistence.rationalHeight f.qCoeff ≤ B)
    (hfc : TDA.Persistence.rationalHeight f.const ≤ B)
    (hgp : TDA.Persistence.rationalHeight g.pCoeff ≤ B)
    (hgq : TDA.Persistence.rationalHeight g.qCoeff ≤ B)
    (hgc : TDA.Persistence.rationalHeight g.const ≤ B) :
    TDA.Persistence.rationalHeight (candidateIntersection f g).1 ≤ 4 * B ^ 8 ∧
    TDA.Persistence.rationalHeight (candidateIntersection f g).2 ≤ 4 * B ^ 8 := by
  have hdet : TDA.Persistence.rationalHeight (rationalDeterminant f g) ≤
      2 * B ^ 4 := by
    unfold rationalDeterminant
    exact rationalHeight_difference_of_products_le B
      f.pCoeff g.qCoeff f.qCoeff g.pCoeff hfp hgq hfq hgp
  have hfirst : TDA.Persistence.rationalHeight
      (f.qCoeff * g.const - g.qCoeff * f.const) ≤ 2 * B ^ 4 :=
    rationalHeight_difference_of_products_le B
      f.qCoeff g.const g.qCoeff f.const hfq hgc hgq hfc
  have hsecond : TDA.Persistence.rationalHeight
      (g.pCoeff * f.const - f.pCoeff * g.const) ≤ 2 * B ^ 4 :=
    rationalHeight_difference_of_products_le B
      g.pCoeff f.const f.pCoeff g.const hgp hfc hfp hgc
  constructor
  · change TDA.Persistence.rationalHeight
      ((f.qCoeff * g.const - g.qCoeff * f.const) /
        rationalDeterminant f g) ≤ 4 * B ^ 8
    calc
      TDA.Persistence.rationalHeight
          ((f.qCoeff * g.const - g.qCoeff * f.const) /
            rationalDeterminant f g) ≤
          TDA.Persistence.rationalHeight
              (f.qCoeff * g.const - g.qCoeff * f.const) *
            TDA.Persistence.rationalHeight (rationalDeterminant f g) :=
        TDA.Persistence.rationalHeight_div_le _ _
      _ ≤ (2 * B ^ 4) * (2 * B ^ 4) := Nat.mul_le_mul hfirst hdet
      _ = 4 * B ^ 8 := by ring
  · change TDA.Persistence.rationalHeight
      ((g.pCoeff * f.const - f.pCoeff * g.const) /
        rationalDeterminant f g) ≤ 4 * B ^ 8
    calc
      TDA.Persistence.rationalHeight
          ((g.pCoeff * f.const - f.pCoeff * g.const) /
            rationalDeterminant f g) ≤
          TDA.Persistence.rationalHeight
              (g.pCoeff * f.const - f.pCoeff * g.const) *
            TDA.Persistence.rationalHeight (rationalDeterminant f g) :=
        TDA.Persistence.rationalHeight_div_le _ _
      _ ≤ (2 * B ^ 4) * (2 * B ^ 4) := Nat.mul_le_mul hsecond hdet
      _ = 4 * B ^ 8 := by ring

/-- If 2 ≤ B and all six coefficients of two rational affine forms have height
at most B, both coordinates of their public Cramer intersection have height at
most B^10, including when the determinant is zero. -/
theorem candidateIntersection_height_pow_le
    (B : ℕ) (hB : 2 ≤ B) (f g : RationalAffineForm)
    (hfp : TDA.Persistence.rationalHeight f.pCoeff ≤ B)
    (hfq : TDA.Persistence.rationalHeight f.qCoeff ≤ B)
    (hfc : TDA.Persistence.rationalHeight f.const ≤ B)
    (hgp : TDA.Persistence.rationalHeight g.pCoeff ≤ B)
    (hgq : TDA.Persistence.rationalHeight g.qCoeff ≤ B)
    (hgc : TDA.Persistence.rationalHeight g.const ≤ B) :
    TDA.Persistence.rationalHeight (candidateIntersection f g).1 ≤ B ^ 10 ∧
    TDA.Persistence.rationalHeight (candidateIntersection f g).2 ≤ B ^ 10 := by
  have hcoeff := candidateIntersection_height_le B f g hfp hfq hfc hgp hgq hgc
  have h4 : 4 ≤ B ^ 2 := by
    calc
      4 = 2 * 2 := by norm_num
      _ ≤ B * B := Nat.mul_le_mul hB hB
      _ = B ^ 2 := by rw [pow_two]
  have hpow : B ^ 2 * B ^ 8 = B ^ 10 := by
    calc
      B ^ 2 * B ^ 8 = B ^ (2 + 8) := (Nat.pow_add B 2 8).symm
      _ = B ^ 10 := by norm_num
  constructor
  · calc
      TDA.Persistence.rationalHeight (candidateIntersection f g).1 ≤ 4 * B ^ 8 :=
        hcoeff.1
      _ ≤ B ^ 2 * B ^ 8 := Nat.mul_le_mul_right _ h4
      _ = B ^ 10 := hpow
  · calc
      TDA.Persistence.rationalHeight (candidateIntersection f g).2 ≤ 4 * B ^ 8 :=
        hcoeff.2
      _ ≤ B ^ 2 * B ^ 8 := Nat.mul_le_mul_right _ h4
      _ = B ^ 10 := hpow

end TDA.Persistence.RationalSliceMatching
