import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Rat.Lemmas

namespace TDA.Persistence

/-- The rational height is the maximum of the normalized numerator absolute value
and denominator. -/
def rationalHeight (q : ℚ) : ℕ :=
  max q.num.natAbs q.den

/-- Every rational has height at least one. -/
theorem one_le_rationalHeight (q : ℚ) : 1 ≤ rationalHeight q := by
  exact le_trans (Nat.succ_le_iff.mpr q.den_pos) (Nat.le_max_right _ _)

/-- The height of zero is one. -/
theorem rationalHeight_zero : rationalHeight (0 : ℚ) = 1 := by
  simp [rationalHeight]

/-- The height of one is one. -/
theorem rationalHeight_one : rationalHeight (1 : ℚ) = 1 := by
  simp [rationalHeight]

/-- The height of a natural number cast to the rationals. -/
theorem rationalHeight_natCast (n : ℕ) :
    rationalHeight (n : ℚ) = max n 1 := by
  simp [rationalHeight]

/-- The height of an integer cast to the rationals. -/
theorem rationalHeight_intCast (z : ℤ) :
    rationalHeight (z : ℚ) = max z.natAbs 1 := by
  simp [rationalHeight]

/-- Negation preserves rational height. -/
theorem rationalHeight_neg (q : ℚ) : rationalHeight (-q) = rationalHeight q := by
  simp [rationalHeight]

/-- Absolute value preserves rational height. -/
theorem rationalHeight_abs (q : ℚ) : rationalHeight (abs q) = rationalHeight q := by
  rcases le_total q 0 with hq | hq
  · rw [abs_of_nonpos hq, rationalHeight_neg]
  · rw [abs_of_nonneg hq]

private theorem rationalHeight_mul_le_two_mul (a b : ℕ) :
    a * b ≤ 2 * a * b := by
  calc
    a * b ≤ a * b + a * b := Nat.le_add_right _ _
    _ = 2 * (a * b) := by rw [Nat.two_mul]
    _ = 2 * a * b := by rw [Nat.mul_assoc]

private theorem rationalHeight_add_num_le (x y : ℚ) :
    (x + y).num.natAbs ≤ 2 * rationalHeight x * rationalHeight y := by
  have hden : (x + y).den ≤ x.den * y.den :=
    Nat.le_of_dvd (Nat.mul_pos x.den_pos y.den_pos) (Rat.add_den_dvd x y)
  have hnum :
      (x + y).num.natAbs * (x.den * y.den) =
        (x.num * y.den + y.num * x.den).natAbs * (x + y).den := by
    have h := congrArg Int.natAbs (Rat.add_num_den' x y)
    simpa only [Int.natAbs_mul, Int.natAbs_natCast, Nat.mul_assoc] using h
  have hxnum : x.num.natAbs ≤ rationalHeight x := Nat.le_max_left _ _
  have hxden : x.den ≤ rationalHeight x := Nat.le_max_right _ _
  have hynum : y.num.natAbs ≤ rationalHeight y := Nat.le_max_left _ _
  have hyden : y.den ≤ rationalHeight y := Nat.le_max_right _ _
  have hraw :
      (x.num * y.den + y.num * x.den).natAbs ≤
        2 * rationalHeight x * rationalHeight y := by
    calc
      (x.num * y.den + y.num * x.den).natAbs ≤
          x.num.natAbs * y.den + y.num.natAbs * x.den := by
        simpa only [Int.natAbs_mul, Int.natAbs_natCast] using
          (Int.natAbs_add_le (x.num * (y.den : ℤ)) (y.num * (x.den : ℤ)))
      _ ≤ rationalHeight x * rationalHeight y +
          rationalHeight y * rationalHeight x :=
        Nat.add_le_add (Nat.mul_le_mul hxnum hyden) (Nat.mul_le_mul hynum hxden)
      _ = rationalHeight x * rationalHeight y +
          rationalHeight x * rationalHeight y := by
        rw [Nat.mul_comm (rationalHeight y) (rationalHeight x)]
      _ = 2 * (rationalHeight x * rationalHeight y) := by
        rw [Nat.two_mul]
      _ = 2 * rationalHeight x * rationalHeight y := by
        rw [Nat.mul_assoc]
  have hprod :
      (x + y).num.natAbs * (x.den * y.den) ≤
        (2 * rationalHeight x * rationalHeight y) * (x.den * y.den) := by
    calc
      _ = (x.num * y.den + y.num * x.den).natAbs * (x + y).den := hnum
      _ ≤ (2 * rationalHeight x * rationalHeight y) * (x.den * y.den) :=
        Nat.mul_le_mul hraw hden
  exact Nat.le_of_mul_le_mul_right hprod (Nat.mul_pos x.den_pos y.den_pos)

private theorem rationalHeight_sub_num_le (x y : ℚ) :
    (x - y).num.natAbs ≤ 2 * rationalHeight x * rationalHeight y := by
  have hden : (x - y).den ≤ x.den * y.den :=
    Nat.le_of_dvd (Nat.mul_pos x.den_pos y.den_pos) (Rat.sub_den_dvd x y)
  have hnum :
      (x - y).num.natAbs * (x.den * y.den) =
        (x.num * y.den - y.num * x.den).natAbs * (x - y).den := by
    have h := congrArg Int.natAbs (Rat.sub_num_den' x y)
    simpa only [Int.natAbs_mul, Int.natAbs_natCast, Nat.mul_assoc] using h
  have hxnum : x.num.natAbs ≤ rationalHeight x := Nat.le_max_left _ _
  have hxden : x.den ≤ rationalHeight x := Nat.le_max_right _ _
  have hynum : y.num.natAbs ≤ rationalHeight y := Nat.le_max_left _ _
  have hyden : y.den ≤ rationalHeight y := Nat.le_max_right _ _
  have hraw :
      (x.num * y.den - y.num * x.den).natAbs ≤
        2 * rationalHeight x * rationalHeight y := by
    calc
      (x.num * y.den - y.num * x.den).natAbs ≤
          x.num.natAbs * y.den + y.num.natAbs * x.den := by
        simpa only [Int.natAbs_mul, Int.natAbs_natCast] using
          (Int.natAbs_sub_le (x.num * (y.den : ℤ)) (y.num * (x.den : ℤ)))
      _ ≤ rationalHeight x * rationalHeight y +
          rationalHeight y * rationalHeight x :=
        Nat.add_le_add (Nat.mul_le_mul hxnum hyden) (Nat.mul_le_mul hynum hxden)
      _ = rationalHeight x * rationalHeight y +
          rationalHeight x * rationalHeight y := by
        rw [Nat.mul_comm (rationalHeight y) (rationalHeight x)]
      _ = 2 * (rationalHeight x * rationalHeight y) := by
        rw [Nat.two_mul]
      _ = 2 * rationalHeight x * rationalHeight y := by
        rw [Nat.mul_assoc]
  have hprod :
      (x - y).num.natAbs * (x.den * y.den) ≤
        (2 * rationalHeight x * rationalHeight y) * (x.den * y.den) := by
    calc
      _ = (x.num * y.den - y.num * x.den).natAbs * (x - y).den := hnum
      _ ≤ (2 * rationalHeight x * rationalHeight y) * (x.den * y.den) :=
        Nat.mul_le_mul hraw hden
  exact Nat.le_of_mul_le_mul_right hprod (Nat.mul_pos x.den_pos y.den_pos)

private theorem rationalHeight_mul_num_le (x y : ℚ) :
    (x * y).num.natAbs ≤ rationalHeight x * rationalHeight y := by
  have hden : (x * y).den ≤ x.den * y.den :=
    Nat.le_of_dvd (Nat.mul_pos x.den_pos y.den_pos) (Rat.mul_den_dvd x y)
  have hnum :
      (x * y).num.natAbs * (x.den * y.den) =
        (x.num * y.num).natAbs * (x * y).den := by
    have h := congrArg Int.natAbs (Rat.mul_num_den' x y)
    simpa only [Int.natAbs_mul, Int.natAbs_natCast, Nat.mul_assoc] using h
  have hxnum : x.num.natAbs ≤ rationalHeight x := Nat.le_max_left _ _
  have hynum : y.num.natAbs ≤ rationalHeight y := Nat.le_max_left _ _
  have hraw : (x.num * y.num).natAbs ≤ rationalHeight x * rationalHeight y := by
    simpa only [Int.natAbs_mul] using Nat.mul_le_mul hxnum hynum
  have hprod :
      (x * y).num.natAbs * (x.den * y.den) ≤
        (rationalHeight x * rationalHeight y) * (x.den * y.den) := by
    calc
      _ = (x.num * y.num).natAbs * (x * y).den := hnum
      _ ≤ (rationalHeight x * rationalHeight y) * (x.den * y.den) :=
        Nat.mul_le_mul hraw hden
  exact Nat.le_of_mul_le_mul_right hprod (Nat.mul_pos x.den_pos y.den_pos)

/-- The height of a sum is at most twice the product of the input heights. -/
theorem rationalHeight_add_le (x y : ℚ) :
    rationalHeight (x + y) ≤ 2 * rationalHeight x * rationalHeight y := by
  change max (x + y).num.natAbs (x + y).den ≤ _
  exact Nat.max_le.mpr ⟨rationalHeight_add_num_le x y, by
    calc
      (x + y).den ≤ x.den * y.den :=
        Nat.le_of_dvd (Nat.mul_pos x.den_pos y.den_pos) (Rat.add_den_dvd x y)
      _ ≤ rationalHeight x * rationalHeight y :=
        Nat.mul_le_mul (Nat.le_max_right _ _) (Nat.le_max_right _ _)
      _ ≤ 2 * rationalHeight x * rationalHeight y :=
        rationalHeight_mul_le_two_mul _ _⟩

/-- The height of a difference is at most twice the product of the input heights. -/
theorem rationalHeight_sub_le (x y : ℚ) :
    rationalHeight (x - y) ≤ 2 * rationalHeight x * rationalHeight y := by
  change max (x - y).num.natAbs (x - y).den ≤ _
  exact Nat.max_le.mpr ⟨rationalHeight_sub_num_le x y, by
    calc
      (x - y).den ≤ x.den * y.den :=
        Nat.le_of_dvd (Nat.mul_pos x.den_pos y.den_pos) (Rat.sub_den_dvd x y)
      _ ≤ rationalHeight x * rationalHeight y :=
        Nat.mul_le_mul (Nat.le_max_right _ _) (Nat.le_max_right _ _)
      _ ≤ 2 * rationalHeight x * rationalHeight y :=
        rationalHeight_mul_le_two_mul _ _⟩

/-- The height of a product is at most the product of the input heights. -/
theorem rationalHeight_mul_le (x y : ℚ) :
    rationalHeight (x * y) ≤ rationalHeight x * rationalHeight y := by
  change max (x * y).num.natAbs (x * y).den ≤ _
  exact Nat.max_le.mpr ⟨rationalHeight_mul_num_le x y, Nat.le_trans
      (Nat.le_of_dvd (Nat.mul_pos x.den_pos y.den_pos) (Rat.mul_den_dvd x y))
      (Nat.mul_le_mul (Nat.le_max_right _ _) (Nat.le_max_right _ _))⟩

/-- Inversion preserves rational height; in particular, `rationalHeight (0 : ℚ)⁻¹ = 1`. -/
theorem rationalHeight_inv (x : ℚ) : rationalHeight x⁻¹ = rationalHeight x := by
  by_cases hx : x = 0
  · simp [hx, rationalHeight]
  · have hnum : x.num ≠ 0 := Rat.num_ne_zero.mpr hx
    have hsign : x.num.sign.natAbs = 1 := Int.natAbs_sign_of_ne_zero hnum
    simp [rationalHeight, hnum, hsign, Int.natAbs_mul, max_comm]

/-- The height of a quotient is at most the product of the input heights,
including when the denominator is zero. -/
theorem rationalHeight_div_le (x y : ℚ) :
    rationalHeight (x / y) ≤ rationalHeight x * rationalHeight y := by
  rw [div_eq_mul_inv]
  calc
    rationalHeight (x * y⁻¹) ≤ rationalHeight x * rationalHeight y⁻¹ :=
      rationalHeight_mul_le x y⁻¹
    _ = rationalHeight x * rationalHeight y := by rw [rationalHeight_inv]

/-- The height of the maximum is bounded by the maximum of the input heights. -/
theorem rationalHeight_max_le (x y : ℚ) :
    rationalHeight (max x y) ≤ max (rationalHeight x) (rationalHeight y) := by
  by_cases hxy : x ≤ y
  · have hmax : max x y = y := max_eq_right hxy
    rw [hmax]
    exact Nat.le_max_right _ _
  · have hyx : y ≤ x := (not_le.mp hxy).le
    have hmax : max x y = x := max_eq_left hyx
    rw [hmax]
    exact Nat.le_max_left _ _

/-- The height of the minimum is bounded by the maximum of the input heights. -/
theorem rationalHeight_min_le (x y : ℚ) :
    rationalHeight (min x y) ≤ max (rationalHeight x) (rationalHeight y) := by
  by_cases hxy : x ≤ y
  · have hmin : min x y = x := min_eq_left hxy
    rw [hmin]
    exact Nat.le_max_left _ _
  · have hyx : y ≤ x := (not_le.mp hxy).le
    have hmin : min x y = y := min_eq_right hyx
    rw [hmin]
    exact Nat.le_max_right _ _

/-- If `2 ≤ B` and the input heights are at most `B ^ a` and `B ^ b`, the sum's
height is at most `B ^ (a + b + 1)`. -/
theorem rationalHeight_add_pow_le (B a b : ℕ) (hB : 2 ≤ B) (x y : ℚ)
    (hx : rationalHeight x ≤ B ^ a) (hy : rationalHeight y ≤ B ^ b) :
    rationalHeight (x + y) ≤ B ^ (a + b + 1) := by
  calc
    rationalHeight (x + y) ≤ 2 * rationalHeight x * rationalHeight y :=
      rationalHeight_add_le x y
    _ ≤ 2 * B ^ a * B ^ b := by
      simpa [Nat.mul_assoc] using
        Nat.mul_le_mul_left 2 (Nat.mul_le_mul hx hy)
    _ = 2 * B ^ (a + b) := by
      rw [Nat.pow_add, Nat.mul_assoc]
    _ ≤ B * B ^ (a + b) := Nat.mul_le_mul_right _ hB
    _ = B ^ (a + b) * B := by rw [Nat.mul_comm]
    _ = B ^ (a + b + 1) := by rw [Nat.pow_succ]

/-- If `2 ≤ B` and the input heights are at most `B ^ a` and `B ^ b`, the difference's
height is at most `B ^ (a + b + 1)`. -/
theorem rationalHeight_sub_pow_le (B a b : ℕ) (hB : 2 ≤ B) (x y : ℚ)
    (hx : rationalHeight x ≤ B ^ a) (hy : rationalHeight y ≤ B ^ b) :
    rationalHeight (x - y) ≤ B ^ (a + b + 1) := by
  calc
    rationalHeight (x - y) ≤ 2 * rationalHeight x * rationalHeight y :=
      rationalHeight_sub_le x y
    _ ≤ 2 * B ^ a * B ^ b := by
      simpa [Nat.mul_assoc] using
        Nat.mul_le_mul_left 2 (Nat.mul_le_mul hx hy)
    _ = 2 * B ^ (a + b) := by
      rw [Nat.pow_add, Nat.mul_assoc]
    _ ≤ B * B ^ (a + b) := Nat.mul_le_mul_right _ hB
    _ = B ^ (a + b) * B := by rw [Nat.mul_comm]
    _ = B ^ (a + b + 1) := by rw [Nat.pow_succ]

/-- If the input heights are at most `B ^ a` and `B ^ b`, the product's height is at most
`B ^ (a + b)`. -/
theorem rationalHeight_mul_pow_le (B a b : ℕ) (x y : ℚ)
    (hx : rationalHeight x ≤ B ^ a) (hy : rationalHeight y ≤ B ^ b) :
    rationalHeight (x * y) ≤ B ^ (a + b) := by
  calc
    rationalHeight (x * y) ≤ rationalHeight x * rationalHeight y :=
      rationalHeight_mul_le x y
    _ ≤ B ^ a * B ^ b := Nat.mul_le_mul hx hy
    _ = B ^ (a + b) := by rw [Nat.pow_add]

/-- If the input heights are at most `B ^ a` and `B ^ b`, the quotient's height is at
most `B ^ (a + b)`, including when the denominator is zero. -/
theorem rationalHeight_div_pow_le (B a b : ℕ) (x y : ℚ)
    (hx : rationalHeight x ≤ B ^ a) (hy : rationalHeight y ≤ B ^ b) :
    rationalHeight (x / y) ≤ B ^ (a + b) := by
  calc
    rationalHeight (x / y) ≤ rationalHeight x * rationalHeight y :=
      rationalHeight_div_le x y
    _ ≤ B ^ a * B ^ b := Nat.mul_le_mul hx hy
    _ = B ^ (a + b) := by rw [Nat.pow_add]

end TDA.Persistence
