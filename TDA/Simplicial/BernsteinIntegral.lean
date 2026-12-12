import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Data.Nat.Choose.Basic

set_option autoImplicit false

namespace TDA.Simplicial.Graph

/-- The unit-interval integral of an unnormalized Bernstein basis term of degree `m`. -/
theorem integral_pow_mul_one_sub_pow (m j : ℕ) (hj : j ≤ m) :
    (∫ p : ℝ in 0..1, p ^ j * (1 - p) ^ (m - j)) =
      1 / (((m : ℝ) + 1) * (m.choose j : ℝ)) := by
  have hsum :
      ((j : ℂ) + 1) + (((m - j : ℕ) : ℂ) + 1) = ((m + 1 : ℕ) : ℂ) + 1 := by
    have hn : (j + 1) + (m - j + 1) = (m + 1) + 1 := by omega
    simpa only [Nat.cast_add, Nat.cast_one] using congrArg (fun n : ℕ => (n : ℂ)) hn
  have hfac :
      ((m + 1).factorial : ℂ) =
        (((m : ℂ) + 1) * (m.choose j : ℂ)) *
          ((j.factorial : ℂ) * ((m - j).factorial : ℂ)) := by
    have hn : (m + 1).factorial =
        ((m + 1) * m.choose j) * (j.factorial * (m - j).factorial) := by
      rw [Nat.factorial_succ, ← Nat.choose_mul_factorial_mul_factorial hj]
      ac_rfl
    simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_mul] using
      congrArg (fun n : ℕ => (n : ℂ)) hn
  have hnum : (j.factorial : ℂ) * ((m - j).factorial : ℂ) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  apply Complex.ofReal_injective
  calc
    _ = Complex.betaIntegral ((j : ℂ) + 1) (((m - j : ℕ) : ℂ) + 1) := by
      rw [← intervalIntegral.integral_ofReal
        (f := fun x : ℝ => x ^ j * (1 - x) ^ (m - j))]
      simp only [Complex.betaIntegral, add_sub_cancel_right, Complex.cpow_natCast,
        Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_sub, Complex.ofReal_one]
    _ = (j.factorial : ℂ) * ((m - j).factorial : ℂ) / ((m + 1).factorial : ℂ) := by
      rw [Complex.betaIntegral_eq_Gamma_mul_div, hsum]
      · simp only [Complex.Gamma_nat_eq_factorial]
      all_goals
        simp only [Complex.add_re, Complex.natCast_re, Complex.one_re]
        positivity
    _ = _ := by
      simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_add,
        Complex.ofReal_one, Complex.ofReal_natCast]
      rw [hfac, one_div]
      exact div_mul_cancel_right₀ hnum _

end TDA.Simplicial.Graph
