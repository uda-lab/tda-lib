import TDA.Simplicial.TreeComponentIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Choose.Bounds

set_option autoImplicit false

/-!
# Elementary estimates for the uniform threshold bounds of tree-component counts

Write `x = n p` for the rescaled threshold, `e = exp 1` and `T = exp (-x / 3)`. The estimates
below bound the expected numbers of tree components
`binom(n, k) · k ^ (k - 2) · p ^ (k - 1) · (1 - p) ^ m` (`expectedTreeComponentCount` is the case
`m = treeComponentAbsentEdgeCount n k`) uniformly in `n` and `p`, and then integrate the bound.

1. `binom(n, k) p ^ k ≤ (n p) ^ k / k!` for `p ≥ 0`. Consequently, when `n p ≤ A`, the sum over
   `1 ≤ k ≤ K` of `binom(n, k) binom(binom(k, 2), k) p ^ k` is at most the `n`-free constant
   `nonTreeComponentConstant A K = ∑_{1 ≤ k ≤ K} binom(binom(k, 2), k) A ^ k / k!`.
2. Counting absent edges: for `n ≥ 9` and `1 ≤ k ≤ n` the exponent
   `b = treeComponentAbsentEdgeCount n k` satisfies `k n ≤ 3 b`; for `2 k ≤ n` one has
   `k n ≤ 3 (k (n - k))`.
3. For `x ≥ 40`, `e x T ≤ 1 / 2`.
4. Term bound: if `k ≥ 1`, `k n ≤ 3 m` and `0 ≤ p ≤ 1`, then
   `binom(n, k) k ^ (k - 2) p ^ (k - 1) (1 - p) ^ m ≤ n e T (e x T) ^ (k - 1)`.
   It combines `binom(n, k) ≤ n ^ k / k!`, `k ^ k / k! ≤ e ^ k` and `(1 - p) ^ m ≤ T ^ k`.
5. For `x ≥ 40` the ratio `e x T` lies in `[0, 1 / 2]`, so the sum of the bounds of 4 over
   `1 ≤ k ≤ N` is at most the geometric sum `2 e n T`. Together with 2 this bounds both
   `∑_{1 ≤ k ≤ n} expectedTreeComponentCount n k p` (`p ≤ 1` and `x ≥ 40` force `n ≥ 40`, so
   the condition `n ≥ 9` of 2 holds) and the sum over `1 ≤ k ≤ n` with `2 k ≤ n` of the terms
   with `m = k (n - k)` by `2 e n T`.
6. The integral `∫_a^1 2 e n exp (-n p / 3) dp` is at most `6 e exp (-n a / 3)`, for every
   natural number `n` and real `a`.
-/

namespace TDA.Simplicial.Graph

/-- The constant `C(A, K) = ∑_{1 ≤ k ≤ K} binom(binom(k, 2), k) A ^ k / k!`, for a real `A` and a
natural number `K`, where the sum runs over the natural numbers `k` with `1 ≤ k ≤ K`. It bounds
the contribution of the non-tree components with at most `K` vertices when `n p ≤ A`
(`sum_choose_mul_choose_mul_pow_le_nonTreeComponentConstant`). -/
noncomputable def nonTreeComponentConstant (A : ℝ) (K : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 K, (((k.choose 2).choose k : ℕ) : ℝ) * A ^ k / (k.factorial : ℝ)

/-- For `A ≥ 0` and every natural number `K`, `nonTreeComponentConstant A K ≥ 0`. -/
theorem nonTreeComponentConstant_nonneg {A : ℝ} (hA : 0 ≤ A) (K : ℕ) :
    0 ≤ nonTreeComponentConstant A K := by
  unfold nonTreeComponentConstant
  exact Finset.sum_nonneg fun k _ => by positivity

/-- For all natural numbers `n`, `k` and every real `p ≥ 0`,
`binom(n, k) p ^ k ≤ (n p) ^ k / k!`. -/
theorem choose_mul_pow_le_pow_div_factorial (n k : ℕ) {p : ℝ} (hp : 0 ≤ p) :
    (n.choose k : ℝ) * p ^ k ≤ ((n : ℝ) * p) ^ k / (k.factorial : ℝ) := by
  calc (n.choose k : ℝ) * p ^ k ≤ ((n : ℝ) ^ k / (k.factorial : ℝ)) * p ^ k := by
        gcongr
        exact Nat.choose_le_pow_div k n
    _ = ((n : ℝ) * p) ^ k / (k.factorial : ℝ) := by rw [mul_pow]; ring

/-- For natural numbers `n`, `K` and reals `p ≥ 0`, `A` with `n p ≤ A`,
`∑_{1 ≤ k ≤ K} binom(n, k) · binom(binom(k, 2), k) · p ^ k ≤ nonTreeComponentConstant A K`.
The bound does not depend on `n`. -/
theorem sum_choose_mul_choose_mul_pow_le_nonTreeComponentConstant (n K : ℕ) {p A : ℝ}
    (hp : 0 ≤ p) (hA : (n : ℝ) * p ≤ A) :
    ∑ k ∈ Finset.Icc 1 K, (n.choose k : ℝ) * (((k.choose 2).choose k : ℕ) : ℝ) * p ^ k ≤
      nonTreeComponentConstant A K := by
  unfold nonTreeComponentConstant
  refine Finset.sum_le_sum fun k _ => ?_
  have h := choose_mul_pow_le_pow_div_factorial n k hp
  have hc : (0 : ℝ) ≤ (((k.choose 2).choose k : ℕ) : ℝ) := Nat.cast_nonneg _
  have hnp : 0 ≤ (n : ℝ) * p := mul_nonneg (Nat.cast_nonneg _) hp
  calc (n.choose k : ℝ) * (((k.choose 2).choose k : ℕ) : ℝ) * p ^ k
      = (((k.choose 2).choose k : ℕ) : ℝ) * ((n.choose k : ℝ) * p ^ k) := by ring
    _ ≤ (((k.choose 2).choose k : ℕ) : ℝ) * (((n : ℝ) * p) ^ k / (k.factorial : ℝ)) := by
        gcongr
    _ ≤ (((k.choose 2).choose k : ℕ) : ℝ) * (A ^ k / (k.factorial : ℝ)) := by
        gcongr
    _ = (((k.choose 2).choose k : ℕ) : ℝ) * A ^ k / (k.factorial : ℝ) := by ring

private lemma two_mul_choose_two (j : ℕ) : 2 * j.choose 2 = j * (j - 1) := by
  rw [Nat.choose_two_right]
  exact Nat.mul_div_cancel' (Nat.even_mul_pred_self j).two_dvd

/-- For `n ≥ 9` and `1 ≤ k ≤ n`, with `b = treeComponentAbsentEdgeCount n k`
(`b = k (n - k) + (binom(k, 2) - (k - 1))`), one has `k n ≤ 3 b`. -/
theorem mul_le_three_mul_treeComponentAbsentEdgeCount {n k : ℕ} (hn : 9 ≤ n) (hk : 1 ≤ k)
    (hkn : k ≤ n) : k * n ≤ 3 * treeComponentAbsentEdgeCount n k := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  obtain ⟨d, rfl⟩ : ∃ d, n = j + 1 + d := ⟨n - (j + 1), by omega⟩
  have hc := pred_le_choose_two (j + 1)
  have h2 := two_mul_choose_two (j + 1)
  have e1 : j + 1 + d - (j + 1) = d := by omega
  have e2 : j + 1 - 1 = j := by omega
  rw [e2] at hc h2
  obtain ⟨c, hc'⟩ : ∃ c, (j + 1).choose 2 = j + c := ⟨(j + 1).choose 2 - j, by omega⟩
  rw [hc'] at h2
  unfold treeComponentAbsentEdgeCount
  rw [e1, e2, hc', Nat.add_sub_cancel_left]
  have h8 : 8 ≤ j + d := by omega
  have h9 := Nat.mul_le_mul_left j h8
  nlinarith

/-- For `2 k ≤ n` (natural numbers), `k n ≤ 3 (k (n - k))`. -/
theorem mul_le_three_mul_mul_sub {n k : ℕ} (hkn : 2 * k ≤ n) : k * n ≤ 3 * (k * (n - k)) := by
  calc k * n ≤ k * (3 * (n - k)) := Nat.mul_le_mul_left _ (by omega)
    _ = 3 * (k * (n - k)) := by ring

/-- For every real `x ≥ 40`, `exp 1 * x * exp (-x / 3) ≤ 1 / 2`. -/
theorem exp_one_mul_mul_exp_neg_div_three_le_half {x : ℝ} (hx : 40 ≤ x) :
    Real.exp 1 * x * Real.exp (-x / 3) ≤ 1 / 2 := by
  have hx0 : 0 < x := by linarith
  have h1 : (x / 3) ^ 3 / ((Nat.factorial 3 : ℕ) : ℝ) ≤ Real.exp (x / 3) :=
    Real.pow_div_factorial_le_exp (x / 3) (by positivity) 3
  have h2 : (x / 3) ^ 3 / ((Nat.factorial 3 : ℕ) : ℝ) = x ^ 3 / 162 := by
    norm_num [Nat.factorial]
    ring
  rw [h2] at h1
  have he : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have h3 : Real.exp (-x / 3) = (Real.exp (x / 3))⁻¹ := by
    rw [← Real.exp_neg]; congr 1; ring
  rw [h3, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  have h4 : 1600 * x ≤ x ^ 3 := by nlinarith [mul_pos hx0 hx0]
  nlinarith [Real.exp_pos 1]

/-- For every natural number `k`, `k ^ (k - 2) / k! ≤ exp k`, with the natural number power
`k ^ (k - 2)` (truncated exponent): `k ^ (k - 2) ≤ k ^ k` and `k ^ k / k! ≤ exp k` by the
exponential series. -/
theorem treeCount_div_factorial_le_exp (k : ℕ) :
    ((k ^ (k - 2) : ℕ) : ℝ) / (k.factorial : ℝ) ≤ Real.exp k := by
  have hpow : ((k ^ (k - 2) : ℕ) : ℝ) ≤ (k : ℝ) ^ k := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · exact_mod_cast Nat.pow_le_pow_right hk (Nat.sub_le k 2)
  exact (div_le_div_of_nonneg_right hpow (by positivity)).trans
    (Real.pow_div_factorial_le_exp (k : ℝ) (by positivity) k)

/-- Term bound. For natural numbers `n`, `k`, `m` with `1 ≤ k` and `k n ≤ 3 m`, and `0 ≤ p ≤ 1`,
writing `x = n p`,
`binom(n, k) · k ^ (k - 2) · (p ^ (k - 1) · (1 - p) ^ m)
  ≤ n · e · exp (-x / 3) · (e · x · exp (-x / 3)) ^ (k - 1)`
with `e = exp 1` and the natural number power `k ^ (k - 2)` (truncated exponent). -/
theorem choose_mul_treeCount_mul_pow_mul_one_sub_pow_le {n k m : ℕ} (hk : 1 ≤ k)
    (hm : k * n ≤ 3 * m) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    (n.choose k : ℝ) * ((k ^ (k - 2) : ℕ) : ℝ) * (p ^ (k - 1) * (1 - p) ^ m) ≤
      (n : ℝ) * Real.exp 1 * Real.exp (-((n : ℝ) * p) / 3) *
        (Real.exp 1 * ((n : ℝ) * p) * Real.exp (-((n : ℝ) * p) / 3)) ^ (k - 1) := by
  obtain ⟨hp0, hp1⟩ := hp
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have hj : j + 1 - 1 = j := by omega
  rw [hj]
  have ht0 : 0 ≤ Real.exp (-((n : ℝ) * p) / 3) := (Real.exp_pos _).le
  have h1p : 0 ≤ 1 - p := by linarith
  have hq : 0 ≤ (1 - p) ^ m := pow_nonneg h1p m
  have hexp : (1 - p) ^ m ≤ Real.exp (-((n : ℝ) * p) / 3) ^ (j + 1) := by
    have h1 : (1 - p) ^ m ≤ Real.exp (-p) ^ m :=
      pow_le_pow_left₀ h1p (Real.one_sub_le_exp_neg p) m
    have h2 : Real.exp (-p) ^ m = Real.exp ((m : ℝ) * (-p)) := (Real.exp_nat_mul _ _).symm
    have h3 : Real.exp (-((n : ℝ) * p) / 3) ^ (j + 1) =
        Real.exp (((j + 1 : ℕ) : ℝ) * (-((n : ℝ) * p) / 3)) := (Real.exp_nat_mul _ _).symm
    have hm' : (((j + 1 : ℕ) : ℝ)) * (n : ℝ) ≤ 3 * (m : ℝ) := by exact_mod_cast hm
    have h4 : ((j + 1 : ℕ) : ℝ) * (n : ℝ) * p ≤ 3 * (m : ℝ) * p :=
      mul_le_mul_of_nonneg_right hm' hp0
    refine h1.trans ?_
    rw [h2, h3]
    exact Real.exp_le_exp.2 (by nlinarith)
  have hA : (n.choose (j + 1) : ℝ) ≤ (n : ℝ) ^ (j + 1) / ((j + 1).factorial : ℝ) :=
    Nat.choose_le_pow_div (j + 1) n
  have hB : (((j + 1) ^ (j + 1 - 2) : ℕ) : ℝ) ≤ (((j + 1 : ℕ) : ℝ)) ^ (j + 1) := by
    have : (j + 1) ^ (j + 1 - 2) ≤ (j + 1) ^ (j + 1) :=
      Nat.pow_le_pow_right (Nat.succ_pos j) (Nat.sub_le _ _)
    exact_mod_cast this
  have hD : (((j + 1 : ℕ) : ℝ)) ^ (j + 1) / ((j + 1).factorial : ℝ) ≤
      Real.exp 1 ^ (j + 1) := by
    have h := Real.pow_div_factorial_le_exp ((j + 1 : ℕ) : ℝ) (Nat.cast_nonneg _) (j + 1)
    rwa [Real.exp_one_pow]
  calc (n.choose (j + 1) : ℝ) * (((j + 1) ^ (j + 1 - 2) : ℕ) : ℝ) * (p ^ j * (1 - p) ^ m)
      ≤ ((n : ℝ) ^ (j + 1) / ((j + 1).factorial : ℝ)) * (((j + 1 : ℕ) : ℝ)) ^ (j + 1) *
          (p ^ j * Real.exp (-((n : ℝ) * p) / 3) ^ (j + 1)) := by
        gcongr
    _ = (n : ℝ) * ((n : ℝ) * p) ^ j *
          ((((j + 1 : ℕ) : ℝ)) ^ (j + 1) / ((j + 1).factorial : ℝ)) *
          Real.exp (-((n : ℝ) * p) / 3) ^ (j + 1) := by ring
    _ ≤ (n : ℝ) * ((n : ℝ) * p) ^ j * Real.exp 1 ^ (j + 1) *
          Real.exp (-((n : ℝ) * p) / 3) ^ (j + 1) := by
        gcongr
    _ = (n : ℝ) * Real.exp 1 * Real.exp (-((n : ℝ) * p) / 3) *
        (Real.exp 1 * ((n : ℝ) * p) * Real.exp (-((n : ℝ) * p) / 3)) ^ j := by ring

private lemma sum_Icc_mul_pow_pred_le (A r : ℝ) (N : ℕ) (hA : 0 ≤ A) (hr0 : 0 ≤ r)
    (hr : r ≤ 1 / 2) : ∑ k ∈ Finset.Icc 1 N, A * r ^ (k - 1) ≤ 2 * A := by
  have hgeom : ∀ N : ℕ, ∑ k ∈ Finset.Icc 1 N, r ^ (k - 1) = ∑ i ∈ Finset.range N, r ^ i := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_range_succ]
      simp
  rw [← Finset.mul_sum, hgeom N]
  have h1 : ∑ i ∈ Finset.range N, r ^ i ≤ ∑ i ∈ Finset.range N, (1 / 2 : ℝ) ^ i :=
    Finset.sum_le_sum fun i _ => pow_le_pow_left₀ hr0 hr i
  calc A * ∑ i ∈ Finset.range N, r ^ i ≤ A * 2 := by
        gcongr
        exact h1.trans (sum_geometric_two_le N)
    _ = 2 * A := mul_comm _ _

/-- Geometric sum. For natural numbers `n`, `N` and a real `p` with `40 ≤ n p`, writing `x = n p`
and `e = exp 1`,
`∑_{1 ≤ k ≤ N} n · e · exp (-x / 3) · (e · x · exp (-x / 3)) ^ (k - 1) ≤ 2 · e · n · exp (-x / 3)`.
The ratio `e x exp (-x / 3)` is at most `1 / 2`
(`exp_one_mul_mul_exp_neg_div_three_le_half`). -/
theorem sum_Icc_geometric_exp_le (n N : ℕ) {p : ℝ} (hx : 40 ≤ (n : ℝ) * p) :
    ∑ k ∈ Finset.Icc 1 N, (n : ℝ) * Real.exp 1 * Real.exp (-((n : ℝ) * p) / 3) *
        (Real.exp 1 * ((n : ℝ) * p) * Real.exp (-((n : ℝ) * p) / 3)) ^ (k - 1) ≤
      2 * Real.exp 1 * (n : ℝ) * Real.exp (-((n : ℝ) * p) / 3) := by
  have hr := exp_one_mul_mul_exp_neg_div_three_le_half hx
  have hx0 : 0 ≤ (n : ℝ) * p := by linarith
  have h := sum_Icc_mul_pow_pred_le ((n : ℝ) * Real.exp 1 * Real.exp (-((n : ℝ) * p) / 3))
    (Real.exp 1 * ((n : ℝ) * p) * Real.exp (-((n : ℝ) * p) / 3)) N (by positivity)
    (mul_nonneg (mul_nonneg (Real.exp_pos 1).le hx0) (Real.exp_pos _).le) hr
  calc _ ≤ _ := h
    _ = _ := by ring

/-- For every natural number `n`, `0 ≤ p ≤ 1` and `40 ≤ n p`,
`∑_{1 ≤ k ≤ n} expectedTreeComponentCount n k p ≤ 2 · e · n · exp (-n p / 3)`, with `e = exp 1`
and the sum over the natural numbers `k` with `1 ≤ k ≤ n`. The hypotheses force `n ≥ 40`, so
that `mul_le_three_mul_treeComponentAbsentEdgeCount` (which needs `n ≥ 9`) applies. -/
theorem sum_expectedTreeComponentCount_le_exp (n : ℕ) {p : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (hx : 40 ≤ (n : ℝ) * p) :
    ∑ k ∈ Finset.Icc 1 n, expectedTreeComponentCount n k p ≤
      2 * Real.exp 1 * (n : ℝ) * Real.exp (-((n : ℝ) * p) / 3) := by
  have hn : 9 ≤ n := by
    have h : (40 : ℝ) ≤ n :=
      hx.trans (mul_le_of_le_one_right (Nat.cast_nonneg n) hp.2)
    have h' : 40 ≤ n := by exact_mod_cast h
    omega
  refine le_trans (Finset.sum_le_sum fun k hk => ?_) (sum_Icc_geometric_exp_le n n hx)
  obtain ⟨hk1, hkn⟩ := Finset.mem_Icc.1 hk
  exact choose_mul_treeCount_mul_pow_mul_one_sub_pow_le hk1
    (mul_le_three_mul_treeComponentAbsentEdgeCount hn hk1 hkn) hp

/-- For `0 ≤ p ≤ 1` and `40 ≤ n p`, with `e = exp 1`, the sum over the natural numbers `k` with
`1 ≤ k ≤ n` and `2 k ≤ n` of `binom(n, k) · k ^ (k - 2) · (p ^ (k - 1) · (1 - p) ^ (k (n - k)))`
is at most `2 · e · n · exp (-n p / 3)`. There is no lower bound on `n`. -/
theorem sum_filter_choose_mul_treeCount_mul_pow_le_exp (n : ℕ) {p : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (hx : 40 ≤ (n : ℝ) * p) :
    ∑ k ∈ (Finset.Icc 1 n).filter (fun k => 2 * k ≤ n),
        (n.choose k : ℝ) * ((k ^ (k - 2) : ℕ) : ℝ) *
          (p ^ (k - 1) * (1 - p) ^ (k * (n - k))) ≤
      2 * Real.exp 1 * (n : ℝ) * Real.exp (-((n : ℝ) * p) / 3) := by
  have hx0 : 0 ≤ (n : ℝ) * p := by linarith
  refine le_trans (Finset.sum_le_sum fun k hk => ?_) (le_trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset (fun k => 2 * k ≤ n)
      (Finset.Icc 1 n)) fun k _ _ => ?_) (sum_Icc_geometric_exp_le n n hx))
  · obtain ⟨hk1, hkn⟩ := Finset.mem_Icc.1 (Finset.mem_filter.1 hk).1
    exact choose_mul_treeCount_mul_pow_mul_one_sub_pow_le hk1
      (mul_le_three_mul_mul_sub (Finset.mem_filter.1 hk).2) hp
  · exact mul_nonneg (by positivity)
      (pow_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos 1).le hx0) (Real.exp_pos _).le) _)

/-- For every natural number `n` and every real `a` (no order between `a` and `1` is needed, and
`n = 0` is allowed, where the integrand is `0`),
`∫ p in a..1, 2 · e · n · exp (-(n p) / 3) ≤ 6 · e · exp (-(n a) / 3)` with `e = exp 1`; the
integral equals `6 e (exp (-(n a) / 3) - exp (-n / 3))`. -/
theorem intervalIntegral_exp_tail_le (n : ℕ) (a : ℝ) :
    ∫ p in a..1, 2 * Real.exp 1 * (n : ℝ) * Real.exp (-((n : ℝ) * p) / 3) ≤
      6 * Real.exp 1 * Real.exp (-((n : ℝ) * a) / 3) := by
  have hderiv : ∀ p ∈ Set.uIcc a 1, HasDerivAt
      (fun q : ℝ => -(6 * Real.exp 1) * Real.exp (-((n : ℝ) * q) / 3))
      (2 * Real.exp 1 * (n : ℝ) * Real.exp (-((n : ℝ) * p) / 3)) p := by
    intro p _
    have h1 : HasDerivAt (fun q : ℝ => -((n : ℝ) * q) / 3) (-(n : ℝ) / 3) p := by
      have := (((hasDerivAt_id p).const_mul (n : ℝ)).neg).div_const 3
      simpa using this
    have h2 := h1.exp.const_mul (-(6 * Real.exp 1))
    convert h2 using 1
    ring
  have hint : IntervalIntegrable
      (fun p : ℝ => 2 * Real.exp 1 * (n : ℝ) * Real.exp (-((n : ℝ) * p) / 3))
      MeasureTheory.volume a 1 := by
    apply Continuous.intervalIntegrable
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have h0 : 0 ≤ Real.exp 1 * Real.exp (-((n : ℝ) * 1) / 3) := by positivity
  show -(6 * Real.exp 1) * Real.exp (-((n : ℝ) * 1) / 3) -
    (-(6 * Real.exp 1) * Real.exp (-((n : ℝ) * a) / 3)) ≤ _
  linarith

end TDA.Simplicial.Graph
