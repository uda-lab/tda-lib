import TDA.Simplicial.BernsteinIntegral
import Mathlib.Analysis.SpecificLimits.Basic

set_option autoImplicit false

/-!
# Expected tree-component counts and their integrals over the threshold interval

Let the edges of the complete graph on `n` vertices carry independent uniform `[0,1]` weights.
The threshold graph at `p ∈ [0,1]` keeps the edges of weight `≤ p`. For `1 ≤ k ≤ n`, a
`k`-element vertex set is the vertex set of a tree component of the threshold graph exactly when
the edges present inside it form a spanning tree (`k ^ (k - 2)` choices, `k - 1` edges, each
present with probability `p`) and the other `b = k (n - k) + (binom(k, 2) - (k - 1))` pairs
meeting it, inside it or towards its complement, are absent (probability `1 - p` each). The
closed form of the expected number of `k`-vertex tree components is therefore
`Tₙ,ₖ(p) = binom(n, k) · k ^ (k - 2) · p ^ (k - 1) · (1 - p) ^ b`
(`expectedTreeComponentCount`). This file takes the closed form as a definition;
`integral_treeComponentCountOfSize_weightThresholdGraph_top` in
`TDA.Simplicial.CompleteGraphTreeComponents` identifies it with the expected count for
`k ≥ 1` and `p ∈ [0,1]`. At `k = 0` the polynomial is `1` and the count is `0`.

For all natural numbers `n` and `k`, the integral of `Tₙ,ₖ` over `[0, 1]` equals
`Iₙ,ₖ = binom(n, k) · k ^ (k - 2) · (k - 1)! · b! / (b + k)!`
(`integratedTreeComponentCount`, `intervalIntegral_expectedTreeComponentCount`). This uses
the unit-interval integral of the Bernstein term of degree `b + k - 1` and exponent `k - 1`
(`integral_pow_mul_one_sub_pow`).

For fixed `k ≥ 1`, `b = k n - c` for `n ≥ k`, with `c` independent of `n`. Writing
`binom(n, k) = (∏_{i < k} (n - i)) / k!` and `(b + k)! / b! = ∏_{i < k} (b + 1 + i)`, the `k`
ratios `(n - i) / (b + 1 + i)` tend to `1 / k`, hence
`Iₙ,ₖ → k ^ (k - 2) · (k - 1)! / k! · k ^ (-k) = 1 / k ^ 3` as `n → ∞`
(`tendsto_integratedTreeComponentCount`).
-/

namespace TDA.Simplicial.Graph

/-- The exponent `b = k (n - k) + (binom(k, 2) - (k - 1))` of `1 - p` in the closed form of the
expected number of `k`-vertex tree components of the threshold graph of the complete graph on
`n` vertices: the `k (n - k)` pairs joining a `k`-set to its complement plus the
`binom(k, 2) - (k - 1)` non-tree pairs inside it. Natural number subtraction is used throughout
(`n - k` is `0` for `n < k`); `pred_le_choose_two` shows the inner subtraction is exact. -/
def treeComponentAbsentEdgeCount (n k : ℕ) : ℕ := k * (n - k) + (k.choose 2 - (k - 1))

/-- The polynomial `Tₙ,ₖ(p) = binom(n, k) · k ^ (k - 2) · p ^ (k - 1) · (1 - p) ^ b`, with
`b = treeComponentAbsentEdgeCount n k`, for natural numbers `n` and `k` and every real `p`.
For `k ≥ 1` and `p ∈ [0,1]`, it gives the expected number of `k`-vertex tree components in
the threshold graph (edges of weight `≤ p`) of the complete graph on `n` vertices with
independent uniform `[0,1]` edge weights. At `k = 0` it equals `1` and the count is `0`.
The polynomial is `0` for `n < k`. -/
noncomputable def expectedTreeComponentCount (n k : ℕ) (p : ℝ) : ℝ :=
  (n.choose k : ℝ) * ((k ^ (k - 2) : ℕ) : ℝ) *
    (p ^ (k - 1) * (1 - p) ^ treeComponentAbsentEdgeCount n k)

/-- The value `Iₙ,ₖ = binom(n, k) · k ^ (k - 2) · (k - 1)! · b! / (b + k)!` with
`b = treeComponentAbsentEdgeCount n k`, the Lebesgue integral of `expectedTreeComponentCount n k`
over `[0, 1]` (`intervalIntegral_expectedTreeComponentCount`). It is `0` for `n < k`, and no
restriction on `n`, `k` is imposed in the definition. -/
noncomputable def integratedTreeComponentCount (n k : ℕ) : ℝ :=
  (n.choose k : ℝ) * ((k ^ (k - 2) : ℕ) : ℝ) *
    (((k - 1).factorial : ℝ) * ((treeComponentAbsentEdgeCount n k).factorial : ℝ) /
      ((treeComponentAbsentEdgeCount n k + k).factorial : ℝ))

/-- For every natural number `k`, `k - 1 ≤ binom(k, 2)` (natural number subtraction), so the
subtraction `binom(k, 2) - (k - 1)` in `treeComponentAbsentEdgeCount` is exact. -/
theorem pred_le_choose_two (k : ℕ) : k - 1 ≤ k.choose 2 := by
  cases k with
  | zero => simp
  | succ k =>
    have h := Nat.choose_succ_succ' k 1
    rw [Nat.choose_one_right] at h
    simp only [Nat.add_sub_cancel]
    rw [show (2 : ℕ) = 1 + 1 from rfl, h]
    exact Nat.le_add_right _ _

/-- For `k = 1` the exponent of `1 - p` is `n - 1` (natural number subtraction), for every
natural number `n`. -/
theorem treeComponentAbsentEdgeCount_one (n : ℕ) : treeComponentAbsentEdgeCount n 1 = n - 1 := by
  simp [treeComponentAbsentEdgeCount]

/-- For `k = n` the exponent of `1 - p` is `binom(n, 2) - (n - 1)` (natural number subtraction),
for every natural number `n`. -/
theorem treeComponentAbsentEdgeCount_self (n : ℕ) :
    treeComponentAbsentEdgeCount n n = n.choose 2 - (n - 1) := by
  simp [treeComponentAbsentEdgeCount]

/-- For `k = 1` the closed form is `Tₙ,₁(p) = n * (1 - p) ^ (n - 1)` for every `n` and every
real `p`: the exponent of `p` is zero and `t₁ = 1`. -/
theorem expectedTreeComponentCount_one (n : ℕ) (p : ℝ) :
    expectedTreeComponentCount n 1 p = (n : ℝ) * (1 - p) ^ (n - 1) := by
  simp [expectedTreeComponentCount, treeComponentAbsentEdgeCount_one]

/-- For `k = n` the closed form is
`Tₙ,ₙ(p) = n ^ (n - 2) * p ^ (n - 1) * (1 - p) ^ (binom(n, 2) - (n - 1))` for every `n` and
every real `p`: the `k * (n - k)` crossing edges are absent from the exponent. -/
theorem expectedTreeComponentCount_self (n : ℕ) (p : ℝ) :
    expectedTreeComponentCount n n p =
      ((n ^ (n - 2) : ℕ) : ℝ) * (p ^ (n - 1) * (1 - p) ^ (n.choose 2 - (n - 1))) := by
  simp [expectedTreeComponentCount, treeComponentAbsentEdgeCount_self]

/-- For `n = k = 1` all exponents vanish and `T₁,₁(p) = 1` for every real `p`. -/
theorem expectedTreeComponentCount_one_one (p : ℝ) : expectedTreeComponentCount 1 1 p = 1 := by
  simp [expectedTreeComponentCount, treeComponentAbsentEdgeCount]

/-- For `n < k` the closed form `Tₙ,ₖ(p)` is `0` for every real `p`, since `binom(n, k) = 0`. -/
theorem expectedTreeComponentCount_eq_zero_of_lt {n k : ℕ} (h : n < k) (p : ℝ) :
    expectedTreeComponentCount n k p = 0 := by
  simp [expectedTreeComponentCount, Nat.choose_eq_zero_of_lt h]

/-- For natural numbers `n`, `k` and `p ∈ [0, 1]` (endpoints included), `Tₙ,ₖ(p) ≥ 0`. -/
theorem expectedTreeComponentCount_nonneg (n k : ℕ) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ expectedTreeComponentCount n k p := by
  have h1p : 0 ≤ 1 - p := sub_nonneg.mpr hp.2
  exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    (mul_nonneg (pow_nonneg hp.1 _) (pow_nonneg h1p _))

/-- For natural numbers `n`, `k`, the function `p ↦ Tₙ,ₖ(p)` is continuous on all of `ℝ`. -/
theorem continuous_expectedTreeComponentCount (n k : ℕ) :
    Continuous (expectedTreeComponentCount n k) := by
  unfold expectedTreeComponentCount
  fun_prop

/-- The Bernstein/beta coefficient in the form used for tree components: for natural numbers
`b`, `j`, `1 / ((b + j + 1) · binom(b + j, j)) = j! · b! / (b + j + 1)!`. -/
private theorem one_div_succ_mul_choose_eq (b j : ℕ) :
    1 / ((((b + j : ℕ) : ℝ) + 1) * ((b + j).choose j : ℝ)) =
      (j.factorial : ℝ) * (b.factorial : ℝ) / ((b + (j + 1)).factorial : ℝ) := by
  have hc := Nat.choose_mul_factorial_mul_factorial (n := b + j) (k := j) (Nat.le_add_left j b)
  rw [Nat.add_sub_cancel] at hc
  have hs : (b + (j + 1)).factorial = (b + j + 1) * (b + j).factorial := Nat.factorial_succ _
  have hc' : ((b + j).choose j : ℝ) * (j.factorial : ℝ) * (b.factorial : ℝ) =
      ((b + j).factorial : ℝ) := by exact_mod_cast hc
  have hs' : ((b + (j + 1)).factorial : ℝ) = (((b + j : ℕ) : ℝ) + 1) * ((b + j).factorial : ℝ) := by
    rw [hs]
    push_cast
    ring
  have hch : ((b + j).choose j : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.le_add_left j b)).ne'
  have hj : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hb : (b.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hpos : (((b + j : ℕ) : ℝ) + 1) ≠ 0 := by positivity
  rw [hs', ← hc']
  field_simp

/-- For all natural numbers `n` and `k`, the integral of `p ↦ Tₙ,ₖ(p)` over `[0, 1]` equals
`Iₙ,ₖ`. For `k ≥ 1` this is the unit-interval integral of `p ^ (k - 1) * (1 - p) ^ b` with
`b = treeComponentAbsentEdgeCount n k`; for `k = 0` both sides are `1` by the truncated
exponents in the two definitions. -/
theorem intervalIntegral_expectedTreeComponentCount (n k : ℕ) :
    ∫ p in (0 : ℝ)..1, expectedTreeComponentCount n k p = integratedTreeComponentCount n k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [expectedTreeComponentCount, integratedTreeComponentCount,
      treeComponentAbsentEdgeCount]
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  set b := treeComponentAbsentEdgeCount n (j + 1) with hb
  have hint := integral_pow_mul_one_sub_pow (b + j) j (Nat.le_add_left j b)
  rw [Nat.add_sub_cancel, one_div_succ_mul_choose_eq] at hint
  unfold expectedTreeComponentCount integratedTreeComponentCount
  simp only [Nat.add_sub_cancel]
  rw [intervalIntegral.integral_const_mul, ← hb, hint]

/-- For `k = 1` and every natural number `n ≥ 1`, `Iₙ,₁ = 1`. -/
theorem integratedTreeComponentCount_one {n : ℕ} (hn : 1 ≤ n) :
    integratedTreeComponentCount n 1 = 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h : treeComponentAbsentEdgeCount (m + 1) 1 = m := by
    rw [treeComponentAbsentEdgeCount_one]
    simp
  unfold integratedTreeComponentCount
  rw [h]
  have hm : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
  simp only [Nat.choose_one_right, Nat.factorial_zero, Nat.cast_one,
    Nat.sub_self, one_mul, Nat.factorial_succ]
  push_cast
  field_simp

/-- For `k = n` and every natural number `n`, `Iₙ,ₙ = n ^ (n - 2) · (n - 1)! · b! / (b + n)!`
with `b = binom(n, 2) - (n - 1)` (natural number subtraction). -/
theorem integratedTreeComponentCount_self (n : ℕ) :
    integratedTreeComponentCount n n =
      ((n ^ (n - 2) : ℕ) : ℝ) * (((n - 1).factorial : ℝ) *
        ((n.choose 2 - (n - 1)).factorial : ℝ) / ((n.choose 2 - (n - 1) + n).factorial : ℝ)) := by
  unfold integratedTreeComponentCount
  rw [treeComponentAbsentEdgeCount_self, Nat.choose_self, Nat.cast_one, one_mul]

/-- For `n < k`, `Iₙ,ₖ = 0`. -/
theorem integratedTreeComponentCount_eq_zero_of_lt {n k : ℕ} (h : n < k) :
    integratedTreeComponentCount n k = 0 := by
  simp [integratedTreeComponentCount, Nat.choose_eq_zero_of_lt h]

/-- For all natural numbers `n`, `k`, `Iₙ,ₖ ≥ 0`. -/
theorem integratedTreeComponentCount_nonneg (n k : ℕ) :
    0 ≤ integratedTreeComponentCount n k := by
  unfold integratedTreeComponentCount
  positivity

/-- For `1 ≤ k ≤ n`, `Iₙ,ₖ = (k ^ (k - 2) / k) · ∏_{i < k} (n - i) / (b + 1 + i)` with real
subtraction and division and `b = treeComponentAbsentEdgeCount n k`. -/
private theorem integratedTreeComponentCount_eq_prod {n k : ℕ} (hk : 1 ≤ k) (hnk : k ≤ n) :
    integratedTreeComponentCount n k =
      ((k ^ (k - 2) : ℕ) : ℝ) / (k : ℝ) *
        ∏ i ∈ Finset.range k, (((n : ℝ) - i) /
          (((treeComponentAbsentEdgeCount n k : ℕ) : ℝ) + 1 + i)) := by
  unfold integratedTreeComponentCount
  generalize treeComponentAbsentEdgeCount n k = b
  have hC : (n.choose k : ℝ) * (k.factorial : ℝ) = ∏ i ∈ Finset.range k, ((n : ℝ) - i) := by
    have h := Nat.descFactorial_eq_factorial_mul_choose n k
    rw [Nat.descFactorial_eq_prod_range] at h
    have h' := congrArg (Nat.cast : ℕ → ℝ) h
    rw [Nat.cast_prod, Nat.cast_mul] at h'
    rw [mul_comm, ← h']
    refine Finset.prod_congr rfl fun i hi => ?_
    have := Finset.mem_range.1 hi
    rw [Nat.cast_sub (by omega)]
  have hP : ((b + k).factorial : ℝ) =
      (b.factorial : ℝ) * ∏ i ∈ Finset.range k, ((b : ℝ) + 1 + i) := by
    have h := Nat.factorial_mul_ascFactorial b k
    rw [Nat.ascFactorial_eq_prod_range] at h
    have h' := congrArg (Nat.cast : ℕ → ℝ) h
    rw [Nat.cast_mul, Nat.cast_prod] at h'
    rw [← h']
    push_cast
    rfl
  have hkne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hP0 : ∏ i ∈ Finset.range k, ((b : ℝ) + 1 + i) ≠ 0 :=
    (Finset.prod_pos fun i _ => by positivity).ne'
  have hb0 : (b.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hk1 : (k.factorial : ℝ) = (k : ℝ) * ((k - 1).factorial : ℝ) := by
    rw [← Nat.cast_mul, Nat.mul_factorial_pred (by omega)]
  have hk1' : ((k - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [Finset.prod_div_distrib, ← hC, hP, hk1]
  field_simp

/-- For `1 ≤ k`, each ratio `(n - i) / (b + 1 + i)` with `b = treeComponentAbsentEdgeCount n k`
tends to `1 / k` as `n → ∞`. -/
private theorem tendsto_ratio (k : ℕ) (hk : 1 ≤ k) (i : ℕ) :
    Filter.Tendsto (fun n : ℕ => ((n : ℝ) - i) /
        (((treeComponentAbsentEdgeCount n k : ℕ) : ℝ) + 1 + i)) Filter.atTop
      (nhds (1 / (k : ℝ))) := by
  obtain ⟨d, hd⟩ : ∃ d : ℝ,
      d = ((k.choose 2 : ℕ) : ℝ) - (k : ℝ) * k - ((k : ℝ) - 1) + 1 + i := ⟨_, rfl⟩
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have h1 : Filter.Tendsto (fun n : ℕ => 1 / (n : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have hlim := (tendsto_const_nhds (x := (1 : ℝ)).sub (h1.const_mul (i : ℝ))).div
    ((tendsto_const_nhds (x := (k : ℝ))).add (h1.const_mul d)) (by simpa using hkpos.ne')
  simp only [mul_zero, sub_zero, add_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (max k 1)] with n hn
  have hnk : k ≤ n := le_trans (le_max_left _ _) hn
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hbcast : ((treeComponentAbsentEdgeCount n k : ℕ) : ℝ) =
      (k : ℝ) * n + (((k.choose 2 : ℕ) : ℝ) - (k : ℝ) * k - ((k : ℝ) - 1)) := by
    unfold treeComponentAbsentEdgeCount
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hnk, Nat.cast_sub (pred_le_choose_two k),
      Nat.cast_sub hk, Nat.cast_one]
    ring
  have e1 : (1 : ℝ) - (i : ℝ) * (1 / (n : ℝ)) = ((n : ℝ) - i) / n := by
    field_simp
  have e2 : (k : ℝ) + d * (1 / (n : ℝ)) = ((k : ℝ) * n + d) / n := by
    field_simp
  simp only [Pi.div_apply]
  rw [e1, e2, div_div_div_cancel_right₀ hn0, hbcast]
  congr 1
  rw [hd]
  ring

/-- For `1 ≤ k`, `k ^ (k - 2) / k · (1 / k) ^ k = 1 / k ^ 3` (real division, natural-number
power with truncated exponent). -/
private theorem tree_constant (k : ℕ) (hk : 1 ≤ k) :
    ((k ^ (k - 2) : ℕ) : ℝ) / (k : ℝ) * (1 / (k : ℝ)) ^ k = 1 / (k : ℝ) ^ 3 := by
  rcases (by omega : k = 1 ∨ 2 ≤ k) with rfl | h2
  · norm_num
  · obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
    have hm : ((m : ℝ) + 2) ≠ 0 := by positivity
    simp only [Nat.add_sub_cancel]
    push_cast
    rw [div_pow, one_pow, pow_add]
    field_simp

/-- For every `k ≥ 1`, `Iₙ,ₖ → 1 / k ^ 3` as `n → ∞` along the natural numbers (the number of
vertices `n` varies, the tree size `k` is fixed; real division). -/
theorem tendsto_integratedTreeComponentCount {k : ℕ} (hk : 1 ≤ k) :
    Filter.Tendsto (fun n : ℕ => integratedTreeComponentCount n k) Filter.atTop
      (nhds (1 / (k : ℝ) ^ 3)) := by
  have hprod := tendsto_finsetProd (Finset.range k) fun i _ => tendsto_ratio k hk i
  have hlim := hprod.const_mul (((k ^ (k - 2) : ℕ) : ℝ) / (k : ℝ))
  rw [Finset.prod_const, Finset.card_range, tree_constant k hk] at hlim
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop k] with n hn
  exact (integratedTreeComponentCount_eq_prod hk hn).symm

/-- Exact value `I₁,₁ = 1` of `integratedTreeComponentCount 1 1`,
obtained by evaluating the definition. -/
theorem integratedTreeComponentCount_one_one : integratedTreeComponentCount 1 1 = 1 := by
  norm_num [integratedTreeComponentCount, treeComponentAbsentEdgeCount, Nat.choose,
    Nat.factorial]

/-- Exact value `I₂,₁ = 1` of `integratedTreeComponentCount 2 1`,
obtained by evaluating the definition. -/
theorem integratedTreeComponentCount_two_one : integratedTreeComponentCount 2 1 = 1 := by
  norm_num [integratedTreeComponentCount, treeComponentAbsentEdgeCount, Nat.choose,
    Nat.factorial]

/-- Exact value `I₂,₂ = 1 / 2` of `integratedTreeComponentCount 2 2`,
obtained by evaluating the definition. -/
theorem integratedTreeComponentCount_two_two : integratedTreeComponentCount 2 2 = 1 / 2 := by
  norm_num [integratedTreeComponentCount, treeComponentAbsentEdgeCount, Nat.choose,
    Nat.factorial]

/-- Exact value `I₃,₁ = 1` of `integratedTreeComponentCount 3 1`,
obtained by evaluating the definition. -/
theorem integratedTreeComponentCount_three_one : integratedTreeComponentCount 3 1 = 1 := by
  norm_num [integratedTreeComponentCount, treeComponentAbsentEdgeCount, Nat.choose,
    Nat.factorial]

/-- Exact value `I₃,₂ = 1 / 4` of `integratedTreeComponentCount 3 2`,
obtained by evaluating the definition. -/
theorem integratedTreeComponentCount_three_two : integratedTreeComponentCount 3 2 = 1 / 4 := by
  norm_num [integratedTreeComponentCount, treeComponentAbsentEdgeCount, Nat.choose,
    Nat.factorial]

/-- Exact value `I₃,₃ = 1 / 4` of `integratedTreeComponentCount 3 3`,
obtained by evaluating the definition. -/
theorem integratedTreeComponentCount_three_three :
    integratedTreeComponentCount 3 3 = 1 / 4 := by
  norm_num [integratedTreeComponentCount, treeComponentAbsentEdgeCount, Nat.choose,
    Nat.factorial]

end TDA.Simplicial.Graph
