import TDA.Simplicial.CompleteGraphThresholdEstimates
import TDA.Simplicial.GraphUniformExpectation
import Mathlib.Analysis.PSeries
import Mathlib.NumberTheory.LSeries.RiemannZeta

set_option autoImplicit false

/-!
# The ζ(3) limit for the complete graph with independent uniform edge weights

Let each edge of the complete graph on `n` vertices carry an independent uniform `[0,1]` weight
(`uniformWeightMeasure` on the edge subtype of `⊤ : SimpleGraph (Fin n)`). The expected weight
of Kruskal's minimum spanning tree and the expected sum of the finite degree-zero lifetimes of
the edge-weight filtration (on the weights clamped to `[0,1]`) both equal the component-count
oracle `componentCountOracle ⊤` for `n ≥ 1`. This oracle is the integral over the threshold
`p ∈ [0,1]` of the expected number of connected components of the threshold graph minus one.
Both expectations tend to `∑_{k ≥ 1} 1 / k ^ 3 = ζ(3)` as `n → ∞`, written with a natural-number
index as `∑' k : ℕ, 1 / ((k : ℝ) + 1) ^ 3`.

For natural numbers `n` and `k`, write `Iₙ,ₖ = integratedTreeComponentCount n k` for the
integral of `expectedTreeComponentCount n k` over `p ∈ [0,1]`. For `k ≥ 1`, this integrates
the expected number of `k`-vertex tree components in the threshold graph of the complete graph
on `n` vertices. Let `C(A, K) = nonTreeComponentConstant A K`. Splitting the threshold
interval at `p = A / n` and using the compact-interval bound on `[0, A / n]` and the exponential
tail on `[A / n, 1]` gives the following bounds for every real `A` with `40 ≤ A ≤ n` and every
natural number `K`.

* `|componentCountOracle ⊤ - ∑_{1 ≤ k ≤ n} Iₙ,ₖ| ≤ A (1 + C(A, K)) / n + A / (K + 1)
  + 6 e exp (-A / 3)`; the left side is the absolute value of the integral over `p ∈ [0,1]` of
  the expected number of non-tree components minus one;
* `∑_{K < k ≤ n} Iₙ,ₖ ≤ A / (K + 1) + 6 e exp (-A / 3)`.

For every `ε > 0`, choosing `A` and then `K₀` sufficiently large gives a size tail at most
`ε` for all `K ≥ K₀` and `n ≥ N`, where `N` is the ceiling of `A`. The full oracle remainder
`componentCountOracle ⊤ - ∑_{1 ≤ k ≤ n} Iₙ,ₖ` tends to zero as `n → ∞`.
Using `Iₙ,ₖ → 1 / k ^ 3` for each fixed `k ≥ 1` and the convergence of `∑ 1 / k ^ 3` gives the
limit.
-/

namespace TDA.Simplicial.Graph

open MeasureTheory Filter Topology TDA.Filtration TDA.Persistence

variable {V : Type*}

/-! ### The series `∑ 1 / (k + 1) ^ 3` -/

/-- The real series `∑_{k ≥ 0} 1 / (k + 1) ^ 3`, that is `∑_{k ≥ 1} 1 / k ^ 3` with the index
shifted by one, is summable. -/
theorem summable_one_div_succ_pow_three :
    Summable (fun k : ℕ => 1 / ((k : ℝ) + 1) ^ 3) := by
  have h := (Real.summable_one_div_nat_pow (p := 3)).2 (by norm_num)
  have h' := (summable_nat_add_iff 1).2 h
  simpa using h'

/-- For every natural number `K`, `∑_{1 ≤ k ≤ K} 1 / k ^ 3 = ∑_{0 ≤ k < K} 1 / (k + 1) ^ 3`:
the index shift between the sum over `Finset.Icc 1 K` and the partial sums of the series
indexed by `ℕ`. -/
theorem sum_Icc_one_div_pow_three_eq_sum_range (K : ℕ) :
    ∑ k ∈ Finset.Icc 1 K, 1 / (k : ℝ) ^ 3 = ∑ k ∈ Finset.range K, 1 / ((k : ℝ) + 1) ^ 3 := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_range_succ, ih]
    push_cast
    rfl

/-- The real number `∑' k : ℕ, 1 / (k + 1) ^ 3`, the sum of the summable series
`∑_{k ≥ 1} 1 / k ^ 3` with shifted index, is the value `ζ(3)` of the Riemann zeta function:
its coercion to `ℂ` equals `riemannZeta 3`. -/
theorem tsum_one_div_succ_pow_three_eq_riemannZeta :
    ((∑' k : ℕ, 1 / ((k : ℝ) + 1) ^ 3 : ℝ) : ℂ) = riemannZeta 3 := by
  have h := zeta_nat_eq_tsum_of_gt_one (k := 3) (by norm_num)
  have hs : Summable (fun n : ℕ => 1 / (n : ℂ) ^ 3) := by
    have := (Complex.summable_one_div_nat_cpow (p := 3)).2 (by norm_num)
    simpa using this
  rw [show (3 : ℂ) = ((3 : ℕ) : ℂ) by norm_num, h, hs.tsum_eq_zero_add, Complex.ofReal_tsum]
  simp

/-- The real number `∑' k : ℕ, 1 / (k + 1) ^ 3` is the real part of `riemannZeta 3`. -/
theorem tsum_one_div_succ_pow_three_eq_re_riemannZeta :
    ∑' k : ℕ, 1 / ((k : ℝ) + 1) ^ 3 = (riemannZeta 3).re := by
  rw [← tsum_one_div_succ_pow_three_eq_riemannZeta, Complex.ofReal_re]

/-! ### Integrated estimates -/

/-- **Uniform tail of the integrated tree counts.** For a natural number `n`, a real `A` with
`40 ≤ A ≤ n` and every natural number `K`, the integrals over `p ∈ [0,1]` of the expected
numbers of tree components with more than `K` vertices of the threshold graph of the complete
graph on `n` vertices satisfy
`∑_{K < k ≤ n} integratedTreeComponentCount n k ≤ A / (K + 1) + 6 * exp 1 * exp (-A / 3)`:
on `[0, A / n]` the expected number of components with more than `K` vertices is at most
`n / (K + 1)`, and on `[A / n, 1]` the exponential tail bound applies. -/
theorem sum_Ioc_integratedTreeComponentCount_le {n : ℕ} {A : ℝ} (hA : 40 ≤ A)
    (hAn : A ≤ n) (K : ℕ) :
    ∑ k ∈ Finset.Ioc K n, integratedTreeComponentCount n k ≤
      A / ((K : ℝ) + 1) + 6 * Real.exp 1 * Real.exp (-A / 3) := by
  have hn0 : (0 : ℝ) < n := by linarith
  set a : ℝ := A / n with ha
  have ha0 : 0 ≤ a := div_nonneg (by linarith) hn0.le
  have ha1 : a ≤ 1 := (div_le_one hn0).2 hAn
  have hna : (n : ℝ) * a = A := by rw [ha]; field_simp
  let t : ℝ → ℝ := fun p => ∑ k ∈ Finset.Ioc K n, expectedTreeComponentCount n k p
  have htc : Continuous t :=
    continuous_finsetSum _ fun k _ => continuous_expectedTreeComponentCount n k
  have hI : ∑ k ∈ Finset.Ioc K n, integratedTreeComponentCount n k =
      ∫ p in (0 : ℝ)..1, t p := by
    rw [intervalIntegral.integral_finsetSum fun k _ =>
      (continuous_expectedTreeComponentCount n k).intervalIntegrable _ _]
    exact Finset.sum_congr rfl fun k _ => (intervalIntegral_expectedTreeComponentCount n k).symm
  rw [hI, ← intervalIntegral.integral_add_adjacent_intervals (htc.intervalIntegrable 0 a)
    (htc.intervalIntegrable a 1)]
  have h1 : ∫ p in (0 : ℝ)..a, t p ≤ A / ((K : ℝ) + 1) := by
    calc ∫ p in (0 : ℝ)..a, t p ≤ ∫ _p in (0 : ℝ)..a, (n : ℝ) / ((K : ℝ) + 1) :=
          intervalIntegral.integral_mono_on ha0 (htc.intervalIntegrable 0 a)
            (continuous_const.intervalIntegrable _ _) fun p hp =>
              sum_Ioc_expectedTreeComponentCount_le n K ⟨hp.1, hp.2.trans ha1⟩
      _ = A / ((K : ℝ) + 1) := by
          rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, ← hna]
          ring
  have h2 : ∫ p in a..1, t p ≤ 6 * Real.exp 1 * Real.exp (-A / 3) := by
    calc ∫ p in a..1, t p
        ≤ ∫ p in a..1, 2 * Real.exp 1 * (n : ℝ) * Real.exp (-((n : ℝ) * p) / 3) :=
          intervalIntegral.integral_mono_on ha1 (htc.intervalIntegrable a 1)
            (Continuous.intervalIntegrable (by fun_prop) _ _) fun p hp => by
              have hp01 : p ∈ Set.Icc (0 : ℝ) 1 := ⟨ha0.trans hp.1, hp.2⟩
              have hx : 40 ≤ (n : ℝ) * p :=
                hA.trans (hna.symm.le.trans (mul_le_mul_of_nonneg_left hp.1 hn0.le))
              refine le_trans ?_ (sum_expectedTreeComponentCount_le_exp n hp01 hx)
              exact Finset.sum_le_sum_of_subset_of_nonneg
                (fun k hk => Finset.mem_Icc.2 ⟨by have := (Finset.mem_Ioc.1 hk).1; omega,
                  (Finset.mem_Ioc.1 hk).2⟩)
                fun k _ _ => expectedTreeComponentCount_nonneg n k hp01
      _ ≤ 6 * Real.exp 1 * Real.exp (-((n : ℝ) * a) / 3) := intervalIntegral_exp_tail_le n a
      _ = 6 * Real.exp 1 * Real.exp (-A / 3) := by rw [hna]
  linarith

/-- On a nonempty finite vertex type `V` with `n` vertices, the component-count oracle of the
complete graph minus `∑_{1 ≤ k ≤ n} integratedTreeComponentCount n k` is the integral over the
threshold `p ∈ [0,1]` of the expected number of connected components of the threshold graph
(independent uniform `[0,1]` edge weights, edges of weight `≤ p`) whose induced graph is not a
tree, minus one: the integrated non-tree-minus-one contribution. -/
theorem componentCountOracle_top_sub_sum_eq_intervalIntegral_nonTree [Fintype V] [Nonempty V]
    [Fintype (⊤ : SimpleGraph V).edgeSet] :
    (componentCountOracle (⊤ : SimpleGraph V) : ℝ) -
        ∑ k ∈ Finset.Icc 1 (Fintype.card V),
          integratedTreeComponentCount (Fintype.card V) k =
      ∫ p in (0 : ℝ)..1,
        (∑ k ∈ Finset.Icc 1 (Fintype.card V),
            ∫ ω, (nonTreeComponentCountOfSize
              (weightThresholdGraph (⊤ : SimpleGraph V) ω p) k : ℝ)
              ∂uniformWeightMeasure (⊤ : SimpleGraph V).edgeSet - 1) := by
  have hqc : Continuous fun p : ℝ =>
      Polynomial.eval₂ (algebraMap ℚ ℝ) p (componentCountPolynomial (⊤ : SimpleGraph V)) :=
    Polynomial.continuous_eval₂ _ _
  have hsc : Continuous fun p : ℝ =>
      ∑ k ∈ Finset.Icc 1 (Fintype.card V), expectedTreeComponentCount (Fintype.card V) k p :=
    continuous_finsetSum _ fun k _ => continuous_expectedTreeComponentCount _ k
  rw [← componentCountPolynomial_integral_eq_oracle,
    Finset.sum_congr rfl fun k _ =>
      (intervalIntegral_expectedTreeComponentCount (Fintype.card V) k).symm,
    ← intervalIntegral.integral_finsetSum fun k _ =>
      (continuous_expectedTreeComponentCount _ k).intervalIntegrable _ _,
    ← intervalIntegral.integral_sub (hqc.intervalIntegrable _ _) (hsc.intervalIntegrable _ _)]
  refine intervalIntegral.integral_congr fun p hp => ?_
  rw [Set.uIcc_of_le zero_le_one] at hp
  have h := integral_thresholdComponentExcess_top_sub_sum_eq (V := V) (Fintype.card V) hp
  rw [integral_thresholdComponentExcess_eq_eval_componentCountPolynomial ⊤ hp] at h
  simpa using h

/-- **Integrated non-tree-minus-one contribution.** On a nonempty finite vertex type `V` with
`n` vertices, for a real `A` with `40 ≤ A ≤ n` and every natural number `K`, the
component-count oracle of the complete graph (the integral over `p ∈ [0,1]` of the expected
number of connected components of the threshold graph minus one) differs from
`∑_{1 ≤ k ≤ n} integratedTreeComponentCount n k` by at most
`A * (1 + nonTreeComponentConstant A K) / n + A / (K + 1) + 6 * exp 1 * exp (-A / 3)`: the
compact-interval bound on `[0, A / n]` and the two exponential tails on `[A / n, 1]`. -/
theorem abs_componentCountOracle_top_sub_sum_integratedTreeComponentCount_le [Fintype V]
    [Nonempty V] {A : ℝ} (hA : 40 ≤ A) (hAn : A ≤ Fintype.card V) (K : ℕ) :
    |(componentCountOracle (⊤ : SimpleGraph V) : ℝ) -
        ∑ k ∈ Finset.Icc 1 (Fintype.card V),
          integratedTreeComponentCount (Fintype.card V) k| ≤
      A * (1 + nonTreeComponentConstant A K) / (Fintype.card V : ℝ) + A / ((K : ℝ) + 1) +
        6 * Real.exp 1 * Real.exp (-A / 3) := by
  classical
  have : Fintype (⊤ : SimpleGraph V).edgeSet := Fintype.ofFinite _
  have hn0 : (0 : ℝ) < Fintype.card V := Nat.cast_pos.2 Fintype.card_pos
  set a : ℝ := A / (Fintype.card V : ℝ) with ha
  have ha0 : 0 ≤ a := div_nonneg (by linarith) hn0.le
  have ha1 : a ≤ 1 := (div_le_one hn0).2 hAn
  have hna : (Fintype.card V : ℝ) * a = A := by rw [ha]; field_simp
  let q : ℝ → ℝ := fun p =>
    Polynomial.eval₂ (algebraMap ℚ ℝ) p (componentCountPolynomial (⊤ : SimpleGraph V))
  let s : ℝ → ℝ := fun p =>
    ∑ k ∈ Finset.Icc 1 (Fintype.card V), expectedTreeComponentCount (Fintype.card V) k p
  have hqc : Continuous q := Polynomial.continuous_eval₂ _ _
  have hsc : Continuous s :=
    continuous_finsetSum _ fun k _ => continuous_expectedTreeComponentCount _ k
  have hq : ∀ p ∈ Set.Icc (0 : ℝ) 1, q p =
      ∫ ω, thresholdComponentExcess (⊤ : SimpleGraph V) ω p
        ∂uniformWeightMeasure (⊤ : SimpleGraph V).edgeSet := fun p hp =>
    (integral_thresholdComponentExcess_eq_eval_componentCountPolynomial ⊤ hp).symm
  have hdc : Continuous fun p => q p - s p := hqc.sub hsc
  have hI : (componentCountOracle (⊤ : SimpleGraph V) : ℝ) -
      ∑ k ∈ Finset.Icc 1 (Fintype.card V),
        integratedTreeComponentCount (Fintype.card V) k =
      ∫ p in (0 : ℝ)..1, (q p - s p) := by
    rw [intervalIntegral.integral_sub (hqc.intervalIntegrable _ _) (hsc.intervalIntegrable _ _),
      componentCountPolynomial_integral_eq_oracle,
      intervalIntegral.integral_finsetSum fun k _ =>
        (continuous_expectedTreeComponentCount _ k).intervalIntegrable _ _]
    congr 1
    exact Finset.sum_congr rfl fun k _ =>
      (intervalIntegral_expectedTreeComponentCount _ k).symm
  rw [hI, ← intervalIntegral.integral_add_adjacent_intervals (hdc.intervalIntegrable 0 a)
    (hdc.intervalIntegrable a 1)]
  have h1 : |∫ p in (0 : ℝ)..a, (q p - s p)| ≤
      A * (1 + nonTreeComponentConstant A K) / (Fintype.card V : ℝ) + A / ((K : ℝ) + 1) := by
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := a)
      (C := 1 + (Fintype.card V : ℝ) / ((K : ℝ) + 1) + nonTreeComponentConstant A K)
      (f := fun p => q p - s p) (fun p hp => by
        rw [Set.uIoc_of_le ha0] at hp
        have hp01 : p ∈ Set.Icc (0 : ℝ) 1 := ⟨hp.1.le, hp.2.trans ha1⟩
        rw [Real.norm_eq_abs, hq p hp01]
        exact abs_integral_thresholdComponentExcess_top_sub_sum_card_le_of_mul_le K hp01
          ((mul_le_mul_of_nonneg_left hp.2 hn0.le).trans_eq hna))
    rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg ha0] at hb
    refine hb.trans_eq ?_
    have hK : ((K : ℝ) + 1) ≠ 0 := by positivity
    rw [ha]
    field_simp
    ring
  have h2 : |∫ p in a..1, (q p - s p)| ≤ 6 * Real.exp 1 * Real.exp (-A / 3) := by
    calc |∫ p in a..1, (q p - s p)| ≤ ∫ p in a..1, |q p - s p| := by
          simpa only [Real.norm_eq_abs] using
            intervalIntegral.norm_integral_le_integral_norm (f := fun p => q p - s p) ha1
      _ ≤ ∫ p in a..1, 2 * Real.exp 1 * (Fintype.card V : ℝ) *
            Real.exp (-((Fintype.card V : ℝ) * p) / 3) :=
          intervalIntegral.integral_mono_on ha1 (hdc.abs.intervalIntegrable _ _)
            (Continuous.intervalIntegrable (by fun_prop) _ _) fun p hp => by
              have hp01 : p ∈ Set.Icc (0 : ℝ) 1 := ⟨ha0.trans hp.1, hp.2⟩
              have hx : 40 ≤ (Fintype.card V : ℝ) * p :=
                hA.trans (hna.symm.le.trans (mul_le_mul_of_nonneg_left hp.1 hn0.le))
              have hq0 : 0 ≤ q p := by
                rw [hq p hp01]
                exact integral_thresholdComponentExcess_nonneg _ p
              have hq1 := integral_thresholdComponentExcess_top_le_exp (V := V) hp01 hx
              rw [← hq p hp01] at hq1
              have hs0 : 0 ≤ s p := Finset.sum_nonneg fun k _ =>
                expectedTreeComponentCount_nonneg _ k hp01
              have hs1 : s p ≤ _ := sum_expectedTreeComponentCount_le_exp _ hp01 hx
              rw [abs_le]
              constructor <;> linarith
      _ ≤ 6 * Real.exp 1 * Real.exp (-((Fintype.card V : ℝ) * a) / 3) :=
          intervalIntegral_exp_tail_le _ a
      _ = 6 * Real.exp 1 * Real.exp (-A / 3) := by rw [hna]
  calc |(∫ p in (0 : ℝ)..a, (q p - s p)) + ∫ p in a..1, (q p - s p)|
      ≤ |∫ p in (0 : ℝ)..a, (q p - s p)| + |∫ p in a..1, (q p - s p)| := abs_add_le _ _
    _ ≤ _ := by linarith

/-- **Uniform closeness to the truncated sum.** On a nonempty finite vertex type `V` with `n`
vertices, for a real `A` with `40 ≤ A ≤ n` and every natural number `K`, the component-count
oracle of the complete graph differs from `∑_{1 ≤ k ≤ K} integratedTreeComponentCount n k` by
at most
`A * (1 + nonTreeComponentConstant A K) / n + 2 * (A / (K + 1)) + 12 * exp 1 * exp (-A / 3)`. -/
theorem abs_componentCountOracle_top_sub_sum_Icc_integratedTreeComponentCount_le [Fintype V]
    [Nonempty V] {A : ℝ} (hA : 40 ≤ A) (hAn : A ≤ Fintype.card V) (K : ℕ) :
    |(componentCountOracle (⊤ : SimpleGraph V) : ℝ) -
        ∑ k ∈ Finset.Icc 1 K, integratedTreeComponentCount (Fintype.card V) k| ≤
      A * (1 + nonTreeComponentConstant A K) / (Fintype.card V : ℝ) +
        2 * (A / ((K : ℝ) + 1)) + 12 * Real.exp 1 * Real.exp (-A / 3) := by
  have h1 := abs_componentCountOracle_top_sub_sum_integratedTreeComponentCount_le hA hAn K
  have h2 := sum_Ioc_integratedTreeComponentCount_le hA hAn K
  have h3 : (0 : ℝ) ≤ ∑ k ∈ Finset.Ioc K (Fintype.card V),
      integratedTreeComponentCount (Fintype.card V) k :=
    Finset.sum_nonneg fun k _ => integratedTreeComponentCount_nonneg _ k
  have hsplit : ∑ k ∈ Finset.Icc 1 (Fintype.card V),
      integratedTreeComponentCount (Fintype.card V) k =
      ∑ k ∈ Finset.Icc 1 K, integratedTreeComponentCount (Fintype.card V) k +
        ∑ k ∈ Finset.Ioc K (Fintype.card V),
          integratedTreeComponentCount (Fintype.card V) k := by
    rcases le_total K (Fintype.card V) with hK | hK
    · rw [← Finset.sum_union]
      · congr 1
        ext k
        simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]
        omega
      · rw [Finset.disjoint_left]
        intro k hk hk'
        simp only [Finset.mem_Icc, Finset.mem_Ioc] at hk hk'
        omega
    · rw [Finset.Ioc_eq_empty (by omega), Finset.sum_empty, add_zero]
      refine Finset.sum_subset (Finset.Icc_subset_Icc_right hK) fun k hk hk' => ?_
      apply integratedTreeComponentCount_eq_zero_of_lt
      simp only [Finset.mem_Icc] at hk hk'
      omega
  rw [hsplit] at h1
  rw [abs_le] at h1 ⊢
  constructor <;> linarith [h1.1, h1.2]

/-! ### Limits -/

private theorem tendsto_const_mul_exp_neg_div_three (c : ℝ) :
    Tendsto (fun A : ℝ => c * Real.exp (-A / 3)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun A : ℝ => -A / 3) atTop atBot :=
    tendsto_neg_atTop_atBot.atBot_div_const (by norm_num)
  simpa using (Real.tendsto_exp_atBot.comp h1).const_mul c

private theorem tendsto_const_div_natCast_add_one (A : ℝ) :
    Tendsto (fun K : ℕ => A / ((K : ℝ) + 1)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)

/-- **The tail of the integrated tree counts vanishes uniformly.** For every `ε > 0` there are
natural numbers `K₀` and `N` such that for all `K ≥ K₀` and all `n ≥ N`,
`∑_{K < k ≤ n} integratedTreeComponentCount n k ≤ ε`. In particular
`lim_{K → ∞} limsup_{n → ∞} ∑_{k > K} Iₙ,ₖ = 0`. -/
theorem exists_forall_sum_Ioc_integratedTreeComponentCount_le {ε : ℝ} (hε : 0 < ε) :
    ∃ K₀ N : ℕ, ∀ K ≥ K₀, ∀ n ≥ N,
      ∑ k ∈ Finset.Ioc K n, integratedTreeComponentCount n k ≤ ε := by
  obtain ⟨A, hA40, hAε⟩ : ∃ A : ℝ, 40 ≤ A ∧ 6 * Real.exp 1 * Real.exp (-A / 3) < ε / 2 :=
    ((eventually_ge_atTop 40).and ((tendsto_const_mul_exp_neg_div_three _).eventually
      (gt_mem_nhds (by positivity)))).exists
  obtain ⟨K₀, hK₀⟩ : ∃ K₀ : ℕ, A / ((K₀ : ℝ) + 1) < ε / 2 :=
    ((tendsto_const_div_natCast_add_one A).eventually (gt_mem_nhds (by positivity))).exists
  refine ⟨K₀, ⌈A⌉₊, fun K hK n hn => ?_⟩
  have hAn : A ≤ n := (Nat.le_ceil A).trans (by exact_mod_cast hn)
  have h := sum_Ioc_integratedTreeComponentCount_le hA40 hAn K
  have hKK : A / ((K : ℝ) + 1) ≤ A / ((K₀ : ℝ) + 1) :=
    div_le_div_of_nonneg_left (by linarith) (by positivity)
      (by have : (K₀ : ℝ) ≤ K := by exact_mod_cast hK
          linarith)
  linarith

/-- **The integrated non-tree-minus-one contribution tends to zero.** As `n → ∞`, the
component-count oracle of the complete graph on `n + 1` vertices minus
`∑_{1 ≤ k ≤ n + 1} integratedTreeComponentCount (n + 1) k` tends to `0`. By
`componentCountOracle_top_sub_sum_eq_intervalIntegral_nonTree` this difference is the integral
over `p ∈ [0,1]` of the expected number of non-tree components of the threshold graph minus
one. -/
theorem tendsto_componentCountOracle_completeGraph_sub_sum_integratedTreeComponentCount :
    Tendsto (fun n : ℕ => (componentCountOracle (⊤ : SimpleGraph (Fin (n + 1))) : ℝ) -
      ∑ k ∈ Finset.Icc 1 (n + 1), integratedTreeComponentCount (n + 1) k) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨A, hA40, hAε⟩ : ∃ A : ℝ, 40 ≤ A ∧ 6 * Real.exp 1 * Real.exp (-A / 3) < ε / 3 :=
    ((eventually_ge_atTop 40).and ((tendsto_const_mul_exp_neg_div_three _).eventually
      (gt_mem_nhds (by positivity)))).exists
  obtain ⟨K, hKε⟩ : ∃ K : ℕ, A / ((K : ℝ) + 1) < ε / 3 :=
    ((tendsto_const_div_natCast_add_one A).eventually (gt_mem_nhds (by positivity))).exists
  have hn1 : Tendsto (fun n : ℕ => A * (1 + nonTreeComponentConstant A K) /
      (((n + 1 : ℕ) : ℝ))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  obtain ⟨N, hN⟩ := eventually_atTop.1
    ((eventually_ge_atTop ⌈A⌉₊).and
      (hn1.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ε / 3))))
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨hnA, hnε⟩ := hN n hn
  have hAn : A ≤ (Fintype.card (Fin (n + 1)) : ℝ) := by
    rw [Fintype.card_fin]
    exact (Nat.le_ceil A).trans (by exact_mod_cast hnA.trans (Nat.le_succ n))
  have hmain := abs_componentCountOracle_top_sub_sum_integratedTreeComponentCount_le
    (V := Fin (n + 1)) hA40 hAn K
  rw [Fintype.card_fin] at hmain
  rw [Real.dist_eq, sub_zero]
  linarith

/-- **The integrated non-tree-minus-one contribution tends to zero, in terms of the model.**
Let each edge of the complete graph on `n` vertices carry an independent uniform `[0,1]` weight
(`uniformWeightMeasure` on the edge subtype of `⊤ : SimpleGraph (Fin n)`, with the caller's
`Fintype` instances). As `n → ∞`, the integral over the threshold `p ∈ [0,1]` of the expected
number of connected components of the threshold graph (edges of weight `≤ p`) whose induced
graph is not a tree, minus one, tends to `0`. The subtraction of one is inside the integral
over the whole threshold interval. -/
theorem tendsto_intervalIntegral_nonTreeComponentCount_sub_one_completeGraph
    [∀ n : ℕ, Fintype (⊤ : SimpleGraph (Fin n)).edgeSet] :
    Tendsto (fun n : ℕ => ∫ p in (0 : ℝ)..1,
      (∑ k ∈ Finset.Icc 1 n,
          ∫ ω, (nonTreeComponentCountOfSize
            (weightThresholdGraph (⊤ : SimpleGraph (Fin n)) ω p) k : ℝ)
            ∂uniformWeightMeasure (⊤ : SimpleGraph (Fin n)).edgeSet - 1)) atTop (𝓝 0) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  refine tendsto_componentCountOracle_completeGraph_sub_sum_integratedTreeComponentCount.congr
    fun n => ?_
  have h := componentCountOracle_top_sub_sum_eq_intervalIntegral_nonTree (V := Fin (n + 1))
  rw [Fintype.card_fin] at h
  exact h

/-- **The component-count oracle of the complete graph tends to `ζ(3)`.** As `n → ∞`, the real
value of `componentCountOracle` of the complete graph on `n + 1` vertices tends to
`∑' k : ℕ, 1 / (k + 1) ^ 3 = ∑_{k ≥ 1} 1 / k ^ 3`. The vertex type is `Fin (n + 1)` because
the oracle is defined for nonempty vertex types. -/
theorem tendsto_componentCountOracle_completeGraph :
    Tendsto (fun n : ℕ => (componentCountOracle (⊤ : SimpleGraph (Fin (n + 1))) : ℝ)) atTop
      (𝓝 (∑' k : ℕ, 1 / ((k : ℝ) + 1) ^ 3)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨A, hA40, hAε⟩ : ∃ A : ℝ, 40 ≤ A ∧ 12 * Real.exp 1 * Real.exp (-A / 3) < ε / 5 :=
    ((eventually_ge_atTop 40).and ((tendsto_const_mul_exp_neg_div_three _).eventually
      (gt_mem_nhds (by positivity)))).exists
  have hK1 : Tendsto (fun K : ℕ => 2 * (A / ((K : ℝ) + 1))) atTop (𝓝 0) := by
    simpa using (tendsto_const_div_natCast_add_one A).const_mul 2
  have hK2 := summable_one_div_succ_pow_three.hasSum.tendsto_sum_nat
  obtain ⟨K, hKε1, hKε2⟩ : ∃ K : ℕ, 2 * (A / ((K : ℝ) + 1)) < ε / 5 ∧
      dist (∑ k ∈ Finset.range K, 1 / ((k : ℝ) + 1) ^ 3)
        (∑' k : ℕ, 1 / ((k : ℝ) + 1) ^ 3) < ε / 5 :=
    ((hK1.eventually (gt_mem_nhds (by positivity))).and
      (hK2.eventually (Metric.ball_mem_nhds _ (by positivity)))).exists
  have hn1 : Tendsto (fun n : ℕ => A * (1 + nonTreeComponentConstant A K) /
      (((n + 1 : ℕ) : ℝ))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  have hn2 : Tendsto (fun n : ℕ => ∑ k ∈ Finset.Icc 1 K,
      integratedTreeComponentCount (n + 1) k) atTop
      (𝓝 (∑ k ∈ Finset.Icc 1 K, 1 / (k : ℝ) ^ 3)) :=
    tendsto_finsetSum _ fun k hk =>
      (tendsto_integratedTreeComponentCount (Finset.mem_Icc.1 hk).1).comp
        (tendsto_add_atTop_nat 1)
  have hsum := sum_Icc_one_div_pow_three_eq_sum_range K
  obtain ⟨N, hN⟩ := eventually_atTop.1
    (((eventually_ge_atTop ⌈A⌉₊).and
      (hn1.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ε / 5)))).and
      (hn2.eventually (Metric.ball_mem_nhds _ (by positivity : (0 : ℝ) < ε / 5))))
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨⟨hnbig, hnε1⟩, hnε2⟩ := hN n hn
  have hAn : A ≤ (Fintype.card (Fin (n + 1)) : ℝ) := by
    rw [Fintype.card_fin]
    exact (Nat.le_ceil A).trans (by exact_mod_cast hnbig.trans (Nat.le_succ n))
  have hmain := abs_componentCountOracle_top_sub_sum_Icc_integratedTreeComponentCount_le
    (V := Fin (n + 1)) hA40 hAn K
  rw [Fintype.card_fin] at hmain
  rw [Real.dist_eq] at hnε2 hKε2 ⊢
  rw [hsum] at hnε2
  have habs := abs_sub_lt_iff.1 hnε2
  have habs2 := abs_sub_lt_iff.1 hKε2
  rw [abs_le] at hmain
  rw [abs_sub_lt_iff]
  constructor <;> linarith [hmain.1, hmain.2]

/-- **Frieze's `ζ(3)` limit for the expected minimum spanning tree weight.** Let each edge of
the complete graph on `n` vertices carry an independent uniform `[0,1]` weight: the weights
have the law `uniformWeightMeasure` on the edge subtype of `⊤ : SimpleGraph (Fin n)`, with the
caller's `Fintype` instances on these edge subtypes. As `n → ∞`, the expected weight of
Kruskal's minimum spanning tree tends to `∑' k : ℕ, 1 / (k + 1) ^ 3`, that is
`∑_{k ≥ 1} 1 / k ^ 3 = ζ(3)`. Tied weights are allowed and no hypothesis is made on the
weights beyond their law. The value of the sequence at `n = 0` (the empty graph) does not
affect the limit; for `n ≥ 1` the term is `componentCountOracle ⊤`. -/
theorem tendsto_integral_mst_weight_completeGraph
    [∀ n : ℕ, Fintype (⊤ : SimpleGraph (Fin n)).edgeSet] :
    Tendsto (fun n : ℕ =>
      ∫ ω, spanningTreeWeight (⊤ : SimpleGraph (Fin n)) ω (kruskalGraph ⊤ ω)
        ∂uniformWeightMeasure (⊤ : SimpleGraph (Fin n)).edgeSet) atTop
      (𝓝 (∑' k : ℕ, 1 / ((k : ℝ) + 1) ^ 3)) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  refine tendsto_componentCountOracle_completeGraph.congr fun n => ?_
  exact (integral_mst_weight_eq_componentCountOracle (⊤ : SimpleGraph (Fin (n + 1)))
    SimpleGraph.connected_top).symm

/-- **The `ζ(3)` limit for the expected sum of finite `H₀` lifetimes.** Let each edge of the
complete graph on `n` vertices carry an independent uniform `[0,1]` weight
(`uniformWeightMeasure` on the edge subtype of `⊤ : SimpleGraph (Fin n)`, with the caller's
`Fintype` instances), all vertices being born at zero. As `n → ∞`, the expected sum of the
finite degree-zero lifetimes over a field `k` of the edge-weight filtration, evaluated on the
weights clamped to `[0,1]` (which equal the sampled weights almost surely), tends to
`∑' j : ℕ, 1 / (j + 1) ^ 3`, that is `∑_{j ≥ 1} 1 / j ^ 3 = ζ(3)`. The field `k` lives in
`Type`, the universe of the vertex types `Fin n`, as in
`integral_totalPersistence_one_eq_componentCountOracle`. The value of the sequence at `n = 0`
does not affect the limit. -/
theorem tendsto_integral_totalPersistence_one_completeGraph (k : Type) [Field k]
    [∀ n : ℕ, Fintype (⊤ : SimpleGraph (Fin n)).edgeSet]
    [∀ n : ℕ, Fintype (TDA.Simplicial.TotalFace (complex (⊤ : SimpleGraph (Fin n))))] :
    Tendsto (fun n : ℕ =>
      ∫ ω, Diagram.totalPersistence 1
          (dgm k (edgeSetWeightFilter (⊤ : SimpleGraph (Fin n)) (clampUnitWeight ω)
            (clampUnitWeight_nonneg ω)) 0)
        ∂uniformWeightMeasure (⊤ : SimpleGraph (Fin n)).edgeSet) atTop
      (𝓝 (∑' j : ℕ, 1 / ((j : ℝ) + 1) ^ 3)) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  refine tendsto_componentCountOracle_completeGraph.congr fun n => ?_
  exact (integral_totalPersistence_one_eq_componentCountOracle k
    (⊤ : SimpleGraph (Fin (n + 1))) SimpleGraph.connected_top).symm

/-- The limit of `tendsto_integral_mst_weight_completeGraph` stated with mathlib's Riemann zeta
function: the expected minimum spanning tree weight of the complete graph on `n` vertices with
independent uniform `[0,1]` edge weights tends to the real part of `riemannZeta 3`, which is
the real number `∑' k : ℕ, 1 / (k + 1) ^ 3`
(`tsum_one_div_succ_pow_three_eq_re_riemannZeta`). -/
theorem tendsto_integral_mst_weight_completeGraph_riemannZeta
    [∀ n : ℕ, Fintype (⊤ : SimpleGraph (Fin n)).edgeSet] :
    Tendsto (fun n : ℕ =>
      ∫ ω, spanningTreeWeight (⊤ : SimpleGraph (Fin n)) ω (kruskalGraph ⊤ ω)
        ∂uniformWeightMeasure (⊤ : SimpleGraph (Fin n)).edgeSet) atTop
      (𝓝 (riemannZeta 3).re) := by
  rw [← tsum_one_div_succ_pow_three_eq_re_riemannZeta]
  exact tendsto_integral_mst_weight_completeGraph

/-- The limit of `tendsto_integral_totalPersistence_one_completeGraph` stated with mathlib's
Riemann zeta function: the expected sum of the finite degree-zero lifetimes tends to the real
part of `riemannZeta 3`, which is the real number `∑' j : ℕ, 1 / (j + 1) ^ 3`
(`tsum_one_div_succ_pow_three_eq_re_riemannZeta`). -/
theorem tendsto_integral_totalPersistence_one_completeGraph_riemannZeta (k : Type) [Field k]
    [∀ n : ℕ, Fintype (⊤ : SimpleGraph (Fin n)).edgeSet]
    [∀ n : ℕ, Fintype (TDA.Simplicial.TotalFace (complex (⊤ : SimpleGraph (Fin n))))] :
    Tendsto (fun n : ℕ =>
      ∫ ω, Diagram.totalPersistence 1
          (dgm k (edgeSetWeightFilter (⊤ : SimpleGraph (Fin n)) (clampUnitWeight ω)
            (clampUnitWeight_nonneg ω)) 0)
        ∂uniformWeightMeasure (⊤ : SimpleGraph (Fin n)).edgeSet) atTop
      (𝓝 (riemannZeta 3).re) := by
  rw [← tsum_one_div_succ_pow_three_eq_re_riemannZeta]
  exact tendsto_integral_totalPersistence_one_completeGraph k

end TDA.Simplicial.Graph
