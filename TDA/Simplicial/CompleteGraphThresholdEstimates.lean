import TDA.Simplicial.CompleteGraphComponentBounds
import TDA.Simplicial.TreeComponentEstimates

set_option autoImplicit false

/-!
# Uniform threshold estimates for the expected component excess of a complete graph

Let the edges of the complete graph on a finite vertex type `V` with `n` vertices carry
independent uniform `[0,1]` weights (`uniformWeightMeasure` on the edge subtype of
`⊤ : SimpleGraph V`), and for `p ∈ [0,1]` let the threshold graph keep all vertices and the
edges of weight `≤ p`. Write `h(p)` for the expected threshold component excess, the expected
number of connected components minus one, `Tₙ,ₖ(p) = expectedTreeComponentCount n k p` for the
expected number of `k`-vertex tree components, and `x = n p` for the rescaled threshold. With
`Hₙ(x) = h(x / n) / n` and `Sₙ(x) = (∑_{1 ≤ k ≤ n} Tₙ,ₖ(x / n)) / n`, the estimates are:

* compact threshold interval: for `x ≤ A`,
  `|h(p) - ∑_{1 ≤ k ≤ K} Tₙ,ₖ(p)| ≤ 1 + n / (K + 1) + C(A, K)` with
  `C(A, K) = nonTreeComponentConstant A K`, that is
  `|Hₙ - Sₙ,≤K| ≤ 1 / n + 1 / (K + 1) + C(A, K) / n`; the same bound holds for
  `|h(p) - ∑_{1 ≤ k ≤ n} Tₙ,ₖ(p)|`, that is for `|Hₙ - Sₙ|`;
* uniform threshold tail: for `x ≥ 40`, `h(p) ≤ 2 e n exp (-x / 3)` and
  `∑_{1 ≤ k ≤ n} Tₙ,ₖ(p) ≤ 2 e n exp (-x / 3)`, that is `Hₙ, Sₙ ≤ 2 e exp (-x / 3)`.

The subtraction of one in `h` is kept at every threshold.
-/

namespace TDA.Simplicial.Graph

open MeasureTheory

variable {V : Type*}

/-- **Compact threshold interval.** Let the edges of the complete graph on a finite vertex type
`V` with `n` vertices carry independent uniform `[0,1]` weights, let `p ∈ [0,1]` (endpoints
included), `K` a natural number and `A` a real number with `n p ≤ A`. The expected threshold
component excess (number of connected components of the threshold graph, edges of weight
`≤ p`, minus one) differs from `∑_{1 ≤ k ≤ K} expectedTreeComponentCount n k p` by at most
`1 + n / (K + 1) + nonTreeComponentConstant A K`, where
`nonTreeComponentConstant A K = ∑_{1 ≤ k ≤ K} binom(binom(k, 2), k) A ^ k / k!` does not depend
on `n`. -/
theorem abs_integral_thresholdComponentExcess_top_sub_sum_le_of_mul_le [Fintype V]
    [Fintype (⊤ : SimpleGraph V).edgeSet] (K : ℕ) {p A : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hA : (Fintype.card V : ℝ) * p ≤ A) :
    |∫ ω, thresholdComponentExcess (⊤ : SimpleGraph V) ω p
          ∂uniformWeightMeasure (⊤ : SimpleGraph V).edgeSet -
        ∑ k ∈ Finset.Icc 1 K, expectedTreeComponentCount (Fintype.card V) k p| ≤
      1 + (Fintype.card V : ℝ) / ((K : ℝ) + 1) + nonTreeComponentConstant A K :=
  (abs_integral_thresholdComponentExcess_top_sub_sum_le K hp).trans (by
    have h := sum_choose_mul_choose_mul_pow_le_nonTreeComponentConstant (Fintype.card V) K
      hp.1 hA
    linarith)

/-- **Compact threshold interval, tree components of all sizes.** With the notation of
`abs_integral_thresholdComponentExcess_top_sub_sum_le_of_mul_le`, for `p ∈ [0,1]`, every
natural number `K` and `n p ≤ A`, the expected threshold component excess differs from the
expected number `∑_{1 ≤ k ≤ n} expectedTreeComponentCount n k p` of tree components of all
sizes by at most the same bound `1 + n / (K + 1) + nonTreeComponentConstant A K`. -/
theorem abs_integral_thresholdComponentExcess_top_sub_sum_card_le_of_mul_le [Fintype V]
    [Fintype (⊤ : SimpleGraph V).edgeSet] (K : ℕ) {p A : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hA : (Fintype.card V : ℝ) * p ≤ A) :
    |∫ ω, thresholdComponentExcess (⊤ : SimpleGraph V) ω p
          ∂uniformWeightMeasure (⊤ : SimpleGraph V).edgeSet -
        ∑ k ∈ Finset.Icc 1 (Fintype.card V),
          expectedTreeComponentCount (Fintype.card V) k p| ≤
      1 + (Fintype.card V : ℝ) / ((K : ℝ) + 1) + nonTreeComponentConstant A K :=
  (abs_integral_thresholdComponentExcess_top_sub_sum_card_le K hp).trans (by
    have h := sum_choose_mul_choose_mul_pow_le_nonTreeComponentConstant (Fintype.card V) K
      hp.1 hA
    linarith)

/-- **Compact threshold interval, normalized.** With the notation of
`abs_integral_thresholdComponentExcess_top_sub_sum_le_of_mul_le` and a nonempty vertex type,
dividing by the number `n` of vertices: the normalized expected threshold component excess
differs from the normalized truncated tree count by at most
`1 / n + 1 / (K + 1) + nonTreeComponentConstant A K / n`, for `p ∈ [0,1]` and `n p ≤ A`. -/
theorem abs_integral_thresholdComponentExcess_top_sub_sum_div_card_le [Fintype V] [Nonempty V]
    [Fintype (⊤ : SimpleGraph V).edgeSet] (K : ℕ) {p A : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hA : (Fintype.card V : ℝ) * p ≤ A) :
    |∫ ω, thresholdComponentExcess (⊤ : SimpleGraph V) ω p
          ∂uniformWeightMeasure (⊤ : SimpleGraph V).edgeSet -
        ∑ k ∈ Finset.Icc 1 K, expectedTreeComponentCount (Fintype.card V) k p| /
        (Fintype.card V : ℝ) ≤
      1 / (Fintype.card V : ℝ) + 1 / ((K : ℝ) + 1) +
        nonTreeComponentConstant A K / (Fintype.card V : ℝ) := by
  have hn : (0 : ℝ) < Fintype.card V := Nat.cast_pos.2 Fintype.card_pos
  rw [div_le_iff₀ hn]
  have h := abs_integral_thresholdComponentExcess_top_sub_sum_le_of_mul_le K hp hA
  have hK : ((K : ℝ) + 1) ≠ 0 := by positivity
  have hmul : (1 / (Fintype.card V : ℝ) + 1 / ((K : ℝ) + 1) +
      nonTreeComponentConstant A K / (Fintype.card V : ℝ)) * (Fintype.card V : ℝ) =
      1 + (Fintype.card V : ℝ) / ((K : ℝ) + 1) + nonTreeComponentConstant A K := by
    field_simp
  rw [hmul]
  exact h

/-- **Uniform threshold tail of the expected component excess.** Let the edges of the complete
graph on a finite vertex type `V` with `n` vertices carry independent uniform `[0,1]` weights
and let `p ∈ [0,1]` (endpoints included) with `40 ≤ n p`. The expected threshold component
excess (number of connected components of the threshold graph, edges of weight `≤ p`, minus
one) is at most `2 * exp 1 * n * exp (-(n p) / 3)`. No lower bound on `n` is assumed. -/
theorem integral_thresholdComponentExcess_top_le_exp [Fintype V]
    [Fintype (⊤ : SimpleGraph V).edgeSet] {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hx : 40 ≤ (Fintype.card V : ℝ) * p) :
    ∫ ω, thresholdComponentExcess (⊤ : SimpleGraph V) ω p
        ∂uniformWeightMeasure (⊤ : SimpleGraph V).edgeSet ≤
      2 * Real.exp 1 * (Fintype.card V : ℝ) *
        Real.exp (-((Fintype.card V : ℝ) * p) / 3) :=
  (integral_thresholdComponentExcess_top_le_sum hp).trans
    (sum_filter_choose_mul_treeCount_mul_pow_le_exp _ hp hx)

/-- **Uniform threshold tail, normalized.** Give the edges of the complete graph on a finite
vertex type `V` independent uniform `[0,1]` weights. For `p ∈ [0,1]` and `40 ≤ n p`, where `n`
is the vertex count, the expected threshold component excess divided by `n` belongs to
`[0, 2 * exp 1 * exp (-(n p) / 3)]`. The threshold bound forces `n > 0`. -/
theorem integral_thresholdComponentExcess_top_div_card_mem_Icc [Fintype V]
    [Fintype (⊤ : SimpleGraph V).edgeSet] {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hx : 40 ≤ (Fintype.card V : ℝ) * p) :
    (∫ ω, thresholdComponentExcess (⊤ : SimpleGraph V) ω p
        ∂uniformWeightMeasure (⊤ : SimpleGraph V).edgeSet) / (Fintype.card V : ℝ) ∈
      Set.Icc (0 : ℝ) (2 * Real.exp 1 * Real.exp (-((Fintype.card V : ℝ) * p) / 3)) := by
  have hn : (0 : ℝ) < Fintype.card V :=
    lt_of_lt_of_le (by norm_num)
      (hx.trans (mul_le_of_le_one_right (Nat.cast_nonneg _) hp.2))
  have : Nonempty V := Fintype.card_pos_iff.1 (Nat.cast_pos.1 hn)
  refine ⟨div_nonneg (integral_thresholdComponentExcess_nonneg _ p) hn.le, ?_⟩
  rw [div_le_iff₀ hn]
  have h := integral_thresholdComponentExcess_top_le_exp hp hx
  linarith

/-- **Uniform threshold tail of the tree counts, normalized.** For every natural number `n`,
`p ∈ [0,1]` and `40 ≤ n p` (which force `n ≥ 40`), the sum over `1 ≤ k ≤ n` of
`expectedTreeComponentCount n k p` divided by `n` lies between `0` and
`2 * exp 1 * exp (-(n p) / 3)`. -/
theorem sum_expectedTreeComponentCount_div_mem_Icc (n : ℕ) {p : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (hx : 40 ≤ (n : ℝ) * p) :
    (∑ k ∈ Finset.Icc 1 n, expectedTreeComponentCount n k p) / (n : ℝ) ∈
      Set.Icc (0 : ℝ) (2 * Real.exp 1 * Real.exp (-((n : ℝ) * p) / 3)) := by
  have hn' : (0 : ℝ) < n :=
    lt_of_lt_of_le (by norm_num) (hx.trans (mul_le_of_le_one_right (Nat.cast_nonneg n) hp.2))
  refine ⟨div_nonneg (Finset.sum_nonneg fun k _ => expectedTreeComponentCount_nonneg n k hp)
    hn'.le, ?_⟩
  rw [div_le_iff₀ hn']
  have h := sum_expectedTreeComponentCount_le_exp n hp hx
  linarith

end TDA.Simplicial.Graph
