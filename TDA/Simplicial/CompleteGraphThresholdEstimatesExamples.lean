import TDA.Simplicial.CompleteGraphThresholdEstimates

set_option autoImplicit false

namespace TDA.Simplicial.Graph.Examples

open MeasureTheory

/-- No connected graph on one or two vertices contains a cycle: the binomial factors
`binom(binom(1, 2), 1)` and `binom(binom(2, 2), 2)` vanish, so the constant of the non-tree
bound is `0` for `K = 2` and every real `A`. -/
theorem nonTreeComponentConstant_two (A : ℝ) : nonTreeComponentConstant A 2 = 0 := by
  simp [nonTreeComponentConstant, Finset.sum_Icc_succ_top, Nat.choose]

/-- The triangle is the only connected graph on three vertices that is not a tree:
`binom(binom(3, 2), 3) = 1`, so the constant of the non-tree bound for `K = 3` is `A ^ 3 / 3!`
for every real `A`. -/
theorem nonTreeComponentConstant_three (A : ℝ) : nonTreeComponentConstant A 3 = A ^ 3 / 6 := by
  simp [nonTreeComponentConstant, Finset.sum_Icc_succ_top, Nat.choose, Nat.factorial]

/-- On the complete graph on two vertices with independent uniform `[0,1]` edge weights, every
connected component of the threshold graph is a tree, and the compact threshold interval bound
with `K = 2` has no non-tree term: for `p ∈ [0,1]`, the expected threshold component excess
differs from `T₂,₁(p) + T₂,₂(p)` by at most `1 + 2 / 3`. -/
example [Fintype (⊤ : SimpleGraph (Fin 2)).edgeSet] {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    |∫ ω, thresholdComponentExcess (⊤ : SimpleGraph (Fin 2)) ω p
          ∂uniformWeightMeasure (⊤ : SimpleGraph (Fin 2)).edgeSet -
        ∑ k ∈ Finset.Icc 1 2, expectedTreeComponentCount 2 k p| ≤ 1 + 2 / 3 := by
  have h := abs_integral_thresholdComponentExcess_top_sub_sum_le_of_mul_le
    (V := Fin 2) 2 hp (A := 2) (by rw [Fintype.card_fin]; have := hp.2; push_cast; linarith)
  rw [Fintype.card_fin, nonTreeComponentConstant_two] at h
  norm_num at h ⊢
  exact h

end TDA.Simplicial.Graph.Examples
