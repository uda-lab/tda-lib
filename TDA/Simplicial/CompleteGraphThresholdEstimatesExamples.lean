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

/-- The lower bound `-1` of `neg_one_le_integral_thresholdComponentExcess_top_sub_sum` is
attained. On the complete graph on two vertices with independent uniform `[0,1]` edge weights
every connected component of the threshold graph (edges of weight `≤ p`) is a tree and no
component has more than two vertices, so for `p ∈ [0,1]` the expected threshold component
excess is exactly `T₂,₁(p) + T₂,₂(p) - 1`. -/
theorem integral_thresholdComponentExcess_completeGraph_fin_two_sub_sum
    [Fintype (⊤ : SimpleGraph (Fin 2)).edgeSet] {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    ∫ ω, thresholdComponentExcess (⊤ : SimpleGraph (Fin 2)) ω p
          ∂uniformWeightMeasure (⊤ : SimpleGraph (Fin 2)).edgeSet -
        ∑ k ∈ Finset.Icc 1 2, expectedTreeComponentCount 2 k p = -1 := by
  have h := integral_thresholdComponentExcess_top_sub_sum_eq (V := Fin 2) 2 hp
  have hν : ∀ k ∈ Finset.Icc 1 2,
      ∫ ω, (nonTreeComponentCountOfSize
          (weightThresholdGraph (⊤ : SimpleGraph (Fin 2)) ω p) k : ℝ)
        ∂uniformWeightMeasure (⊤ : SimpleGraph (Fin 2)).edgeSet = 0 := by
    intro k hk
    refine le_antisymm ?_ (integral_nonneg fun ω => Nat.cast_nonneg _)
    refine (integral_nonTreeComponentCountOfSize_weightThresholdGraph_top_le k hp).trans_eq ?_
    obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.1 hk
    interval_cases k <;> simp [Nat.choose]
  rw [Fintype.card_fin] at h
  rw [h, Finset.sum_congr rfl hν]
  simp

/-- With `p = 1 / 2` in the previous identity and the values `T₂,₁(1/2) = 1`, `T₂,₂(1/2) = 1/2`:
the expected number of connected components minus one of the threshold graph at `1 / 2` of the
complete graph on two vertices is `1 / 2`. -/
example [Fintype (⊤ : SimpleGraph (Fin 2)).edgeSet] :
    ∫ ω, thresholdComponentExcess (⊤ : SimpleGraph (Fin 2)) ω (1 / 2)
        ∂uniformWeightMeasure (⊤ : SimpleGraph (Fin 2)).edgeSet = 1 / 2 := by
  have h := integral_thresholdComponentExcess_completeGraph_fin_two_sub_sum
    (p := 1 / 2) ⟨by norm_num, by norm_num⟩
  have hT : ∑ k ∈ Finset.Icc 1 2, expectedTreeComponentCount 2 k (1 / 2) = 3 / 2 := by
    simp [Finset.sum_Icc_succ_top, expectedTreeComponentCount, treeComponentAbsentEdgeCount,
      Nat.choose]
    norm_num
  linarith

end TDA.Simplicial.Graph.Examples
