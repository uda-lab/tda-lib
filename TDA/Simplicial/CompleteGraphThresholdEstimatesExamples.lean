import Init.Core
import Init.Data.Cast
import Init.Data.Nat.Basic
import Init.Data.Order.Lemmas
import Init.Data.Zero
import Init.Prelude
import Init.SimpLemmas
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.DivInvMonoid
import Mathlib.Algebra.Group.Monoid
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Order.Group.Nat
import Mathlib.Algebra.Order.Monoid.Defs
import Mathlib.Algebra.Order.Star.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Order.ZeroLEOne
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Nat
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Order.Lattice
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Basic.Real.Star
import Mathlib.Basic.SetLike.Basic
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.Empty
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Cast.Order.Basic
import Mathlib.Data.Nat.Cast.Order.Ring
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Init
import Mathlib.Data.Set.CoeSort
import Mathlib.Data.Set.Defs
import Mathlib.Data.Sym.Sym2
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.Order.Basic
import Mathlib.Order.BooleanAlgebra.Defs
import Mathlib.Order.CompleteBooleanAlgebra
import Mathlib.Order.Defs.PartialOrder
import Mathlib.Order.Interval.Finset.Basic
import Mathlib.Order.Interval.Finset.Defs
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.Interval.Set.Defs
import Mathlib.Order.Notation
import Mathlib.Order.RelClasses
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Basic
import Mathlib.Tactic.NormNum.Result
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Topology.UniformSpace.Defs
import TDA.Simplicial.CompleteGraphComponentBounds
import TDA.Simplicial.CompleteGraphThresholdEstimates
import TDA.Simplicial.GraphComponentSize
import TDA.Simplicial.GraphKruskal
import TDA.Simplicial.GraphKruskalIntegral
import TDA.Simplicial.TreeComponentEstimates
import TDA.Simplicial.TreeComponentIntegral
import TDA.Simplicial.UniformThresholdPattern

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

example {V : Type*} [Fintype V] [Fintype (⊤ : SimpleGraph V).edgeSet]
    {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (hx : 40 ≤ (Fintype.card V : ℝ) * p) :
    (∫ ω, thresholdComponentExcess (⊤ : SimpleGraph V) ω p
        ∂uniformWeightMeasure (⊤ : SimpleGraph V).edgeSet) / (Fintype.card V : ℝ) ∈
      Set.Icc (0 : ℝ) (2 * Real.exp 1 * Real.exp (-((Fintype.card V : ℝ) * p) / 3)) :=
  integral_thresholdComponentExcess_top_div_card_mem_Icc hp hx

example :
    (∫ p : ℝ in (1 / 2)..1, ∫ ω, thresholdComponentExcess (⊤ : SimpleGraph (Fin 100)) ω p
        ∂uniformWeightMeasure (⊤ : SimpleGraph (Fin 100)).edgeSet) ≤
      6 * Real.exp 1 * Real.exp (-(50 : ℝ) / 3) := by
  let G : SimpleGraph (Fin 100) := ⊤
  calc
    _ ≤ ∫ p : ℝ in (1 / 2)..1, 2 * Real.exp 1 * (100 : ℝ) * Real.exp (-(100 * p) / 3) := by
      refine intervalIntegral.integral_mono_on (by norm_num)
        (intervalIntegrable_integral_thresholdComponentExcess G (by norm_num) (by norm_num) le_rfl)
        (Continuous.intervalIntegrable (by fun_prop) _ _) ?_
      intro p hp
      have hp01 : p ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hp.1], hp.2⟩
      have hx : 40 ≤ (Fintype.card (Fin 100) : ℝ) * p := by
        norm_num only [Fintype.card_fin, Nat.cast_ofNat]
        linarith [hp.1]
      have h := (integral_thresholdComponentExcess_top_div_card_mem_Icc hp01 hx).2
      norm_num only [Fintype.card_fin, Nat.cast_ofNat] at h
      simpa only [mul_assoc, mul_left_comm, mul_comm] using
        (div_le_iff₀ (by norm_num : (0 : ℝ) < 100)).mp h
    _ ≤ _ := by
      convert intervalIntegral_exp_tail_le 100 (1 / 2) using 1
      norm_num

end TDA.Simplicial.Graph.Examples
