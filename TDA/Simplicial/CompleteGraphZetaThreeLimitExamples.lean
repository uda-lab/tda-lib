import Batteries.Logic
import Init.Core
import Init.Data.Cast
import Init.Data.Int.Basic
import Init.Data.Nat.Basic
import Init.Data.NeZero
import Init.Data.Zero
import Init.Prelude
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.DivInvMonoid
import Mathlib.Algebra.Group.Monoid
import Mathlib.Algebra.Group.Semigroup
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.NeZero
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Algebra.NeZero
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Order.Group.Defs
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Algebra.Order.GroupWithZero.Defs
import Mathlib.Algebra.Order.Monoid.Defs
import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Nat
import Mathlib.AlgebraicTopology.SimplicialComplex.Basic
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Order.Lattice
import Mathlib.Basic.Finite.Defs
import Mathlib.Basic.Real.Basic
import Mathlib.Basic.SetLike.Basic
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.Empty
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finset.Range
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Cast.Order.Basic
import Mathlib.Data.Nat.Cast.Order.Ring
import Mathlib.Data.Nat.Init
import Mathlib.Order.BooleanAlgebra.Defs
import Mathlib.Order.CompleteBooleanAlgebra
import Mathlib.Order.Defs.LinearOrder
import Mathlib.Order.Defs.PartialOrder
import Mathlib.Order.Notation
import Mathlib.Tactic.CancelDenoms.Core
import Mathlib.Tactic.FieldSimp.Lemmas
import Mathlib.Tactic.Linarith.Lemmas
import Mathlib.Tactic.Linarith.Preprocessing
import Mathlib.Tactic.NormNum.Basic
import Mathlib.Tactic.NormNum.BigOperators
import Mathlib.Tactic.NormNum.Eq
import Mathlib.Tactic.NormNum.Ineq
import Mathlib.Tactic.NormNum.Inv
import Mathlib.Tactic.NormNum.Pow
import Mathlib.Tactic.NormNum.Result
import Mathlib.Tactic.Positivity.Core
import Mathlib.Tactic.Ring.Basic
import Mathlib.Tactic.Ring.Common
import Mathlib.Topology.Algebra.InfiniteSum.Defs
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.SummationFilter
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Topology.UniformSpace.Defs
import TDA.Simplicial.Bridge
import TDA.Simplicial.CompleteGraphZetaThreeLimit
import TDA.Simplicial.GraphH0
import TDA.Simplicial.GraphUniformExpectationExamples

set_option autoImplicit false

namespace TDA.Simplicial.Graph.Examples

open MeasureTheory Filter _root_.Topology TDA.Filtration TDA.Persistence

/-- The limit value `∑' k : ℕ, 1 / (k + 1) ^ 3` is at least its first two terms `1 + 1 / 8`.
In particular it starts at `k = 1` of `∑ 1 / k ^ 3` (the term `1`), and it exceeds the exact
finite expectations `0`, `1 / 2` and `3 / 4` of the complete graphs on one, two and three
vertices. -/
theorem nine_eighths_le_tsum_one_div_succ_pow_three :
    (9 / 8 : ℝ) ≤ ∑' k : ℕ, 1 / ((k : ℝ) + 1) ^ 3 := by
  have h := summable_one_div_succ_pow_three.sum_le_tsum (Finset.range 2)
    (fun k _ => by positivity)
  have h2 : ∑ k ∈ Finset.range 2, 1 / ((k : ℝ) + 1) ^ 3 = 9 / 8 := by
    norm_num [Finset.sum_range_succ]
  linarith

private theorem one_div_succ_pow_three_le_sub {m : ℝ} (hm : 1 ≤ m) :
    1 / (m + 1) ^ 3 ≤ 1 / (2 * m * (m + 1)) - 1 / (2 * (m + 1) * (m + 2)) := by
  have h : 1 / (2 * m * (m + 1)) - 1 / (2 * (m + 1) * (m + 2)) = 1 / (m * (m + 1) * (m + 2)) := by
    field_simp
    ring
  rw [h]
  exact one_div_le_one_div_of_le (by positivity) (by nlinarith)

private theorem sum_range_succ_one_div_succ_pow_three_le (N : ℕ) :
    ∑ k ∈ Finset.range (N + 1), 1 / ((k : ℝ) + 1) ^ 3 ≤
      5 / 4 - 1 / (2 * ((N : ℝ) + 1) * ((N : ℝ) + 2)) := by
  induction N with
  | zero => norm_num
  | succ N ih =>
    rw [Finset.sum_range_succ]
    have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    have hstep := one_div_succ_pow_three_le_sub (m := (N : ℝ) + 1) (by linarith)
    push_cast at hstep ⊢
    have e1 : (N : ℝ) + 1 + 1 = (N : ℝ) + 2 := by ring
    have e2 : (N : ℝ) + 1 + 2 = (N : ℝ) + 3 := by ring
    rw [e1, e2] at hstep ⊢
    linarith

/-- The limit value `∑' k : ℕ, 1 / (k + 1) ^ 3` is at most `5 / 4`: for `k ≥ 1`,
`1 / (k + 1) ^ 3 ≤ 1 / (2 k (k + 1)) - 1 / (2 (k + 1) (k + 2))`, and the telescoping sum of the
right-hand sides is `1 / 4`. With `nine_eighths_le_tsum_one_div_succ_pow_three` the value lies
in `[9 / 8, 5 / 4]`, which excludes a shifted start of the series and the exponent `2`. -/
theorem tsum_one_div_succ_pow_three_le_five_fourths :
    ∑' k : ℕ, 1 / ((k : ℝ) + 1) ^ 3 ≤ 5 / 4 := by
  refine summable_one_div_succ_pow_three.tsum_le_of_sum_range_le fun n => ?_
  rcases n with _ | N
  · norm_num
  · have h := sum_range_succ_one_div_succ_pow_three_le N
    have hpos : (0 : ℝ) ≤ 1 / (2 * ((N : ℝ) + 1) * ((N : ℝ) + 2)) := by positivity
    linarith

/-- The exact expected minimum spanning tree weight `3 / 4` of the complete graph on three
vertices with independent uniform `[0,1]` edge weights is below the limit value
`∑' k : ℕ, 1 / (k + 1) ^ 3` of `tendsto_integral_mst_weight_completeGraph`. -/
example [Fintype (⊤ : SimpleGraph (Fin 3)).edgeSet] :
    ∫ ω, spanningTreeWeight (⊤ : SimpleGraph (Fin 3)) ω (kruskalGraph ⊤ ω)
        ∂uniformWeightMeasure (⊤ : SimpleGraph (Fin 3)).edgeSet <
      ∑' k : ℕ, 1 / ((k : ℝ) + 1) ^ 3 := by
  rw [integral_mst_weight_completeGraph_fin_three]
  linarith [nine_eighths_le_tsum_one_div_succ_pow_three]

/-- The instance hypotheses of `tendsto_integral_mst_weight_completeGraph_riemannZeta` are
satisfied by the instances obtained from finiteness: the expected minimum spanning tree weight
of the complete graph on `n` vertices with independent uniform `[0,1]` edge weights tends to
the real part of `riemannZeta 3`. -/
example :
    Tendsto (fun n : ℕ =>
      ∫ ω, spanningTreeWeight (⊤ : SimpleGraph (Fin n)) ω (kruskalGraph ⊤ ω)
        ∂@uniformWeightMeasure (⊤ : SimpleGraph (Fin n)).edgeSet (Fintype.ofFinite _)) atTop
      (𝓝 (riemannZeta 3).re) :=
  @tendsto_integral_mst_weight_completeGraph_riemannZeta fun _ => Fintype.ofFinite _

/-- The instance hypotheses of `tendsto_integral_totalPersistence_one_completeGraph` are
satisfied by the instances obtained from finiteness, over the field `ZMod 2`: this is the
statement that the expected sum of the finite degree-zero lifetimes of the complete graph on
`n` vertices with independent uniform `[0,1]` edge weights (clamped to `[0,1]`) tends to
`∑' j : ℕ, 1 / (j + 1) ^ 3`, for those instances. -/
example :=
  @tendsto_integral_totalPersistence_one_completeGraph (ZMod 2) _
    (fun _ => Fintype.ofFinite _) (fun _ => Fintype.ofFinite _)

noncomputable local instance completeFaces (n : ℕ) :
    Fintype (TotalFace (complex (⊤ : SimpleGraph (Fin n)))) := Fintype.ofFinite _

example :
    Tendsto (fun n : ℕ =>
      ∫ ω, Diagram.totalPersistence 1
          (dgm ℝ (edgeSetWeightFilter (⊤ : SimpleGraph (Fin n)) (clampUnitWeight ω)
            (clampUnitWeight_nonneg ω)) 0)
        ∂uniformWeightMeasure (⊤ : SimpleGraph (Fin n)).edgeSet) atTop
      (𝓝 (riemannZeta 3).re) :=
  tendsto_integral_totalPersistence_one_completeGraph_riemannZeta ℝ

end TDA.Simplicial.Graph.Examples
