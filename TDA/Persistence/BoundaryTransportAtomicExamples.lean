import Init.Core
import Init.Data.Int.Basic
import Init.Data.Nat.Basic
import Init.Data.NeZero
import Init.Data.Zero
import Init.Prelude
import Init.SimpLemmas
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.DivInvMonoid
import Mathlib.Algebra.Group.Finsupp
import Mathlib.Algebra.Group.Monoid
import Mathlib.Algebra.Group.Semigroup
import Mathlib.Algebra.Group.Units.Basic
import Mathlib.Algebra.Group.Units.Defs
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Order.Group.Defs
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Algebra.Ring.CharZero
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Nat
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Basic.ENNReal.Basic
import Mathlib.Basic.FunLike.Basic
import Mathlib.Basic.NNReal.Basic
import Mathlib.Basic.NNReal.Defs
import Mathlib.Basic.Real.Basic
import Mathlib.Basic.SetLike.Basic
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.Empty
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finsupp.Defs
import Mathlib.Data.Finsupp.Single
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Fintype.Sets
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Cast.Order.Ring
import Mathlib.Data.Nat.Init
import Mathlib.Data.Set.Defs
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Order.Defs.LinearOrder
import Mathlib.Order.Defs.PartialOrder
import Mathlib.Tactic.Linarith.Lemmas
import Mathlib.Tactic.NormNum.Basic
import Mathlib.Tactic.NormNum.Eq
import Mathlib.Tactic.NormNum.Ineq
import Mathlib.Tactic.NormNum.Inv
import Mathlib.Tactic.NormNum.Pow
import Mathlib.Tactic.NormNum.Result
import Mathlib.Tactic.Ring.Basic
import Mathlib.Tactic.Ring.Common
import TDA.Persistence.AdditiveFeatures
import TDA.Persistence.BoundaryPlanLaws
import TDA.Persistence.BoundaryPlans
import TDA.Persistence.BoundaryTransportApproximation
import TDA.Persistence.BoundaryTransportAtomic
import TDA.Persistence.BoundaryTransportGeometryCore
import TDA.Persistence.BoundaryTransportMetric
import TDA.Persistence.DiagramBottleneck
import TDA.Persistence.FiniteWeightedBoundaryTransport
import TDA.Persistence.WeightedBoundaryTransportStability

/-!
# Atomic boundary transport consumers

Fractional mass stays linear when the geometric distance is squared. Summing
coincident atoms combines their masses, and zero inputs retain zero value.
-/

noncomputable section
set_option autoImplicit false

namespace TDA.Persistence.BoundaryTransport.AtomicExamples

open MeasureTheory WeightedKernel
open scoped ENNReal NNReal Classical

private def point : Interior := ⟨(0, 4), by norm_num⟩
private def halfDiagram : FiniteWeightedDiagram := Finsupp.single point (1 / 2)

private theorem single_power_zero (p : ℝ) (w : ℝ≥0) :
    FiniteWeightedDiagram.powerBoundaryTransportCost p (Finsupp.single point w) 0 =
      w * (2 : ℝ) ^ p := by
  rw [FiniteWeightedDiagram.powerBoundaryTransportCost_zero_right]
  change (∑ i : ↥(Finsupp.single point w).support,
    ((Finsupp.single point w) i.1 : ℝ) * (diagonalCost i.1.1).toReal ^ p) = w * 2 ^ p
  calc
    _ = ∑ z ∈ (Finsupp.single point w).support,
        ((Finsupp.single point w) z : ℝ) * (diagonalCost z.1).toReal ^ p :=
      Finset.sum_coe_sort (Finsupp.single point w).support _
    _ = _ := by
      by_cases hw : w = 0
      · simp [hw]
      · rw [Finsupp.support_single point hw, Finset.sum_singleton, Finsupp.single_eq_same]
        norm_num [point, diagonalCost]

private theorem fractional_powered_cost :
    boundaryTransportPowerValue 2 (atomicMeasure halfDiagram) (atomicMeasure 0) = 2 := by
  rw [boundaryTransportPowerValue_atomic_eq_native 2 (by norm_num)]
  norm_num [halfDiagram, single_power_zero, ENNReal.ofReal_div_of_pos]

private theorem fractional_rooted_cost :
    boundaryTransportDistance 1 (atomicMeasure halfDiagram) (atomicMeasure 0) = 1 := by
  rw [boundaryTransportDistance_atomic_eq_native 1 (by norm_num)]
  change ENNReal.ofReal
    ((FiniteWeightedDiagram.powerBoundaryTransportCost 1 halfDiagram 0) ^ (1 : ℝ)⁻¹) = 1
  norm_num [halfDiagram, single_power_zero, ENNReal.ofReal_div_of_pos]

private theorem coincident_half_masses :
    atomicMeasure (halfDiagram + halfDiagram) {point} = 1 := by
  rw [atomicMeasure_singleton]
  norm_num [halfDiagram]

private theorem coalesced_powered_cost :
    boundaryTransportPowerValue 2 (atomicMeasure (halfDiagram + halfDiagram))
      (atomicMeasure 0) = 4 := by
  have hsum : halfDiagram + halfDiagram = Finsupp.single point 1 := by
    unfold halfDiagram
    rw [← Finsupp.single_add, show (1 / 2 : ℝ≥0) + 1 / 2 = 1 by norm_num]
  rw [hsum, boundaryTransportPowerValue_atomic_eq_native 2 (by norm_num)]
  norm_num [single_power_zero]

private theorem zero_powered_cost (p : ℝ) (hp : 0 ≤ p) :
    boundaryTransportPowerValue p (atomicMeasure 0) (atomicMeasure 0) = 0 := by
  rw [boundaryTransportPowerValue_atomic_eq_native p hp]
  simp [FiniteWeightedDiagram.powerBoundaryTransportCost_zero]

private theorem fractional_minimizer :
    ∃ π : Measure PlanSpace,
      IsBoundaryPlan π (atomicMeasure halfDiagram) (atomicMeasure 0) ∧
      (∫⁻ z, planPowerCost 2 z ∂π) = 2 := by
  obtain ⟨π, hπ, hcost⟩ := exists_atomic_minimizing_boundaryPlan 2 (by norm_num) halfDiagram 0
  exact ⟨π, hπ, hcost.trans fractional_powered_cost⟩

private def unitAtom (b : ℝ) : FiniteWeightedDiagram :=
  Finsupp.single ⟨(b, b + 2), by linarith⟩ 1

example :
    boundaryTransportDistance 2 (atomicMeasure (unitAtom 0)) (atomicMeasure (unitAtom 2)) ≤
      boundaryTransportDistance 2 (atomicMeasure (unitAtom 0)) (atomicMeasure (unitAtom 1)) +
        boundaryTransportDistance 2 (atomicMeasure (unitAtom 1)) (atomicMeasure (unitAtom 2)) :=
  boundaryTransportDistance_triangle 2 (by norm_num) _ _ _

example {A B : ℝ} (σ : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) (w : PersistenceImage.Weight A B) :
    ‖weightedPersistenceEmbedding σ (upperWeight w) (atomicMeasure (unitAtom 0)) -
      weightedPersistenceEmbedding σ (upperWeight w) (atomicMeasure (unitAtom 1))‖ ≤
      stabilityConstant σ A B *
        (boundaryTransportDistance 1
          (atomicMeasure (unitAtom 0)) (atomicMeasure (unitAtom 1))).toReal :=
  norm_weightedPersistenceEmbedding_sub_le_boundaryTransportDistance σ hA hB w _ _
    (atomicMeasure_firstDiagonalMoment_lt_top _) (atomicMeasure_firstDiagonalMoment_lt_top _)

open Filter in
example :
    Tendsto (fun n => boundaryTransportDistance 1 (atomicMeasure (unitAtom 1))
      (atomicMeasure (quantizedDiagram (atomicMeasure (unitAtom 1)) n))) atTop (nhds 0) :=
  boundaryTransportDistance_quantizedDiagram_tendsto 1 le_rfl _
    (by simpa only [Real.rpow_one] using atomicMeasure_firstDiagonalMoment_lt_top (unitAtom 1))

end TDA.Persistence.BoundaryTransport.AtomicExamples
