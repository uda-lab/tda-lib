import Init.Core
import Init.Data.Cast
import Init.Data.Nat.Basic
import Init.Data.Zero
import Init.Prelude
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Group.DivInvMonoid
import Mathlib.Algebra.Group.Monoid
import Mathlib.Algebra.Ring.Defs
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Basic.Countable.Defs
import Mathlib.Basic.ENNReal.Basic
import Mathlib.Basic.FunLike.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Set.CoeSort
import Mathlib.Data.Set.Defs
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Defs
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.Order.Defs.LinearOrder
import Mathlib.Order.Defs.PartialOrder
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.EMetricSpace.Defs
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.MetricSpace.Defs
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.MetricSpace.Pseudo.Constructions
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Cauchy
import Mathlib.Topology.UniformSpace.Defs
import TDA.Persistence.LocallyFiniteDiagramBottleneck
import TDA.Persistence.RipsQTameInfiniteMetricStability
import TDA.Persistence.RipsSamplingConfidence
import TDA.Probability.MeasureSampling
import TDA.Probability.SamplingCoverage
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Lp.MeasurableSpace

/-!
# Client statements of the Rips sampling confidence bounds

Regression fixtures for #1266, family 6 of the downstream-use audit (#1207). Each statement is
written as a downstream client writes it: the file opens no scope and declares no instance, and
the ambient metric space carries no order.

* A compactly supported Borel probability on a Euclidean space: the probability that the Rips
  diagram of `n` iid draws is farther than `2 * r` from the diagram of the support, bounded
  through a finite `r / 2`-net of the support, and measurability of that event.
* A compact metric space: the same bound against the diagram of the whole space.
-/

namespace TDA.Persistence.RipsConfidenceClientExamples

/-- The compact-support confidence bound on a Euclidean space. -/
theorem euclidean_support_confidence {d n : ℕ}
    (μ : MeasureTheory.ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) (k : Type) [Field k]
    (hK : IsCompact (μ : MeasureTheory.Measure (EuclideanSpace ℝ (Fin d))).support)
    (hn : 0 < n) (degree : ℕ) {C : Type} [Fintype C] [Nonempty C]
    (c : C → (μ : MeasureTheory.Measure (EuclideanSpace ℝ (Fin d))).support) {r : ℝ}
    (hr : 0 < r)
    (hnet : ∀ x : (μ : MeasureTheory.Measure (EuclideanSpace ℝ (Fin d))).support,
      ∃ j, dist x (c j) < r / 2) :
    (TDA.Probability.iidMeasure μ n :
        MeasureTheory.Measure (Fin n → EuclideanSpace ℝ (Fin d)))
      {t | ENNReal.ofReal (2 * r) <
        (TDA.Persistence.Rips.qTameSampleDiagramOrderFree k t degree).bottleneck
          (TDA.Persistence.Rips.qTameCompactCarrierDiagramOrderFree k
            (μ : MeasureTheory.Measure (EuclideanSpace ℝ (Fin d))).support hK degree)} ≤
      (Fintype.card C : ENNReal) *
        (1 - TDA.Probability.finiteCoverMass μ
          (fun j => Metric.ball (c j : EuclideanSpace ℝ (Fin d)) (r / 2))) ^ n :=
  TDA.Persistence.Rips.measure_bottleneck_qTameSampleDiagramOrderFree_support_gt_le
    μ k hK hn degree c hr hnet

/-- The event of the bound is measurable. -/
theorem euclidean_support_event_measurable {d n : ℕ}
    (μ : MeasureTheory.ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) (k : Type) [Field k]
    (hK : IsCompact (μ : MeasureTheory.Measure (EuclideanSpace ℝ (Fin d))).support)
    (hn : 0 < n) (degree : ℕ) (a : ENNReal) :
    MeasurableSet {t : Fin n → EuclideanSpace ℝ (Fin d) |
      a < (TDA.Persistence.Rips.qTameSampleDiagramOrderFree k t degree).bottleneck
        (TDA.Persistence.Rips.qTameCompactCarrierDiagramOrderFree k
          (μ : MeasureTheory.Measure (EuclideanSpace ℝ (Fin d))).support hK degree)} :=
  TDA.Persistence.Rips.measurableSet_bottleneck_qTameSampleDiagramOrderFree_support_gt
    μ k hK hn degree a

/-- The confidence bound on a compact metric space, against the diagram of the space. -/
theorem compact_space_confidence {X : Type} [MetricSpace X] [CompactSpace X] [Nonempty X]
    [MeasurableSpace X] [BorelSpace X] {n : ℕ}
    (μ : MeasureTheory.ProbabilityMeasure X) (k : Type) [Field k] (hn : 0 < n) (degree : ℕ)
    {C : Type} [Fintype C] [Nonempty C] (c : C → X) {r : ℝ} (hr : 0 < r)
    (hnet : ∀ x, ∃ j, dist x (c j) < r / 2) :
    (TDA.Probability.iidMeasure μ n : MeasureTheory.Measure (Fin n → X))
      {t | ENNReal.ofReal (2 * r) <
        (TDA.Persistence.Rips.qTameSampleDiagramOrderFree k t degree).bottleneck
          (TDA.Persistence.Rips.qTameLocallyFiniteDiagramOrderFree X k
            isCompact_univ.totallyBounded degree)} ≤
      (Fintype.card C : ENNReal) *
        (1 - TDA.Probability.finiteCoverMass μ (fun j => Metric.ball (c j) (r / 2))) ^ n :=
  TDA.Persistence.Rips.measure_bottleneck_qTameSampleDiagramOrderFree_gt_le
    μ k isCompact_univ.totallyBounded hn degree c hr hnet

/-- With an order on the ambient space, the order-free sample diagram is the ordered one. -/
theorem sampleDiagram_orderFree_eq {X : Type} [MetricSpace X] [LinearOrder X] {n : ℕ}
    (k : Type) [Field k] (t : Fin n → X) (degree : ℕ) :
    TDA.Persistence.Rips.qTameSampleDiagramOrderFree k t degree =
      TDA.Persistence.Rips.qTameSampleDiagram k t degree :=
  TDA.Persistence.Rips.qTameSampleDiagramOrderFree_eq k t degree

section TotallyBoundedCarrier

open MeasureTheory TDA.Probability TDA.Persistence.Rips
open scoped ENNReal

variable {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
variable {n : ℕ} (μ : ProbabilityMeasure X) (hn : 0 < n)
variable {C : Type} [Fintype C] [Nonempty C] {r : ℝ} (hr : 0 < r)

example [Nonempty X] (hX : TotallyBounded (Set.univ : Set X)) (c : C → X)
    (hnet : ∀ x, ∃ j, dist x (c j) < r / 2) :
    (iidMeasure μ n : Measure (Fin n → X))
      {t | ENNReal.ofReal (2 * r) < (qTameSampleDiagramOrderFree ℚ t 1).bottleneck
        (qTameLocallyFiniteDiagramOrderFree X ℚ hX 1)} ≤
      (Fintype.card C : ℝ≥0∞) *
        (1 - finiteCoverMass μ (fun j => Metric.ball (c j) (r / 2))) ^ n :=
  measure_bottleneck_qTameSampleDiagramOrderFree_gt_le μ ℚ hX hn 1 c hr hnet

example [Nonempty X] [LinearOrder X] (hX : TotallyBounded (Set.univ : Set X)) (c : C → X)
    (hnet : ∀ x, ∃ j, dist x (c j) < r / 2) :
    (iidMeasure μ n : Measure (Fin n → X))
      {t | ENNReal.ofReal (2 * r) < (qTameSampleDiagram ℚ t 1).bottleneck
        (qTameLocallyFiniteDiagram (X := X) ℚ hX 1)} ≤
      (Fintype.card C : ℝ≥0∞) *
        (1 - finiteCoverMass μ (fun j => Metric.ball (c j) (r / 2))) ^ n :=
  measure_bottleneck_qTameSampleDiagram_gt_le μ ℚ hX hn 1 c hr hnet

variable {K : Set X} [Nonempty K] (hK : TotallyBounded (Set.univ : Set K))
variable (hKm : MeasurableSet K) (hfull : (μ : Measure X) K = 1) (c : C → K)
variable (hnet : ∀ x : K, ∃ j, dist x (c j) < r / 2)

example :
    (iidMeasure μ n : Measure (Fin n → X))
      {t | ENNReal.ofReal (2 * r) < (qTameSampleDiagramOrderFree ℚ t 1).bottleneck
        (qTameLocallyFiniteDiagramOrderFree K ℚ hK 1)} ≤
      (Fintype.card C : ℝ≥0∞) *
        (1 - finiteCoverMass μ (fun j => Metric.ball (c j : X) (r / 2))) ^ n :=
  measure_bottleneck_qTameSampleDiagramOrderFree_carrier_gt_le μ ℚ hK hKm hfull hn 1 c hr hnet

example [LinearOrder X] :
    (iidMeasure μ n : Measure (Fin n → X))
      {t | ENNReal.ofReal (2 * r) < (qTameSampleDiagram ℚ t 1).bottleneck
        (qTameLocallyFiniteDiagram (X := K) ℚ hK 1)} ≤
      (Fintype.card C : ℝ≥0∞) *
        (1 - finiteCoverMass μ (fun j => Metric.ball (c j : X) (r / 2))) ^ n :=
  measure_bottleneck_qTameSampleDiagram_carrier_gt_le μ ℚ hK hKm hfull hn 1 c hr hnet

end TotallyBoundedCarrier

end TDA.Persistence.RipsConfidenceClientExamples
