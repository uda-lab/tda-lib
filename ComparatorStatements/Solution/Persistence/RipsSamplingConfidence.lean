import TDA.Persistence.RipsSamplingConfidence

universe u v

namespace ComparatorStatement.TDA.Persistence.Rips

open _root_.TDA.Persistence.Rips
open MeasureTheory Metric Set TDA.Probability
open scoped ENNReal NNReal Topology

variable {X : Type u} [MetricSpace X] [LinearOrder X] {n : ℕ}

theorem measure_bottleneck_qTameSampleDiagram_support_gt_le
    [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    (μ : ProbabilityMeasure X) (k : Type v) [Field k]
    (hK : IsCompact (μ : Measure X).support) (hn : 0 < n) (degree : ℕ)
    {C : Type*} [Fintype C] [Nonempty C] (c : C → (μ : Measure X).support)
    {r : ℝ} (hr : 0 < r)
    (hnet : ∀ x : (μ : Measure X).support, ∃ j, dist x (c j) < r / 2) :
    (iidMeasure μ n : Measure (Fin n → X))
      {t | ENNReal.ofReal (2 * r) < (qTameSampleDiagram k t degree).bottleneck
        (qTameCompactCarrierDiagram k (μ : Measure X).support hK degree)} ≤
      (Fintype.card C : ℝ≥0∞) *
        (1 - finiteCoverMass μ (fun j => ball (c j : X) (r / 2))) ^ n := by
  exact _root_.TDA.Persistence.Rips.measure_bottleneck_qTameSampleDiagram_support_gt_le μ k hK hn degree c hr hnet

end ComparatorStatement.TDA.Persistence.Rips
