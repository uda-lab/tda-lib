import TDA.Persistence.CechStability
import TDA.Persistence.DiagramBottleneckTopology
import TDA.Persistence.DiagramBoundsOrderFree

/-!
# Continuity and measurability of finite Čech diagrams

Labelled samples carry the finite product sup pseudometric. The existing Čech
diagram of a sample takes values in the extended bottleneck metric space of finite
diagrams, equipped with its Borel σ-algebra.
-/

namespace TDA.Persistence.Cech

open scoped ENNReal

universe v

variable {X : Type*} [PseudoMetricSpace X] {n : ℕ}

/-- In every degree the Čech diagram is 1-Lipschitz for the sup pseudometric on
labelled tuples and the extended bottleneck metric. The empty tuple is allowed. -/
theorem lipschitzWith_sampleDiagram (k : Type v) [Field k] (degree : ℕ) :
    LipschitzWith 1 (fun p : Fin n → X => diagram k p degree) := by
  intro p q
  change bottleneck (diagram k p degree) (diagram k q degree) ≤ 1 * edist p q
  rw [one_mul, edist_dist]
  let label (i : ULift.{v} (Fin (Fintype.card (Fin n)))) : Fin n :=
    (Fintype.equivFin (Fin n)).symm i.down
  exact bottleneck_dgm_le_of_dist_le k (fun i => p (label i)) (fun i => q (label i))
    (ε := dist p q) (fun i => dist_le_pi_dist p q (label i)) degree

/-- The Čech diagram map is continuous on the whole labelled sample space in every degree. -/
theorem continuous_sampleDiagram (k : Type*) [Field k] (degree : ℕ) :
    Continuous (fun p : Fin n → X => diagram k p degree) :=
  (lipschitzWith_sampleDiagram k degree).continuous

/-- The Čech diagram map is measurable from any sample σ-algebra containing the open sets
of the sup topology to the Borel σ-algebra of the extended bottleneck metric. -/
theorem measurable_sampleDiagram [MeasurableSpace (Fin n → X)]
    [OpensMeasurableSpace (Fin n → X)] (k : Type*) [Field k] (degree : ℕ) :
    Measurable (fun p : Fin n → X => diagram k p degree) :=
  (continuous_sampleDiagram k degree).measurable

/-- The event that the sample diagram exceeds a fixed bottleneck radius about `D`
is measurable. -/
theorem measurableSet_bottleneck_sampleDiagram_gt [MeasurableSpace (Fin n → X)]
    [OpensMeasurableSpace (Fin n → X)] (k : Type*) [Field k] (degree : ℕ)
    (D : Diagram ℝ) (a : ℝ≥0∞) :
    MeasurableSet {p : Fin n → X | a < bottleneck (diagram k p degree) D} := by
  change MeasurableSet {p : Fin n → X | a < edist (diagram k p degree) D}
  exact measurableSet_lt measurable_const
    (measurable_edist_left.comp (measurable_sampleDiagram k degree))

end TDA.Persistence.Cech
