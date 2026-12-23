import TDA.Persistence.CechStability
import TDA.Persistence.CechDiagramOrderFree
import TDA.Persistence.FiniteFilterStabilityOrderFree

set_option autoImplicit false
set_option maxHeartbeats 800000

universe u v w

namespace TDA.Persistence.Cech

open TDA.Filtration

variable {X : Type w} [PseudoMetricSpace X]

/-- Čech diagram stability in same-label displacement with no order or field-universe
restriction on the finite labels. -/
theorem bottleneck_diagramOrderFree_le_displacement (k : Type v) [Field k]
    {V : Type u} [Fintype V] (p q : V → X) (n : ℕ) :
    bottleneck (Cech.diagram k p n) (Cech.diagram k q n) ≤
      ENNReal.ofReal (Cech.displacement p q) := by
  rw [diagram_eq_dgmOrderFree k p n, diagram_eq_dgmOrderFree k q n]
  exact (bottleneck_dgmOrderFree_le_faceSupDifference k
      (Cech.filter p) (Cech.filter q) n).trans
    (ENNReal.ofReal_le_ofReal (Cech.faceSupDifference_filter_le p q))

end TDA.Persistence.Cech
