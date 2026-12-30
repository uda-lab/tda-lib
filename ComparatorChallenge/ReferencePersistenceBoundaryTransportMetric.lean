import ComparatorChallenge.ReferencePersistenceBoundaryPlanLaws

noncomputable section
set_option autoImplicit false

open Set MeasureTheory
open scoped ENNReal ProbabilityTheory

namespace TDA.Persistence.BoundaryTransport

theorem boundaryTransportDistance_triangle (p : ℝ) (hp : 1 ≤ p)
    (μ ν ξ : Measure Interior)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure ξ] :
    boundaryTransportDistance p μ ξ ≤
      boundaryTransportDistance p μ ν + boundaryTransportDistance p ν ξ := by
  sorry

end TDA.Persistence.BoundaryTransport
