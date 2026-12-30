import ComparatorChallenge.ReferencePersistenceBoundaryPlans

set_option autoImplicit false

noncomputable section

namespace TDA.Persistence.BoundaryTransport

open Set MeasureTheory
open scoped ENNReal

def boundaryTransportDistance (p : ℝ) (μ ν : Measure Interior) : ℝ≥0∞ :=
  (boundaryTransportPowerValue p μ ν) ^ (1 / p)

end TDA.Persistence.BoundaryTransport
