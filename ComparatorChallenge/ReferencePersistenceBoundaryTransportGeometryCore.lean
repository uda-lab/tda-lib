import Mathlib

noncomputable section

namespace TDA.Persistence.BoundaryTransport

abbrev Interior := {x : ℝ × ℝ // x.1 < x.2}

abbrev ClosedHalfPlane := {x : ℝ × ℝ // x.1 ≤ x.2}

end TDA.Persistence.BoundaryTransport
