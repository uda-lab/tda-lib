import Mathlib.AlgebraicTopology.SimplicialComplex.Basic
import Mathlib.Geometry.Convex.ConvexSpace.Topology
import Mathlib.Topology.Algebra.Ring.Real

set_option autoImplicit false

namespace TDA.Topology

open Convexity

noncomputable section

variable {V : Type*}

abbrev Realization (K : PreAbstractSimplicialComplex V) :=
  {p : StdSimplex ℝ V // p.weights.support ∈ K}

end
end TDA.Topology
