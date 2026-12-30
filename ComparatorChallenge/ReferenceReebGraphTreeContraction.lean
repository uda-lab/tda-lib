import ComparatorChallenge.ReferenceReebGraphRealization
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Topology.Homotopy.Contractible
import Mathlib.Topology.Algebra.Algebra

set_option autoImplicit false

open SimpleGraph unitInterval Topology
open scoped ContinuousMap

namespace TDA.Reeb.GraphTreeContraction

open TDA.Reeb.GraphRealization

universe u

noncomputable section

variable {V : Type u} (G : SimpleGraph V)

theorem isTree_iff_simplyConnectedSpace_realization [Finite V] :
    G.IsTree ↔ SimplyConnectedSpace (Realization G) := by
  sorry

end

end TDA.Reeb.GraphTreeContraction
