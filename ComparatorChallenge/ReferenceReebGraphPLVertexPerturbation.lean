import ComparatorChallenge.ReferenceReebGraphPLHeight
import ComparatorChallenge.ReferenceReebInterleavingDistance
import ComparatorChallenge.ReferenceReebIntervalComponents
import Mathlib.Topology.MetricSpace.UniformConvergence

open Set CategoryTheory TDA.Reeb.GraphRealization
open scoped NNReal ENNReal UniformConvergence

universe u

namespace TDA.Reeb.GraphPL

variable {V : Type u}

section interleaving

variable (G : SimpleGraph V) {h g : V → ℝ}

theorem interleavingDistance_intervalComponents_plHeight_le_edist_ofFun (h g : V → ℝ) :
    interleavingDistance (intervalComponents (plHeight G h))
      (intervalComponents (plHeight G g)) ≤ edist (UniformFun.ofFun h) (UniformFun.ofFun g) :=
  sorry

end interleaving

end TDA.Reeb.GraphPL
