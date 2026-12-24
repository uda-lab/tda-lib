import TDA.Mapper.GraphPLConstructibleHeight
import Mathlib.Combinatorics.SimpleGraph.Hasse

/-!
# Graph-PL heights on a vertex type in universe `1`

Fixtures for `TDA/Mapper/GraphPLConstructibleHeight.lean`. The vertex type is `ULift.{1} (Fin 3)`
with the path graph pulled back along `ULift.down`, so the carrier of the graph-PL heights is a
type in universe `1`; no equivalence with a type in universe `0` is supplied.

* The vertex-budget bound for the vertex heights `v` and `v + 1`.
* The sup-norm bound on the carrier in universe `1`.
-/

open scoped NNReal ENNReal

namespace TDA.Mapper.GraphPLConstructibleHeightExamples

open TDA.Reeb TDA.Reeb.GraphPL TDA.Reeb.RGraph TDA.Mapper.GraphPL

/-- The path graph on `ULift.{1} (Fin 3)`. -/
abbrev pathUp : SimpleGraph (ULift.{1} (Fin 3)) := (SimpleGraph.pathGraph 3).comap ULift.down

/-- The vertex heights `0, 1, 2`. -/
noncomputable def lowHeights (v : ULift.{1} (Fin 3)) : ℝ := ((v.down : ℕ) : ℝ)

/-- The vertex heights `1, 2, 3`. -/
noncomputable def highHeights (v : ULift.{1} (Fin 3)) : ℝ := ((v.down : ℕ) : ℝ) + 1

/-- The vertex-budget bound on `ULift.{1} (Fin 3)`. -/
theorem pathUp_le_one :
    constructibleHeightDistance (isConstructibleHeight_plHeight pathUp lowHeights)
      (isConstructibleHeight_plHeight pathUp highHeights) ≤ (1 : ℝ≥0) :=
  constructibleHeightDistance_plHeight_le pathUp fun v => by simp [lowHeights, highHeights]

/-- The sup-norm bound on the realization of `pathUp`, a carrier in universe `1`. -/
theorem pathUp_le_edist :
    constructibleHeightDistance (isConstructibleHeight_plHeight pathUp lowHeights)
      (isConstructibleHeight_plHeight pathUp highHeights) ≤
      edist (UniformFun.ofFun ⇑(plHeight pathUp lowHeights))
        (UniformFun.ofFun ⇑(plHeight pathUp highHeights)) :=
  constructibleHeightDistance_le_edist _ _

end TDA.Mapper.GraphPLConstructibleHeightExamples
