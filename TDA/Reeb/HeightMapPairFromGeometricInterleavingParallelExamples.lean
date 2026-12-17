import TDA.Reeb.HeightMapPairFromGeometricInterleaving
import TDA.Reeb.GeometricInterleavingExamples

open TDA.Reeb
open scoped NNReal

namespace TDA.Reeb.Examples.HeightMapPairFromGeometricInterleaving.Parallel

open TDA.Reeb.Examples.GeometricInterleaving
open TDA.Reeb.Examples.RGraphCosheafEquivalence (parallelGraph singleGraph)
open TDA.Reeb.Examples.ConstructibleSmoothing (quarter)
open TDA.Reeb.RGraph

/-- The actual parallel-edge interleaving yields one pair with both height bounds and both
centred return paths. -/
example (sigma : ℝ≥0) (hσ : 0 < sigma) :
    Nonempty (HeightMapPair (overBaseMap parallelGraph.obj)
      (overBaseMap singleGraph.obj) (quarter + sigma)) :=
  exists_heightMapPair_of_geometricInterleaving parallelSingleInterleaving sigma hσ

end TDA.Reeb.Examples.HeightMapPairFromGeometricInterleaving.Parallel
