import TDA.Reeb.HeightMapPairFromGeometricInterleaving
import TDA.Reeb.RGraphExamples
import TDA.Reeb.RGraphSmoothingExamples

open TDA.Reeb
open scoped NNReal

namespace TDA.Reeb.Examples.HeightMapPairFromGeometricInterleaving.Components

open TDA.Reeb.Examples.Cylinder (S01)
open TDA.Reeb.RGraph
open TDA.Reeb.RGraph.Examples (isoData)
open TDA.Reeb.Examples.RGraphSmoothing (twoSegGraph)

/-- The zero interleaving on finite data with an isolated vertex yields the full pair. -/
example (sigma : ℝ≥0) (hσ : 0 < sigma) :
    Nonempty (HeightMapPair
      (overBaseMap ((toRGraph S01).obj isoData).obj)
      (overBaseMap ((toRGraph S01).obj isoData).obj) (0 + sigma)) :=
  exists_heightMapPair_of_geometricInterleaving
    (GeometricInterleaving.refl 0 ((toRGraph S01).obj isoData)) sigma hσ

/-- The zero interleaving on two disjoint segments yields the full pair without joining the
components to one another. -/
example (sigma : ℝ≥0) (hσ : 0 < sigma) :
    Nonempty (HeightMapPair (overBaseMap twoSegGraph.obj)
      (overBaseMap twoSegGraph.obj) (0 + sigma)) :=
  exists_heightMapPair_of_geometricInterleaving
    (GeometricInterleaving.refl 0 twoSegGraph) sigma hσ

end TDA.Reeb.Examples.HeightMapPairFromGeometricInterleaving.Components
