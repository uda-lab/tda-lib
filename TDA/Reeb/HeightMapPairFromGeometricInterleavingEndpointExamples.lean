import TDA.Reeb.HeightMapPairFromGeometricInterleaving
import TDA.Reeb.GeometricInterleavingExamples

open TDA.Reeb
open scoped NNReal

namespace TDA.Reeb.Examples.HeightMapPairFromGeometricInterleaving.Endpoint

open TDA.Reeb.Examples.GeometricInterleaving
open TDA.Reeb.Examples.RGraphCosheafEquivalence (singleGraph)
open TDA.Reeb.Examples.RGraphThickening (halfNN coe_halfNN)
open TDA.Reeb.RGraph

/-- The original edge-to-midpoint interleaving reaches the positive endpoint of its closed band,
and the public approximation theorem supplies one pair with both height and return bounds. -/
example (sigma : ℝ≥0) (hσ : 0 < sigma) :
    (edgeOffset edgeTop : ℝ) = (halfNN : ℝ) ∧
      Nonempty (HeightMapPair (overBaseMap singleGraph.obj)
        (overBaseMap midGraph.obj) (halfNN + sigma)) := by
  constructor
  · change overBaseMap singleGraph.obj edgeTop - (1 / 2 : ℝ) = (halfNN : ℝ)
    rw [height_edgeTop, coe_halfNN]
    norm_num
  · exact exists_heightMapPair_of_geometricInterleaving edgeMidInterleaving sigma hσ

/-- A zero-radius geometric interleaving still gives the pair at every positive slack. -/
example (sigma : ℝ≥0) (hσ : 0 < sigma) :
    Nonempty (HeightMapPair (overBaseMap singleGraph.obj)
      (overBaseMap singleGraph.obj) (0 + sigma)) :=
  exists_heightMapPair_of_geometricInterleaving
    (GeometricInterleaving.refl 0 singleGraph) sigma hσ

end TDA.Reeb.Examples.HeightMapPairFromGeometricInterleaving.Endpoint
