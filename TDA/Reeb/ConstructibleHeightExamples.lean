import TDA.Reeb.ConstructibleHeightDistance
import TDA.Reeb.GeometricComponentObstructionExamples

/-!
# Constructible heights on carriers in several universes

Fixtures for `TDA/Reeb/ConstructibleHeight.lean` and `TDA/Reeb/ConstructibleHeightDistance.lean`,
on the parallel-edge loop and the single edge over the levels `0 < 1`.

* For the universe-`0` realization heights, the distance `1 / 4` of the parallel loop and the
  single edge is recovered through the agreement with `constructibleInterleavingDistance`.
* The parallel-loop height on the carrier `ULift.{1}` of its realization, a type in universe `1`,
  and the single-edge height on a carrier in universe `0` are at distance `1 / 4`.
* Any two heights on the empty carrier `PEmpty.{2}`, a type in universe `1`, are at distance `0`.
-/

open CategoryTheory
open scoped NNReal ENNReal

namespace TDA.Reeb.Examples.ConstructibleHeight

open TDA.Reeb TDA.Reeb.RGraph CylinderPresentation
open TDA.Reeb.Examples.Cylinder (S01 parallelData)
open TDA.Reeb.Examples.RGraphCosheafEquivalence (parallelGraph singleGraph)
open TDA.Reeb.RGraph.Examples (singleEdge)
open TDA.Reeb.Examples.GeometricComponentObstruction
  (geometricInterleavingDistance_parallel_single)

/-- The height of the parallel-edge loop over `0 < 1`, on a carrier in universe `0`. -/
noncomputable abbrev parallelHeight : C((ofFiniteData parallelData).Realization S01, ℝ) :=
  (ofFiniteData parallelData).height S01

/-- The height of the single edge over `0 < 1`, on a carrier in universe `0`. -/
noncomputable abbrev singleHeight : C((ofFiniteData singleEdge).Realization S01, ℝ) :=
  (ofFiniteData singleEdge).height S01

theorem isConstructibleHeight_parallel : IsConstructibleHeight parallelHeight :=
  isConstructibleHeight_height S01 _

theorem isConstructibleHeight_single : IsConstructibleHeight singleHeight :=
  isConstructibleHeight_height S01 _

/-- The parallel-loop height on the carrier `ULift.{1}` of its realization, in universe `1`. -/
noncomputable abbrev parallelHeightUp :
    C(ULift.{1} ((ofFiniteData parallelData).Realization S01), ℝ) :=
  parallelHeight.comp ⟨ULift.down, continuous_uliftDown⟩

theorem isConstructibleHeight_parallelUp : IsConstructibleHeight parallelHeightUp :=
  isConstructibleHeight_parallel.ulift

/-- The distance `1 / 4` of the parallel loop and the single edge, recovered through the agreement
with the constructible interleaving distance of universe-`0` carriers. -/
theorem constructibleHeightDistance_parallel_single :
    constructibleHeightDistance isConstructibleHeight_parallel isConstructibleHeight_single =
      1 / 4 := by
  rw [constructibleHeightDistance_eq_constructibleInterleavingDistance]
  exact (constructibleInterleavingDistance_rgraphToConstructible parallelGraph singleGraph).trans
    geometricInterleavingDistance_parallel_single

/-- Carriers in two universes: the parallel loop on a carrier in universe `1` and the single edge
on a carrier in universe `0` are at distance `1 / 4`. -/
theorem constructibleHeightDistance_parallelUp_single :
    constructibleHeightDistance isConstructibleHeight_parallelUp isConstructibleHeight_single =
      1 / 4 := by
  rw [constructibleHeightDistance_congr isConstructibleHeight_parallelUp
    isConstructibleHeight_single isConstructibleHeight_parallel isConstructibleHeight_single
    Homeomorph.ulift (fun _ => rfl) (Homeomorph.refl _) (fun _ => rfl)]
  exact constructibleHeightDistance_parallel_single

/-- Any two heights on the empty carrier `PEmpty.{2}`, in universe `1`, are at distance `0`. -/
theorem constructibleHeightDistance_empty (f g : C(PEmpty.{2}, ℝ)) :
    constructibleHeightDistance (isConstructibleHeight_of_isEmpty f)
      (isConstructibleHeight_of_isEmpty g) = 0 := by
  refine le_antisymm ((constructibleHeightDistance_le_edist _ _).trans ?_) zero_le
  rw [edist_uniformFun_ofFun_eq_iSup]
  simp

end TDA.Reeb.Examples.ConstructibleHeight
