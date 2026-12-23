import TDA.Stability.FlowIntervalPrecosheaf
import TDA.Reeb.InterleavingDistanceExamples

/-!
# Examples for interval-precosheaf smoothing as a strong flow

These kernel-checked examples transport the existing interval fixtures through the public
identification theorems.
-/

open CategoryTheory
open scoped NNReal ENNReal

universe u v

namespace TDA.Stability.Examples

example : Flow (TDA.Reeb.OpenInterval ⥤ Type) := intervalSmoothing Type

/-- The point/closure distance is zero with no zero witness and no isomorphism. -/
example :
    (intervalSmoothing Type).interleavingDist (TDA.Reeb.Examples.pointPrecosheaf 0)
        (TDA.Reeb.Examples.closurePrecosheaf 0) = 0 ∧
      IsEmpty ((intervalSmoothing Type).Interleaving 0
        (TDA.Reeb.Examples.pointPrecosheaf 0) (TDA.Reeb.Examples.closurePrecosheaf 0)) ∧
      IsEmpty (TDA.Reeb.Examples.pointPrecosheaf 0 ≅
        TDA.Reeb.Examples.closurePrecosheaf 0) := by
  have h := TDA.Reeb.Examples.point_closure_distance
  refine ⟨?_, ?_, h.2.2⟩
  · rw [interleavingDist_intervalSmoothing]
    exact h.1
  · exact ⟨fun i => h.2.1.false ((intervalInterleavingEquiv 0
      (TDA.Reeb.Examples.pointPrecosheaf 0)
      (TDA.Reeb.Examples.closurePrecosheaf 0)).symm i)⟩

/-- The empty witness set remains at infinite distance over the smoothing flow. -/
example :
    (intervalSmoothing Type).interleavingDist
        ((Functor.const TDA.Reeb.OpenInterval).obj PEmpty.{1})
        ((Functor.const TDA.Reeb.OpenInterval).obj PUnit.{1}) = ⊤ := by
  rw [interleavingDist_intervalSmoothing]
  exact TDA.Reeb.Examples.const_empty_const_unit_distance

/-- The point precosheaves retain their exact distance under the flow identification. -/
example :
    (intervalSmoothing Type).interleavingDist (TDA.Reeb.Examples.pointPrecosheaf 0)
        (TDA.Reeb.Examples.pointPrecosheaf 1) = 1 := by
  rw [interleavingDist_intervalSmoothing]
  exact TDA.Reeb.Examples.point_distance_eq_one

/-- The interval-flow triangle inequality gives the concrete inequality for every category. -/
example {C : Type u} [Category.{v} C] (F G H : TDA.Reeb.OpenInterval ⥤ C) :
    TDA.Reeb.interleavingDistance F H ≤
      TDA.Reeb.interleavingDistance F G + TDA.Reeb.interleavingDistance G H := by
  simpa only [← interleavingDist_intervalSmoothing] using
    Flow.interleavingDist_triangle (intervalSmoothing C) F G H

end TDA.Stability.Examples
