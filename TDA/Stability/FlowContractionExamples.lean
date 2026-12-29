import TDA.Stability.FlowContractionIntervalPrecosheaf
import TDA.Stability.FlowContractionRealModule
import TDA.Reeb.InterleavingDistanceExamples

/-!
# Compatible functor fixtures

Postcomposition can strictly contract the interval-precosheaf distance. A composite
comparison transports the radius-one witness for two point precosheaves. The associativity
fixture evaluates the smoothing coherence at three positive shifts.
-/

open CategoryTheory
open scoped NNReal

universe v v' u u' w w'

namespace TDA.Stability

example {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
    (F F' : TDA.Reeb.OpenInterval ⥤ C) (G : C ⥤ D) :
    TDA.Reeb.interleavingDistance (F ⋙ G) (F' ⋙ G) ≤
      TDA.Reeb.interleavingDistance F F' :=
  intervalInterleavingDistance_postcomp F F' G

example {R : Type u} [Ring R] {S : Type u'} [Ring S]
    (M N : TDA.Persistence.PModule.{u,0,w} R ℝ)
    (G : ModuleCat.{w} R ⥤ ModuleCat.{w'} S) :
    TDA.Persistence.realInterleavingDistance (M ⋙ G) (N ⋙ G) ≤
      TDA.Persistence.realInterleavingDistance M N :=
  realInterleavingDistance_postcomp M N G

open TDA.Reeb in
/-- The constant functor to a point strictly contracts a pair at infinite distance. -/
example :
    let F := (Functor.const OpenInterval).obj PEmpty.{1}
    let G := (Functor.const OpenInterval).obj PUnit.{1}
    let forgetLabels := (Functor.const Type).obj PUnit.{1}
    interleavingDistance (F ⋙ forgetLabels) (G ⋙ forgetLabels) < interleavingDistance F G := by
  dsimp only
  apply lt_of_le_of_ne (intervalInterleavingDistance_postcomp _ _ _)
  rw [TDA.Reeb.Examples.const_empty_const_unit_distance]
  change interleavingDistance ((Functor.const OpenInterval).obj PUnit.{1})
    ((Functor.const OpenInterval).obj PUnit.{1}) ≠ ⊤
  rw [interleavingDistance_self]
  exact ENNReal.zero_ne_top

open TDA.Reeb TDA.Reeb.Examples in
/-- Compose the identity comparison with postcomposition to a point and transport the
radius-one interleaving. -/
example :
    let forgetLabels := (Functor.const Type).obj PUnit.{1}
    Nonempty ((intervalSmoothing Type).Interleaving 1
      (pointPrecosheaf 0 ⋙ forgetLabels) (pointPrecosheaf 1 ⋙ forgetLabels)) := by
  dsimp only
  let T := intervalSmoothing Type
  let h := Translation.compatibleWhiskeringRight intervalThickening
    ((Functor.const Type).obj PUnit.{1})
  let i := intervalInterleavingEquiv 1 (pointPrecosheaf 0) (pointPrecosheaf 1)
    pointInterleaving
  exact ⟨((Flow.Compatible.id T).comp h).mapInterleaving i⟩

open TDA.Reeb.Examples in
/-- The two composite smoothings agree on the point precosheaf at shifts one, two and three. -/
example :
    let T := intervalSmoothing Type
    let F := pointPrecosheaf 0
    let a : ℝ≥0 := 1
    let b : ℝ≥0 := 2
    let c : ℝ≥0 := 3
    (T.obj a).map ((T.compIso b c).hom.app F) ≫ (T.compIso a (b + c)).hom.app F ≫
        (T.le (add_assoc a b c).ge).app F =
      (T.compIso a b).hom.app ((T.obj c).obj F) ≫ (T.compIso (a + b) c).hom.app F :=
  (intervalSmoothing Type).assoc 1 2 3 (pointPrecosheaf 0)

end TDA.Stability
