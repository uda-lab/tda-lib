import TDA.Stability.FlowContractionIntervalPrecosheaf
import TDA.Stability.FlowContractionRealModule
import TDA.Reeb.InterleavingDistanceExamples

open CategoryTheory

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

end TDA.Stability
