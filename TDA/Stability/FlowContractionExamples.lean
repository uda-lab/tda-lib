import TDA.Stability.FlowContractionIntervalPrecosheaf
import TDA.Stability.FlowContractionRealModule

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

end TDA.Stability
