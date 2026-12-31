import TDA.Reeb.ConstructibleGeometricInterleaving

namespace ComparatorStatement.TDA.Reeb.RGraph

theorem constructibleInterleavingDistance_eq_interleavingDistance :
  ∀ (X Y : TDA.Reeb.ConstructibleSpaceCat), Eq.{1}
  (TDA.Reeb.RGraph.constructibleInterleavingDistance X Y)
  (TDA.Reeb.interleavingDistance.{0, 1} (TDA.Reeb.intervalComponents.{0}
  (TDA.Reeb.overBaseMap.{0} (CategoryTheory.ObjectProperty.FullSubcategory.obj.{0, 1} X)))
  (TDA.Reeb.intervalComponents.{0} (TDA.Reeb.overBaseMap.{0}
  (CategoryTheory.ObjectProperty.FullSubcategory.obj.{0, 1} Y)))) := by
  exact _root_.TDA.Reeb.RGraph.constructibleInterleavingDistance_eq_interleavingDistance

end ComparatorStatement.TDA.Reeb.RGraph
