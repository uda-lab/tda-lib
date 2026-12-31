import TDA.Reeb.GeometricInterleavingEquivalence

open _root_.TDA.Reeb _root_.TDA.Reeb.RGraph

namespace ComparatorStatement.TDA.Reeb.RGraph

theorem geometricInterleavingDistance_eq_interleavingDistance (A B : RGraphCat) :
    geometricInterleavingDistance A B =
      interleavingDistance (cosheafFunctor.obj A).obj (cosheafFunctor.obj B).obj := by
  exact _root_.TDA.Reeb.RGraph.geometricInterleavingDistance_eq_interleavingDistance A B

end ComparatorStatement.TDA.Reeb.RGraph
