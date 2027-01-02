import TDA.Reeb.ConstructibleHeightDistance

universe u

namespace ComparatorStatement.TDA.Reeb.RGraph

theorem constructibleHeightDistance_le_edist :
  ∀ {X : Type u} [inst : TopologicalSpace.{u} X] {f g : ContinuousMap.{u, 0} X ℝ} (hf :
  TDA.Reeb.RGraph.IsConstructibleHeight.{u} f) (hg :
  TDA.Reeb.RGraph.IsConstructibleHeight.{u} g), LE.le.{0}
  (TDA.Reeb.RGraph.constructibleHeightDistance.{u, u} hf hg) (edist.{u}
  (UniformFun.ofFun.{u, 0} ⇑f) (UniformFun.ofFun.{u, 0} ⇑g)) := by
  exact _root_.TDA.Reeb.RGraph.constructibleHeightDistance_le_edist

end ComparatorStatement.TDA.Reeb.RGraph
