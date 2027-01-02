import TDA.Persistence.LocallyFiniteMatchingCompactness

universe u w

namespace ComparatorStatement.TDA.Persistence

theorem qTame_bottleneck_le_of_realInterleaving :
  ∀ {k : Type u} [inst : Field.{u} k] {ε : NNReal} {M N : TDA.Persistence.PModule.{u, 0,
  w} k ℝ} (i : TDA.Persistence.RealInterleaving.{u, w} ε M N) (hM :
  TDA.Persistence.PModule.QTame.{u, w} M) (hN : TDA.Persistence.PModule.QTame.{u, w} N),
  LE.le.{0} ((TDA.Persistence.LocallyFiniteDecoratedDiagram.ofQModule.{u, w}
  hM).bottleneck (TDA.Persistence.LocallyFiniteDecoratedDiagram.ofQModule.{u, w} hN))
  (ENNReal.ofReal ↑ε) := by
  exact _root_.TDA.Persistence.qTame_bottleneck_le_of_realInterleaving

end ComparatorStatement.TDA.Persistence
