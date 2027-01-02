import TDA.Persistence.CechHausdorff

universe u w

namespace ComparatorStatement.TDA.Persistence.Cech

theorem bottleneck_dgm_le_hausdorffDist :
  ∀ {Z : Type w} [inst : MetricSpace.{w} Z] {V W : Type u} [inst_1 : LinearOrder.{u} V]
  [inst_2 : LinearOrder.{u} W] [inst_3 : Fintype.{u} V] [inst_4 : Fintype.{u} W] (k : Type
  u) [inst_5 : Field.{u} k] (p : V → Z) (q : W → Z) [Nonempty.{u + 1} V] [Nonempty.{u + 1}
  W] (n : ℕ), LE.le.{0} (TDA.Persistence.bottleneck (TDA.Persistence.dgm.{u, 0} k
  (TDA.Filtration.Cech.filter.{w, u} p) n) (TDA.Persistence.dgm.{u, 0} k
  (TDA.Filtration.Cech.filter.{w, u} q) n)) (ENNReal.ofReal (Metric.hausdorffDist.{w}
  (Set.range.{w, u + 1} p) (Set.range.{w, u + 1} q))) := by
  exact _root_.TDA.Persistence.Cech.bottleneck_dgm_le_hausdorffDist

end ComparatorStatement.TDA.Persistence.Cech
