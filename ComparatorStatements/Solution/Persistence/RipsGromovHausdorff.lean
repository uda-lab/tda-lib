import TDA.Persistence.RipsGromovHausdorff

universe u v w z

namespace ComparatorStatement.TDA.Persistence.Rips

theorem bottleneck_diagram_le_two_mul_hausdorffDist :
  ∀ (k : Type z) [inst : Field.{z} k] {X : Type u} {Y : Type v} {Z : Type w} [inst_1 :
  Fintype.{u} X] [inst_2 : Fintype.{v} Y] [inst_3 : MetricSpace.{u} X] [inst_4 :
  MetricSpace.{v} Y] [Nonempty.{u + 1} X] [Nonempty.{v + 1} Y] [inst_7 : MetricSpace.{w}
  Z] {f : X → Z} {g : Y → Z}, Isometry.{u, w} f → Isometry.{v, w} g → ∀ (n : ℕ), LE.le.{0}
  (TDA.Persistence.bottleneck (TDA.Persistence.Rips.diagram.{u, z} k X n)
  (TDA.Persistence.Rips.diagram.{v, z} k Y n)) (ENNReal.ofReal (HMul.hMul.{0, 0, 0} 2
  (Metric.hausdorffDist.{w} (Set.range.{w, u + 1} f) (Set.range.{w, v + 1} g)))) := by
  exact _root_.TDA.Persistence.Rips.bottleneck_diagram_le_two_mul_hausdorffDist

end ComparatorStatement.TDA.Persistence.Rips
