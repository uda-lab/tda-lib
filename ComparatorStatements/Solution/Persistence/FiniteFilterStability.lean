import TDA.Persistence.FiniteFilterStability

universe u

namespace ComparatorStatement.TDA.Persistence

theorem bottleneck_dgm_le_faceSupDifference :
  ∀ {V : Type u} [inst : LinearOrder.{u} V] {K : PreAbstractSimplicialComplex.{u} V}
  [inst_1 : Fintype.{u} (TDA.Simplicial.TotalFace.{u} K)] (k : Type u) [inst_2 : Field.{u}
  k] (f g : TDA.Filtration.FilterFunction.{u, 0} K ℝ) (n : ℕ), LE.le.{0}
  (TDA.Persistence.bottleneck (TDA.Persistence.dgm.{u, 0} k f n) (TDA.Persistence.dgm.{u,
  0} k g n)) (ENNReal.ofReal (TDA.Persistence.faceSupDifference.{u} f g)) := by
  exact _root_.TDA.Persistence.bottleneck_dgm_le_faceSupDifference

end ComparatorStatement.TDA.Persistence
