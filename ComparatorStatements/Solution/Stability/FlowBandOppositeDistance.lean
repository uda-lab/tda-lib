import TDA.Stability.FlowBandOppositeDistance

universe u_1 u_2 u_3 u_4 u_5

namespace ComparatorStatement.TDA.Sheaf.BandConvolution

theorem distance_eq_bandOpFlow :
  ∀ (k : Type) [inst : Ring.{0} k] [inst_1 : HasDerivedCategory.{u_1, 0, 1}
  (TDA.Sheaf.TopologicalSheaf.{1, 0, 0} (ModuleCat.{0, 0} k) TDA.Sheaf.realLine)] [inst_2
  : (a : ℝ) → HasDerivedCategory.{u_2, 0, 1} (TDA.Sheaf.TopologicalSheaf.{1, 0, 0}
  (ModuleCat.{0, 0} k) (TDA.Sheaf.BandConvolution.D a))] [inst_3 : (a b : ℝ) →
  HasDerivedCategory.{u_3, 0, 1} (TDA.Sheaf.TopologicalSheaf.{1, 0, 0} (ModuleCat.{0, 0}
  k) (TDA.Sheaf.BandConvolution.Z a b))] [inst_4 : HasDerivedCategory.{u_4, 0, 1}
  (TDA.Sheaf.TopologicalSheaf.{1, 0, 0} (ModuleCat.{0, 0} k) TDA.Sheaf.pt)] [inst_5 : (u v
  : ℝ) → HasDerivedCategory.{u_5, 0, 1} (TDA.Sheaf.TopologicalSheaf.{1, 0, 0}
  (ModuleCat.{0, 0} k) ↧↑(Set.Icc.{0} u v))] (F G : DerivedCategory.Plus.{u_1, 0, 1}
  (TDA.Sheaf.TopologicalSheaf.{1, 0, 0} (ModuleCat.{0, 0} k) TDA.Sheaf.realLine)), Eq.{1}
  (TDA.Sheaf.BandConvolution.distance.{u_1, u_2, u_3, u_4, u_5} F G)
  (TDA.Stability.Flow.interleavingDist.{u_1, 1}
  (TDA.Sheaf.BandConvolution.bandOpFlow.{u_1, u_2, u_3, u_4, u_5} k) (Opposite.op.{2} F)
  (Opposite.op.{2} G)) := by
  exact _root_.TDA.Sheaf.BandConvolution.distance_eq_bandOpFlow

end ComparatorStatement.TDA.Sheaf.BandConvolution
