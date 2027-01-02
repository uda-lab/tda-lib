import TDA.Persistence.RipsSampling

universe u v w

namespace ComparatorStatement.TDA.Persistence.Rips

theorem wasserstein_sampleLaw_le_gromovWasserstein_allDegrees :
  ∀ {X : Type u} {Y : Type v} [inst : MetricSpace.{u} X] [inst_1 : MetricSpace.{v} Y] (k :
  Type w) [inst_2 : Field.{w} k] (μ : PMF.{u} X) (ν : PMF.{v} Y) {p : ℝ}, LE.le.{0} 1 p →
  ∀ (n q : ℕ), LE.le.{0} 2 n → LE.le.{0} (TDA.Probability.wasserstein.{0, 0} p
  TDA.Persistence.bottleneck (TDA.Persistence.Rips.sampleLaw.{u, w} k μ n q)
  (TDA.Persistence.Rips.sampleLaw.{v, w} k ν n q)) (HMul.hMul.{0, 0, 0} (HPow.hPow.{0, 0,
  0} (↑(n.choose 2)) (Inv.inv.{0} p)) (HMul.hMul.{0, 0, 0} 2
  (TDA.Probability.gromovWasserstein.{u, v} p μ ν))) := by
  exact _root_.TDA.Persistence.Rips.wasserstein_sampleLaw_le_gromovWasserstein_allDegrees

end ComparatorStatement.TDA.Persistence.Rips
