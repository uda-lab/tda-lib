import TDA.Sheaf.RationalPointProjectionExamples
import TDA.Sheaf.RealPointProjectionFixture

namespace TDA.Sheaf.RationalPointProjection

/-- In every nonzero rational direction, the fixture returns a finite squared distance
of at most one half. -/
theorem fixture_le_half (v : Pt) (hv : v ≠ 0) :
    ∃ q : ℚ, squaredDistance v diagonalCloud offDiagonalCloud = .finite q ∧ q ≤ 1 / 2 := by
  refine ⟨_, fixture_all_directions v hv, ?_⟩
  have h : ((v.1 : ℝ), (v.2 : ℝ)) ≠ (0, 0) := by
    intro he
    have h₁ : (v.1 : ℝ) = 0 := congrArg Prod.fst he
    have h₂ : (v.2 : ℝ) = 0 := congrArg Prod.snd he
    exact hv (Prod.ext (Rat.cast_eq_zero.mp h₁) (Rat.cast_eq_zero.mp h₂))
  have hb := RealPointProjectionFixture.squaredDistance_le_half (v.1 : ℝ) (v.2 : ℝ) h
  rw [RealPointProjectionFixture.squaredDistance_eq (v.1 : ℝ) (v.2 : ℝ) h] at hb
  apply (Rat.cast_le (K := ℝ)).mp
  push_cast
  exact hb

example :
    squaredDistance (-2, 1) diagonalCloud offDiagonalCloud = .finite (1 / 5) := by
  rw [fixture_all_directions (-2, 1) (by norm_num)]
  norm_num [min_def]

end TDA.Sheaf.RationalPointProjection
