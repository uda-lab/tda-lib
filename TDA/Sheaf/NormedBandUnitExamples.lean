import TDA.Sheaf.NormedBandUnit

/-! Derived units of lens fibres and of the forget-middle projection on the plane. -/

set_option autoImplicit false

noncomputable section

open CategoryTheory Metric
open TDA.Sheaf TDA.Sheaf.NormedBand

namespace TDA.Sheaf.NormedBandUnitExamples

attribute [local instance] HasDerivedCategory.standard

variable (k : Type) [Ring k]

/-- The derived unit of `pr₁₃` on the plane at radii `1` and `2`. -/
example : IsIso (derivedUnit k (pr₁₃ (Fin 2 → ℝ) 1 2)) :=
  isIso_derivedUnit_pr₁₃ k (Fin 2 → ℝ) zero_le_one zero_le_two

/-- The derived unit of `pr₁₃` on the plane at radii `0` and `0`, where every lens is a point. -/
example : IsIso (derivedUnit k (pr₁₃ (Fin 2 → ℝ) 0 0)) :=
  isIso_derivedUnit_pr₁₃ k (Fin 2 → ℝ) le_rfl le_rfl

/-- The derived unit of a closed ball of `Fin 3 → ℝ` with nonnegative radius. -/
example (x : Fin 3 → ℝ) {a : ℝ} (ha : 0 ≤ a) :
    IsIso (derivedUnit k (toPt (TopCat.of (closedBall x a)))) :=
  isIso_derivedUnit_toPt_of_isCompact_convex k (isCompact_closedBall x a) (convex_closedBall x a)
    (nonempty_closedBall.2 ha)

/-- A lens at the boundary distance for the supremum norm: the unit is invertible although the
lens is not a point. -/
example : IsIso (derivedUnit k
    (toPt (TopCat.of (lens (0 : Fin 2 → ℝ) ![2, 0] 1 1)))) :=
  isIso_derivedUnit_toPt_of_isCompact_convex k (isCompact_lens _ _ 1 1) (convex_lens _ _ 1 1)
    ((lens_nonempty_iff zero_le_one zero_le_one).2 (by
      rw [dist_pi_le_iff (by norm_num)]
      intro i
      fin_cases i <;> norm_num [Real.dist_eq]))

end TDA.Sheaf.NormedBandUnitExamples
