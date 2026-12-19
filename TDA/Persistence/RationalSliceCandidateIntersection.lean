import TDA.Persistence.CompactSliceCandidateArrangement
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace TDA.Persistence.RationalSliceMatching

/-- A rational affine cut in the compact chart. -/
structure RationalAffineForm where
  pCoeff : ℚ
  qCoeff : ℚ
  const : ℚ
  deriving DecidableEq, Inhabited, Repr

/-- Regard a rational affine cut as a real affine cut. -/
def RationalAffineForm.toReal (f : RationalAffineForm) : AffineRatioArrangement.AffineForm :=
  ⟨f.pCoeff, f.qCoeff, f.const⟩

/-- The determinant of the two linear coefficient rows of rational affine forms. -/
def rationalDeterminant (f g : RationalAffineForm) : ℚ :=
  f.pCoeff * g.qCoeff - f.qCoeff * g.pCoeff

private def rationalIntersectionPoint (f g : RationalAffineForm) : ℚ × ℚ :=
  ((f.qCoeff * g.const - g.qCoeff * f.const) / rationalDeterminant f g,
   (g.pCoeff * f.const - f.pCoeff * g.const) / rationalDeterminant f g)

/-- The exact Cramer intersection of two rational affine cuts. -/
def candidateIntersection (f g : RationalAffineForm) : ℚ × ℚ :=
  rationalIntersectionPoint f g

/-- The rational Cramer point casts to the real intersection of the same affine cuts. -/
theorem candidateIntersection_toReal (f g : RationalAffineForm) :
    AffineRatioArrangement.intersectionPoint f.toReal g.toReal =
      (((candidateIntersection f g).1 : ℝ), ((candidateIntersection f g).2 : ℝ)) := by
  apply Prod.ext
  · simp [AffineRatioArrangement.intersectionPoint, candidateIntersection,
      rationalIntersectionPoint, AffineRatioArrangement.determinant,
      rationalDeterminant, RationalAffineForm.toReal, Rat.cast_div]
  · simp [AffineRatioArrangement.intersectionPoint, candidateIntersection,
      rationalIntersectionPoint, AffineRatioArrangement.determinant,
      rationalDeterminant, RationalAffineForm.toReal, Rat.cast_div]

/-- The intersection of the lower vertical and upper horizontal box sides. -/
theorem candidateIntersection_lowerBoxCorner (b : ℚ) :
    candidateIntersection ⟨1, 0, 0⟩ ⟨0, -1, b⟩ = (0, b) := by
  norm_num [candidateIntersection, rationalIntersectionPoint, rationalDeterminant]

end TDA.Persistence.RationalSliceMatching
