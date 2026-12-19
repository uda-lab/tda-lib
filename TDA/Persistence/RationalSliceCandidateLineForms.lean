import TDA.Persistence.CompactSliceCandidateArrangement
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace TDA.Persistence.RationalSliceMatching

open AffineRatioArrangement

/-- A rational affine cut in the compact chart. -/
structure RationalAffineForm where
  pCoeff : ℚ
  qCoeff : ℚ
  const : ℚ
  deriving DecidableEq, Inhabited, Repr

/-- Regard a rational affine cut as a real affine cut. -/
def RationalAffineForm.toReal (f : RationalAffineForm) : AffineForm :=
  ⟨f.pCoeff, f.qCoeff, f.const⟩

private def RationalAffineForm.scale (a : ℚ) (f : RationalAffineForm) :
    RationalAffineForm :=
  ⟨a * f.pCoeff, a * f.qCoeff, a * f.const⟩

private def RationalAffineForm.lineScale (f : RationalAffineForm) : ℚ :=
  if f.pCoeff ≠ 0 then f.pCoeff
  else if f.qCoeff ≠ 0 then f.qCoeff
  else f.const

/-- A canonical rational representative of the line defined by a nonzero affine form.
The zero form remains zero. -/
def RationalAffineForm.lineNormalForm (f : RationalAffineForm) : RationalAffineForm :=
  if f.pCoeff ≠ 0 then ⟨1, f.qCoeff / f.pCoeff, f.const / f.pCoeff⟩
  else if f.qCoeff ≠ 0 then ⟨0, 1, f.const / f.qCoeff⟩
  else if f.const ≠ 0 then ⟨0, 0, 1⟩
  else ⟨0, 0, 0⟩

private theorem RationalAffineForm.eq_lineScale_normalForm (f : RationalAffineForm) :
    f = RationalAffineForm.scale f.lineScale f.lineNormalForm := by
  cases f with
  | mk p q c =>
    by_cases hp : p ≠ 0
    · simp only [RationalAffineForm.lineScale, if_pos hp,
        RationalAffineForm.lineNormalForm, if_pos hp, RationalAffineForm.scale,
        RationalAffineForm.mk.injEq]
      constructor
      · ring
      · constructor <;> field_simp [hp] <;> ring
    · by_cases hq : q ≠ 0
      · have hp0 : p = 0 := not_ne_iff.mp hp
        simp [RationalAffineForm.lineScale, RationalAffineForm.lineNormalForm,
          RationalAffineForm.scale, hp0, hq] <;> field_simp [hq] <;> ring
      · by_cases hc : c ≠ 0
        · have hp0 : p = 0 := not_ne_iff.mp hp
          have hq0 : q = 0 := not_ne_iff.mp hq
          simp [RationalAffineForm.lineScale, RationalAffineForm.lineNormalForm,
            RationalAffineForm.scale, hp0, hq0, hc]
        · have hp0 : p = 0 := not_ne_iff.mp hp
          have hq0 : q = 0 := not_ne_iff.mp hq
          have hc0 : c = 0 := by simpa using hc
          subst p
          subst q
          subst c
          simp [RationalAffineForm.lineScale, RationalAffineForm.lineNormalForm,
            RationalAffineForm.scale]

private theorem RationalAffineForm.lineScale_ne_zero_of_ne_zero
    (f : RationalAffineForm) (hf : f ≠ (⟨0, 0, 0⟩ : RationalAffineForm)) :
    f.lineScale ≠ 0 := by
  cases f with
  | mk p q c =>
    by_cases hp : p ≠ 0
    · simp [RationalAffineForm.lineScale, hp]
    · by_cases hq : q ≠ 0
      · simp [RationalAffineForm.lineScale, hp, hq]
      · have hc : c ≠ 0 := by
          intro hc
          apply hf
          simp [not_ne_iff.mp hp, not_ne_iff.mp hq, hc]
        simp [RationalAffineForm.lineScale, hp, hq, hc]

/-- The determinant of the two linear coefficient rows of rational affine forms. -/
def rationalDeterminant (f g : RationalAffineForm) : ℚ :=
  f.pCoeff * g.qCoeff - f.qCoeff * g.pCoeff

private theorem rationalDeterminant_scale (a b : ℚ) (f g : RationalAffineForm) :
    rationalDeterminant (RationalAffineForm.scale a f) (RationalAffineForm.scale b g) =
      a * b * rationalDeterminant f g := by
  simp [rationalDeterminant, RationalAffineForm.scale]
  ring

/-- A nonzero determinant is unchanged by canonical line normalization. -/
theorem rationalDeterminant_lineNormalForm_ne_iff (f g : RationalAffineForm) :
    rationalDeterminant f g ≠ 0 ↔
      rationalDeterminant f.lineNormalForm g.lineNormalForm ≠ 0 := by
  by_cases hf : f = (⟨0, 0, 0⟩ : RationalAffineForm)
  · subst f
    simp [RationalAffineForm.lineNormalForm, rationalDeterminant]
  by_cases hg : g = (⟨0, 0, 0⟩ : RationalAffineForm)
  · subst g
    simp [RationalAffineForm.lineNormalForm, rationalDeterminant]
  have hscaleF := RationalAffineForm.lineScale_ne_zero_of_ne_zero f hf
  have hscaleG := RationalAffineForm.lineScale_ne_zero_of_ne_zero g hg
  have hdetEq : rationalDeterminant f g =
      f.lineScale * g.lineScale *
        rationalDeterminant f.lineNormalForm g.lineNormalForm := by
    calc
      rationalDeterminant f g = rationalDeterminant
          (RationalAffineForm.scale f.lineScale f.lineNormalForm)
          (RationalAffineForm.scale g.lineScale g.lineNormalForm) := by
        rw [← RationalAffineForm.eq_lineScale_normalForm f,
          ← RationalAffineForm.eq_lineScale_normalForm g]
      _ = f.lineScale * g.lineScale *
          rationalDeterminant f.lineNormalForm g.lineNormalForm :=
        rationalDeterminant_scale _ _ _ _
  rw [hdetEq]
  simp [mul_ne_zero hscaleF hscaleG]

private def rationalIntersectionPoint (f g : RationalAffineForm) : ℚ × ℚ :=
  ((f.qCoeff * g.const - g.qCoeff * f.const) / rationalDeterminant f g,
   (g.pCoeff * f.const - f.pCoeff * g.const) / rationalDeterminant f g)

/-- The exact Cramer intersection of two rational affine cuts. -/
def candidateIntersection (f g : RationalAffineForm) : ℚ × ℚ :=
  rationalIntersectionPoint f g

private theorem rationalIntersectionPoint_scale (a b : ℚ) (f g : RationalAffineForm)
    (ha : a ≠ 0) (hb : b ≠ 0) (hdet : rationalDeterminant f g ≠ 0) :
    rationalIntersectionPoint (RationalAffineForm.scale a f)
      (RationalAffineForm.scale b g) = rationalIntersectionPoint f g := by
  unfold rationalIntersectionPoint
  apply Prod.ext
  · rw [rationalDeterminant_scale]
    simp only [RationalAffineForm.scale]
    field_simp [ha, hb, hdet]
  · rw [rationalDeterminant_scale]
    simp only [RationalAffineForm.scale]
    field_simp [ha, hb, hdet]

private theorem rationalIntersectionPoint_lineNormalForm_eq (f g : RationalAffineForm)
    (hdet : rationalDeterminant f g ≠ 0) :
    rationalIntersectionPoint f g =
      rationalIntersectionPoint f.lineNormalForm g.lineNormalForm := by
  have hdetNormal := (rationalDeterminant_lineNormalForm_ne_iff f g).mp hdet
  have hf : f ≠ (⟨0, 0, 0⟩ : RationalAffineForm) := by
    intro h
    subst f
    simp [rationalDeterminant] at hdet
  have hg : g ≠ (⟨0, 0, 0⟩ : RationalAffineForm) := by
    intro h
    subst g
    simp [rationalDeterminant] at hdet
  have hscaleF := RationalAffineForm.lineScale_ne_zero_of_ne_zero f hf
  have hscaleG := RationalAffineForm.lineScale_ne_zero_of_ne_zero g hg
  calc
    rationalIntersectionPoint f g =
        rationalIntersectionPoint
          (RationalAffineForm.scale f.lineScale f.lineNormalForm)
          (RationalAffineForm.scale g.lineScale g.lineNormalForm) := by
      rw [← RationalAffineForm.eq_lineScale_normalForm f,
        ← RationalAffineForm.eq_lineScale_normalForm g]
    _ = rationalIntersectionPoint f.lineNormalForm g.lineNormalForm :=
      rationalIntersectionPoint_scale f.lineScale g.lineScale
        f.lineNormalForm g.lineNormalForm hscaleF hscaleG hdetNormal

/-- Canonical line representatives preserve every nonparallel intersection. -/
theorem candidateIntersection_lineNormalForm_eq (f g : RationalAffineForm)
    (hdet : rationalDeterminant f g ≠ 0) :
    candidateIntersection f g =
      candidateIntersection f.lineNormalForm g.lineNormalForm :=
  rationalIntersectionPoint_lineNormalForm_eq f g hdet

/-- The rational Cramer point casts to the real intersection of the same affine cuts. -/
theorem candidateIntersection_toReal (f g : RationalAffineForm)
    (hdet : rationalDeterminant f g ≠ 0) :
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
