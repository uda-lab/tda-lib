import Mathlib.Basic.Sign.Defs
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.Real.Lemmas

set_option autoImplicit false

namespace TDA.Persistence.AffineRatioArrangement

noncomputable section

/-- A point in the real affine plane. -/
abbrev Point := ℝ × ℝ

/-- An affine form on the real plane, including constant and zero forms. -/
structure AffineForm where
  pCoeff : ℝ
  qCoeff : ℝ
  const : ℝ

/-- Evaluate an affine form at a point. -/
def AffineForm.eval (f : AffineForm) (x : Point) : ℝ :=
  f.pCoeff * x.1 + f.qCoeff * x.2 + f.const

/-- Evaluate the linear part of an affine form on a direction. -/
def AffineForm.linearEval (f : AffineForm) (d : Point) : ℝ :=
  f.pCoeff * d.1 + f.qCoeff * d.2

/-- A nondegenerate closed rectangle with real endpoints. -/
structure Box where
  pLo : ℝ
  pHi : ℝ
  pLt : pLo < pHi
  qLo : ℝ
  qHi : ℝ
  qLt : qLo < qHi

/-- Membership in the closed box. -/
def Box.contains (B : Box) : Set Point :=
  {x | B.pLo ≤ x.1 ∧ x.1 ≤ B.pHi ∧ B.qLo ≤ x.2 ∧ x.2 ≤ B.qHi}

/-- Membership in the open interior of the box. -/
def Box.openContains (B : Box) : Set Point :=
  {x | B.pLo < x.1 ∧ x.1 < B.pHi ∧ B.qLo < x.2 ∧ x.2 < B.qHi}

/-- The center of the box. -/
def Box.center (B : Box) : Point :=
  ((B.pLo + B.pHi) / 2, (B.qLo + B.qHi) / 2)

/-- The four inward-oriented affine forms defining the sides of a box. -/
def Box.sideForm (B : Box) (i : Fin 4) : AffineForm :=
  match i.val with
  | 0 => ⟨1, 0, -B.pLo⟩
  | 1 => ⟨-1, 0, B.pHi⟩
  | 2 => ⟨0, 1, -B.qLo⟩
  | _ => ⟨0, -1, B.qHi⟩

/-- A finite indexed family contains each inward-oriented side form exactly. -/
def Box.hasSideForms {ι : Type*} (B : Box) (forms : ι → AffineForm) : Prop :=
  ∀ j : Fin 4, ∃ i, forms i = B.sideForm j

/-- Affine interpolation from one point to another. -/
def interpolate (x y : Point) (t : ℝ) : Point :=
  ((1 - t) * x.1 + t * y.1, (1 - t) * x.2 + t * y.2)

/-- Affine evaluation commutes with interpolation between two plane points. -/
@[simp]
theorem AffineForm.eval_interpolate (f : AffineForm) (x y : Point) (t : ℝ) :
    f.eval (interpolate x y t) = (1 - t) * f.eval x + t * f.eval y := by
  simp [AffineForm.eval, interpolate]
  ring

/-- Interpolation between points in the closed box remains in the closed box. -/
theorem Box.contains_interpolate (B : Box) {x y : Point}
    (hx : x ∈ B.contains) (hy : y ∈ B.contains) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : interpolate x y t ∈ B.contains := by
  change B.pLo ≤ (1 - t) * x.1 + t * y.1 ∧
    (1 - t) * x.1 + t * y.1 ≤ B.pHi ∧
    B.qLo ≤ (1 - t) * x.2 + t * y.2 ∧
    (1 - t) * x.2 + t * y.2 ≤ B.qHi
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    nlinarith [mul_nonneg (sub_nonneg.mpr ht1) (sub_nonneg.mpr hx.1),
      mul_nonneg ht0 (sub_nonneg.mpr hy.1),
      mul_nonneg (sub_nonneg.mpr ht1) (sub_nonneg.mpr (And.left (And.right hx))),
      mul_nonneg ht0 (sub_nonneg.mpr (And.left (And.right hy))),
      mul_nonneg (sub_nonneg.mpr ht1) (sub_nonneg.mpr (And.left (And.right (And.right hx)))),
      mul_nonneg ht0 (sub_nonneg.mpr (And.left (And.right (And.right hy)))),
      mul_nonneg (sub_nonneg.mpr ht1) (sub_nonneg.mpr (And.right (And.right (And.right hx)))),
      mul_nonneg ht0 (sub_nonneg.mpr (And.right (And.right (And.right hy))))]

/-- The center of a nondegenerate box lies in its open interior. -/
@[simp]
theorem Box.center_mem_openContains (B : Box) : B.center ∈ B.openContains := by
  change B.pLo < (B.pLo + B.pHi) / 2 ∧ (B.pLo + B.pHi) / 2 < B.pHi ∧
    B.qLo < (B.qLo + B.qHi) / 2 ∧ (B.qLo + B.qHi) / 2 < B.qHi
  refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith [B.pLt, B.qLt]

/-- The sign vector of a point with respect to an indexed family of affine forms. -/
def signVector {ι : Type*} (forms : ι → AffineForm) (x : Point) : ι → SignType :=
  fun i => SignType.sign ((forms i).eval x)

/-- A point is weakly compatible with a sign vector when it lies on, or in, each
indicated closed half-space; zero signs require equality on the corresponding form. -/
def weaklyCompatible {ι : Type*} (forms : ι → AffineForm) (x : Point)
    (σ : ι → SignType) : Prop :=
  (∀ i, SignType.sign ((forms i).eval x) = 0 ∨
    SignType.sign ((forms i).eval x) = σ i) ∧
  (∀ i, σ i = 0 → (forms i).eval x = 0)

/-- Each open-box sign class has one absolute-affine-over-positive-affine formula.
The denominator is required to stay positive on the weakly compatible part of the
closed box, while the formula itself is assumed only in the open box. -/
def HasOpenCellFormula {ι : Type*} (B : Box) (forms : ι → AffineForm)
    (F : Point → ℝ) : Prop :=
  ∀ w, w ∈ B.openContains → ∃ N D : AffineForm,
    (∀ x, x ∈ B.contains → weaklyCompatible forms x (signVector forms w) →
      0 < D.eval x) ∧
    (∀ y, y ∈ B.openContains → signVector forms y = signVector forms w →
      F y = |N.eval y| / D.eval y)

/-- The quotient of two affine functions of one real variable. -/
def affineQuotient (a b c d t : ℝ) : ℝ := (a * t + b) / (c * t + d)

/-- An affine quotient with positive denominator is monotone when its determinant
`a*d-b*c` is nonnegative. -/
theorem affineQuotient_monotoneOn (a b c d lo hi : ℝ)
    (hdet : 0 ≤ a * d - b * c)
    (hden : ∀ t ∈ Set.Icc lo hi, 0 < c * t + d) :
    MonotoneOn (affineQuotient a b c d) (Set.Icc lo hi) := by
  intro x hx y hy hxy
  rw [affineQuotient, affineQuotient, div_le_div_iff₀ (hden x hx) (hden y hy)]
  nlinarith [mul_nonneg hdet (sub_nonneg.mpr hxy)]

/-- An affine quotient with positive denominator is antitone when its determinant
`a*d-b*c` is nonpositive. -/
theorem affineQuotient_antitoneOn (a b c d lo hi : ℝ)
    (hdet : a * d - b * c ≤ 0)
    (hden : ∀ t ∈ Set.Icc lo hi, 0 < c * t + d) :
    AntitoneOn (affineQuotient a b c d) (Set.Icc lo hi) := by
  intro x hx y hy hxy
  rw [affineQuotient, affineQuotient, div_le_div_iff₀ (hden y hy) (hden x hx)]
  nlinarith [mul_nonpos_of_nonpos_of_nonneg hdet (sub_nonneg.mpr hxy)]

/-- The absolute value of an affine quotient on an interval is bounded by its two
endpoint values when the denominator stays positive. -/
theorem abs_affineQuotient_le_max_endpoints (a b c d lo hi t : ℝ)
    (hlo : lo ≤ hi) (ht : t ∈ Set.Icc lo hi)
    (hden : ∀ s ∈ Set.Icc lo hi, 0 < c * s + d) :
    |affineQuotient a b c d t| ≤
      max |affineQuotient a b c d lo| |affineQuotient a b c d hi| := by
  have hlo' : lo ∈ Set.Icc lo hi := ⟨le_rfl, hlo⟩
  have hhi' : hi ∈ Set.Icc lo hi := ⟨hlo, le_rfl⟩
  by_cases hdet : 0 ≤ a * d - b * c
  · have hmono := affineQuotient_monotoneOn a b c d lo hi hdet hden
    have hleft := hmono hlo' ht ht.1
    have hright := hmono ht hhi' ht.2
    rw [abs_le]
    constructor
    · calc
        -max |affineQuotient a b c d lo| |affineQuotient a b c d hi| ≤
            -|affineQuotient a b c d lo| := neg_le_neg (le_max_left _ _)
        _ ≤ affineQuotient a b c d lo := neg_abs_le _
        _ ≤ affineQuotient a b c d t := hleft
    · calc
        affineQuotient a b c d t ≤ affineQuotient a b c d hi := hright
        _ ≤ |affineQuotient a b c d hi| := le_abs_self _
        _ ≤ max |affineQuotient a b c d lo| |affineQuotient a b c d hi| :=
          le_max_right _ _
  · have hdet' : a * d - b * c ≤ 0 := le_of_not_ge hdet
    have hanti := affineQuotient_antitoneOn a b c d lo hi hdet' hden
    have hleft := hanti hlo' ht ht.1
    have hright := hanti ht hhi' ht.2
    rw [abs_le]
    constructor
    · calc
        -max |affineQuotient a b c d lo| |affineQuotient a b c d hi| ≤
            -|affineQuotient a b c d hi| := neg_le_neg (le_max_right _ _)
        _ ≤ affineQuotient a b c d hi := neg_abs_le _
        _ ≤ affineQuotient a b c d t := hright
    · calc
        affineQuotient a b c d t ≤ affineQuotient a b c d lo := hleft
        _ ≤ |affineQuotient a b c d lo| := le_abs_self _
        _ ≤ max |affineQuotient a b c d lo| |affineQuotient a b c d hi| :=
          le_max_left _ _

end

end TDA.Persistence.AffineRatioArrangement
