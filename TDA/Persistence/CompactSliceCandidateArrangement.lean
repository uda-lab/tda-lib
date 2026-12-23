import TDA.Persistence.CompactSliceChartBox
import TDA.Persistence.MatrixPresentationSliceActiveCost
import TDA.Persistence.AffineRatioArrangementDomination
import Mathlib.Tactic.Linarith

set_option autoImplicit false

universe u

noncomputable section

namespace TDA.Persistence

open AffineRatioArrangement

variable {k : Type u} [Field k] {g r g' r' : ℕ}

/-- The closed chart rectangle, including both limiting slope coordinates. -/
def compactSliceCandidateBox
    (X : MatrixPresentation k (Fin 2 → ℝ) g r)
    (Y : MatrixPresentation k (Fin 2 → ℝ) g' r') : Box := by
  have hB := compactSliceShearBound_pos X Y
  exact ⟨0, 1, by norm_num, -compactSliceShearBound X Y,
    compactSliceShearBound X Y, by linarith⟩

/-- Pull an affine cut in slope/intercept coordinates back to the compact chart. -/
def compactSliceSwitchChartForm (f : AffineSwitch.Form) : AffineForm :=
  ⟨f.A - f.C, f.B, f.C⟩

/-- The pulled-back cut evaluates to the old cut multiplied by `1-p`. -/
theorem compactSliceSwitchChartForm_eval
    (f : AffineSwitch.Form) (x : Point) (hx : x.1 < 1) :
    (compactSliceSwitchChartForm f).eval x =
      (1 - x.1) * f.eval (compactChartFromPlane x.1 x.2) := by
  have hden : 1 - x.1 ≠ 0 := ne_of_gt (sub_pos.mpr hx)
  simp [compactSliceSwitchChartForm, AffineForm.eval, AffineSwitch.Form.eval,
    compactChartFromPlane]
  field_simp [hden]
  ring

private theorem sign_mul_pos_left {a b : ℝ} (ha : 0 < a) :
    SignType.sign (a * b) = SignType.sign b := by
  rcases lt_trichotomy b 0 with hb | hb | hb
  · rw [sign_neg (mul_neg_of_pos_of_neg ha hb), sign_neg hb]
  · simp [hb]
  · rw [sign_pos (mul_pos ha hb), sign_pos hb]

/-- The chart arrangement contains the pulled cuts, the normalization cut, and
the four sides of the shear-bounded rectangle. -/
def compactSliceCandidateForms
    (X : MatrixPresentation k (Fin 2 → ℝ) g r)
    (Y : MatrixPresentation k (Fin 2 → ℝ) g' r') : Finset AffineForm := by
  classical
  let B := compactSliceCandidateBox X Y
  let S := X.affineGradeSet ∪ Y.affineGradeSet
  exact insert ⟨1, 0, -(1 / 2 : ℝ)⟩
    ((AffineSwitch.cuts S).image compactSliceSwitchChartForm ∪
      Finset.univ.image B.sideForm)

/-- Each side equation of the candidate box occurs in its chart arrangement. -/
theorem compactSliceCandidateForms_hasSideForms
    (X : MatrixPresentation k (Fin 2 → ℝ) g r)
    (Y : MatrixPresentation k (Fin 2 → ℝ) g' r') :
    (compactSliceCandidateBox X Y).hasSideForms
      (fun i : {f : AffineForm // f ∈ compactSliceCandidateForms X Y} => i.1) := by
  classical
  intro j
  let B := compactSliceCandidateBox X Y
  have hmem : B.sideForm j ∈ compactSliceCandidateForms X Y := by
    change B.sideForm j ∈ insert ⟨1, 0, -(1 / 2 : ℝ)⟩
      ((AffineSwitch.cuts (X.affineGradeSet ∪ Y.affineGradeSet)).image
          compactSliceSwitchChartForm ∪
        Finset.univ.image B.sideForm)
    simp only [Finset.mem_insert, Finset.mem_union]
    exact Or.inr (Or.inr (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩))
  exact ⟨⟨B.sideForm j, hmem⟩, rfl⟩

/-- The finite set of box-contained intersections of independent chart cuts. -/
def compactSliceCandidatePoints
    (X : MatrixPresentation k (Fin 2 → ℝ) g r)
    (Y : MatrixPresentation k (Fin 2 → ℝ) g' r') : Finset Point := by
  classical
  exact Box.candidatePoints (compactSliceCandidateBox X Y)
    (fun i : {f : AffineForm // f ∈ compactSliceCandidateForms X Y} => i.1)

/-- Membership in the closed candidate box: `0 ≤ p ≤ 1` and `|q|` at most the shear bound. -/
theorem compactSliceCandidateBox_contains_iff
    (X : MatrixPresentation k (Fin 2 → ℝ) g r)
    (Y : MatrixPresentation k (Fin 2 → ℝ) g' r') (x : Point) :
    x ∈ (compactSliceCandidateBox X Y).contains ↔
      0 ≤ x.1 ∧ x.1 ≤ 1 ∧ -compactSliceShearBound X Y ≤ x.2 ∧
        x.2 ≤ compactSliceShearBound X Y :=
  Iff.rfl

open Classical in
/-- A chart form is a candidate form exactly when it is the normalization cut `p = 1/2`, the
pullback of a slope/intercept cut of the two grade sets, or a side of the candidate box. -/
theorem mem_compactSliceCandidateForms_iff
    (X : MatrixPresentation k (Fin 2 → ℝ) g r)
    (Y : MatrixPresentation k (Fin 2 → ℝ) g' r') (f : AffineForm) :
    f ∈ compactSliceCandidateForms X Y ↔
      f = ⟨1, 0, -(1 / 2 : ℝ)⟩ ∨
        (∃ c ∈ AffineSwitch.cuts (X.affineGradeSet ∪ Y.affineGradeSet),
          compactSliceSwitchChartForm c = f) ∨
        ∃ j, (compactSliceCandidateBox X Y).sideForm j = f := by
  unfold compactSliceCandidateForms
  simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
    true_and]

/-- A chart point is a candidate exactly when it lies in the candidate box and is the
intersection point of two candidate forms with nonzero determinant. -/
theorem mem_compactSliceCandidatePoints_iff
    (X : MatrixPresentation k (Fin 2 → ℝ) g r)
    (Y : MatrixPresentation k (Fin 2 → ℝ) g' r') (x : Point) :
    x ∈ compactSliceCandidatePoints X Y ↔
      x ∈ (compactSliceCandidateBox X Y).contains ∧
        ∃ f ∈ compactSliceCandidateForms X Y, ∃ f' ∈ compactSliceCandidateForms X Y,
          determinant f f' ≠ 0 ∧ intersectionPoint f f' = x := by
  classical
  unfold compactSliceCandidatePoints
  rw [mem_candidatePoints_iff]
  simp only [Subtype.exists, exists_prop]

/-- The four box sides ensure that the candidate set contains its corners. -/
theorem compactSliceCandidatePoints_nonempty
    (X : MatrixPresentation k (Fin 2 → ℝ) g r)
    (Y : MatrixPresentation k (Fin 2 → ℝ) g' r') :
    (compactSliceCandidatePoints X Y).Nonempty :=
  candidatePoints_nonempty (compactSliceCandidateBox X Y)
    (fun i : {f : AffineForm // f ∈ compactSliceCandidateForms X Y} => i.1)
    (compactSliceCandidateForms_hasSideForms X Y)

/-- Chart sign classes inside the open rectangle pull back to one affine-switch
sign cell on positive slope/intercept parameters. -/
theorem compactSliceCandidateSignVector_eq_sameCell
    (X : MatrixPresentation k (Fin 2 → ℝ) g r)
    (Y : MatrixPresentation k (Fin 2 → ℝ) g' r')
    {x y : Point}
    (hx : x ∈ (compactSliceCandidateBox X Y).openContains)
    (hy : y ∈ (compactSliceCandidateBox X Y).openContains)
    (hsign :
      signVector (fun i : {f : AffineForm // f ∈ compactSliceCandidateForms X Y} => i.1) x =
        signVector (fun i : {f : AffineForm // f ∈ compactSliceCandidateForms X Y} => i.1) y) :
    AffineSwitch.SameCell (X.affineGradeSet ∪ Y.affineGradeSet)
      (compactChartFromPlane x.1 x.2) (compactChartFromPlane y.1 y.2) := by
  classical
  apply (AffineSwitch.sameCell_iff _ _ _).2
  intro f hf
  have hfx : compactSliceSwitchChartForm f ∈ compactSliceCandidateForms X Y := by
    change compactSliceSwitchChartForm f ∈ insert ⟨1, 0, -(1 / 2 : ℝ)⟩
      ((AffineSwitch.cuts (X.affineGradeSet ∪ Y.affineGradeSet)).image
          compactSliceSwitchChartForm ∪
        Finset.univ.image (compactSliceCandidateBox X Y).sideForm)
    simp only [Finset.mem_insert, Finset.mem_union]
    exact Or.inr (Or.inl (Finset.mem_image.mpr ⟨f, hf, rfl⟩))
  have hsign' := congrFun hsign ⟨compactSliceSwitchChartForm f, hfx⟩
  change SignType.sign ((compactSliceSwitchChartForm f).eval x) =
    SignType.sign ((compactSliceSwitchChartForm f).eval y) at hsign'
  have hxlt : x.1 < 1 := hx.2.1
  have hylt : y.1 < 1 := hy.2.1
  have hxscale : 0 < 1 - x.1 := sub_pos.mpr hxlt
  have hyscale : 0 < 1 - y.1 := sub_pos.mpr hylt
  have hevalx := compactSliceSwitchChartForm_eval f x hxlt
  have hevaly := compactSliceSwitchChartForm_eval f y hylt
  rw [hevalx, hevaly] at hsign'
  rw [sign_mul_pos_left hxscale, sign_mul_pos_left hyscale] at hsign'
  exact hsign'

end TDA.Persistence
