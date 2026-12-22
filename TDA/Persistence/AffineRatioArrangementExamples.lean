import TDA.Persistence.AffineRatioArrangementDomination
import Mathlib.Tactic

set_option autoImplicit false

noncomputable section

namespace TDA.Persistence.AffineRatioArrangement

/-- A square used by the finite-arrangement examples. -/
private def exampleBox : Box := ⟨-1, 1, by norm_num, -1, 1, by norm_num⟩

private def exampleSideForms : Fin 4 → AffineForm := exampleBox.sideForm

private theorem exampleSideForms_present : exampleBox.hasSideForms exampleSideForms := by
  intro i
  exact ⟨i, rfl⟩

private theorem exampleBox_bounds {x : Point} (hx : x ∈ exampleBox.contains) :
    -1 ≤ x.1 ∧ x.1 ≤ 1 ∧ -1 ≤ x.2 ∧ x.2 ≤ 1 := by
  simpa [Box.contains, exampleBox] using hx

private def noCutFunction (x : Point) : ℝ := |x.2| / (2 - x.1)

private theorem noCutFunction_continuous : ContinuousOn noCutFunction exampleBox.contains := by
  have hnum : Continuous fun x : Point => |x.2| := by fun_prop
  have hden : Continuous fun x : Point => 2 - x.1 := by fun_prop
  change ContinuousOn (fun x : Point => |x.2| / (2 - x.1)) exampleBox.contains
  apply hnum.continuousOn.div hden.continuousOn
  intro x hx
  have hbox := exampleBox_bounds hx
  have hp : x.1 ≤ 1 := hbox.2.1
  exact ne_of_gt (by linarith)

private theorem noCutFunction_formula :
    HasOpenCellFormula exampleBox exampleSideForms noCutFunction := by
  intro w hw
  refine ⟨⟨0, 1, 0⟩, ⟨-1, 0, 2⟩, ?_, ?_⟩
  · intro x hx hc
    simp [AffineForm.eval]
    have hbox := exampleBox_bounds hx
    linarith [hbox.2.1]
  · intro y hy hsign
    simp [noCutFunction, AffineForm.eval]
    all_goals ring_nf

private theorem noCut_corner_candidate :
    (1, 1) ∈ exampleBox.candidatePoints exampleSideForms := by
  rw [mem_candidatePoints_iff]
  have hbox : (1, 1) ∈ exampleBox.contains := by
    change -1 ≤ 1 ∧ 1 ≤ 1 ∧ -1 ≤ 1 ∧ 1 ≤ 1
    norm_num
  have hdet : determinant (exampleSideForms 1) (exampleSideForms 3) ≠ 0 := by
    norm_num [exampleSideForms, determinant, Box.sideForm, exampleBox]
  have hp : intersectionPoint (exampleSideForms 1) (exampleSideForms 3) =
      (1, 1) := by
    norm_num [exampleSideForms, intersectionPoint, determinant, Box.sideForm,
      exampleBox]
  exact ⟨hbox, 1, 3, hdet, hp⟩

/-- The side-only example is maximized at the upper right corner. -/
private theorem noCut_corner_is_maximum {x : Point} (hx : x ∈ exampleBox.contains) :
    noCutFunction x ≤ noCutFunction (1, 1) := by
  have hbox := exampleBox_bounds hx
  have hnum : |x.2| ≤ 1 := by
    rw [abs_le]
    exact ⟨by linarith [hbox.2.2.1], by linarith [hbox.2.2.2]⟩
  have hden : 0 < 2 - x.1 := by linarith [hbox.2.1]
  have hdenLower : 1 ≤ 2 - x.1 := by linarith [hbox.2.1]
  calc
    noCutFunction x = |x.2| / (2 - x.1) := rfl
    _ ≤ 1 := by
      rw [div_le_iff₀ hden]
      nlinarith [hnum, hdenLower]
    _ = noCutFunction (1, 1) := by norm_num [noCutFunction]

private theorem noCut_generic_candidate_bound {x : Point} (hx : x ∈ exampleBox.contains) :
    ∃ y, y ∈ exampleBox.candidatePoints exampleSideForms ∧
      noCutFunction x ≤ noCutFunction y :=
  exists_candidate_dominating exampleBox exampleSideForms noCutFunction
    noCutFunction_continuous noCutFunction_formula exampleSideForms_present hx

private theorem sign_le_zero_of_sign_eq {a b : ℝ}
    (hs : SignType.sign a = SignType.sign b) (hb : b ≤ 0) : a ≤ 0 := by
  rcases eq_or_lt_of_le hb with hb0 | hbneg
  · have ha0 : a = 0 := sign_eq_zero_iff.mp (hs.trans (by simp [hb0]))
    simp [ha0]
  · exact (sign_eq_neg_one_iff.mp (hs.trans (sign_neg hbneg))).le

private theorem sign_pos_of_sign_eq {a b : ℝ}
    (hs : SignType.sign a = SignType.sign b) (hb : 0 < b) : 0 < a := by
  exact sign_eq_one_iff.mp (hs.trans (sign_pos hb))

private abbrev DiagonalIndex := Fin 4 ⊕ PUnit

private def diagonalForms : DiagonalIndex → AffineForm
  | Sum.inl i => exampleBox.sideForm i
  | Sum.inr _ => ⟨1, -1, 0⟩

private theorem diagonalForms_present : exampleBox.hasSideForms diagonalForms := by
  intro i
  exact ⟨Sum.inl i, rfl⟩

private def diagonalFunction (x : Point) : ℝ :=
  |x.1 - x.2| / (2 - min x.1 x.2)

private theorem diagonalFunction_continuous :
    ContinuousOn diagonalFunction exampleBox.contains := by
  have hnum : Continuous fun x : Point => |x.1 - x.2| := by fun_prop
  have hden : Continuous fun x : Point => 2 - min x.1 x.2 := by fun_prop
  change ContinuousOn (fun x : Point => |x.1 - x.2| / (2 - min x.1 x.2))
    exampleBox.contains
  apply hnum.continuousOn.div hden.continuousOn
  intro x hx
  have hbox := exampleBox_bounds hx
  have hp : x.1 ≤ 1 := hbox.2.1
  have hmin : min x.1 x.2 ≤ 1 := (min_le_left _ _).trans hp
  exact ne_of_gt (by linarith)

private theorem diagonalFunction_formula :
    HasOpenCellFormula exampleBox diagonalForms diagonalFunction := by
  intro w hw
  by_cases hwle : w.1 ≤ w.2
  · refine ⟨⟨1, -1, 0⟩, ⟨-1, 0, 2⟩, ?_, ?_⟩
    · intro x hx hc
      simp [AffineForm.eval]
      have hbox := exampleBox_bounds hx
      linarith [hbox.2.1]
    · intro y hy hsign
      have hdiag := congrFun hsign (Sum.inr PUnit.unit)
      have hwdiag : (diagonalForms (Sum.inr PUnit.unit)).eval w ≤ 0 := by
        simp [diagonalForms, AffineForm.eval]
        linarith
      have hydiag : (diagonalForms (Sum.inr PUnit.unit)).eval y ≤ 0 :=
        sign_le_zero_of_sign_eq hdiag hwdiag
      have hydiag' : y.1 - y.2 ≤ 0 := by
        simpa [diagonalForms, AffineForm.eval] using hydiag
      have hymin : min y.1 y.2 = y.1 := min_eq_left (by linarith)
      have hydiag'' : y.1 + -y.2 ≤ 0 := by simpa using hydiag'
      simp [diagonalFunction, AffineForm.eval, hymin,
        abs_of_nonpos hydiag', abs_of_nonpos hydiag'']
      all_goals ring_nf
  · refine ⟨⟨1, -1, 0⟩, ⟨0, -1, 2⟩, ?_, ?_⟩
    · intro x hx hc
      simp [AffineForm.eval]
      have hbox := exampleBox_bounds hx
      linarith [hbox.2.2.2]
    · intro y hy hsign
      have hdiag := congrFun hsign (Sum.inr PUnit.unit)
      have hwdiag : 0 < (diagonalForms (Sum.inr PUnit.unit)).eval w := by
        simp [diagonalForms, AffineForm.eval]
        have : w.2 < w.1 := lt_of_not_ge hwle
        linarith
      have hydiag : 0 < (diagonalForms (Sum.inr PUnit.unit)).eval y :=
        sign_pos_of_sign_eq hdiag hwdiag
      have hydiag' : 0 < y.1 - y.2 := by
        simpa [diagonalForms, AffineForm.eval] using hydiag
      have hymin : min y.1 y.2 = y.2 := min_eq_right (by linarith)
      have hydiag'' : 0 < y.1 + -y.2 := by simpa using hydiag'
      simp [diagonalFunction, AffineForm.eval, hymin,
        abs_of_pos hydiag', abs_of_pos hydiag'']
      all_goals ring_nf

private theorem diagonal_left_formula {x : Point} (h : x.1 ≤ x.2) :
    diagonalFunction x = |x.1 - x.2| / (2 - x.1) := by
  simp [diagonalFunction, min_eq_left h]

private theorem diagonal_right_formula {x : Point} (h : x.2 ≤ x.1) :
    diagonalFunction x = |x.1 - x.2| / (2 - x.2) := by
  simp [diagonalFunction, min_eq_right h]

private theorem diagonal_generic_candidate_bound {x : Point} (hx : x ∈ exampleBox.contains) :
    ∃ y, y ∈ exampleBox.candidatePoints diagonalForms ∧
      diagonalFunction x ≤ diagonalFunction y :=
  exists_candidate_dominating exampleBox diagonalForms diagonalFunction
    diagonalFunction_continuous diagonalFunction_formula diagonalForms_present hx

private def zeroFunction (_ : Point) : ℝ := 0

private theorem zeroFunction_continuous : ContinuousOn zeroFunction exampleBox.contains :=
  continuous_const.continuousOn

private theorem zeroFunction_formula {ι : Type*} (forms : ι → AffineForm) :
    HasOpenCellFormula exampleBox forms zeroFunction := by
  intro w hw
  refine ⟨⟨0, 0, 0⟩, ⟨0, 0, 1⟩, ?_, ?_⟩
  · intro x hx hc
    simp [AffineForm.eval]
  · intro y hy hsign
    simp [zeroFunction, AffineForm.eval]

private abbrev ConcurrentIndex := Fin 4 ⊕ Fin 3

private def concurrentForms : ConcurrentIndex → AffineForm
  | Sum.inl i => exampleBox.sideForm i
  | Sum.inr i => match i.val with
      | 0 => ⟨1, 0, 0⟩
      | 1 => ⟨0, 1, 0⟩
      | _ => ⟨1, -1, 0⟩

private theorem concurrentForms_present : exampleBox.hasSideForms concurrentForms := by
  intro i
  exact ⟨Sum.inl i, rfl⟩

private theorem concurrentCuts_candidate_bound {x : Point} (hx : x ∈ exampleBox.contains) :
    ∃ y, y ∈ exampleBox.candidatePoints concurrentForms ∧
      zeroFunction x ≤ zeroFunction y :=
  exists_candidate_dominating exampleBox concurrentForms zeroFunction
    zeroFunction_continuous (zeroFunction_formula concurrentForms)
    concurrentForms_present hx

private abbrev DegenerateIndex := Fin 4 ⊕ Fin 7

private def degenerateForms : DegenerateIndex → AffineForm
  | Sum.inl i => exampleBox.sideForm i
  | Sum.inr i => match i.val with
      | 0 => ⟨1, -1, 0⟩
      | 1 => ⟨1, -1, 0⟩
      | 2 => ⟨1, -1, (1 / 2 : ℝ)⟩
      | 3 => ⟨0, 0, 0⟩
      | 4 => exampleBox.sideForm 0
      | 5 => ⟨1, 0, 0⟩
      | _ => ⟨0, 1, 0⟩

private theorem degenerateForms_present : exampleBox.hasSideForms degenerateForms := by
  intro i
  exact ⟨Sum.inl i, rfl⟩

private theorem degenerateCuts_candidate_bound {x : Point} (hx : x ∈ exampleBox.contains) :
    ∃ y, y ∈ exampleBox.candidatePoints degenerateForms ∧
      zeroFunction x ≤ zeroFunction y :=
  exists_candidate_dominating exampleBox degenerateForms zeroFunction
    zeroFunction_continuous (zeroFunction_formula degenerateForms)
    degenerateForms_present hx

private abbrev SideCellIndex := Fin 4 ⊕ PUnit

private def sideCellForms : SideCellIndex → AffineForm
  | Sum.inl i => exampleBox.sideForm i
  | Sum.inr _ => ⟨0, 1, 0⟩

private theorem sideCellForms_present : exampleBox.hasSideForms sideCellForms := by
  intro i
  exact ⟨Sum.inl i, rfl⟩

private def sideCellFunction (x : Point) : ℝ := |x.2| / (2 - x.2)

private theorem sideCellFunction_continuous :
    ContinuousOn sideCellFunction exampleBox.contains := by
  have hnum : Continuous fun x : Point => |x.2| := by fun_prop
  have hden : Continuous fun x : Point => 2 - x.2 := by fun_prop
  change ContinuousOn (fun x : Point => |x.2| / (2 - x.2)) exampleBox.contains
  apply hnum.continuousOn.div hden.continuousOn
  intro x hx
  have hbox := exampleBox_bounds hx
  exact ne_of_gt (by linarith [hbox.2.2.2])

private theorem sideCellFunction_formula_for {ι : Type*} (forms : ι → AffineForm) :
    HasOpenCellFormula exampleBox forms sideCellFunction := by
  intro w hw
  refine ⟨⟨0, 1, 0⟩, ⟨0, -1, 2⟩, ?_, ?_⟩
  · intro x hx hc
    simp [AffineForm.eval]
    have hbox := exampleBox_bounds hx
    linarith [hbox.2.2.2]
  · intro y hy hsign
    simp [sideCellFunction, AffineForm.eval]
    all_goals ring_nf

private theorem sideCellFunction_formula :
    HasOpenCellFormula exampleBox sideCellForms sideCellFunction :=
  sideCellFunction_formula_for sideCellForms

private theorem degenerateCuts_sSup_eq_candidates :
    sSup (sideCellFunction '' exampleBox.contains) =
      (exampleBox.candidatePoints degenerateForms).sup'
        (candidatePoints_nonempty exampleBox degenerateForms degenerateForms_present)
        sideCellFunction :=
  sSup_on_box_eq_candidate_sup exampleBox degenerateForms sideCellFunction
    sideCellFunction_continuous (sideCellFunction_formula_for degenerateForms)
    degenerateForms_present

private theorem sideCell_positive_part_le_one {x : Point} (hx : x ∈ exampleBox.contains)
    (hqx : 0 ≤ x.2) : sideCellFunction x ≤ 1 := by
  have hbox := exampleBox_bounds hx
  have hden : 0 < 2 - x.2 := by linarith [hbox.2.2.2]
  rw [sideCellFunction, abs_of_nonneg hqx, div_le_iff₀ hden]
  linarith [hbox.2.2.2]

private theorem sideCell_attains_one_on_box_side :
    sideCellFunction (0, 1) = 1 := by
  norm_num [sideCellFunction]

private theorem sideCell_generic_candidate_bound {x : Point}
    (hx : x ∈ exampleBox.contains) :
    ∃ y, y ∈ exampleBox.candidatePoints sideCellForms ∧
      sideCellFunction x ≤ sideCellFunction y :=
  exists_candidate_dominating exampleBox sideCellForms sideCellFunction
    sideCellFunction_continuous sideCellFunction_formula sideCellForms_present hx

end TDA.Persistence.AffineRatioArrangement
