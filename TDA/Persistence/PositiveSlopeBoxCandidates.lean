import TDA.Persistence.AffineRatioArrangementDomination
import TDA.Persistence.CompactSliceCandidateValue
import TDA.Persistence.MatrixPresentationSliceActiveCost
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Candidate points for slice costs on a positive-slope box

Let `B` be a closed box in slope/intercept coordinates whose slopes are all positive. The weighted
slice bottleneck of two matrix presentations with equal essential counts is finite and continuous
on `B`. The affine-switch cuts of the two grade sets, together with the sides of `B`, form an
arrangement on whose open sign classes this value is an absolute affine form over a positive affine
form: the constant `δ` at slopes at most one, and `δ` times the slope at larger slopes. Every value
on `B` is therefore dominated by the value at an intersection point of the arrangement in `B`.
-/

set_option autoImplicit false

universe u

noncomputable section

namespace TDA.Persistence

open AffineRatioArrangement
open scoped ENNReal

variable {k : Type u} [Field k] {g r g' r' : ℕ}

/-- The real value of the weighted slice bottleneck on the line of slope `x.1` and intercept
`x.2`. It is zero by convention at nonpositive slopes, and where the bottleneck is infinite. -/
def positiveSlopeRealValue (X : MatrixPresentation k (Fin 2 → ℝ) g r)
    (Y : MatrixPresentation k (Fin 2 → ℝ) g' r') (x : Point) : ℝ :=
  if hx : 0 < x.1 then
    ((PositiveAffineLine.slopeIntercept x.1 x.2 hx).val.weightedSliceBottleneck
      X.toPresentation.presented Y.toPresentation.presented
      X.finitelyPresented Y.finitelyPresented).toReal
  else 0

/-- The compact chart point of the line with slope `x.1` and intercept `x.2`. -/
private def chartPoint (x : Point) : Point := (x.1 / (1 + x.1), x.2 / (1 + x.1))

private theorem weighted_eq_chart (X : MatrixPresentation k (Fin 2 → ℝ) g r)
    (Y : MatrixPresentation k (Fin 2 → ℝ) g' r') (x : Point) (hx : 0 < x.1) :
    (PositiveAffineLine.slopeIntercept x.1 x.2 hx).val.weightedSliceBottleneck
        X.toPresentation.presented Y.toPresentation.presented
        X.finitelyPresented Y.finitelyPresented =
      compactSliceCandidateValue X Y (chartPoint x) := by
  have h1 : 0 < 1 + x.1 := by linarith
  have hp : x.1 / (1 + x.1) ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨div_pos hx h1, (div_lt_one h1).2 (by linarith)⟩
  have hsub : 1 - x.1 / (1 + x.1) = 1 / (1 + x.1) := by
    field_simp
    ring
  have hm : x.1 / (1 + x.1) / (1 - x.1 / (1 + x.1)) = x.1 := by
    rw [hsub]
    field_simp
  have hc : x.2 / (1 + x.1) / (1 - x.1 / (1 + x.1)) = x.2 := by
    rw [hsub]
    field_simp
  have h := compactSliceCandidateValue_eq_weightedSliceBottleneck X Y
    ⟨x.1 / (1 + x.1), hp⟩ (x.2 / (1 + x.1))
  simp only [hm, hc] at h
  exact h.symm

/-- With equal essential counts the weighted slice bottleneck is finite on every line of positive
slope, so it is recovered from its real value. -/
theorem ofReal_positiveSlopeRealValue (X : MatrixPresentation k (Fin 2 → ℝ) g r)
    (Y : MatrixPresentation k (Fin 2 → ℝ) g' r')
    (hEss : Module.finrank k X.coefficientCokernel =
      Module.finrank k Y.coefficientCokernel) (x : Point) (hx : 0 < x.1) :
    ENNReal.ofReal (positiveSlopeRealValue X Y x) =
      (PositiveAffineLine.slopeIntercept x.1 x.2 hx).val.weightedSliceBottleneck
        X.toPresentation.presented Y.toPresentation.presented
        X.finitelyPresented Y.finitelyPresented := by
  rw [positiveSlopeRealValue, dite_eq_left hx, ENNReal.ofReal_toReal]
  rw [weighted_eq_chart X Y x hx]
  exact compactSliceChartValue_ne_top_of_cokernel_finrank_eq X Y hEss _ _

/-- With equal essential counts the real slice value is continuous at positive slopes. -/
theorem positiveSlopeRealValue_continuousOn (X : MatrixPresentation k (Fin 2 → ℝ) g r)
    (Y : MatrixPresentation k (Fin 2 → ℝ) g' r')
    (hEss : Module.finrank k X.coefficientCokernel =
      Module.finrank k Y.coefficientCokernel) :
    ContinuousOn (positiveSlopeRealValue X Y) {x | 0 < x.1} := by
  have hchart : ContinuousOn chartPoint {x | 0 < x.1} := by
    have hden : ∀ x ∈ {x : Point | 0 < x.1}, 1 + x.1 ≠ 0 := fun x hx =>
      (add_pos zero_lt_one hx).ne'
    have hsum : ContinuousOn (fun x : Point => 1 + x.1) {x | 0 < x.1} :=
      (continuous_const.add continuous_fst).continuousOn
    exact (continuousOn_fst.div hsum hden).prodMk (continuousOn_snd.div hsum hden)
  have hreal : Continuous fun y => (compactSliceCandidateValue X Y y).toReal :=
    continuous_iff_continuousAt.mpr fun y =>
      (ENNReal.continuousAt_toReal (x := compactSliceCandidateValue X Y y)
        (compactSliceChartValue_ne_top_of_cokernel_finrank_eq X Y hEss _ _)).comp
        (compactSliceCandidateValue_continuous X Y hEss).continuousAt
  refine (hreal.comp_continuousOn hchart).congr fun x hx => ?_
  rw [positiveSlopeRealValue, dite_eq_left (show 0 < x.1 from hx), weighted_eq_chart X Y x hx]
  rfl

/-- An affine-switch cut as an affine form with the same coefficients. -/
def switchAffineForm (f : AffineSwitch.Form) : AffineForm := ⟨f.A, f.B, f.C⟩

@[simp] theorem switchAffineForm_eval (f : AffineSwitch.Form) (x : Point) :
    (switchAffineForm f).eval x = f.eval x := rfl

/-- The arrangement of a slope/intercept box: the affine-switch cuts of the two grade sets, which
include the cut at slope one, and the four sides of the box. -/
def positiveSlopeForms (X : MatrixPresentation k (Fin 2 → ℝ) g r)
    (Y : MatrixPresentation k (Fin 2 → ℝ) g' r') (B : Box) : Finset AffineForm := by
  classical
  exact (AffineSwitch.cuts (X.affineGradeSet ∪ Y.affineGradeSet)).image switchAffineForm ∪
    Finset.univ.image B.sideForm

open Classical in
/-- A form belongs to the box arrangement exactly when it is a cut of the two grade sets or a side
of the box. -/
theorem mem_positiveSlopeForms_iff (X : MatrixPresentation k (Fin 2 → ℝ) g r)
    (Y : MatrixPresentation k (Fin 2 → ℝ) g' r') (B : Box) (f : AffineForm) :
    f ∈ positiveSlopeForms X Y B ↔
      (∃ c ∈ AffineSwitch.cuts (X.affineGradeSet ∪ Y.affineGradeSet), switchAffineForm c = f) ∨
        ∃ j, B.sideForm j = f := by
  unfold positiveSlopeForms
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]

/-- The box arrangement contains the four side forms. -/
theorem positiveSlopeForms_hasSideForms (X : MatrixPresentation k (Fin 2 → ℝ) g r)
    (Y : MatrixPresentation k (Fin 2 → ℝ) g' r') (B : Box) :
    B.hasSideForms (fun i : {f // f ∈ positiveSlopeForms X Y B} => i.1) := fun j =>
  ⟨⟨B.sideForm j, (mem_positiveSlopeForms_iff X Y B _).mpr (Or.inr ⟨j, rfl⟩)⟩, rfl⟩

/-- Points with equal sign vectors in the box arrangement lie in one affine-switch cell. -/
theorem sameCell_of_positiveSlopeForms_signVector_eq (X : MatrixPresentation k (Fin 2 → ℝ) g r)
    (Y : MatrixPresentation k (Fin 2 → ℝ) g' r') (B : Box) {x y : Point}
    (h : signVector (fun i : {f // f ∈ positiveSlopeForms X Y B} => i.1) x =
      signVector (fun i : {f // f ∈ positiveSlopeForms X Y B} => i.1) y) :
    AffineSwitch.SameCell (X.affineGradeSet ∪ Y.affineGradeSet) x y := by
  classical
  exact (AffineSwitch.sameCell_iff _ _ _).mpr fun f hf =>
    congrFun h ⟨switchAffineForm f, (mem_positiveSlopeForms_iff X Y B _).mpr (Or.inl ⟨f, hf, rfl⟩)⟩

/-- If `X` and `Y` have equal coefficient-cokernel finranks and `0 < B.pLo`, then on each open
sign class in the arrangement of `B` and their grade sets, `positiveSlopeRealValue X Y` is the
absolute value of an affine form divided by an affine form positive on the compatible closed cell.
-/
theorem positiveSlopeRealValue_hasOpenCellFormula (X : MatrixPresentation k (Fin 2 → ℝ) g r)
    (Y : MatrixPresentation k (Fin 2 → ℝ) g' r')
    (hEss : Module.finrank k X.coefficientCokernel =
      Module.finrank k Y.coefficientCokernel) (B : Box) (hB : 0 < B.pLo) :
    HasOpenCellFormula B (fun i : {f // f ∈ positiveSlopeForms X Y B} => i.1)
      (positiveSlopeRealValue X Y) := by
  classical
  intro w hw
  have hwpos : 0 < w.1 := hB.trans hw.1
  obtain ⟨-, -, -, -, -, hactive⟩ :=
    MatrixPresentation.weightedSliceBottleneck_active_cost_on_cell X Y w hwpos hEss
  rcases hactive with hzero | ⟨u, v, δ, hδ, -, hcost⟩
  · refine ⟨⟨0, 0, 0⟩, ⟨0, 0, 1⟩, fun _ _ _ => by simp [AffineForm.eval], fun y hy hsign => ?_⟩
    have hypos : 0 < y.1 := hB.trans hy.1
    have h := hzero y hypos (sameCell_of_positiveSlopeForms_signVector_eq X Y B hsign.symm)
    rw [positiveSlopeRealValue, dite_eq_left hypos, h]
    simp [AffineForm.eval]
  · have hδpos : 0 < δ := by rcases hδ with rfl | rfl <;> norm_num
    let N := switchAffineForm ((AffineSwitch.branch u (AffineSwitch.active u w)).sub
      (AffineSwitch.branch v (AffineSwitch.active v w)))
    have hvalue : ∀ y ∈ B.openContains,
        signVector (fun i : {f // f ∈ positiveSlopeForms X Y B} => i.1) y =
          signVector (fun i : {f // f ∈ positiveSlopeForms X Y B} => i.1) w →
        (w.1 ≤ 1 ↔ y.1 ≤ 1) ∧
          positiveSlopeRealValue X Y y = |N.eval y| / (δ * max 1 y.1) := by
      intro y hy hsign
      have hypos : 0 < y.1 := hB.trans hy.1
      have hcell := sameCell_of_positiveSlopeForms_signVector_eq X Y B hsign.symm
      refine ⟨hcell.slope_le_one_iff, ?_⟩
      have h := hcost y hypos hcell
      rw [positiveSlopeRealValue, dite_eq_left hypos, h, ENNReal.toReal_ofReal]
      · rw [switchAffineForm_eval, AffineSwitch.Form.eval_sub]
      · exact div_nonneg (abs_nonneg _) (AffineSwitch.cost_denominator_pos y hδpos).le
    by_cases hw1 : w.1 ≤ 1
    · refine ⟨N, ⟨0, 0, δ⟩, fun _ _ _ => by simpa [AffineForm.eval] using hδpos,
        fun y hy hsign => ?_⟩
      obtain ⟨hiff, hy'⟩ := hvalue y hy hsign
      rw [hy', max_eq_left (hiff.mp hw1)]
      simp [AffineForm.eval]
    · refine ⟨N, ⟨δ, 0, 0⟩, fun x hx _ => ?_, fun y hy hsign => ?_⟩
      · simpa [AffineForm.eval] using mul_pos hδpos (hB.trans_le hx.1)
      · obtain ⟨hiff, hy'⟩ := hvalue y hy hsign
        rw [hy', max_eq_right (le_of_not_ge fun h => hw1 (hiff.mpr h))]
        simp [AffineForm.eval]

/-- If `X` and `Y` have equal coefficient-cokernel finranks and `0 < B.pLo`, then for each
`x ∈ B.contains` there is a candidate `y` with
`positiveSlopeRealValue X Y x ≤ positiveSlopeRealValue X Y y`. -/
theorem exists_positiveSlope_candidate_dominating (X : MatrixPresentation k (Fin 2 → ℝ) g r)
    (Y : MatrixPresentation k (Fin 2 → ℝ) g' r')
    (hEss : Module.finrank k X.coefficientCokernel =
      Module.finrank k Y.coefficientCokernel) (B : Box) (hB : 0 < B.pLo)
    {x : Point} (hx : x ∈ B.contains) :
    ∃ y, y ∈ B.candidatePoints (fun i : {f // f ∈ positiveSlopeForms X Y B} => i.1) ∧
      positiveSlopeRealValue X Y x ≤ positiveSlopeRealValue X Y y :=
  exists_candidate_dominating B _ _
    ((positiveSlopeRealValue_continuousOn X Y hEss).mono fun _ hy => hB.trans_le hy.1)
    (positiveSlopeRealValue_hasOpenCellFormula X Y hEss B hB)
    (positiveSlopeForms_hasSideForms X Y B) hx

end TDA.Persistence
