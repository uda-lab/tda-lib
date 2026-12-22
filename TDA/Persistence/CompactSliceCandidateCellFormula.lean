import TDA.Persistence.CompactSliceCandidateValue
import TDA.Persistence.CompactSliceChartMatching
import TDA.Persistence.MatrixPresentationSliceActiveCost
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false

universe u

noncomputable section

namespace TDA.Persistence

open AffineRatioArrangement
open scoped ENNReal

variable {k : Type u} [Field k] {g r g' r' : ℕ}

private def compactSliceBranchChartForm (z : ℝ × ℝ) (b : Bool) : AffineForm :=
  if b then ⟨z.1, 0, 0⟩ else ⟨-z.2, -1, z.2⟩

private theorem compactSliceBranchChartForm_eval (z : ℝ × ℝ) (b : Bool)
    (x : Point) :
    (compactSliceBranchChartForm z b).eval x =
      if b then x.1 * z.1 else (1 - x.1) * z.2 - x.2 := by
  cases b <;> simp [compactSliceBranchChartForm, AffineForm.eval] <;> ring

private theorem compactSliceBranchChartForm_rescale (z : ℝ × ℝ) (b : Bool)
    (x : Point) (hx : x.1 < 1) :
    (compactSliceBranchChartForm z b).eval x =
      (1 - x.1) * (AffineSwitch.branch z b).eval
        (compactChartFromPlane x.1 x.2) := by
  have hden : 1 - x.1 ≠ 0 := ne_of_gt (sub_pos.mpr hx)
  cases b
  · simp [compactSliceBranchChartForm, AffineForm.eval, AffineSwitch.branch,
      AffineSwitch.Form.eval, compactChartFromPlane]
    field_simp [hden]
    ring
  · simp [compactSliceBranchChartForm, AffineForm.eval, AffineSwitch.branch,
      AffineSwitch.Form.eval, compactChartFromPlane]
    field_simp [hden]

private def compactSliceCandidateNumeratorForm (u v : ℝ × ℝ) (bu bv : Bool) :
    AffineForm :=
  let U := compactSliceBranchChartForm u bu
  let V := compactSliceBranchChartForm v bv
  ⟨U.pCoeff - V.pCoeff, U.qCoeff - V.qCoeff, U.const - V.const⟩

private theorem compactSliceCandidateNumeratorForm_eval (u v : ℝ × ℝ)
    (bu bv : Bool) (x : Point) :
    (compactSliceCandidateNumeratorForm u v bu bv).eval x =
      (compactSliceBranchChartForm u bu).eval x -
        (compactSliceBranchChartForm v bv).eval x := by
  simp [compactSliceCandidateNumeratorForm, AffineForm.eval]
  ring

private def compactSliceCandidateDenominatorForm (δ : ℝ) (left : Bool) :
    AffineForm :=
  if left then ⟨-δ, 0, δ⟩ else ⟨δ, 0, 0⟩

private theorem compactSliceCandidateDenominatorForm_eval (δ : ℝ)
    (left : Bool) (x : Point) :
    (compactSliceCandidateDenominatorForm δ left).eval x =
      if left then δ * (1 - x.1) else δ * x.1 := by
  cases left
  · simp [compactSliceCandidateDenominatorForm, AffineForm.eval]
  · simp [compactSliceCandidateDenominatorForm, AffineForm.eval]
    ring

private def compactSliceCandidateHalfForm : AffineForm := ⟨1, 0, -(1 / 2 : ℝ)⟩

private theorem compactSliceCandidateHalfForm_mem
    (X : MatrixPresentation k (Fin 2 → ℝ) g r)
    (Y : MatrixPresentation k (Fin 2 → ℝ) g' r') :
    compactSliceCandidateHalfForm ∈ compactSliceCandidateForms X Y := by
  classical
  simp [compactSliceCandidateForms, compactSliceCandidateHalfForm]

private theorem le_half_of_sign_nonpos {a : ℝ}
    (h : SignType.sign (a - 1 / 2) ≤ 0) : a ≤ 1 / 2 := by
  by_contra ha
  have hpos : 0 < a - 1 / 2 := by linarith
  rw [sign_pos hpos] at h
  norm_num at h

private theorem half_le_of_sign_nonneg {a : ℝ}
    (h : 0 ≤ SignType.sign (a - 1 / 2)) : 1 / 2 ≤ a := by
  by_contra ha
  have hneg : a - 1 / 2 < 0 := by linarith
  rw [sign_neg hneg] at h
  norm_num at h

private theorem abs_scaled_quotient (a b δ A : ℝ) (ha : 0 < a)
    (hδ : 0 < δ) (hA : 0 < A) :
    |a * b| / (δ * (a * A)) = |b| / (δ * A) := by
  rw [abs_mul, abs_of_pos ha]
  field_simp [ne_of_gt ha, ne_of_gt hδ, ne_of_gt hA]

/-- On every open-box sign class the real chart value has one absolute-affine
numerator over a positive affine denominator, as required by the finite
arrangement theorem. -/
theorem compactSliceCandidateRealValue_has_open_cell_formula
    (X : MatrixPresentation k (Fin 2 → ℝ) g r)
    (Y : MatrixPresentation k (Fin 2 → ℝ) g' r')
    (hEss : Module.finrank k X.coefficientCokernel =
      Module.finrank k Y.coefficientCokernel) :
    HasOpenCellFormula (compactSliceCandidateBox X Y)
      (fun i : {f : AffineForm // f ∈ compactSliceCandidateForms X Y} => i.1)
      (compactSliceCandidateRealValue X Y) := by
  classical
  intro w hw
  change 0 < w.1 ∧ w.1 < 1 ∧
    -(compactSliceShearBound X Y) < w.2 ∧
      w.2 < compactSliceShearBound X Y at hw
  let oldW := compactChartFromPlane w.1 w.2
  have hdenW : 0 < 1 - w.1 := sub_pos.mpr hw.2.1
  have holdW : 0 < oldW.1 := by
    dsimp [oldW, compactChartFromPlane]
    exact div_pos hw.1 hdenW
  obtain ⟨TX, TY, M, _, _, hzeroOrActive⟩ :=
    MatrixPresentation.weightedSliceBottleneck_active_cost_on_cell
      X Y oldW holdW hEss
  rcases hzeroOrActive with hzero | ⟨u, v, δ, hδ, _, hcost⟩
  · refine ⟨⟨0, 0, 0⟩, ⟨0, 0, 1⟩, ?_, ?_⟩
    · intro x hx hcompat
      simp [AffineForm.eval]
    · intro y hy hsign
      change 0 < y.1 ∧ y.1 < 1 ∧
        -(compactSliceShearBound X Y) < y.2 ∧
          y.2 < compactSliceShearBound X Y at hy
      have hybox : y ∈ (compactSliceCandidateBox X Y).contains := by
        change 0 ≤ y.1 ∧ y.1 ≤ 1 ∧
          -(compactSliceShearBound X Y) ≤ y.2 ∧
            y.2 ≤ compactSliceShearBound X Y
        exact ⟨le_of_lt hy.1, le_of_lt hy.2.1, le_of_lt hy.2.2.1,
          le_of_lt hy.2.2.2⟩
      let hp : Set.Ioo (0 : ℝ) 1 := ⟨y.1, hy.1, hy.2.1⟩
      have hyold : 0 < (compactChartFromPlane y.1 y.2).1 := by
        dsimp [compactChartFromPlane]
        exact div_pos hy.1 (sub_pos.mpr hy.2.1)
      have hcell := compactSliceCandidateSignVector_eq_sameCell X Y hw
        hy hsign.symm
      have hweighted := hzero (compactChartFromPlane y.1 y.2) hyold hcell
      have hchart := compactSliceChartValue_eq_weightedSliceBottleneck X Y hp y.2
      have hchart' : compactSliceChartValue X Y
          ⟨y.1, ⟨le_of_lt hy.1, le_of_lt hy.2.1⟩⟩ y.2 =
          (PositiveAffineLine.slopeIntercept (y.1 / (1 - y.1))
            (y.2 / (1 - y.1)) (div_pos hy.1 (sub_pos.mpr hy.2.1))).val.weightedSliceBottleneck
            X.toPresentation.presented Y.toPresentation.presented
            X.finitelyPresented Y.finitelyPresented := by
        simpa [compactSliceParameterOfOpen, hp] using hchart
      have hval : compactSliceCandidateValue X Y y = 0 := by
        have hweighted' :
            (PositiveAffineLine.slopeIntercept (y.1 / (1 - y.1))
              (y.2 / (1 - y.1)) (div_pos hy.1 (sub_pos.mpr hy.2.1))).val.weightedSliceBottleneck
              X.toPresentation.presented Y.toPresentation.presented
              X.finitelyPresented Y.finitelyPresented = 0 := by
          simpa [compactChartFromPlane] using hweighted
        rw [compactSliceCandidateValue_eq_chartValue_of_mem_box X Y hybox,
          hchart', hweighted']
      rw [compactSliceCandidateRealValue, hval]
      norm_num [AffineForm.eval]
  · by_cases hwleft : w.1 ≤ 1 / 2
    · let bu := AffineSwitch.active u.1 oldW
      let bv := AffineSwitch.active v.1 oldW
      let N := compactSliceCandidateNumeratorForm u.1 v.1 bu bv
      let D := compactSliceCandidateDenominatorForm δ true
      have hδpos : 0 < δ := by
        rcases hδ with hδ | hδ <;> rw [hδ] <;> norm_num
      refine ⟨N, D, ?_, ?_⟩
      · intro x hx hcompat
        change 0 ≤ x.1 ∧ x.1 ≤ 1 ∧
          -(compactSliceShearBound X Y) ≤ x.2 ∧
            x.2 ≤ compactSliceShearBound X Y at hx
        let i : {f : AffineForm // f ∈ compactSliceCandidateForms X Y} :=
          ⟨compactSliceCandidateHalfForm, compactSliceCandidateHalfForm_mem X Y⟩
        have hwSign : SignType.sign (compactSliceCandidateHalfForm.eval w) ≤ 0 := by
          rw [show compactSliceCandidateHalfForm.eval w =
            w.1 + -(1 / 2 : ℝ) by simp [compactSliceCandidateHalfForm, AffineForm.eval]]
          have hnonpos : w.1 + -(1 / 2 : ℝ) ≤ 0 := by linarith
          rcases lt_or_eq_of_le hnonpos with hneg | heq
          · rw [sign_neg hneg]
            norm_num
          · rw [heq]
            norm_num
        have hxSign : SignType.sign (compactSliceCandidateHalfForm.eval x) ≤ 0 := by
          rcases hcompat.1 i with hi0 | hieq
          · rw [hi0]
          · rw [hieq]
            exact hwSign
        have hxhalf : x.1 ≤ 1 / 2 := by
          apply le_half_of_sign_nonpos
          simpa [compactSliceCandidateHalfForm, AffineForm.eval] using hxSign
        have hDeval : D.eval x = δ * (1 - x.1) := by
          simp [D, compactSliceCandidateDenominatorForm_eval]
        rw [hDeval]
        have hpos : 0 < 1 - x.1 := by linarith
        exact mul_pos hδpos hpos
      · intro y hy hsign
        change 0 < y.1 ∧ y.1 < 1 ∧
          -(compactSliceShearBound X Y) < y.2 ∧
            y.2 < compactSliceShearBound X Y at hy
        have hybox : y ∈ (compactSliceCandidateBox X Y).contains := by
          change 0 ≤ y.1 ∧ y.1 ≤ 1 ∧
            -(compactSliceShearBound X Y) ≤ y.2 ∧
              y.2 ≤ compactSliceShearBound X Y
          exact ⟨le_of_lt hy.1, le_of_lt hy.2.1, le_of_lt hy.2.2.1,
            le_of_lt hy.2.2.2⟩
        let i : {f : AffineForm // f ∈ compactSliceCandidateForms X Y} :=
          ⟨compactSliceCandidateHalfForm, compactSliceCandidateHalfForm_mem X Y⟩
        have hhalfSign := congrFun hsign i
        change SignType.sign (compactSliceCandidateHalfForm.eval y) =
          SignType.sign (compactSliceCandidateHalfForm.eval w) at hhalfSign
        have hwSign : SignType.sign (compactSliceCandidateHalfForm.eval w) ≤ 0 := by
          rw [show compactSliceCandidateHalfForm.eval w =
            w.1 + -(1 / 2 : ℝ) by simp [compactSliceCandidateHalfForm, AffineForm.eval]]
          have hnonpos : w.1 + -(1 / 2 : ℝ) ≤ 0 := by linarith
          rcases lt_or_eq_of_le hnonpos with hneg | heq
          · rw [sign_neg hneg]
            norm_num
          · rw [heq]
            norm_num
        have hySign : SignType.sign (compactSliceCandidateHalfForm.eval y) ≤ 0 := by
          rw [hhalfSign]
          exact hwSign
        have hyleft : y.1 ≤ 1 / 2 := by
          apply le_half_of_sign_nonpos
          simpa [compactSliceCandidateHalfForm, AffineForm.eval] using hySign
        let hp : Set.Ioo (0 : ℝ) 1 := ⟨y.1, hy.1, hy.2.1⟩
        have hyold : 0 < (compactChartFromPlane y.1 y.2).1 := by
          dsimp [compactChartFromPlane]
          exact div_pos hy.1 (sub_pos.mpr hy.2.1)
        have hcell := compactSliceCandidateSignVector_eq_sameCell X Y hw
          hy hsign.symm
        have hweighted := hcost (compactChartFromPlane y.1 y.2) hyold hcell
        have hchart := compactSliceChartValue_eq_weightedSliceBottleneck X Y hp y.2
        have hchart' : compactSliceChartValue X Y
            ⟨y.1, ⟨le_of_lt hy.1, le_of_lt hy.2.1⟩⟩ y.2 =
            (PositiveAffineLine.slopeIntercept (y.1 / (1 - y.1))
              (y.2 / (1 - y.1)) (div_pos hy.1 (sub_pos.mpr hy.2.1))).val.weightedSliceBottleneck
              X.toPresentation.presented Y.toPresentation.presented
              X.finitelyPresented Y.finitelyPresented := by
          simpa [compactSliceParameterOfOpen, hp] using hchart
        have hchartVal : compactSliceCandidateValue X Y y =
            ENNReal.ofReal
              (|(AffineSwitch.branch u.1 bu).eval (compactChartFromPlane y.1 y.2) -
                (AffineSwitch.branch v.1 bv).eval (compactChartFromPlane y.1 y.2)| /
                (δ * max 1 (compactChartFromPlane y.1 y.2).1)) := by
          rw [compactSliceCandidateValue_eq_chartValue_of_mem_box X Y hybox,
            hchart']
          simpa [bu, bv, compactChartFromPlane] using hweighted
        have hrealCost : 0 ≤
            |(AffineSwitch.branch u.1 bu).eval (compactChartFromPlane y.1 y.2) -
                (AffineSwitch.branch v.1 bv).eval (compactChartFromPlane y.1 y.2)| /
                (δ * max 1 (compactChartFromPlane y.1 y.2).1) := by
          apply div_nonneg (abs_nonneg _)
          exact le_of_lt (mul_pos hδpos
            (lt_of_lt_of_le zero_lt_one (le_max_left _ _)))
        have hreal : compactSliceCandidateRealValue X Y y =
            |(AffineSwitch.branch u.1 bu).eval (compactChartFromPlane y.1 y.2) -
                (AffineSwitch.branch v.1 bv).eval (compactChartFromPlane y.1 y.2)| /
                (δ * max 1 (compactChartFromPlane y.1 y.2).1) := by
          rw [compactSliceCandidateRealValue, hchartVal,
            ENNReal.toReal_ofReal hrealCost]
        have hscaleU := compactSliceBranchChartForm_rescale u.1 bu y hy.2.1
        have hscaleV := compactSliceBranchChartForm_rescale v.1 bv y hy.2.1
        have hnum : N.eval y = (1 - y.1) *
            ((AffineSwitch.branch u.1 bu).eval (compactChartFromPlane y.1 y.2) -
              (AffineSwitch.branch v.1 bv).eval (compactChartFromPlane y.1 y.2)) := by
          rw [compactSliceCandidateNumeratorForm_eval, hscaleU, hscaleV]
          ring
        have hmax : max 1 (compactChartFromPlane y.1 y.2).1 = 1 := by
          apply max_eq_left
          dsimp [compactChartFromPlane]
          apply (div_le_one₀ (sub_pos.mpr hy.2.1)).2
          linarith
        have hD : D.eval y = δ * (1 - y.1) := by
          simp [D, compactSliceCandidateDenominatorForm_eval]
        rw [hreal, hnum, hD, hmax]
        simpa using (abs_scaled_quotient (1 - y.1)
          ((AffineSwitch.branch u.1 bu).eval (compactChartFromPlane y.1 y.2) -
            (AffineSwitch.branch v.1 bv).eval (compactChartFromPlane y.1 y.2))
          δ 1 (sub_pos.mpr hy.2.1) hδpos (by norm_num)).symm
    · let bu := AffineSwitch.active u.1 oldW
      let bv := AffineSwitch.active v.1 oldW
      let N := compactSliceCandidateNumeratorForm u.1 v.1 bu bv
      let D := compactSliceCandidateDenominatorForm δ false
      have hδpos : 0 < δ := by
        rcases hδ with hδ | hδ <;> rw [hδ] <;> norm_num
      refine ⟨N, D, ?_, ?_⟩
      · intro x hx hcompat
        change 0 ≤ x.1 ∧ x.1 ≤ 1 ∧
          -(compactSliceShearBound X Y) ≤ x.2 ∧
            x.2 ≤ compactSliceShearBound X Y at hx
        let i : {f : AffineForm // f ∈ compactSliceCandidateForms X Y} :=
          ⟨compactSliceCandidateHalfForm, compactSliceCandidateHalfForm_mem X Y⟩
        have hwSign : 0 < SignType.sign (compactSliceCandidateHalfForm.eval w) := by
          have hgt : 1 / 2 < w.1 := lt_of_not_ge hwleft
          rw [show compactSliceCandidateHalfForm.eval w =
            w.1 + -(1 / 2 : ℝ) by simp [compactSliceCandidateHalfForm, AffineForm.eval]]
          change 0 < SignType.sign (w.1 + -(1 / 2 : ℝ))
          rw [sign_pos (by linarith)]
          norm_num
        have hxSign : 0 ≤ SignType.sign (compactSliceCandidateHalfForm.eval x) := by
          rcases hcompat.1 i with hi0 | hieq
          · rw [hi0]
          · rw [hieq]
            exact le_of_lt hwSign
        have hxhalf : 1 / 2 ≤ x.1 := by
          apply half_le_of_sign_nonneg
          simpa [compactSliceCandidateHalfForm, AffineForm.eval] using hxSign
        have hDeval : D.eval x = δ * x.1 := by
          simp [D, compactSliceCandidateDenominatorForm_eval]
        rw [hDeval]
        exact mul_pos hδpos (lt_of_lt_of_le (by norm_num) hxhalf)
      · intro y hy hsign
        change 0 < y.1 ∧ y.1 < 1 ∧
          -(compactSliceShearBound X Y) < y.2 ∧
            y.2 < compactSliceShearBound X Y at hy
        have hybox : y ∈ (compactSliceCandidateBox X Y).contains := by
          change 0 ≤ y.1 ∧ y.1 ≤ 1 ∧
            -(compactSliceShearBound X Y) ≤ y.2 ∧
              y.2 ≤ compactSliceShearBound X Y
          exact ⟨le_of_lt hy.1, le_of_lt hy.2.1, le_of_lt hy.2.2.1,
            le_of_lt hy.2.2.2⟩
        let i : {f : AffineForm // f ∈ compactSliceCandidateForms X Y} :=
          ⟨compactSliceCandidateHalfForm, compactSliceCandidateHalfForm_mem X Y⟩
        have hhalfSign := congrFun hsign i
        change SignType.sign (compactSliceCandidateHalfForm.eval y) =
          SignType.sign (compactSliceCandidateHalfForm.eval w) at hhalfSign
        have hwSign : 0 < SignType.sign (compactSliceCandidateHalfForm.eval w) := by
          have hgt : 1 / 2 < w.1 := lt_of_not_ge hwleft
          rw [show compactSliceCandidateHalfForm.eval w =
            w.1 + -(1 / 2 : ℝ) by simp [compactSliceCandidateHalfForm, AffineForm.eval]]
          change 0 < SignType.sign (w.1 + -(1 / 2 : ℝ))
          rw [sign_pos (by linarith)]
          norm_num
        have hySign : 0 ≤ SignType.sign (compactSliceCandidateHalfForm.eval y) := by
          rw [hhalfSign]
          exact le_of_lt hwSign
        have hyleft : 1 / 2 ≤ y.1 := by
          apply half_le_of_sign_nonneg
          simpa [compactSliceCandidateHalfForm, AffineForm.eval] using hySign
        let hp : Set.Ioo (0 : ℝ) 1 := ⟨y.1, hy.1, hy.2.1⟩
        have hyold : 0 < (compactChartFromPlane y.1 y.2).1 := by
          dsimp [compactChartFromPlane]
          exact div_pos hy.1 (sub_pos.mpr hy.2.1)
        have hcell := compactSliceCandidateSignVector_eq_sameCell X Y hw
          (by change 0 < y.1 ∧ y.1 < 1 ∧ _; exact hy) hsign.symm
        have hweighted := hcost (compactChartFromPlane y.1 y.2) hyold hcell
        have hchart := compactSliceChartValue_eq_weightedSliceBottleneck X Y hp y.2
        have hchart' : compactSliceChartValue X Y
            ⟨y.1, ⟨le_of_lt hy.1, le_of_lt hy.2.1⟩⟩ y.2 =
            (PositiveAffineLine.slopeIntercept (y.1 / (1 - y.1))
              (y.2 / (1 - y.1)) (div_pos hy.1 (sub_pos.mpr hy.2.1))).val.weightedSliceBottleneck
              X.toPresentation.presented Y.toPresentation.presented
              X.finitelyPresented Y.finitelyPresented := by
          simpa [compactSliceParameterOfOpen, hp] using hchart
        have hchartVal : compactSliceCandidateValue X Y y =
            ENNReal.ofReal
              (|(AffineSwitch.branch u.1 bu).eval (compactChartFromPlane y.1 y.2) -
                (AffineSwitch.branch v.1 bv).eval (compactChartFromPlane y.1 y.2)| /
                (δ * max 1 (compactChartFromPlane y.1 y.2).1)) := by
          rw [compactSliceCandidateValue_eq_chartValue_of_mem_box X Y hybox,
            hchart']
          simpa [bu, bv, compactChartFromPlane] using hweighted
        have hrealCost : 0 ≤
            |(AffineSwitch.branch u.1 bu).eval (compactChartFromPlane y.1 y.2) -
                (AffineSwitch.branch v.1 bv).eval (compactChartFromPlane y.1 y.2)| /
                (δ * max 1 (compactChartFromPlane y.1 y.2).1) := by
          apply div_nonneg (abs_nonneg _)
          exact le_of_lt (mul_pos hδpos
            (lt_of_lt_of_le zero_lt_one (le_max_left _ _)))
        have hreal : compactSliceCandidateRealValue X Y y =
            |(AffineSwitch.branch u.1 bu).eval (compactChartFromPlane y.1 y.2) -
                (AffineSwitch.branch v.1 bv).eval (compactChartFromPlane y.1 y.2)| /
                (δ * max 1 (compactChartFromPlane y.1 y.2).1) := by
          rw [compactSliceCandidateRealValue, hchartVal,
            ENNReal.toReal_ofReal hrealCost]
        have hscaleU := compactSliceBranchChartForm_rescale u.1 bu y hy.2.1
        have hscaleV := compactSliceBranchChartForm_rescale v.1 bv y hy.2.1
        have hnum : N.eval y = (1 - y.1) *
            ((AffineSwitch.branch u.1 bu).eval (compactChartFromPlane y.1 y.2) -
              (AffineSwitch.branch v.1 bv).eval (compactChartFromPlane y.1 y.2)) := by
          rw [compactSliceCandidateNumeratorForm_eval, hscaleU, hscaleV]
          ring
        have hmax : max 1 (compactChartFromPlane y.1 y.2).1 =
            (compactChartFromPlane y.1 y.2).1 := by
          apply max_eq_right
          dsimp [compactChartFromPlane]
          apply (one_le_div₀ (sub_pos.mpr hy.2.1)).2
          linarith
        have hA : y.1 = (1 - y.1) *
            (compactChartFromPlane y.1 y.2).1 := by
          dsimp [compactChartFromPlane]
          field_simp [ne_of_gt (sub_pos.mpr hy.2.1)]
        have hD : D.eval y = δ * ((1 - y.1) *
            (compactChartFromPlane y.1 y.2).1) := by
          calc
            D.eval y = δ * y.1 := by
              simp [D, compactSliceCandidateDenominatorForm_eval]
            _ = δ * ((1 - y.1) *
                (compactChartFromPlane y.1 y.2).1) := by
              congr 1
        rw [hreal, hnum, hD, hmax]
        exact (abs_scaled_quotient (1 - y.1)
          ((AffineSwitch.branch u.1 bu).eval (compactChartFromPlane y.1 y.2) -
            (AffineSwitch.branch v.1 bv).eval (compactChartFromPlane y.1 y.2))
          δ (compactChartFromPlane y.1 y.2).1
          (sub_pos.mpr hy.2.1) hδpos
          (div_pos hy.1 (sub_pos.mpr hy.2.1))).symm

end TDA.Persistence
