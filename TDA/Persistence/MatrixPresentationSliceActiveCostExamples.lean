import TDA.Persistence.MatrixPresentationSliceActiveCost
import TDA.Persistence.MatrixPresentationOrdinaryBarcodeTransport
import TDA.Persistence.MatrixPresentationSliceTemplateExamples
import TDA.Persistence.MatrixPresentationSliceEssentialExamples
import TDA.Persistence.MatrixPresentationIntervalExamples
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

set_option autoImplicit false

namespace TDA.Persistence.MatrixPresentationSliceActiveCostExamples

open TDA.Persistence
open scoped ENNReal

private abbrev X := MatrixPresentationSliceTemplateExamples.boundaryMatrix
private abbrev Y := MatrixPresentationSliceEssentialExamples.emptyMatrixPresentation
private noncomputable abbrev L := MatrixPresentationSliceTemplateExamples.strictLine

private abbrev twoBarLeft : MatrixPresentation ℚ (Fin 2 → ℝ) 1 1 where
  generatorGrade _ := fun _ => 0
  relationGrade _ a := if a = 0 then 0 else 1
  coefficients _ _ := 1
  support := by
    intro i j _ k
    fin_cases j
    fin_cases k <;> norm_num

private noncomputable abbrev twoBarRight : MatrixPresentation ℚ (Fin 2 → ℝ) 1 1 where
  generatorGrade _ := fun _ => 0
  relationGrade _ a := if a = 0 then 0 else 11 / 10
  coefficients _ _ := 1
  support := by
    intro i j _ k
    fin_cases j
    fin_cases k <;> norm_num

private theorem coefficientMap_surjective : Function.Surjective X.coefficientMap := by
  intro x
  refine ⟨fun _ => x 0, ?_⟩
  ext i
  fin_cases i
  simp [MatrixPresentation.coefficientMap, Matrix.mulVecLin_apply, Matrix.mulVec,
    dotProduct, Matrix.transpose]

private theorem coefficientCokernel_finrank :
    Module.finrank ℚ X.coefficientCokernel = 0 := by
  change Module.finrank ℚ
    ((Fin 1 → ℚ) ⧸ LinearMap.range X.coefficientMap) = 0
  rw [LinearMap.range_eq_top.mpr coefficientMap_surjective]
  have h := Submodule.finrank_quotient_add_finrank
    (⊤ : Submodule ℚ (Fin 1 → ℚ))
  have hdim : Module.finrank ℚ (Fin 1 → ℚ) = 1 := by
    simp
  rw [finrank_top, hdim] at h
  omega

private theorem empty_slice_is_empty :
    L.ordinarySliceBarcode Y.toPresentation.presented Y.finitelyPresented = Diagram.empty := by
  apply Diagram.ext
  rw [MatrixPresentationSliceEssentialExamples.emptyMatrix_sliceBarcode_points_empty]
  simp [Diagram.empty, orderedQ]

private theorem strict_slice_empty_bottleneck :
    bottleneck
        (L.ordinarySliceBarcode X.toPresentation.presented X.finitelyPresented)
        (L.ordinarySliceBarcode Y.toPresentation.presented Y.finitelyPresented) =
      ENNReal.ofReal (1 / 2 : ℝ) := by
  rw [MatrixPresentationSliceTemplateExamples.strictCell_actual_ordinaryDiagram,
    empty_slice_is_empty]
  have hfinite : (Finset.univ : Finset (Fin 1)).val.map
      (fun _ => (1, (2 : ℝ))) =
        finitePart MatrixPresentationSliceTemplateExamples.intervalOneTwo.points := by
    norm_num [MatrixPresentationSliceTemplateExamples.intervalOneTwo, finitePart]
    let f : ℝ × WithTop ℝ → Option (ℝ × ℝ) := fun p => match p.2 with
        | none => none
        | some d => some (p.1, d)
    have hf : f (1, (2 : WithTop ℝ)) = some (1, (2 : ℝ)) := rfl
    change {((1 : ℝ), (2 : ℝ))} = Multiset.filterMap f
      {(1, (2 : WithTop ℝ))}
    rw [← Multiset.cons_zero (a := (1, (2 : WithTop ℝ))),
      Multiset.filterMap_cons_some f (1, (2 : WithTop ℝ))
        (0 : Multiset (ℝ × WithTop ℝ)) hf, Multiset.filterMap_zero]
    simp
  have hempty : (Finset.univ : Finset (Fin 0)).val.map
      (Fin.elim0 : Fin 0 → ℝ × ℝ) = finitePart Diagram.empty.points := by
    simp [Diagram.empty, orderedQ, finitePart]
  have hessLeft : (Finset.univ : Finset (Fin 0)).val.map
      (Fin.elim0 : Fin 0 → ℝ) =
        essentialPart MatrixPresentationSliceTemplateExamples.intervalOneTwo.points := by
    norm_num [MatrixPresentationSliceTemplateExamples.intervalOneTwo, essentialPart]
    let f : ℝ × WithTop ℝ → Option ℝ := fun p => match p.2 with
        | none => some p.1
        | some _ => none
    have hf : f (1, (2 : WithTop ℝ)) = none := rfl
    change (0 : Multiset ℝ) = Multiset.filterMap f
      {(1, (2 : WithTop ℝ))}
    rw [← Multiset.cons_zero (a := (1, (2 : WithTop ℝ))),
      Multiset.filterMap_cons_none _ _ hf, Multiset.filterMap_zero]
  have hessRight : (Finset.univ : Finset (Fin 0)).val.map
      (Fin.elim0 : Fin 0 → ℝ) = essentialPart Diagram.empty.points := by
    simp [Diagram.empty, orderedQ, essentialPart]
  rw [bottleneck_eq_presentation _ _ (fun _ : Fin 1 => (1, (2 : ℝ)))
    (Fin.elim0 : Fin 0 → ℝ × ℝ) (Fin.elim0 : Fin 0 → ℝ)
    (Fin.elim0 : Fin 0 → ℝ) hfinite hempty hessLeft hessRight]
  rw [presentationBottleneck_constant_empty]
  norm_num [diagonalCost]

private theorem weighted_strict_slice_empty :
    L.weightedSliceBottleneck X.toPresentation.presented Y.toPresentation.presented
      X.finitelyPresented Y.finitelyPresented = ENNReal.ofReal (1 / 4 : ℝ) := by
  have hmin : (L.minSlope : ℝ) = 1 / 2 := by
    change ((PositiveAffineLine.slopeIntercept (1 / 2) 0 (by norm_num)).val.minSlope : ℝ) = _
    rw [PositiveAffineLine.slopeIntercept_minSlope]
    norm_num
  have hminEN : (L.minSlope : ℝ≥0∞) = ENNReal.ofReal (1 / 2 : ℝ) := by
    rw [← ENNReal.ofReal_coe_nnreal, hmin]
  rw [PositiveAffineLine.weightedSliceBottleneck, strict_slice_empty_bottleneck,
    hminEN]
  rw [← ENNReal.ofReal_mul (by norm_num : 0 ≤ (1 / 2 : ℝ))]
  norm_num

/-- The actual slice fixture compares a single finite interval with the empty
presentation and exhibits a cost with denominator `2`. Its weighted bottleneck
is `1/4`; omitting the half-length factor would produce `1/2`. -/
theorem activeDeletion_keeps_half_length :
    ∃ u v : {z : ℝ × ℝ //
      z ∈ (MatrixPresentationSliceTemplateExamples.boundaryMatrix.affineGradeSet ∪
        MatrixPresentationSliceEssentialExamples.emptyMatrixPresentation.affineGradeSet)},
      ∃ δ : ℝ, δ = 2 ∧
        MatrixPresentationSliceTemplateExamples.strictLine.weightedSliceBottleneck
          MatrixPresentationSliceTemplateExamples.boundaryMatrix.toPresentation.presented
          MatrixPresentationSliceEssentialExamples.emptyMatrixPresentation.toPresentation.presented
          MatrixPresentationSliceTemplateExamples.boundaryMatrix.finitelyPresented
          MatrixPresentationSliceEssentialExamples.emptyMatrixPresentation.finitelyPresented =
          ENNReal.ofReal (AffineSwitch.cost u v (1 / 2, 0) δ) := by
  have hEss : Module.finrank ℚ X.coefficientCokernel =
      Module.finrank ℚ Y.coefficientCokernel := by
    rw [coefficientCokernel_finrank,
      MatrixPresentationSliceEssentialExamples.emptyMatrix_coefficientCokernel_finrank]
  obtain ⟨TX, TY, M, htemplates, hmatching, hzeroOrActive⟩ :=
    MatrixPresentation.weightedSliceBottleneck_active_cost_on_cell
      X Y (1 / 2, 0) (by norm_num) hEss
  have hcell : AffineSwitch.SameCell (X.affineGradeSet ∪ Y.affineGradeSet)
      (1 / 2, 0) (1 / 2, 0) := AffineSwitch.SameCell.refl _ _
  have hvalue := weighted_strict_slice_empty
  rcases hzeroOrActive with hzero | hactive
  · have hz := hzero (1 / 2, 0) (by norm_num) hcell
    change L.weightedSliceBottleneck X.toPresentation.presented Y.toPresentation.presented
      X.finitelyPresented Y.finitelyPresented = 0 at hz
    rw [hvalue] at hz
    norm_num at hz
  · rcases hactive with ⟨u, v, δ, hδ, hcost, hbranch⟩
    have hcostValue := hcost (1 / 2, 0) (by norm_num) hcell
    change L.weightedSliceBottleneck X.toPresentation.presented Y.toPresentation.presented
        X.finitelyPresented Y.finitelyPresented =
      ENNReal.ofReal (AffineSwitch.cost u v (1 / 2, 0) δ) at hcostValue
    have hcostNonneg : 0 ≤ AffineSwitch.cost u v (1 / 2, 0) δ := by
      unfold AffineSwitch.cost
      apply div_nonneg (abs_nonneg _)
      exact le_of_lt (mul_pos (by rcases hδ with h | h <;> rw [h] <;> norm_num)
        (AffineSwitch.normalization_pos _))
    have hcostReal : AffineSwitch.cost u v (1 / 2, 0) δ = 1 / 4 := by
      apply (ENNReal.ofReal_eq_ofReal_iff hcostNonneg (by norm_num)).mp
      exact (hvalue.symm.trans hcostValue).symm
    have hgrade (z : {z : ℝ × ℝ // z ∈ (X.affineGradeSet ∪ Y.affineGradeSet)}) :
        z.1 = (1, 0) ∨ z.1 = (1, 1) := by
      have hz := z.2
      simp [MatrixPresentation.affineGradeSet, X, Y] at hz ⊢
      exact hz
    have hδtwo : δ = 2 := by
      rcases hδ with hδone | hδtwo
      · rcases hgrade u with hu | hu <;> rcases hgrade v with hv | hv
        all_goals norm_num [AffineSwitch.cost, AffineSwitch.push, hδone, hu, hv] at hcostReal
      · exact hδtwo
    exact ⟨u, v, δ, hδtwo, hcostValue⟩

theorem ordinaryBarcode_transport_addRight_one :
    (MatrixPresentationIntervalExamples.oneBarMatrix.regrade
        (OrderIso.addRight 1 : ℝ ≃o ℝ) (OrderIso.addRight 1).monotone).ordinaryBarcode =
      MatrixPresentationIntervalExamples.oneBarMatrix.ordinaryBarcode.map
        (OrderIso.addRight 1 : ℝ ≃o ℝ).toOrderEmbedding :=
  MatrixPresentation.ordinaryBarcode_regrade_orderIso
    MatrixPresentationIntervalExamples.oneBarMatrix (OrderIso.addRight 1)

example : ∃ TX : MatrixPresentation.SliceBarcodeTemplate 1 1,
    ∃ TY : MatrixPresentation.SliceBarcodeTemplate 1 1,
    ∃ M : OccurrenceMatching TX.finiteTokens TY.finiteTokens
      TX.essentialLabels TY.essentialLabels,
      (let Lp := (PositiveAffineLine.slopeIntercept (1 / 2) (-2)
        (by norm_num : 0 < (1 / 2 : ℝ))).val
       M.cost
          (fun i : TX.finiteTokens =>
            (Lp.entrance (twoBarLeft.generatorGrade i.1.1),
              Lp.entrance (twoBarLeft.relationGrade i.1.2)))
          (fun j : TY.finiteTokens =>
            (Lp.entrance (twoBarRight.generatorGrade j.1.1),
              Lp.entrance (twoBarRight.relationGrade j.1.2)))
          (fun i : TX.essentialLabels => Lp.entrance (twoBarLeft.generatorGrade i.1))
          (fun j : TY.essentialLabels => Lp.entrance (twoBarRight.generatorGrade j.1)) =
        bottleneck (Lp.ordinarySliceBarcode twoBarLeft.toPresentation.presented
          twoBarLeft.finitelyPresented)
          (Lp.ordinarySliceBarcode twoBarRight.toPresentation.presented
            twoBarRight.finitelyPresented)) ∧
      (let Lq := (PositiveAffineLine.slopeIntercept (3 / 4) (-2)
        (by norm_num : 0 < (3 / 4 : ℝ))).val
       M.cost
          (fun i : TX.finiteTokens =>
            (Lq.entrance (twoBarLeft.generatorGrade i.1.1),
              Lq.entrance (twoBarLeft.relationGrade i.1.2)))
          (fun j : TY.finiteTokens =>
            (Lq.entrance (twoBarRight.generatorGrade j.1.1),
              Lq.entrance (twoBarRight.relationGrade j.1.2)))
          (fun i : TX.essentialLabels => Lq.entrance (twoBarLeft.generatorGrade i.1))
          (fun j : TY.essentialLabels => Lq.entrance (twoBarRight.generatorGrade j.1)) =
        bottleneck (Lq.ordinarySliceBarcode twoBarLeft.toPresentation.presented
          twoBarLeft.finitelyPresented)
          (Lq.ordinarySliceBarcode twoBarRight.toPresentation.presented
            twoBarRight.finitelyPresented)) := by
  let S := twoBarLeft.affineGradeSet ∪ twoBarRight.affineGradeSet
  let p : ℝ × ℝ := (1 / 2, -2)
  let q : ℝ × ℝ := (3 / 4, -2)
  have hzero (z : ℝ × ℝ) (hz : z ∈ S) : z.1 = 0 := by
    simp [S, MatrixPresentation.affineGradeSet] at hz
    rcases hz with rfl | rfl | rfl <;> rfl
  have hcell : AffineSwitch.SameCell S p q := by
    apply (AffineSwitch.sameCell_iff _ _ _).2
    intro f hf
    have hbranch (z : S) (b : Bool) (hz : z.1.1 = 0) :
        (AffineSwitch.branch z b).A = 0 := by
      cases b <;> simp [AffineSwitch.branch, hz]
    have hform : f.A = 0 ∨ f = AffineSwitch.slopeCut := by
      classical
      simp only [AffineSwitch.cuts, Finset.mem_insert, Finset.mem_union] at hf
      rcases hf with hf | hf
      · exact Or.inr hf
      · rcases hf with hf | hf
        · rcases Finset.mem_image.mp hf with ⟨z, hz, rfl⟩
          exact Or.inl (by simp [AffineSwitch.pushCut, hzero z hz])
        · rcases Finset.mem_image.mp hf with ⟨i, _, rfl⟩
          have hu := hzero i.u i.u.2
          have hv := hzero i.v i.v.2
          have hw := hzero i.w i.w.2
          have hx := hzero i.x i.x.2
          have hbu := hbranch i.u i.bu hu
          have hbv := hbranch i.v i.bv hv
          have hbw := hbranch i.w i.bw hw
          have hbx := hbranch i.x i.bx hx
          have hA : i.form.A = 0 := by
            cases hplus : i.plus <;>
              simp [AffineSwitch.SwitchIndex.form, AffineSwitch.switchForm,
                AffineSwitch.Form.add, AffineSwitch.Form.sub, AffineSwitch.Form.scale,
                hplus, hbu, hbv, hbw, hbx]
          exact Or.inl hA
    rcases hform with hA | hcut
    · simp [AffineSwitch.Form.eval, hA, p, q]
    · subst f
      norm_num [AffineSwitch.slopeCut, AffineSwitch.Form.eval, p, q]
  have hEss : Module.finrank ℚ twoBarLeft.coefficientCokernel =
      Module.finrank ℚ twoBarRight.coefficientCokernel := rfl
  obtain ⟨TX, TY, M, _, hmatching, _⟩ :=
    MatrixPresentation.weightedSliceBottleneck_active_cost_on_cell
      twoBarLeft twoBarRight p (by norm_num [p]) hEss
  refine ⟨TX, TY, M, ?_, ?_⟩
  · exact hmatching p (by norm_num [p]) (AffineSwitch.SameCell.refl _ _)
  · exact hmatching q (by norm_num [q]) (by simpa [S, p, q] using hcell)

end TDA.Persistence.MatrixPresentationSliceActiveCostExamples
