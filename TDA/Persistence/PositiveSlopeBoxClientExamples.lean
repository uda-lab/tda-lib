import TDA.Persistence.PositiveSlopeBoxCandidates

set_option autoImplicit false

/-!
# Example: a client pair on the slope/intercept box `[1, 2] × [-1, 1]`

Two presentations with one generator and one relation each. The box arrangement supplies the
continuity, cell-formula and side-form premises of `exists_candidate_dominating`.
-/

namespace TDA.Persistence.PositiveSlopeBoxClientExamples

open AffineRatioArrangement

private def left : MatrixPresentation (ZMod 2) (Fin 2 → ℝ) 1 1 where
  generatorGrade := fun _ _ => 0
  relationGrade := fun _ _ => 3
  coefficients := fun _ _ => 1
  support := by
    intro i j hij a
    norm_num

private def right : MatrixPresentation (ZMod 2) (Fin 2 → ℝ) 1 1 where
  generatorGrade := fun _ _ => 1
  relationGrade := fun _ _ => 5
  coefficients := fun _ _ => 1
  support := by
    intro i j hij a
    norm_num

private theorem equal_essential : Module.finrank (ZMod 2) left.coefficientCokernel =
    Module.finrank (ZMod 2) right.coefficientCokernel := rfl

private noncomputable def box : Box := ⟨1, 2, by norm_num, -1, 1, by norm_num⟩

private theorem box_pos : 0 < box.pLo := by norm_num [box]

private noncomputable abbrev forms (i : {f // f ∈ positiveSlopeForms left right box}) :
    AffineForm := i.1

private theorem continuous_on_box :
    ContinuousOn (positiveSlopeRealValue left right) box.contains :=
  (positiveSlopeRealValue_continuousOn left right equal_essential).mono
    fun _ hx => box_pos.trans_le hx.1

private theorem open_cell_formula :
    HasOpenCellFormula box forms (positiveSlopeRealValue left right) :=
  positiveSlopeRealValue_hasOpenCellFormula left right equal_essential box box_pos

private theorem side_forms : box.hasSideForms forms := positiveSlopeForms_hasSideForms left right box

/-- The three premises give a dominating candidate for every point of the box. -/
private theorem candidate_dominates {x : Point} (hx : x ∈ box.contains) :
    ∃ y, y ∈ box.candidatePoints forms ∧
      positiveSlopeRealValue left right x ≤ positiveSlopeRealValue left right y :=
  exists_candidate_dominating box forms _ continuous_on_box open_cell_formula side_forms hx

example :
    ∃ y, y ∈ box.candidatePoints forms ∧
      positiveSlopeRealValue left right (box.pLo, box.qLo) ≤
        positiveSlopeRealValue left right y :=
  exists_positiveSlope_candidate_dominating left right equal_essential box box_pos
    (x := (box.pLo, box.qLo)) (by
      simp only [Box.contains, Set.mem_setOf_eq]
      exact ⟨le_rfl, le_of_lt box.pLt, le_rfl, le_of_lt box.qLt⟩)

/-- In terms of the slice bottlenecks themselves, on every line of the box. -/
example (m b : ℝ) (hm : 1 ≤ m) (hm' : m ≤ 2) (hb : -1 ≤ b) (hb' : b ≤ 1) :
    ∃ y ∈ box.candidatePoints forms, ∃ hy : 0 < y.1,
      (PositiveAffineLine.slopeIntercept m b (by linarith)).val.weightedSliceBottleneck
          left.toPresentation.presented right.toPresentation.presented
          left.finitelyPresented right.finitelyPresented ≤
        (PositiveAffineLine.slopeIntercept y.1 y.2 hy).val.weightedSliceBottleneck
          left.toPresentation.presented right.toPresentation.presented
          left.finitelyPresented right.finitelyPresented := by
  obtain ⟨y, hy, hle⟩ := candidate_dominates (x := (m, b)) ⟨hm, hm', hb, hb'⟩
  have hypos : 0 < y.1 := box_pos.trans_le ((mem_candidatePoints_iff _ _).mp hy).1.1
  refine ⟨y, hy, hypos, ?_⟩
  have hx := ofReal_positiveSlopeRealValue left right equal_essential (m, b) (by linarith)
  rw [← ofReal_positiveSlopeRealValue left right equal_essential y hypos]
  exact hx.symm.le.trans (ENNReal.ofReal_le_ofReal hle)

end TDA.Persistence.PositiveSlopeBoxClientExamples
