import TDA.Persistence.CompactSliceCandidateFixtureBounds
import TDA.Persistence.CompactSliceChartBoundaryApproaches
import TDA.Persistence.CompactSliceChartF2Approaches
import TDA.Persistence.MatrixPresentationSliceActiveCostExamples
import TDA.Persistence.AffineRatioArrangementExamples
import Mathlib.Tactic.NormNum

set_option autoImplicit false

universe u

open Filter
open scoped Topology

namespace TDA.Persistence

open scoped Classical ENNReal

private theorem f2EqualCokernelFinrank :
    Module.finrank (ZMod 2) f2ZeroPresentation.coefficientCokernel =
      Module.finrank (ZMod 2) f2SharedRelationPresentation.coefficientCokernel := by
  rw [f2SharedRelation_coefficientCokernel_finrank]
  exact Module.finrank_eq_zero_of_subsingleton (ZMod 2) _

private theorem boundaryEqualCokernelFinrank :
    Module.finrank (ZMod 2) boundaryZeroPresentation.coefficientCokernel =
      Module.finrank (ZMod 2) boundaryDeletionPresentation.coefficientCokernel := by
  rw [boundaryDeletion_coefficientCokernel_finrank]
  exact boundaryZero_coefficientCokernel_finrank

private theorem boundarySwappedEqualCokernelFinrank :
    Module.finrank (ZMod 2) boundaryZeroPresentation.coefficientCokernel =
      Module.finrank (ZMod 2) boundaryDeletionSwappedPresentation.coefficientCokernel := by
  rw [boundaryDeletionSwapped_coefficientCokernel_finrank]
  exact boundaryZero_coefficientCokernel_finrank

/-- The full slice matching distance of the shared-relation F₂ fixture is one half. -/
theorem f2SharedRelation_sliceMatchingDistance_eq_half :
    sliceMatchingDistance f2ZeroPresentation.toPresentation.presented
      f2SharedRelationPresentation.toPresentation.presented
      f2ZeroPresentation.finitelyPresented
      f2SharedRelationPresentation.finitelyPresented = (1 / 2 : ℝ≥0∞) := by
  rw [sliceMatchingDistance_eq_compactBox_sup f2ZeroPresentation
    f2SharedRelationPresentation f2EqualCokernelFinrank]
  apply le_antisymm
  · apply iSup_le
    intro p
    apply iSup_le
    intro q
    simpa using f2SharedRelation_chartValue_le_half p q.1
  · let p₀ : CompactSliceParameter := f2CenterParameter
    have hB := (compactSliceShearBound_pos
      f2ZeroPresentation f2SharedRelationPresentation).le
    let q₀ : Set.Icc (-compactSliceShearBound f2ZeroPresentation f2SharedRelationPresentation)
        (compactSliceShearBound f2ZeroPresentation f2SharedRelationPresentation) :=
      ⟨0, ⟨neg_nonpos.mpr hB, hB⟩⟩
    calc
      (1 / 2 : ℝ≥0∞) = compactSliceChartValue f2ZeroPresentation
          f2SharedRelationPresentation p₀ q₀.1 := by
            simpa [p₀, q₀, f2CenterParameter] using f2SharedRelation_centerValue.symm
      _ ≤ ⨆ q : Set.Icc (-compactSliceShearBound f2ZeroPresentation
          f2SharedRelationPresentation)
          (compactSliceShearBound f2ZeroPresentation f2SharedRelationPresentation),
            compactSliceChartValue f2ZeroPresentation f2SharedRelationPresentation p₀ q.1 :=
        le_iSup_of_le q₀ le_rfl
      _ ≤ ⨆ p : CompactSliceParameter, ⨆ q : Set.Icc
          (-compactSliceShearBound f2ZeroPresentation f2SharedRelationPresentation)
          (compactSliceShearBound f2ZeroPresentation f2SharedRelationPresentation),
            compactSliceChartValue f2ZeroPresentation f2SharedRelationPresentation p q.1 :=
        le_iSup_of_le p₀ le_rfl

/-- The finite candidate maximum agrees with the full F₂ supremum, at one half. -/
theorem f2SharedRelation_candidateMaximum_eq_half :
    (compactSliceCandidatePoints f2ZeroPresentation f2SharedRelationPresentation).sup'
      (compactSliceCandidatePoints_nonempty f2ZeroPresentation f2SharedRelationPresentation)
      (compactSliceCandidateValue f2ZeroPresentation f2SharedRelationPresentation) =
      (1 / 2 : ℝ≥0∞) := by
  rw [← sliceMatchingDistance_eq_compactSliceCandidateSup f2ZeroPresentation
    f2SharedRelationPresentation f2EqualCokernelFinrank]
  exact f2SharedRelation_sliceMatchingDistance_eq_half

/-- The centre `(1/2, 0)` is an arrangement candidate of the F₂ fixture, checked from the
membership lemmas: it is the meeting point of the normalization cut `p = 1/2` and the
pulled-back push cut of the generator grade `(0, 0)`, which is the line `q = 0`. -/
example : ((1 / 2 : ℝ), (0 : ℝ)) ∈
    compactSliceCandidatePoints f2ZeroPresentation f2SharedRelationPresentation := by
  have hB := compactSliceShearBound_pos f2ZeroPresentation f2SharedRelationPresentation
  have hgrade : ((0 : ℝ), (0 : ℝ)) ∈ f2ZeroPresentation.affineGradeSet ∪
      f2SharedRelationPresentation.affineGradeSet := by
    refine Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_image.mpr ?_))
    exact ⟨0, Finset.mem_univ _, rfl⟩
  rw [mem_compactSliceCandidatePoints_iff, compactSliceCandidateBox_contains_iff]
  refine ⟨⟨by norm_num, by norm_num, by linarith, hB.le⟩, ⟨1, 0, -(1 / 2 : ℝ)⟩,
    (mem_compactSliceCandidateForms_iff _ _ _).mpr (Or.inl rfl),
    compactSliceSwitchChartForm (AffineSwitch.pushCut (0, 0)),
    (mem_compactSliceCandidateForms_iff _ _ _).mpr
      (Or.inr (Or.inl ⟨_, AffineSwitch.pushCut_mem hgrade, rfl⟩)), ?_, ?_⟩
  · norm_num [compactSliceSwitchChartForm, AffineSwitch.pushCut,
      AffineRatioArrangement.determinant]
  · norm_num [compactSliceSwitchChartForm, AffineSwitch.pushCut,
      AffineRatioArrangement.intersectionPoint, AffineRatioArrangement.determinant]

/-- The complete finite candidate maximum includes the F₂ tie's full supremum. -/
example : compactSliceCandidateValue f2ZeroPresentation f2SharedRelationPresentation
    (1 / 2, 0) = (1 / 2 : ℝ≥0∞) := by
  rw [compactSliceCandidateValue_eq_chartValue_of_mem_Icc f2ZeroPresentation
    f2SharedRelationPresentation (by norm_num : (1 / 2 : ℝ) ∈ Set.Icc 0 1)]
  exact f2SharedRelation_centerValue

/-- Both compactified slope axes have zero value in the F₂ fixture. -/
example : compactSliceCandidateValue f2ZeroPresentation f2SharedRelationPresentation
    (0, 0) = 0 := by
  rw [compactSliceCandidateValue_eq_chartValue_of_mem_Icc f2ZeroPresentation
    f2SharedRelationPresentation (by norm_num : (0 : ℝ) ∈ Set.Icc 0 1)]
  exact f2SharedRelation_leftAxisValue

example : compactSliceCandidateValue f2ZeroPresentation f2SharedRelationPresentation
    (1, 0) = 0 := by
  rw [compactSliceCandidateValue_eq_chartValue_of_mem_Icc f2ZeroPresentation
    f2SharedRelationPresentation (by norm_num : (1 : ℝ) ∈ Set.Icc 0 1)]
  exact f2SharedRelation_rightAxisValue

/-- The slice matching distance between the boundary zero fixture and the left boundary
deletion is one. -/
theorem boundaryDeletion_sliceMatchingDistance_eq_one :
    sliceMatchingDistance boundaryZeroPresentation.toPresentation.presented
      boundaryDeletionPresentation.toPresentation.presented
      boundaryZeroPresentation.finitelyPresented
      boundaryDeletionPresentation.finitelyPresented = 1 := by
  rw [sliceMatchingDistance_eq_compactBox_sup boundaryZeroPresentation
    boundaryDeletionPresentation boundaryEqualCokernelFinrank]
  apply le_antisymm
  · apply iSup_le
    intro p
    apply iSup_le
    intro q
    exact boundaryDeletion_chartValue_le_one p q.1
  · let p₀ : CompactSliceParameter := ⟨0, by norm_num⟩
    have hB := (compactSliceShearBound_pos
      boundaryZeroPresentation boundaryDeletionPresentation).le
    let q₀ : Set.Icc
        (-compactSliceShearBound boundaryZeroPresentation boundaryDeletionPresentation)
        (compactSliceShearBound boundaryZeroPresentation boundaryDeletionPresentation) :=
      ⟨0, ⟨neg_nonpos.mpr hB, hB⟩⟩
    calc
      (1 : ℝ≥0∞) = compactSliceChartValue boundaryZeroPresentation
          boundaryDeletionPresentation p₀ q₀.1 := by
            simpa [p₀, q₀] using boundaryDeletion_leftAxisValue.symm
      _ ≤ ⨆ q : Set.Icc (-compactSliceShearBound boundaryZeroPresentation
          boundaryDeletionPresentation)
          (compactSliceShearBound boundaryZeroPresentation boundaryDeletionPresentation),
            compactSliceChartValue boundaryZeroPresentation boundaryDeletionPresentation p₀ q.1 :=
        le_iSup_of_le q₀ le_rfl
      _ ≤ ⨆ p : CompactSliceParameter, ⨆ q : Set.Icc
          (-compactSliceShearBound boundaryZeroPresentation boundaryDeletionPresentation)
          (compactSliceShearBound boundaryZeroPresentation boundaryDeletionPresentation),
            compactSliceChartValue boundaryZeroPresentation boundaryDeletionPresentation p q.1 :=
        le_iSup_of_le p₀ le_rfl

/-- The finite candidate maximum reaches the full left boundary value one. -/
theorem boundaryDeletion_candidateMaximum_eq_one :
    (compactSliceCandidatePoints boundaryZeroPresentation boundaryDeletionPresentation).sup'
      (compactSliceCandidatePoints_nonempty boundaryZeroPresentation boundaryDeletionPresentation)
      (compactSliceCandidateValue boundaryZeroPresentation boundaryDeletionPresentation) = 1 := by
  rw [← sliceMatchingDistance_eq_compactSliceCandidateSup boundaryZeroPresentation
    boundaryDeletionPresentation boundaryEqualCokernelFinrank]
  exact boundaryDeletion_sliceMatchingDistance_eq_one

/-- The coordinate-swapped right boundary deletion also has full distance one. -/
theorem boundaryDeletionSwapped_sliceMatchingDistance_eq_one :
    sliceMatchingDistance boundaryZeroPresentation.toPresentation.presented
      boundaryDeletionSwappedPresentation.toPresentation.presented
      boundaryZeroPresentation.finitelyPresented
      boundaryDeletionSwappedPresentation.finitelyPresented = 1 := by
  rw [sliceMatchingDistance_eq_compactBox_sup boundaryZeroPresentation
    boundaryDeletionSwappedPresentation boundarySwappedEqualCokernelFinrank]
  apply le_antisymm
  · apply iSup_le
    intro p
    apply iSup_le
    intro q
    exact boundaryDeletionSwapped_chartValue_le_one p q.1
  · let p₀ : CompactSliceParameter := ⟨1, by norm_num⟩
    have hB := (compactSliceShearBound_pos
      boundaryZeroPresentation boundaryDeletionSwappedPresentation).le
    let q₀ : Set.Icc (-compactSliceShearBound boundaryZeroPresentation
        boundaryDeletionSwappedPresentation)
        (compactSliceShearBound boundaryZeroPresentation boundaryDeletionSwappedPresentation) :=
      ⟨0, ⟨neg_nonpos.mpr hB, hB⟩⟩
    calc
      (1 : ℝ≥0∞) = compactSliceChartValue boundaryZeroPresentation
          boundaryDeletionSwappedPresentation p₀ q₀.1 := by
            simpa [p₀, q₀] using boundaryDeletion_rightAxisValue.symm
      _ ≤ ⨆ q : Set.Icc (-compactSliceShearBound boundaryZeroPresentation
          boundaryDeletionSwappedPresentation)
          (compactSliceShearBound boundaryZeroPresentation boundaryDeletionSwappedPresentation),
            compactSliceChartValue boundaryZeroPresentation
              boundaryDeletionSwappedPresentation p₀ q.1 :=
        le_iSup_of_le q₀ le_rfl
      _ ≤ ⨆ p : CompactSliceParameter, ⨆ q : Set.Icc
          (-compactSliceShearBound boundaryZeroPresentation boundaryDeletionSwappedPresentation)
          (compactSliceShearBound boundaryZeroPresentation boundaryDeletionSwappedPresentation),
            compactSliceChartValue boundaryZeroPresentation
              boundaryDeletionSwappedPresentation p q.1 :=
        le_iSup_of_le p₀ le_rfl

/-- The finite candidate maximum also reaches the swapped right boundary value one. -/
theorem boundaryDeletionSwapped_candidateMaximum_eq_one :
    (compactSliceCandidatePoints boundaryZeroPresentation boundaryDeletionSwappedPresentation).sup'
      (compactSliceCandidatePoints_nonempty boundaryZeroPresentation
        boundaryDeletionSwappedPresentation)
      (compactSliceCandidateValue boundaryZeroPresentation
        boundaryDeletionSwappedPresentation) = 1 := by
  rw [← sliceMatchingDistance_eq_compactSliceCandidateSup boundaryZeroPresentation
    boundaryDeletionSwappedPresentation boundarySwappedEqualCokernelFinrank]
  exact boundaryDeletionSwapped_sliceMatchingDistance_eq_one

/-- Equal empty presentations have zero full slice matching distance. -/
theorem compactSliceNoGrade_sliceMatchingDistance_eq_zero :
    sliceMatchingDistance compactSliceNoGradePresentation.toPresentation.presented
      compactSliceNoGradePresentation.toPresentation.presented
      compactSliceNoGradePresentation.finitelyPresented
      compactSliceNoGradePresentation.finitelyPresented = 0 := by
  have hEss : Module.finrank (ZMod 2) compactSliceNoGradePresentation.coefficientCokernel =
      Module.finrank (ZMod 2) compactSliceNoGradePresentation.coefficientCokernel := rfl
  rw [sliceMatchingDistance_eq_compactBox_sup compactSliceNoGradePresentation
    compactSliceNoGradePresentation hEss]
  apply le_antisymm
  · apply iSup_le
    intro p
    apply iSup_le
    intro q
    rw [compactSliceNoGradeValue]
  · exact bot_le

/-- The no-grade candidate maximum is zero, matching the full supremum. -/
theorem compactSliceNoGrade_candidateMaximum_eq_zero :
    (compactSliceCandidatePoints compactSliceNoGradePresentation
      compactSliceNoGradePresentation).sup'
      (compactSliceCandidatePoints_nonempty compactSliceNoGradePresentation
        compactSliceNoGradePresentation)
      (compactSliceCandidateValue compactSliceNoGradePresentation
        compactSliceNoGradePresentation) = 0 := by
  rw [← sliceMatchingDistance_eq_compactSliceCandidateSup
    compactSliceNoGradePresentation compactSliceNoGradePresentation rfl]
  exact compactSliceNoGrade_sliceMatchingDistance_eq_zero

/-- Unequal essential tails remain infinite independently of the finite candidates. -/
theorem compactSliceUnequalTail_sliceMatchingDistance_eq_top :
    sliceMatchingDistance compactSliceNoGradePresentation.toPresentation.presented
      compactSliceUnequalTailPresentation.toPresentation.presented
      compactSliceNoGradePresentation.finitelyPresented
      compactSliceUnequalTailPresentation.finitelyPresented = ⊤ := by
  apply sliceMatchingDistance_eq_top_of_coefficientCokernel_finrank_ne
  rw [compactSliceNoGrade_coefficientCokernel_finrank,
    compactSliceUnequalTail_coefficientCokernel_finrank]
  norm_num

/-- The F₂ shared-relation fixture retains its tied relation costs at the center. -/
example : compactSliceHeight (f2SharedRelationPresentation.relationGrade 0) (1 / 2) 0 =
    compactSliceHeight (f2SharedRelationPresentation.relationGrade 1) (1 / 2) 0 :=
  f2SharedRelation_tiedAtCenter

/-- The tail shear clamp does not increase the F₂ value on either outer tail. -/
example : compactSliceChartValue f2ZeroPresentation f2SharedRelationPresentation
      ⟨(1 / 2 : ℝ), by norm_num⟩ 3 =
    compactSliceChartValue f2ZeroPresentation f2SharedRelationPresentation
      ⟨(1 / 2 : ℝ), by norm_num⟩ 2 := compactSliceF2UpperTailShear

example : compactSliceChartValue f2ZeroPresentation f2SharedRelationPresentation
      ⟨(1 / 2 : ℝ), by norm_num⟩ (-3) =
    compactSliceChartValue f2ZeroPresentation f2SharedRelationPresentation
      ⟨(1 / 2 : ℝ), by norm_num⟩ (-2) := compactSliceF2LowerTailShear

/-- Repeated endpoints in a nonempty grade set retain the collapsed zero cut. -/
example : AffineSwitch.Form.mk 0 0 0 ∈
    AffineSwitch.cuts ({((0 : ℝ), (0 : ℝ))} : Finset (ℝ × ℝ)) := by
  apply AffineSwitch.zero_mem_cuts
  simp

/-- A collapsed cut stays zero after its pullback to the compact chart. -/
example : compactSliceSwitchChartForm (AffineSwitch.Form.mk 0 0 0) =
    AffineRatioArrangement.AffineForm.mk 0 0 0 := by
  simp [compactSliceSwitchChartForm]

/-- The active deletion fixture witnesses the required factor one half. -/
example : ∃ u v : {z : ℝ × ℝ //
      z ∈ (MatrixPresentationSliceTemplateExamples.boundaryMatrix.affineGradeSet ∪
        MatrixPresentationSliceEssentialExamples.emptyMatrixPresentation.affineGradeSet)},
    ∃ δ : ℝ, δ = 2 ∧
      MatrixPresentationSliceTemplateExamples.strictLine.weightedSliceBottleneck
        MatrixPresentationSliceTemplateExamples.boundaryMatrix.toPresentation.presented
        MatrixPresentationSliceEssentialExamples.emptyMatrixPresentation.toPresentation.presented
        MatrixPresentationSliceTemplateExamples.boundaryMatrix.finitelyPresented
        MatrixPresentationSliceEssentialExamples.emptyMatrixPresentation.finitelyPresented =
        ENNReal.ofReal (AffineSwitch.cost u v (1 / 2, 0) δ) :=
  MatrixPresentationSliceActiveCostExamples.activeDeletion_keeps_half_length

end TDA.Persistence
