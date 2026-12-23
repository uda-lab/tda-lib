import TDA.Persistence.RationalSliceMatchingDistanceFixtures
import TDA.Persistence.RationalSliceMatchingDistance
import TDA.Persistence.CompactSliceCandidateArrangement
import TDA.Persistence.AffineRatioArrangement

set_option autoImplicit false

namespace TDA.Persistence.RationalSliceMatching

open TDA.Persistence.RationalPresentationInput

private theorem lower_deletion_axis_candidate_mem :
    (0, 0) ∈ candidatePoints boundaryAgainstEmpty := by
  classical
  let X : ValidatedInput :=
    ⟨boundaryDeletionValidatedPresentation false, emptyValidatedPresentation⟩
  let B := compactSliceCandidateBox X.left.toMatrixPresentation X.right.toMatrixPresentation
  have hgrade0 : (0, 0) ∈
      (boundaryDeletionValidatedPresentation false).toMatrixPresentation.affineGradeSet := by
    simp only [MatrixPresentation.affineGradeSet, Finset.mem_union]
    apply Or.inl
    apply Finset.mem_image.mpr
    refine ⟨(0 : Fin 1), Finset.mem_univ _, ?_⟩
    simp [RationalPresentationInput.ValidatedPresentation.toMatrixPresentation,
      boundaryDeletionValidatedPresentation, boundaryDeletionRawPresentation]
  have hgrade : (0, 0) ∈ X.left.toMatrixPresentation.affineGradeSet := by
    simpa [X] using hgrade0
  have hpush : AffineSwitch.pushCut (0, 0) ∈
      AffineSwitch.cuts (X.left.toMatrixPresentation.affineGradeSet ∪
        X.right.toMatrixPresentation.affineGradeSet) :=
    AffineSwitch.pushCut_mem (Finset.mem_union_left _ hgrade)
  have hcut : compactSliceSwitchChartForm (AffineSwitch.pushCut (0, 0)) ∈
      compactSliceCandidateForms X.left.toMatrixPresentation
        X.right.toMatrixPresentation := by
    exact (mem_compactSliceCandidateForms_iff _ _ _).mpr (Or.inr (Or.inl ⟨_, hpush, rfl⟩))
  let j : {f : AffineRatioArrangement.AffineForm //
      f ∈ compactSliceCandidateForms X.left.toMatrixPresentation
        X.right.toMatrixPresentation} :=
    ⟨compactSliceSwitchChartForm (AffineSwitch.pushCut (0, 0)), hcut⟩
  obtain ⟨i, hi⟩ := compactSliceCandidateForms_hasSideForms
    X.left.toMatrixPresentation X.right.toMatrixPresentation ⟨0, by decide⟩
  have hi' : i.1 = ⟨1, 0, 0⟩ := by
    simpa [X, B, compactSliceCandidateBox, AffineRatioArrangement.Box.sideForm] using hi
  have hdet : AffineRatioArrangement.determinant i.1 j.1 ≠ 0 := by
    rw [hi']
    norm_num [j, compactSliceSwitchChartForm, AffineSwitch.pushCut,
      AffineRatioArrangement.determinant]
  have hinter : AffineRatioArrangement.intersectionPoint i.1 j.1 = (0, 0) := by
    rw [hi']
    norm_num [j, compactSliceSwitchChartForm, AffineSwitch.pushCut,
      AffineRatioArrangement.intersectionPoint, AffineRatioArrangement.determinant]
  have hradius : 0 < compactSliceShearBound X.left.toMatrixPresentation
      X.right.toMatrixPresentation := by
    exact compactSliceShearBound_pos X.left.toMatrixPresentation
      X.right.toMatrixPresentation
  have hbox : (0, 0) ∈ B.contains := by
    apply (compactSliceCandidateBox_contains_iff X.left.toMatrixPresentation
      X.right.toMatrixPresentation _).mpr
    exact ⟨by norm_num, by norm_num, by linarith, le_of_lt hradius⟩
  have hreal : (0, 0) ∈ compactSliceCandidatePoints X.left.toMatrixPresentation
      X.right.toMatrixPresentation := by
    apply (mem_compactSliceCandidatePoints_iff X.left.toMatrixPresentation
      X.right.toMatrixPresentation _).mpr
    exact ⟨hbox, i.1, i.2, j.1, j.2, hdet, hinter⟩
  obtain ⟨z, hz, hcast⟩ := (candidatePoints_cast_iff X (0, 0)).mp hreal
  have hzpoint : z = (0, 0) := by
    apply Prod.ext
    · exact_mod_cast (by simpa using congrArg Prod.fst hcast)
    · exact_mod_cast (by simpa using congrArg Prod.snd hcast)
  simpa [hzpoint, X, boundaryDeletionValidatedPresentation,
    emptyValidatedPresentation, compareRaw, boundaryAgainstEmpty] using hz

example : classifyChartPoint 0 = .lowerSlopeLimit ∧
    classifyChartPoint 1 = .upperSlopeLimit := by
  decide +kernel

end TDA.Persistence.RationalSliceMatching
