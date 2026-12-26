import TDA.Persistence.CompactSliceCandidateSemantics
import TDA.Persistence.MatrixPresentationEssentialCount

set_option autoImplicit false

noncomputable section

open Filter
open scoped ENNReal

namespace TDA.Persistence.CompactSliceMaximizationClientExamples

universe u

variable {k : Type u} [Field k] {g r g' r' : ℕ}

theorem distance_le_of_candidate_bounds
    (X : MatrixPresentation k (Fin 2 → ℝ) g r)
    (Y : MatrixPresentation k (Fin 2 → ℝ) g' r')
    (hEss : Module.finrank k X.coefficientCokernel =
      Module.finrank k Y.coefficientCokernel)
    (B : ℝ≥0∞)
    (hBound : ∀ c ∈ compactSliceCandidatePoints X Y,
      compactSliceCandidateValue X Y c ≤ B) :
    sliceMatchingDistance X.toPresentation.presented Y.toPresentation.presented
      X.finitelyPresented Y.finitelyPresented ≤ B := by
  rw [sliceMatchingDistance_eq_compactSliceCandidateSup X Y hEss]
  exact Finset.sup'_le (compactSliceCandidatePoints_nonempty X Y)
    (compactSliceCandidateValue X Y) hBound

theorem unequal_finrank_distance_eq_top
    (X : MatrixPresentation k (Fin 2 → ℝ) g r)
    (Y : MatrixPresentation k (Fin 2 → ℝ) g' r')
    (hNe : Module.finrank k X.coefficientCokernel ≠
      Module.finrank k Y.coefficientCokernel) :
    sliceMatchingDistance X.toPresentation.presented Y.toPresentation.presented
      X.finitelyPresented Y.finitelyPresented = ⊤ :=
  sliceMatchingDistance_eq_top_of_coefficientCokernel_finrank_ne X Y hNe

theorem left_axis_threshold_line
    (X : MatrixPresentation k (Fin 2 → ℝ) g r)
    (Y : MatrixPresentation k (Fin 2 → ℝ) g' r')
    (c : ℝ × ℝ)
    (hAxis : c.1 = 0)
    (hWin : compactSliceCandidateValue X Y c = (compactSliceCandidatePoints X Y).sup'
      (compactSliceCandidatePoints_nonempty X Y) (compactSliceCandidateValue X Y))
    (threshold : ℝ≥0∞)
    (hThreshold : threshold <
      (compactSliceCandidatePoints X Y).sup'
        (compactSliceCandidatePoints_nonempty X Y) (compactSliceCandidateValue X Y)) :
    ∃ (L : ℕ → NormalizedAffineLine 2) (n : ℕ),
      threshold < (L n).val.weightedSliceBottleneck
        X.toPresentation.presented Y.toPresentation.presented
        X.finitelyPresented Y.finitelyPresented := by
  by_cases hEss : Module.finrank k X.coefficientCokernel =
      Module.finrank k Y.coefficientCokernel
  · obtain ⟨L, hL⟩ :=
      compactSliceCandidateValue_leftAxis_is_limit_of_weightedSliceBottleneck
        X Y hEss c.2
    have hAtCandidate : threshold < compactSliceCandidateValue X Y c := by
      rw [hWin]
      exact hThreshold
    have hc : c = (0, c.2) := Prod.ext hAxis rfl
    have hAtAxis : threshold < compactSliceCandidateValue X Y (0, c.2) := by
      rw [← hc]
      exact hAtCandidate
    have hEventually : ∀ᶠ n : ℕ in atTop, threshold <
        (L n).val.weightedSliceBottleneck
          X.toPresentation.presented Y.toPresentation.presented
          X.finitelyPresented Y.finitelyPresented :=
      hL.eventually (isOpen_Ioi.mem_nhds hAtAxis)
    obtain ⟨n, hn⟩ := hEventually.exists
    exact ⟨L, n, hn⟩
  · have hSup : (compactSliceCandidatePoints X Y).sup'
        (compactSliceCandidatePoints_nonempty X Y) (compactSliceCandidateValue X Y) = ⊤ := by
      rw [← sliceMatchingDistance_eq_compactSliceCandidateSup' X Y]
      exact sliceMatchingDistance_eq_top_of_coefficientCokernel_finrank_ne X Y hEss
    have hThresholdTop : threshold < ⊤ := by
      simpa [hSup] using hThreshold
    let L₀ : NormalizedAffineLine 2 := NormalizedAffineLine.diagonal 2
    have hLine :=
      PositiveAffineLine.weightedSliceBottleneck_eq_top_of_coefficientCokernel_finrank_ne
        L₀.val X Y hEss
    have hAbove : threshold < L₀.val.weightedSliceBottleneck
        X.toPresentation.presented Y.toPresentation.presented
        X.finitelyPresented Y.finitelyPresented := by
      rw [hLine]
      exact hThresholdTop
    exact ⟨fun _ => L₀, 0, by simpa using hAbove⟩

theorem interior_candidate_slice_value
    (X : MatrixPresentation k (Fin 2 → ℝ) g r)
    (Y : MatrixPresentation k (Fin 2 → ℝ) g' r')
    (c : ℝ × ℝ)
    (hp : c.1 ∈ Set.Ioo (0 : ℝ) 1) :
    compactSliceCandidateValue X Y c =
      (PositiveAffineLine.slopeIntercept (c.1 / (1 - c.1))
        (c.2 / (1 - c.1)) (div_pos hp.1 (sub_pos.mpr hp.2))).val.weightedSliceBottleneck
        X.toPresentation.presented Y.toPresentation.presented
        X.finitelyPresented Y.finitelyPresented := by
  simpa using compactSliceCandidateValue_eq_weightedSliceBottleneck X Y
    ⟨c.1, hp⟩ c.2

private def clientGradeZero : Fin 2 → ℝ := fun _ => 0

private def clientGradeFirst : Fin 2 → ℝ := fun i => if i = 0 then 1 else 0

private def clientLeftPresentation : MatrixPresentation (ZMod 2) (Fin 2 → ℝ) 1 0 where
  generatorGrade := fun _ => clientGradeZero
  relationGrade := fun i => Fin.elim0 i
  coefficients := 0
  support := by
    intro i
    exact Fin.elim0 i

private def clientRightPresentation : MatrixPresentation (ZMod 2) (Fin 2 → ℝ) 1 0 where
  generatorGrade := fun _ => clientGradeFirst
  relationGrade := fun i => Fin.elim0 i
  coefficients := 0
  support := by
    intro i
    exact Fin.elim0 i

private theorem client_pair_has_equal_cokernel_finrank :
    Module.finrank (ZMod 2) clientLeftPresentation.coefficientCokernel =
      Module.finrank (ZMod 2) clientRightPresentation.coefficientCokernel :=
  MatrixPresentation.coefficientCokernel_finrank_eq_of_coefficients_eq
    clientLeftPresentation clientRightPresentation rfl

private theorem client_pair_bound_uses_generated_candidates
    (B : ℝ≥0∞)
    (hBound : ∀ c ∈ compactSliceCandidatePoints clientLeftPresentation
      clientRightPresentation,
      compactSliceCandidateValue clientLeftPresentation clientRightPresentation c ≤ B) :
    sliceMatchingDistance clientLeftPresentation.toPresentation.presented
      clientRightPresentation.toPresentation.presented
      clientLeftPresentation.finitelyPresented clientRightPresentation.finitelyPresented ≤ B :=
  distance_le_of_candidate_bounds clientLeftPresentation clientRightPresentation
    client_pair_has_equal_cokernel_finrank B hBound

private def clientEmptyPresentation : MatrixPresentation (ZMod 2) (Fin 2 → ℝ) 0 0 where
  generatorGrade := fun i => Fin.elim0 i
  relationGrade := fun i => Fin.elim0 i
  coefficients := 0
  support := by
    intro i
    exact Fin.elim0 i

private theorem client_empty_candidate_value (c : ℝ × ℝ) :
    compactSliceCandidateValue clientEmptyPresentation clientEmptyPresentation c = 0 := by
  rw [compactSliceCandidateValue_eq_regradedBarcodes]
  simp [bottleneck_self]

private theorem client_empty_self_distance_zero :
    sliceMatchingDistance clientEmptyPresentation.toPresentation.presented
      clientEmptyPresentation.toPresentation.presented
      clientEmptyPresentation.finitelyPresented clientEmptyPresentation.finitelyPresented = 0 := by
  rw [sliceMatchingDistance_eq_compactSliceCandidateSup' clientEmptyPresentation
    clientEmptyPresentation]
  have hfun : compactSliceCandidateValue clientEmptyPresentation clientEmptyPresentation =
      fun _ => (0 : ℝ≥0∞) := by
    funext c
    exact client_empty_candidate_value c
  rw [hfun, Finset.sup'_const]

end TDA.Persistence.CompactSliceMaximizationClientExamples
