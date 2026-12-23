import TDA.Persistence.RationalSliceStoredResult
import TDA.Persistence.RationalSliceMatchingDistanceCorrectness

set_option autoImplicit false

namespace TDA.Persistence.RationalSliceMatching

open RationalPresentationInput RationalBottleneck
open scoped ENNReal

/-- A validated stored winner is a positive-line point or one of the two slope limits. -/
theorem runStored_chartPoint_classification (X : ValidatedInput) :
    ((runStored X).chartKind = .positiveLine ∧
      0 < (runStored X).chartPoint.1 ∧ (runStored X).chartPoint.1 < 1) ∨
    ((runStored X).chartKind = .lowerSlopeLimit ∧ (runStored X).chartPoint.1 = 0) ∨
    ((runStored X).chartKind = .upperSlopeLimit ∧ (runStored X).chartPoint.1 = 1) := by
  have hb := ((mem_candidatePoints_iff _ _).mp (runStored_winner_mem X)).1
  have hk : (runStored X).chartKind = classifyChartPoint (runStored X).chartPoint.1 := by
    obtain ⟨z, _, he⟩ := runStored_winner_spec X
    rw [Result.chartKind, Result.chartPoint, he]
    rfl
  rw [hk]
  rcases hb.1.eq_or_lt with h | h
  · exact .inr (.inl ⟨by simp [h.symm, classifyChartPoint], h.symm⟩)
  rcases hb.2.1.eq_or_lt with e | e
  · exact .inr (.inr ⟨by simp [e, classifyChartPoint], e⟩)
  · exact .inl ⟨by simp [classifyChartPoint, h.not_gt, e.not_gt, h.ne', e.ne], h, e⟩

/-- For validated `X` and a matching `a` returned by its stored winner, the inverse-normalized
matching cost equals the embedded stored value. -/
theorem runStored_witness_cost (X : ValidatedInput)
    (a : RationalBottleneck.Candidate
      (runStored X).winner.leftDiagram (runStored X).winner.rightDiagram)
    (h : (runStored X).winner.matching = some a) :
    (ENNReal.ofReal
      (compactSliceNormalization ((runStored X).chartPoint.1 : ℝ)))⁻¹ *
        a.toMatching.cost
          (fun i => rationalFiniteAt
            (commonDenominator (runStored X).winner.leftDiagram
              (runStored X).winner.rightDiagram) (runStored X).winner.leftDiagram i)
          (fun j => rationalFiniteAt
            (commonDenominator (runStored X).winner.leftDiagram
              (runStored X).winner.rightDiagram) (runStored X).winner.rightDiagram j)
          (rationalEssentialAt
            (commonDenominator (runStored X).winner.leftDiagram
              (runStored X).winner.rightDiagram) (runStored X).winner.leftDiagram)
          (rationalEssentialAt
            (commonDenominator (runStored X).winner.leftDiagram
              (runStored X).winner.rightDiagram) (runStored X).winner.rightDiagram) =
      RationalBottleneck.embedValue (runStored X).value := by
  let p := (runStored X).chartPoint.1
  have hp : 0 < max p (1 - p) := by
    rcases lt_or_ge 0 p with h | h
    · exact h.trans_le (le_max_left _ _)
    · exact (sub_pos.mpr (lt_of_le_of_lt h zero_lt_one)).trans_le (le_max_right _ _)
  have hv : (runStored X).value =
      (exactBottleneck (runStored X).winner.leftDiagram
        (runStored X).winner.rightDiagram).map (fun q => q / max p (1 - p)) := by
    obtain ⟨z, _, he⟩ := runStored_winner_spec X
    unfold p
    rw [Result.value, Result.chartPoint, he]
    rfl
  rw [(runStored X).winner.matching_cost a h, hv, embedValue_div hp]
  simp [p, compactSliceNormalization]

/-- For validated `X`, the stored value is `⊤` exactly when its coefficient cokernel dimensions
differ. -/
theorem runStored_value_top_iff (X : ValidatedInput) :
    (runStored X).value = ⊤ ↔
      Module.finrank (ZMod 2) X.left.toMatrixPresentation.coefficientCokernel ≠
        Module.finrank (ZMod 2) X.right.toMatrixPresentation.coefficientCokernel := by
  rw [runStored_value_eq, run_value_top_iff]

/-- For validated `X`, the stored search has no matching exactly when its value is `⊤`. -/
theorem runStored_matching_eq_none_iff_value_top (X : ValidatedInput) :
    (runStored X).matching = none ↔ (runStored X).value = ⊤ := by
  obtain ⟨z, _, he⟩ := runStored_winner_spec X
  rw [Result.matching, Result.value, he]
  let D := chartDiagram X.left.raw z
  let E := chartDiagram X.right.raw z
  change (RationalBottleneck.run D E).matching = none ↔
    (exactBottleneck D E).map (fun q => q / max z.1 (1 - z.1)) = ⊤
  rw [WithTop.map_eq_top_iff, exactBottleneck_top_iff, RationalBottleneck.run,
    IntegerBottleneck.run_matching, IntegerBottleneck.solve_eq_none_iff,
    integerPresentation_essential_length, integerPresentation_essential_length]

/-- For validated `X`, its embedded stored value equals the slice matching distance of the two
presented modules, using their finite-presentation proofs. -/
theorem runStored_correct (X : ValidatedInput) :
    RationalBottleneck.embedValue (runStored X).value =
      sliceMatchingDistance X.left.presentedModule X.right.presentedModule
        X.left.presentedModule_finitelyPresented X.right.presentedModule_finitelyPresented := by
  rw [runStored_value_eq, run_correct]

/-- Permuting rows and columns of either validated presentation preserves the embedded value. -/
theorem runStored_embedded_permuteRowsColumns
    (X Y : ValidatedPresentation)
    (ρX : Equiv.Perm (Fin X.raw.relationCount))
    (γX : Equiv.Perm (Fin X.raw.generatorCount))
    (ρY : Equiv.Perm (Fin Y.raw.relationCount))
    (γY : Equiv.Perm (Fin Y.raw.generatorCount)) :
    RationalBottleneck.embedValue (runStored ⟨X, Y⟩).value =
      RationalBottleneck.embedValue
        (runStored ⟨X.permuteRowsColumns ρX γX, Y.permuteRowsColumns ρY γY⟩).value := by
  rw [runStored_value_eq, runStored_value_eq]
  exact run_embedded_permuteRowsColumns X Y ρX γX ρY γY

end TDA.Persistence.RationalSliceMatching
