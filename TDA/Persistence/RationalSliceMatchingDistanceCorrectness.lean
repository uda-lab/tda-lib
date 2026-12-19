import TDA.Persistence.RationalSliceMatchingDistanceWitness
import TDA.Persistence.RationalPresentationPermutation
import TDA.Persistence.CompactSliceCandidateSemantics

set_option autoImplicit false

namespace TDA.Persistence.RationalSliceMatching

open TDA.Persistence.RationalPresentationInput
open TDA.Persistence.RationalBottleneck
open TDA.Persistence
open scoped ENNReal

private theorem embedValue_mono : Monotone RationalBottleneck.embedValue := by
  intro x y hxy
  cases x using WithTop.recTopCoe with
  | top =>
    cases y using WithTop.recTopCoe with
    | top => simp
    | coe y => simp at hxy
  | coe x =>
    cases y using WithTop.recTopCoe with
    | top => simp [RationalBottleneck.embedValue]
    | coe y =>
      change ENNReal.ofReal (x : ℝ) ≤ ENNReal.ofReal (y : ℝ)
      exact ENNReal.ofReal_le_ofReal (by exact_mod_cast hxy)

/-- The exact evaluator, embedded into extended reals, is the slice matching distance of the
actual modules specified by the two validated matrices. -/
theorem run_correct (X : ValidatedInput) :
    RationalBottleneck.embedValue (run X).value =
      sliceMatchingDistance X.left.presentedModule X.right.presentedModule
        X.left.presentedModule_finitelyPresented X.right.presentedModule_finitelyPresented := by
  let M := X.left.toMatrixPresentation
  let N := X.right.toMatrixPresentation
  change RationalBottleneck.embedValue (run X).value =
      sliceMatchingDistance M.toPresentation.presented N.toPresentation.presented
        M.finitelyPresented N.finitelyPresented
  by_cases hEss : Module.finrank (ZMod 2) M.coefficientCokernel =
      Module.finrank (ZMod 2) N.coefficientCokernel
  · rw [sliceMatchingDistance_eq_compactSliceCandidateSup M N hEss]
    apply le_antisymm
    · obtain ⟨z, hz, hspec⟩ := run_winner_spec X
      have hcast :
          ((z.1 : ℝ), (z.2 : ℝ)) ∈ compactSliceCandidatePoints M N :=
        (candidatePoints_cast_iff X _).2 ⟨z, hz, rfl⟩
      have hvalue : (run X).value = candidateValue ⟨X.left.raw, X.right.raw⟩ z := by
        have hpoint : (run X).chartPoint = z := by
          change (run X).winner.chartPoint = z
          rw [hspec]
          rfl
        rw [run_winner_value X, hpoint]
      calc
        RationalBottleneck.embedValue (run X).value =
            compactSliceCandidateValue M N ((z.1 : ℝ), (z.2 : ℝ)) := by
              rw [hvalue]
              exact candidateValue_correct X z hz
        _ ≤ (compactSliceCandidatePoints M N).sup'
            (compactSliceCandidatePoints_nonempty M N) (compactSliceCandidateValue M N) :=
              Finset.le_sup' (f := compactSliceCandidateValue M N) hcast
    · apply Finset.sup'_le (compactSliceCandidatePoints_nonempty M N)
      intro c hc
      obtain ⟨z, hz, hzc⟩ := (candidatePoints_cast_iff X c).mp hc
      calc
        compactSliceCandidateValue M N c =
            RationalBottleneck.embedValue
              (candidateValue ⟨X.left.raw, X.right.raw⟩ z) := by
                rw [← hzc]
                exact (candidateValue_correct X z hz).symm
        _ ≤ RationalBottleneck.embedValue (run X).value :=
              embedValue_mono (run_maximal X z hz)
  · have htop : (run X).value = ⊤ :=
      (run_value_top_iff X).2 hEss
    rw [sliceMatchingDistance_eq_top_of_coefficientCokernel_finrank_ne M N hEss]
    simp [htop, RationalBottleneck.embedValue]

/-- The embedded executable result is invariant under independent row and column permutations
of both validated presentations. -/
theorem run_embedded_permuteRowsColumns
    (X Y : ValidatedPresentation)
    (ρX : Equiv.Perm (Fin X.raw.relationCount))
    (γX : Equiv.Perm (Fin X.raw.generatorCount))
    (ρY : Equiv.Perm (Fin Y.raw.relationCount))
    (γY : Equiv.Perm (Fin Y.raw.generatorCount)) :
    RationalBottleneck.embedValue (run ⟨X, Y⟩).value =
      RationalBottleneck.embedValue
        (run ⟨X.permuteRowsColumns ρX γX, Y.permuteRowsColumns ρY γY⟩).value := by
  rw [run_correct, run_correct]
  exact RationalPresentationInput.sliceMatchingDistance_permuteRowsColumns
    X Y ρX γX ρY γY

end TDA.Persistence.RationalSliceMatching
