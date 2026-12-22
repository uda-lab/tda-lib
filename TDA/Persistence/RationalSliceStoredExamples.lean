import TDA.Persistence.RationalSliceStoredReport
import TDA.Persistence.RationalSliceStoredCorrectness
import TDA.Persistence.RationalSliceMatchingDistanceFixtures
import TDA.Persistence.RationalSliceStoredSharedExample
import TDA.Persistence.RationalSliceStoredBoundaryExample
import TDA.Persistence.RationalSliceStoredSwappedExample
import TDA.Persistence.RationalSliceStoredTwoGeneratorExample

set_option autoImplicit false

namespace TDA.Persistence.RationalSliceMatching

open RationalPresentationInput

example : (computeStored sharedAgainstEmpty).map Result.report =
    .ok (↑(1 / 2 : ℚ), .positiveLine, (1 / 2, 0), true) := by
  apply computeStored_report_of_eval
  rw [show encode sharedAgainstEmpty = Stored.shared from rfl]
  exact Stored.shared_eval

example : (computeStored boundaryAgainstEmpty).map Result.report =
    .ok (1, .lowerSlopeLimit, (0, 0), true) := by
  apply computeStored_report_of_eval
  rw [show encode boundaryAgainstEmpty = Stored.boundary from rfl]
  exact Stored.boundary_eval

example : (computeStored swappedBoundaryAgainstEmpty).map Result.report =
    .ok (1, .upperSlopeLimit, (1, 0), true) := by
  apply computeStored_report_of_eval
  rw [show encode swappedBoundaryAgainstEmpty = Stored.swapped from rfl]
  exact Stored.swapped_eval

private def twoGeneratorInput : RawInput :=
  ⟨{ generatorCount := 2
     relationCount := 1
     generatorGrade _ _ := 0
     relationGrade _ _ := 1
     coefficients _ j := if j = 0 then 1 else 0 }, oneEssentialRawPresentation⟩

private theorem twoGeneratorResult : (computeStored twoGeneratorInput).map Result.report =
    .ok (↑(1 / 2 : ℚ), .lowerSlopeLimit, (0, 0), true) := by
  apply computeStored_report_of_eval
  rw [show encode twoGeneratorInput = Stored.twoGenerator from rfl]
  exact Stored.twoGenerator_eval

private def twoGeneratorValidated : ValidatedInput :=
  ⟨⟨twoGeneratorInput.left, (supportCheck_eq_true_iff _).mp (by decide +kernel)⟩,
    ⟨twoGeneratorInput.right, (supportCheck_eq_true_iff _).mp (by decide +kernel)⟩⟩

private theorem report_value {x : Result} {v : WithTop ℚ} {k : ChartPointKind}
    {z : Stored.Point} {b : Bool}
    (h : (Except.ok x : Except ValidationError Result).map Result.report = .ok (v, k, z, b)) :
    x.value = v :=
  congrArg Prod.fst (show Result.report x = (v, k, z, b) from Except.ok.inj h)

private theorem twoGeneratorValue :
    (runStored twoGeneratorValidated).value = ↑(1 / 2 : ℚ) := by
  have h := twoGeneratorResult
  have hv : validateInput twoGeneratorInput = .ok twoGeneratorValidated := rfl
  rw [computeStored, hv] at h
  exact report_value (x := runStored twoGeneratorValidated) h

example : (run twoGeneratorValidated).value = ↑(1 / 2 : ℚ) :=
  (runStored_value_eq twoGeneratorValidated).symm.trans twoGeneratorValue

example :
    RationalBottleneck.embedValue (↑(1 / 2 : ℚ)) =
      sliceMatchingDistance twoGeneratorValidated.left.presentedModule
        twoGeneratorValidated.right.presentedModule
        twoGeneratorValidated.left.presentedModule_finitelyPresented
        twoGeneratorValidated.right.presentedModule_finitelyPresented := by
  rw [← twoGeneratorValue, runStored_correct]

end TDA.Persistence.RationalSliceMatching
