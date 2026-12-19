import TDA.Persistence.RationalSliceStoredValidation
import TDA.Persistence.RationalSliceStoredCorrectness
import TDA.Persistence.RationalSliceMatchingDistanceFixtures
import TDA.Persistence.RationalSliceStoredSharedExample
import TDA.Persistence.RationalSliceStoredBoundaryExample
import TDA.Persistence.RationalSliceStoredSwappedExample
import TDA.Persistence.RationalSliceStoredTwoGeneratorExample

set_option autoImplicit false

namespace TDA.Persistence.RationalSliceMatching

open RationalPresentationInput

private def report (r : Result) : WithTop ℚ × ChartPointKind × Stored.Point × Bool :=
  (r.value, r.chartKind, r.chartPoint, r.matching.isSome)

private theorem kind_injective : Function.Injective observeKind := by
  intro a b
  cases a <;> cases b <;> simp [observeKind]

private theorem report_of_observe (x : Except ValidationError Result)
    {v : WithTop ℚ} {k : ChartPointKind} {z : Stored.Point} {b : Bool}
    (h : (x.toOption.map fun r => observe r.winner).map Stored.Entry.report =
      some (v, observeKind k, z, b)) :
    x.map report = .ok (v, k, z, b) := by
  cases x with
  | error e => exact (Option.noConfusion (show none = some (v, observeKind k, z, b) from h))
  | ok r =>
    change some (Stored.Entry.report (observe r.winner)) = _ at h
    simp only [Stored.Entry.report, observe, Option.isSome_map, Option.some.injEq,
      Prod.mk.injEq, kind_injective.eq_iff] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    rfl

private theorem result_of_compute {I : RawInput} {v : WithTop ℚ} {k : ChartPointKind}
    {z : Stored.Point} {b : Bool}
    (h : (Stored.compute (encode I)).map Stored.Entry.report =
      some (v, observeKind k, z, b)) :
    (computeStored I).map report = .ok (v, k, z, b) := by
  apply report_of_observe
  rw [observe_computeStored]
  exact h

example : (computeStored sharedAgainstEmpty).map report =
    .ok (↑(1 / 2 : ℚ), .positiveLine, (1 / 2, 0), true) := by
  apply result_of_compute
  rw [show encode sharedAgainstEmpty = Stored.shared from rfl]
  exact Stored.shared_eval

example : (computeStored boundaryAgainstEmpty).map report =
    .ok (1, .lowerSlopeLimit, (0, 0), true) := by
  apply result_of_compute
  rw [show encode boundaryAgainstEmpty = Stored.boundary from rfl]
  exact Stored.boundary_eval

example : (computeStored swappedBoundaryAgainstEmpty).map report =
    .ok (1, .upperSlopeLimit, (1, 0), true) := by
  apply result_of_compute
  rw [show encode swappedBoundaryAgainstEmpty = Stored.swapped from rfl]
  exact Stored.swapped_eval

private def twoGeneratorInput : RawInput :=
  ⟨{ generatorCount := 2
     relationCount := 1
     generatorGrade _ _ := 0
     relationGrade _ _ := 1
     coefficients _ j := if j = 0 then 1 else 0 }, oneEssentialRawPresentation⟩

private theorem twoGeneratorResult : (computeStored twoGeneratorInput).map report =
    .ok (↑(1 / 2 : ℚ), .lowerSlopeLimit, (0, 0), true) := by
  apply result_of_compute
  rw [show encode twoGeneratorInput = Stored.twoGenerator from rfl]
  exact Stored.twoGenerator_eval

private def twoGeneratorValidated : ValidatedInput :=
  ⟨⟨twoGeneratorInput.left, (supportCheck_eq_true_iff _).mp (by decide +kernel)⟩,
    ⟨twoGeneratorInput.right, (supportCheck_eq_true_iff _).mp (by decide +kernel)⟩⟩

private theorem report_value {x : Result} {v : WithTop ℚ} {k : ChartPointKind}
    {z : Stored.Point} {b : Bool}
    (h : (Except.ok x : Except ValidationError Result).map report = .ok (v, k, z, b)) :
    x.value = v :=
  congrArg Prod.fst (show report x = (v, k, z, b) from Except.ok.inj h)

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
