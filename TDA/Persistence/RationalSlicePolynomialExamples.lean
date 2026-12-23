import TDA.Persistence.RationalSlicePolynomialCorrectness
import TDA.Persistence.RationalSlicePolynomialBoundaryFormsFixture
import TDA.Persistence.RationalSlicePolynomialSharedFixture
import TDA.Persistence.RationalSlicePolynomialSwappedFixture
import TDA.Persistence.RationalSlicePolynomialTwoGeneratorCandidateFixture
import TDA.Persistence.RationalSlicePolynomialEssentialMismatchFixture
import TDA.Persistence.RationalSlicePolynomialTiedCostsCandidateFixture
import TDA.Persistence.RationalSliceStoredExamples

set_option autoImplicit false

namespace TDA.Persistence.RationalSliceMatching

open RationalPresentationInput

private theorem report_value {x : Result} {v : WithTop ℚ} {k : ChartPointKind}
    {z : Stored.Point} {b : Bool}
    (h : (Except.ok x : Except ValidationError Result).map Result.report =
      .ok (v, k, z, b)) : x.value = v :=
  congrArg Prod.fst (Except.ok.inj h)

private theorem run_value_of_stored_report {I : RawInput} {X : ValidatedInput}
    {v : WithTop ℚ} {k : ChartPointKind} {z : Stored.Point} {b : Bool}
    (heval : (Stored.compute (encode I)).map Stored.Entry.report =
      some (v, observeKind k, z, b))
    (hvalid : validateInput I = .ok X) : (run X).value = v := by
  have hreport := computeStored_report_of_eval heval
  rw [computeStored, hvalid] at hreport
  have hstored : (runStored X).value = v := report_value hreport
  rw [← runStored_value_eq]
  exact hstored

theorem polynomialBoundary_candidateValue :
    candidateValue boundaryAgainstEmpty (0, 0) = ↑(1 : ℚ) := by
  have hscore := congrArg Prod.fst PolynomialBoundaryFixture.boundary_stages.2
  change (polynomialCandidateScoreCounted (encode boundaryAgainstEmpty) (0, 0)).1 =
    ↑(1 : ℚ) at hscore
  rw [← polynomialCandidateScore_value_eq_candidateValue boundaryAgainstEmpty (0, 0)]
  exact hscore

theorem polynomialShared_candidateValue :
    candidateValue sharedAgainstEmpty (1 / 2, 0) = ↑(1 / 2 : ℚ) := by
  have hscore := congrArg Prod.fst PolynomialSharedFixture.shared_candidate_score
  change (polynomialCandidateScoreCounted (encode sharedAgainstEmpty) (1 / 2, 0)).1 =
    ↑(1 / 2 : ℚ) at hscore
  rw [← polynomialCandidateScore_value_eq_candidateValue sharedAgainstEmpty (1 / 2, 0)]
  exact hscore

theorem polynomialSwapped_candidateValue :
    candidateValue swappedBoundaryAgainstEmpty (1, 0) = ↑(1 : ℚ) := by
  have hscore := congrArg Prod.fst PolynomialSwappedFixture.swapped_stages.2
  change (polynomialCandidateScoreCounted (encode swappedBoundaryAgainstEmpty) (1, 0)).1 =
    ↑(1 : ℚ) at hscore
  rw [← polynomialCandidateScore_value_eq_candidateValue swappedBoundaryAgainstEmpty (1, 0)]
  exact hscore

private def polynomialTwoGeneratorLeft : RawPresentation :=
  { generatorCount := 2
    relationCount := 1
    generatorGrade _ _ := 0
    relationGrade _ _ := 1
    coefficients _ j := if j = 0 then 1 else 0 }

def polynomialTwoGeneratorInput : RawInput :=
  ⟨polynomialTwoGeneratorLeft, oneEssentialRawPresentation⟩

def polynomialTwoGeneratorValidated : ValidatedInput :=
  ⟨⟨polynomialTwoGeneratorLeft, by
      intro i j _ c
      have h : (0 : ℚ) ≤ 1 := by norm_num
      simpa [polynomialTwoGeneratorLeft] using h⟩,
    ⟨oneEssentialRawPresentation, by
      intro i j _ c
      exact Fin.elim0 i⟩⟩

theorem polynomialTwoGenerator_candidateValue :
    candidateValue polynomialTwoGeneratorInput (0, 0) = ↑(1 / 2 : ℚ) := by
  have hscore := congrArg Prod.fst PolynomialTwoGeneratorFixture.two_generator_candidate_score
  change (polynomialCandidateScoreCounted (encode polynomialTwoGeneratorInput) (0, 0)).1 =
    ↑(1 / 2 : ℚ) at hscore
  rw [← polynomialCandidateScore_value_eq_candidateValue polynomialTwoGeneratorInput (0, 0)]
  exact hscore

theorem polynomialEssentialMismatch_candidateValue :
    candidateValue unequalEssentialInput (1 / 2, 0) = ⊤ := by
  have hscore := congrArg Prod.fst PolynomialEssentialMismatchFixture.essential_mismatch_stages.2
  change (polynomialCandidateScoreCounted (encode unequalEssentialInput) (1 / 2, 0)).1 =
    ⊤ at hscore
  rw [← polynomialCandidateScore_value_eq_candidateValue unequalEssentialInput (1 / 2, 0)]
  exact hscore

def polynomialTiedInput : RawInput :=
  ⟨repeatedEssentialRawPresentation, repeatedEssentialRawPresentation⟩

theorem polynomialTied_candidateValue :
    candidateValue polynomialTiedInput (1 / 2, 0) = ↑(0 : ℚ) := by
  have hscore := congrArg Prod.fst PolynomialTiedCostsFixture.tied_costs_candidate_score
  change (polynomialCandidateScoreCounted (encode polynomialTiedInput) (1 / 2, 0)).1 =
    ↑(0 : ℚ) at hscore
  rw [← polynomialCandidateScore_value_eq_candidateValue polynomialTiedInput (1 / 2, 0)]
  exact hscore

theorem polynomialBoundary_run_value :
    (run boundaryAgainstEmptyValidated).value = ↑(1 : ℚ) := by
  exact run_value_of_stored_report
    (I := boundaryAgainstEmpty) (X := boundaryAgainstEmptyValidated)
    (v := ↑(1 : ℚ)) (k := .lowerSlopeLimit) (z := (0, 0)) (b := true)
    (by
      rw [show encode boundaryAgainstEmpty = Stored.boundary from rfl]
      exact Stored.boundary_eval)
    rfl

theorem polynomialShared_run_value :
    (run sharedAgainstEmptyValidated).value = ↑(1 / 2 : ℚ) := by
  exact run_value_of_stored_report
    (I := sharedAgainstEmpty) (X := sharedAgainstEmptyValidated)
    (v := ↑(1 / 2 : ℚ)) (k := .positiveLine) (z := (1 / 2, 0)) (b := true)
    (by
      rw [show encode sharedAgainstEmpty = Stored.shared from rfl]
      exact Stored.shared_eval)
    rfl

theorem polynomialSwapped_run_value :
    (run swappedBoundaryAgainstEmptyValidated).value = ↑(1 : ℚ) := by
  exact run_value_of_stored_report
    (I := swappedBoundaryAgainstEmpty) (X := swappedBoundaryAgainstEmptyValidated)
    (v := ↑(1 : ℚ)) (k := .upperSlopeLimit) (z := (1, 0)) (b := true)
    (by
      rw [show encode swappedBoundaryAgainstEmpty = Stored.swapped from rfl]
      exact Stored.swapped_eval)
    rfl

theorem polynomialTwoGenerator_run_value :
    (run polynomialTwoGeneratorValidated).value = ↑(1 / 2 : ℚ) := by
  exact run_value_of_stored_report
    (I := polynomialTwoGeneratorInput) (X := polynomialTwoGeneratorValidated)
    (v := ↑(1 / 2 : ℚ)) (k := .lowerSlopeLimit) (z := (0, 0)) (b := true)
    (by
      rw [show encode polynomialTwoGeneratorInput = Stored.twoGenerator from rfl]
      exact Stored.twoGenerator_eval)
    rfl

theorem polynomialBoundary_candidateValue_eq_run :
    candidateValue boundaryAgainstEmpty (0, 0) =
      (run boundaryAgainstEmptyValidated).value := by
  rw [polynomialBoundary_candidateValue, polynomialBoundary_run_value]

theorem polynomialShared_candidateValue_eq_run :
    candidateValue sharedAgainstEmpty (1 / 2, 0) =
      (run sharedAgainstEmptyValidated).value := by
  rw [polynomialShared_candidateValue, polynomialShared_run_value]

theorem polynomialSwapped_candidateValue_eq_run :
    candidateValue swappedBoundaryAgainstEmpty (1, 0) =
      (run swappedBoundaryAgainstEmptyValidated).value := by
  rw [polynomialSwapped_candidateValue, polynomialSwapped_run_value]

theorem polynomialTwoGenerator_candidateValue_eq_run :
    candidateValue polynomialTwoGeneratorInput (0, 0) =
      (run polynomialTwoGeneratorValidated).value := by
  rw [polynomialTwoGenerator_candidateValue, polynomialTwoGenerator_run_value]

/-- The polynomial evaluator returns `1 / 2` on the two-generator fixture, through
`polynomialRun_value_eq_run`. -/
theorem polynomialTwoGenerator_polynomialRun_value :
    (polynomialRun (encode polynomialTwoGeneratorInput)).value = ↑(1 / 2 : ℚ) := by
  rw [← polynomialTwoGenerator_run_value]
  exact polynomialRun_value_eq_run polynomialTwoGeneratorValidated

/-- The polynomial evaluator returns `1` on the boundary fixture, through
`polynomialRun_value_eq_run`. -/
theorem polynomialBoundary_polynomialRun_value :
    (polynomialRun (encode boundaryAgainstEmpty)).value = ↑(1 : ℚ) := by
  rw [← polynomialBoundary_run_value]
  exact polynomialRun_value_eq_run boundaryAgainstEmptyValidated

end TDA.Persistence.RationalSliceMatching
