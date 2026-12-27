import TDA.Persistence.RationalSliceStoredPoints
import TDA.Persistence.RationalSliceStoredEvaluation

set_option autoImplicit false

namespace TDA.Persistence.RationalSliceMatching

open RationalPresentationInput

private def selectStored (l : List CandidateEvaluation) (d : CandidateEvaluation) : Result :=
  ⟨(l.argmax CandidateEvaluation.value).getD d⟩

/-- Select the first maximum in the stored order, retaining the complete candidate witness. -/
def runStored (X : ValidatedInput) : Result :=
  let I : RawInput := ⟨X.left.raw, X.right.raw⟩
  let entries := (candidatePointsStored I).map (evaluateCandidateStored I)
  selectStored entries (evaluateCandidateStored I (0, 0))

/-- Validate both input presentations before evaluating the stored candidate list. -/
def computeStored (I : RawInput) : Except ValidationError Result :=
  (validateInput I).map runStored

/-- A successful public validation exposes the result returned by the stored computation. -/
theorem computeStored_of_validateInput_eq_ok {I : RawInput} {X : ValidatedInput}
    (h : validateInput I = .ok X) :
    computeStored I = .ok (runStored X) := by
  rw [computeStored, h]
  rfl

private theorem argmax_getD (l : List CandidateEvaluation) (hne : l ≠ [])
    (d : CandidateEvaluation) :
    l.argmax CandidateEvaluation.value = some (selectStored l d).winner := by
  unfold selectStored
  cases h : l.argmax CandidateEvaluation.value with
  | none => exact (hne (List.argmax_eq_none.mp h)).elim
  | some e => rfl

/-- For validated `X`, the stored evaluation list has the stored winner as its argmax. -/
theorem runStored_argmax (X : ValidatedInput) :
    let I : RawInput := ⟨X.left.raw, X.right.raw⟩
    let entries := (candidatePointsStored I).map (evaluateCandidateStored I)
    entries.argmax CandidateEvaluation.value = some (runStored X).winner := by
  intro I entries
  have hn : entries ≠ [] := by
    intro h
    have hp := List.map_eq_nil_iff.mp h
    have hperm := (candidatePointsStored_perm I).symm
    rw [hp] at hperm
    exact candidatePoints_nonempty I hperm.eq_nil
  rw [runStored]
  exact argmax_getD entries hn (evaluateCandidateStored I (0, 0))

/-- The entire stored winner is a reference evaluation at one of the original points. -/
theorem runStored_winner_spec (X : ValidatedInput) :
    ∃ z ∈ candidatePoints ⟨X.left.raw, X.right.raw⟩,
      (runStored X).winner = evaluateCandidate ⟨X.left.raw, X.right.raw⟩ z := by
  obtain ⟨z, hz, h⟩ := List.mem_map.mp (List.argmax_mem (runStored_argmax X))
  exact ⟨z, (candidatePointsStored_perm _).mem_iff.mp hz,
    h.symm.trans (evaluateCandidateStored_eq _ _)⟩

/-- The stored winner's diagrams are the chart diagrams at its selected point. -/
theorem runStored_winner_chartDiagrams_eq (X : ValidatedInput) :
    (runStored X).winner.leftDiagram =
        chartDiagram X.left.raw (runStored X).chartPoint ∧
      (runStored X).winner.rightDiagram =
        chartDiagram X.right.raw (runStored X).chartPoint := by
  obtain ⟨z, _, hwinner⟩ := runStored_winner_spec X
  constructor
  · change (runStored X).winner.leftDiagram =
      chartDiagram X.left.raw (runStored X).winner.chartPoint
    rw [hwinner]
    rfl
  · change (runStored X).winner.rightDiagram =
      chartDiagram X.right.raw (runStored X).winner.chartPoint
    rw [hwinner]
    rfl

/-- The validated stored winner's chart point belongs to the reference candidate list. -/
theorem runStored_winner_mem (X : ValidatedInput) :
    (runStored X).chartPoint ∈ candidatePoints ⟨X.left.raw, X.right.raw⟩ := by
  obtain ⟨z, hz, he⟩ := runStored_winner_spec X
  rw [Result.chartPoint, he]
  exact hz

/-- The validated stored winner's value is its reference value at the winning point. -/
theorem runStored_winner_value (X : ValidatedInput) :
    (runStored X).value =
      candidateValue ⟨X.left.raw, X.right.raw⟩ (runStored X).chartPoint := by
  obtain ⟨z, _, he⟩ := runStored_winner_spec X
  rw [Result.value, Result.chartPoint, he]
  rfl

/-- For validated `X`, every candidate point `z` has value at most the stored winner's value. -/
theorem runStored_maximal (X : ValidatedInput) (z : ℚ × ℚ)
    (hz : z ∈ candidatePoints ⟨X.left.raw, X.right.raw⟩) :
    candidateValue ⟨X.left.raw, X.right.raw⟩ z ≤ (runStored X).value := by
  let I : RawInput := ⟨X.left.raw, X.right.raw⟩
  have he := List.mem_map_of_mem (f := evaluateCandidateStored I)
    ((candidatePointsStored_perm I).mem_iff.mpr hz)
  rw [← candidateValueStored_eq, candidateValueStored, Result.value]
  exact List.le_of_mem_argmax (f := CandidateEvaluation.value) he (runStored_argmax X)

/-- Different tie choices in the two traversals always have the same maximum value. -/
theorem runStored_value_eq (X : ValidatedInput) : (runStored X).value = (run X).value := by
  apply le_antisymm
  · rw [runStored_winner_value]
    exact run_maximal X _ (runStored_winner_mem X)
  · rw [run_winner_value]
    exact runStored_maximal X _ (run_winner_mem X)

private theorem map_value_congr (v : Except ValidationError ValidatedInput)
    (a b : ValidatedInput → Result) (h : ∀ X, (a X).value = (b X).value) :
    (v.map a).map Result.value = (v.map b).map Result.value := by
  cases v with
  | error e => rfl
  | ok X => exact congrArg Except.ok (h X)

/-- Raw evaluation preserves both validation errors and exact successful values. -/
theorem computeStored_value_eq (I : RawInput) :
    (computeStored I).map Result.value = (compute I).map Result.value := by
  rw [computeStored, compute]
  exact map_value_congr _ _ _ runStored_value_eq

end TDA.Persistence.RationalSliceMatching
