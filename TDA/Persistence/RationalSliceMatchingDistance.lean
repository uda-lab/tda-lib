import TDA.Persistence.RationalSliceCandidateBarcode
import Mathlib.Data.Rat.Cast.Order

set_option autoImplicit false

namespace TDA.Persistence.RationalSliceMatching

open TDA.Persistence.RationalPresentationInput
open TDA.Persistence.RationalBottleneck

/-- Classification of a rational chart point as an interior positive line, an axis limit,
or an unused point outside the compact chart. -/
inductive ChartPointKind where
  | positiveLine
  | lowerSlopeLimit
  | upperSlopeLimit
  | outsideChart
  deriving DecidableEq, Repr

/-- Classify a rational slope coordinate in the compact chart. -/
def classifyChartPoint (p : ℚ) : ChartPointKind :=
  if p < 0 ∨ 1 < p then
    .outsideChart
  else if p = 0 then
    .lowerSlopeLimit
  else if p = 1 then
    .upperSlopeLimit
  else
    .positiveLine

/-- The data computed at one rational compact-chart candidate, including the exact occurrence
matching returned by the rational bottleneck search. -/
structure CandidateEvaluation where
  chartPoint : ℚ × ℚ
  leftDiagram : RationalDiagram
  rightDiagram : RationalDiagram
  value : WithTop ℚ
  matching : Option (RationalBottleneck.Candidate leftDiagram rightDiagram)
  chartKind : ChartPointKind
  matching_cost : ∀ a : RationalBottleneck.Candidate leftDiagram rightDiagram,
    matching = some a →
      a.toMatching.cost
        (fun i => rationalFiniteAt (commonDenominator leftDiagram rightDiagram) leftDiagram i)
        (fun j => rationalFiniteAt (commonDenominator leftDiagram rightDiagram) rightDiagram j)
        (rationalEssentialAt (commonDenominator leftDiagram rightDiagram) leftDiagram)
        (rationalEssentialAt (commonDenominator leftDiagram rightDiagram) rightDiagram) =
          RationalBottleneck.embedValue
            (RationalBottleneck.exactBottleneck leftDiagram rightDiagram)

/-- Build a candidate witness using a value already computed by the maximum search. -/
private def evaluateCandidateWithValue (I : RawInput) (z : ℚ × ℚ)
    (value : WithTop ℚ) : CandidateEvaluation :=
  let D := chartDiagram I.left z
  let E := chartDiagram I.right z
  { chartPoint := z
    leftDiagram := D
    rightDiagram := E
    value := value
    matching := (RationalBottleneck.run D E).matching
    chartKind := classifyChartPoint z.1
    matching_cost := by
      intro a h
      change (RationalBottleneck.run D E).matching = some a at h
      exact RationalBottleneck.run_witness_cost D E a h }

/-- For any raw input `I` and rational point `z`, return both executable barcodes, the exact
normalized bottleneck and an optional occurrence matching. The compact-slice correctness bridge
applies when `I` validates and `z ∈ candidatePoints I`. -/
def evaluateCandidate (I : RawInput) (z : ℚ × ℚ) : CandidateEvaluation :=
  evaluateCandidateWithValue I z (candidateValue I z)

/-- The maximum candidate evaluation and its winning chart/matching witness. -/
structure Result where
  winner : CandidateEvaluation

/-- Exact rational matching-distance value. -/
def Result.value (R : Result) : WithTop ℚ :=
  R.winner.value

/-- Winning rational compact-chart point. -/
def Result.chartPoint (R : Result) : ℚ × ℚ :=
  R.winner.chartPoint

/-- Optional occurrence matching returned for the winning candidate. -/
def Result.matching (R : Result) : Option
    (RationalBottleneck.Candidate R.winner.leftDiagram R.winner.rightDiagram) :=
  R.winner.matching

/-- The winning point is classified as a positive line or an axis limit. -/
def Result.chartKind (R : Result) : ChartPointKind :=
  R.winner.chartKind

private structure CandidateScore where
  chartPoint : ℚ × ℚ
  value : WithTop ℚ

private def scoreCandidate (I : RawInput) (z : ℚ × ℚ) : CandidateScore :=
  ⟨z, candidateValue I z⟩

private def selectMaximumScore (I : RawInput) (best : CandidateScore) :
    List (ℚ × ℚ) → CandidateScore
  | [] => best
  | next :: rest =>
      let nextScore := scoreCandidate I next
      if nextScore.value ≤ best.value then
        selectMaximumScore I best rest
      else
        selectMaximumScore I nextScore rest

private theorem selectMaximumScore_mem (I : RawInput) (best : CandidateScore)
    (xs : List (ℚ × ℚ)) :
    selectMaximumScore I best xs ∈ best :: xs.map (scoreCandidate I) := by
  induction xs generalizing best with
  | nil =>
      simp [selectMaximumScore]
  | cons next rest ih =>
      let nextScore := scoreCandidate I next
      by_cases h : nextScore.value ≤ best.value
      · have hselect : selectMaximumScore I best (next :: rest) =
            selectMaximumScore I best rest := by
          simp [selectMaximumScore, nextScore, h]
        rw [hselect]
        rcases List.mem_cons.mp (ih best) with heq | hmem
        · rw [heq]
          simp
        · exact List.mem_cons_of_mem best
            (List.mem_cons_of_mem (scoreCandidate I next) hmem)
      · have hselect : selectMaximumScore I best (next :: rest) =
            selectMaximumScore I nextScore rest := by
          simp [selectMaximumScore, nextScore, h]
        rw [hselect]
        rcases List.mem_cons.mp (ih nextScore) with heq | hmem
        · rw [heq]
          simp [nextScore]
        · exact List.mem_cons_of_mem best
            (List.mem_cons_of_mem (scoreCandidate I next) hmem)

private theorem selectMaximumScore_bounds (I : RawInput) (best : CandidateScore) :
    ∀ xs : List (ℚ × ℚ),
      best.value ≤ (selectMaximumScore I best xs).value ∧
      ∀ e ∈ xs, candidateValue I e ≤ (selectMaximumScore I best xs).value := by
  intro xs
  induction xs generalizing best with
  | nil =>
      simp [selectMaximumScore]
  | cons next rest ih =>
      let nextScore := scoreCandidate I next
      by_cases h : nextScore.value ≤ best.value
      · have hrest := ih best
        have hselect : selectMaximumScore I best (next :: rest) =
            selectMaximumScore I best rest := by
          simp [selectMaximumScore, nextScore, h]
        rw [hselect]
        constructor
        · exact hrest.1
        · intro e he
          rcases List.mem_cons.mp he with he | he
          · subst e
            simpa [nextScore, scoreCandidate] using h.trans hrest.1
          · exact hrest.2 e he
      · have hnext : best.value ≤ nextScore.value := le_of_not_ge h
        have hcurrent := ih nextScore
        have hselect : selectMaximumScore I best (next :: rest) =
            selectMaximumScore I nextScore rest := by
          simp [selectMaximumScore, nextScore, h]
        rw [hselect]
        constructor
        · exact hnext.trans hcurrent.1
        · intro e he
          rcases List.mem_cons.mp he with he | he
          · subst e
            exact hcurrent.1
          · exact hcurrent.2 e he

private def maximizeCandidate (I : RawInput) : CandidateScore :=
  match RationalSliceMatching.candidatePoints I with
  | [] => scoreCandidate I (0, 0)
  | z :: zs => selectMaximumScore I (scoreCandidate I z) zs

private theorem selectMaximumScore_value_eq (I : RawInput) (best : CandidateScore)
    (hbest : best.value = candidateValue I best.chartPoint) :
    ∀ xs : List (ℚ × ℚ),
      (selectMaximumScore I best xs).value =
        candidateValue I (selectMaximumScore I best xs).chartPoint := by
  intro xs
  induction xs generalizing best with
  | nil => simpa [selectMaximumScore] using hbest
  | cons next rest ih =>
      let nextScore := scoreCandidate I next
      have hnext : nextScore.value = candidateValue I next := rfl
      by_cases h : nextScore.value ≤ best.value
      · rw [show selectMaximumScore I best (next :: rest) =
          selectMaximumScore I best rest by simp [selectMaximumScore, nextScore, h]]
        exact ih best hbest
      · rw [show selectMaximumScore I best (next :: rest) =
          selectMaximumScore I nextScore rest by simp [selectMaximumScore, nextScore, h]]
        exact ih nextScore hnext

private theorem maximizeCandidate_value_eq (I : RawInput) :
    (maximizeCandidate I).value = candidateValue I (maximizeCandidate I).chartPoint := by
  cases hpoints : RationalSliceMatching.candidatePoints I with
  | nil => simp [maximizeCandidate, hpoints, scoreCandidate]
  | cons z zs =>
      simpa [maximizeCandidate, hpoints] using
        selectMaximumScore_value_eq I (scoreCandidate I z) rfl zs

private theorem maximizeCandidate_mem (I : RawInput)
    (hnonempty : RationalSliceMatching.candidatePoints I ≠ []) :
    (maximizeCandidate I).chartPoint ∈ RationalSliceMatching.candidatePoints I := by
  cases hpoints : RationalSliceMatching.candidatePoints I with
  | nil => exact (hnonempty hpoints).elim
  | cons z zs =>
      have hmem := selectMaximumScore_mem I (scoreCandidate I z) zs
      rcases List.mem_cons.mp hmem with heq | htail
      · have hpoint := congrArg CandidateScore.chartPoint heq
        have hchosen : (maximizeCandidate I).chartPoint = z := by
          simpa [maximizeCandidate, hpoints, scoreCandidate] using hpoint
        simpa [hchosen, hpoints] using (List.mem_cons_self z zs)
      · rcases List.mem_map.mp htail with ⟨w, hw, heq⟩
        have hpoint := congrArg CandidateScore.chartPoint heq.symm
        have hchosen : (maximizeCandidate I).chartPoint = w := by
          simpa [maximizeCandidate, hpoints, scoreCandidate] using hpoint
        simpa [hchosen, hpoints] using (List.mem_cons_of_mem z hw)

/-- Run the executable exact evaluator on two validated rational presentations. -/
def run (X : ValidatedInput) : Result :=
  let I : RawInput := ⟨X.left.raw, X.right.raw⟩
  let best := maximizeCandidate I
  ⟨evaluateCandidateWithValue I best.chartPoint best.value⟩

/-- Validate raw input before producing an exact matching-distance result. -/
def compute (I : RawInput) : Except ValidationError Result :=
  (validateInput I).map run

/-- Successful raw validation makes `compute` return the corresponding validated result. -/
theorem compute_validated (I : RawInput) (X : ValidatedInput)
    (h : validateInput I = .ok X) :
    (compute I).map Result.value = .ok (run X).value := by
  rw [compute, h]
  rfl

/-- The selected result is exactly the evaluation at one member of the exhaustive candidate
list, with its diagrams and occurrence witness computed at that same point. -/
theorem run_winner_spec (X : ValidatedInput) :
    ∃ z ∈ RationalSliceMatching.candidatePoints ⟨X.left.raw, X.right.raw⟩,
      (run X).winner =
        evaluateCandidate ⟨X.left.raw, X.right.raw⟩ z := by
  let I : RawInput := ⟨X.left.raw, X.right.raw⟩
  have hmem := maximizeCandidate_mem I (RationalSliceMatching.candidatePoints_nonempty I)
  refine ⟨(maximizeCandidate I).chartPoint, hmem, ?_⟩
  change evaluateCandidateWithValue I (maximizeCandidate I).chartPoint
      (maximizeCandidate I).value = evaluateCandidate I (maximizeCandidate I).chartPoint
  rw [maximizeCandidate_value_eq]
  rfl

/-- The selected chart point belongs to the rational candidate list. -/
theorem run_winner_mem (X : ValidatedInput) :
    (run X).chartPoint ∈
      RationalSliceMatching.candidatePoints ⟨X.left.raw, X.right.raw⟩ := by
  let I : RawInput := ⟨X.left.raw, X.right.raw⟩
  have hmem := maximizeCandidate_mem I (RationalSliceMatching.candidatePoints_nonempty I)
  change (evaluateCandidateWithValue I (maximizeCandidate I).chartPoint
    (maximizeCandidate I).value).chartPoint ∈ RationalSliceMatching.candidatePoints I
  simpa [evaluateCandidateWithValue] using hmem

/-- The selected point's exact rational value is the reported result. -/
theorem run_winner_value (X : ValidatedInput) :
    (run X).value = candidateValue ⟨X.left.raw, X.right.raw⟩ (run X).chartPoint := by
  obtain ⟨z, _, hspec⟩ := run_winner_spec X
  change (run X).winner.value =
    candidateValue ⟨X.left.raw, X.right.raw⟩ (run X).winner.chartPoint
  rw [hspec]
  rfl

/-- Every rational candidate value is at most the selected maximum. -/
theorem run_maximal (X : ValidatedInput) (z : ℚ × ℚ)
    (hz : z ∈ RationalSliceMatching.candidatePoints ⟨X.left.raw, X.right.raw⟩) :
    candidateValue ⟨X.left.raw, X.right.raw⟩ z ≤ (run X).value := by
  let I : RawInput := ⟨X.left.raw, X.right.raw⟩
  have hzI : z ∈ RationalSliceMatching.candidatePoints I := by
    simpa [I] using hz
  change candidateValue I z ≤ (maximizeCandidate I).value
  cases hpoints : RationalSliceMatching.candidatePoints I with
  | nil => exact (RationalSliceMatching.candidatePoints_nonempty I hpoints).elim
  | cons z₀ zs =>
      have hz' : z ∈ z₀ :: zs := by simpa [hpoints] using hzI
      have hbound := selectMaximumScore_bounds I (scoreCandidate I z₀) zs
      have hmax : candidateValue I z ≤
          (selectMaximumScore I (scoreCandidate I z₀) zs).value := by
        rcases List.mem_cons.mp hz' with heq | hmem
        · rw [heq]
          simpa [scoreCandidate] using hbound.1
        · exact hbound.2 z hmem
      simpa [maximizeCandidate, hpoints] using hmax

end TDA.Persistence.RationalSliceMatching
