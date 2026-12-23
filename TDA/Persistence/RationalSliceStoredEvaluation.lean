import TDA.Persistence.IntegerBottleneckStored
import TDA.Persistence.RationalSliceMatchingDistance
import TDA.Persistence.Reduction.StoredPresentationBarcode

set_option autoImplicit false

namespace TDA.Persistence.RationalSliceMatching

open RationalPresentationInput RationalBottleneck Reduction.PresentationBarcode

/-- Store both height assignments before reducing the raw presentation at a chart point. -/
def chartDiagramStored (X : RawPresentation) (z : ℚ × ℚ) : RationalDiagram :=
  let hg := Vector.ofFn (generatorHeights X z)
  let hr := Vector.ofFn (relationHeights X z)
  let out := barcodeOutputStored X.coefficients (fun j => hg[j]) (fun i => hr[i])
  ⟨out.1, out.2⟩

/-- Stored chart reduction returns the same rational diagram as `chartDiagram`. -/
theorem chartDiagramStored_eq (X : RawPresentation) (z : ℚ × ℚ) :
    chartDiagramStored X z = chartDiagram X z := by
  simp [chartDiagramStored, chartDiagram, Fin.getElem_fin, barcodeOutputStored_eq]

private def evaluateDiagrams (z : ℚ × ℚ) (D E : RationalDiagram) : CandidateEvaluation :=
  let N := commonDenominator D E
  let result := IntegerBottleneck.runStored (integerPresentation N D) (integerPresentation N E)
  let cost := result.twiceDistance.map (fun (q : ℕ) => (q : ℚ) / (2 * (N : ℚ)))
  { chartPoint := z
    leftDiagram := D
    rightDiagram := E
    value := cost.map (fun q => q / max z.1 (1 - z.1))
    matching := result.matching
    chartKind := classifyChartPoint z.1
    matching_cost := by
      intro a ha
      unfold result at ha
      rw [IntegerBottleneck.runStored_eq] at ha
      exact RationalBottleneck.run_witness_cost D E a ha }

/-- Store both barcodes and compute the normalized value and witness from one search. -/
def evaluateCandidateStored (I : RawInput) (z : ℚ × ℚ) : CandidateEvaluation :=
  evaluateDiagrams z (chartDiagramStored I.left z) (chartDiagramStored I.right z)

/-- Stored candidate evaluation equals the reference evaluation on every raw input and point. -/
theorem evaluateCandidateStored_eq (I : RawInput) (z : ℚ × ℚ) :
    evaluateCandidateStored I z = evaluateCandidate I z := by
  rw [evaluateCandidateStored, chartDiagramStored_eq, chartDiagramStored_eq]
  simp only [evaluateDiagrams, IntegerBottleneck.runStored_eq]
  rfl

/-- Exact normalized rational cost of the stored evaluation at a chart point. -/
def candidateValueStored (I : RawInput) (z : ℚ × ℚ) : WithTop ℚ :=
  (evaluateCandidateStored I z).value

/-- Stored and reference evaluators return the same exact value on every raw input and point. -/
theorem candidateValueStored_eq (I : RawInput) (z : ℚ × ℚ) :
    candidateValueStored I z = candidateValue I z := by
  rw [candidateValueStored, evaluateCandidateStored_eq]
  rfl

end TDA.Persistence.RationalSliceMatching
