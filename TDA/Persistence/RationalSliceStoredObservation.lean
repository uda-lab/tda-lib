import TDA.Persistence.RationalSliceStoredScaling
import TDA.Persistence.RationalSliceStoredEvaluation

set_option autoImplicit false

namespace TDA.Persistence.RationalSliceMatching

open RationalPresentationInput RationalBottleneck

/-- Forget the semantic interface and retain all raw grade and coefficient data. -/
def encodePresentation (X : RawPresentation) : Stored.Presentation :=
  ⟨X.generatorCount, X.relationCount, X.generatorGrade, X.relationGrade, X.coefficients⟩

/-- Encode both raw presentations as stored presentation data. -/
def encode (I : RawInput) : Stored.Input :=
  (encodePresentation I.left, encodePresentation I.right)

/-- Convert each rational evaluator chart classification to the stored classification. -/
def observeKind : ChartPointKind → Stored.Kind
  | .positiveLine => .positiveLine
  | .lowerSlopeLimit => .lowerSlopeLimit
  | .upperSlopeLimit => .upperSlopeLimit
  | .outsideChart => .outsideChart

private theorem observe_classify (p : ℚ) :
    observeKind (classifyChartPoint p) = Stored.classify p := by
  dsimp only [classifyChartPoint, Stored.classify]
  split_ifs <;> rfl

/-- Retain the chart data, exact value and matched finite and essential occurrence indices. -/
def observe (e : CandidateEvaluation) : Stored.Entry :=
  ⟨e.value, observeKind e.chartKind, e.chartPoint,
    e.matching.map fun a => (a.finitePairs, a.essentialPairs)⟩

private theorem observe_score (I : RawInput) (z : ℚ × ℚ) :
    observe (evaluateCandidateStored I z) =
      Stored.score z
        (Stored.bars (chartDiagramStored I.left z))
        (Stored.bars (chartDiagramStored I.right z)) := by
  rw [Stored.score_eq]
  have h : (evaluateCandidateStored I z).chartKind = classifyChartPoint z.1 := rfl
  unfold observe
  rw [h, observe_classify]
  rfl

/-- Observation of the stored evaluation equals `Stored.evaluate` on encoded raw input. -/
theorem observe_evaluateCandidateStored (I : RawInput) (z : ℚ × ℚ) :
    observe (evaluateCandidateStored I z) = Stored.evaluate (encode I) z := by
  rw [observe_score, Stored.evaluate, Stored.withDiagram_eq, Stored.withDiagram_eq]
  rfl

end TDA.Persistence.RationalSliceMatching
