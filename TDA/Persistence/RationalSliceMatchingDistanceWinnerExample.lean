import TDA.Persistence.RationalSliceMatchingDistanceFixtures
import TDA.Persistence.RationalSliceMatchingDistanceWitness

set_option autoImplicit false

namespace TDA.Persistence.RationalSliceMatching

open TDA.Persistence.RationalPresentationInput

private def noGradeValidated : ValidatedInput :=
  ⟨emptyValidatedPresentation, emptyValidatedPresentation⟩

example :
    ∃ z ∈ candidatePoints noGradeAgainstItself,
      (run noGradeValidated).chartPoint = z := by
  obtain ⟨z, hz, hspec⟩ := run_winner_spec noGradeValidated
  have hpoint : (run noGradeValidated).chartPoint = z := by
    change (run noGradeValidated).winner.chartPoint = z
    rw [hspec]
    rfl
  refine ⟨z, ?_, ?_⟩
  · simpa [noGradeValidated, noGradeAgainstItself, compareRaw,
      emptyValidatedPresentation, emptyRawPresentation] using hz
  · exact hpoint

example :
    ((run noGradeValidated).chartKind = .positiveLine ∧
      0 < (run noGradeValidated).chartPoint.1 ∧
      (run noGradeValidated).chartPoint.1 < 1) ∨
    ((run noGradeValidated).chartKind = .lowerSlopeLimit ∧
      (run noGradeValidated).chartPoint.1 = 0) ∨
    ((run noGradeValidated).chartKind = .upperSlopeLimit ∧
      (run noGradeValidated).chartPoint.1 = 1) :=
  run_chartPoint_classification noGradeValidated

end TDA.Persistence.RationalSliceMatching
