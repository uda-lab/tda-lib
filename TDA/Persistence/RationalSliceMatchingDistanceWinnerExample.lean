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

example : (run noGradeValidated).chartKind = .positiveLine := by
  decide +kernel

end TDA.Persistence.RationalSliceMatching
