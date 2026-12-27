import TDA.Persistence.RationalSlicePolynomialBits
import TDA.Persistence.RationalSlicePolynomialCorrectness

set_option autoImplicit false

namespace TDA.Persistence.CountedResourcePathClientExamples

open TDA.Persistence.RationalPresentationInput
open TDA.Persistence.RationalSliceMatching

private def pathLeftRaw : RawPresentation where
  generatorCount := 1
  relationCount := 1
  generatorGrade := fun _ _ => 0
  relationGrade := fun _ _ => 1
  coefficients := fun _ _ => 1

private def pathRightRaw : RawPresentation where
  generatorCount := 1
  relationCount := 1
  generatorGrade := fun _ _ => 0
  relationGrade := fun _ _ => 2
  coefficients := fun _ _ => 1

private def pathRaw : RawInput := ⟨pathLeftRaw, pathRightRaw⟩

private theorem client_reached_candidate_exists :
    ∃ z : Stored.Point, polynomialCandidatePointOnPath (encode pathRaw) z := by
  obtain ⟨z, hz⟩ := List.exists_mem_of_ne_nil (candidatePoints pathRaw)
    (candidatePoints_nonempty pathRaw)
  exact ⟨z, (polynomialStream_member_iff_candidatePoints pathRaw z).mpr hz⟩

end TDA.Persistence.CountedResourcePathClientExamples
