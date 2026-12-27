import TDA.Persistence.RationalSlicePolynomialBits
import TDA.Persistence.RationalPresentationInput

set_option autoImplicit false

namespace TDA.Persistence.CountedResourceStorageClientExamples

open TDA.Persistence.RationalPresentationInput
open TDA.Persistence.RationalSliceMatching

private def storageLeftRaw : RawPresentation where
  generatorCount := 1
  relationCount := 1
  generatorGrade := fun _ _ => 0
  relationGrade := fun _ _ => 1
  coefficients := fun _ _ => 1

private def storageRightRaw : RawPresentation where
  generatorCount := 1
  relationCount := 1
  generatorGrade := fun _ _ => 0
  relationGrade := fun _ _ => 2
  coefficients := fun _ _ => 1

private def storageRaw : RawInput := ⟨storageLeftRaw, storageRightRaw⟩

private theorem client_storage_bound_at_reached_candidate :
    ∃ z : Stored.Point, polynomialCandidatePointOnPath (encode storageRaw) z ∧
      ∀ k : ℕ, k ∈ polynomialRunStoredLengths (encode storageRaw) z →
        k ≤ 4096 * (polynomialInputSize (encode storageRaw) + 1) ^ 4 := by
  obtain ⟨z, hz⟩ := List.exists_mem_of_ne_nil (candidatePoints storageRaw)
    (candidatePoints_nonempty storageRaw)
  refine ⟨z, (polynomialStream_member_iff_candidatePoints storageRaw z).mpr hz, ?_⟩
  intro k hk
  exact (polynomialRunStoredLength_le (encode storageRaw) z hk).trans
    (polynomialRunWorkingSetEntries_le (encode storageRaw) z)

end TDA.Persistence.CountedResourceStorageClientExamples
