import TDA.Mapper.MultiNerveRefinementDecidableEq
import TDA.Mapper.PullbackCoverExamples

/-!
# Caller-instance preimage-map examples

The empty component-label finset gives the whole domain as its intersection. This fixture
uses the constructive `DecidableEq Bool` instance for the original cover labels.
-/

namespace TDA.Mapper.MultiNerveRefinementDecidableEqExamples

open TDA.Topology
open TDA.Mapper.Examples (boolToUnit duplicateUnitCover)

noncomputable section

/-- The empty family of component labels. -/
def emptyComponentLabels : Finset (ComponentIndex boolToUnit duplicateUnitCover) := ∅

/-- A representative of the whole-space component-cover intersection. -/
def emptyComponentIntersectionPoint :
    interMember (componentCover boolToUnit duplicateUnitCover) emptyComponentLabels :=
  ⟨false, (mem_interMember_iff _).2 (by simp [emptyComponentLabels])⟩

/-- The preimage intersection indexed by no original labels is the whole domain. -/
theorem emptyImage_preimage_eq_univ :
    boolToUnit ⁻¹' ⋂ i ∈ emptyComponentLabels.image Sigma.fst, duplicateUnitCover i =
      Set.univ := by
  ext x
  constructor
  · intro _
    trivial
  · intro _
    rw [Set.mem_preimage, Set.mem_iInter₂]
    intro i hi
    obtain ⟨a, ha, _⟩ := Finset.mem_image.mp hi
    exact (Finset.notMem_empty a ha).elim

/-- The representative equation applies with the caller's Boolean equality instance. -/
theorem emptyImage_map_representative :
    interMemberPreimageMapWithDecidableEq boolToUnit duplicateUnitCover emptyComponentLabels
      (ZerothHomotopy.mk emptyComponentIntersectionPoint) =
    ZerothHomotopy.mk
      ⟨false, componentCover_interMember_subset_preimage boolToUnit duplicateUnitCover
        emptyComponentLabels emptyComponentIntersectionPoint.property⟩ :=
  interMemberPreimageMapWithDecidableEq_mk boolToUnit duplicateUnitCover
    emptyComponentLabels emptyComponentIntersectionPoint

/-- The caller-instance representative agrees with the existing classical interface after
the canonical identity-inclusion transport. -/
theorem emptyImage_classical_compatibility :
    interMemberPreimageMapClassicalTransport boolToUnit duplicateUnitCover
      emptyComponentLabels
      (interMemberPreimageMapWithDecidableEq boolToUnit duplicateUnitCover
        emptyComponentLabels (ZerothHomotopy.mk emptyComponentIntersectionPoint)) =
      interMemberPreimageMap boolToUnit duplicateUnitCover emptyComponentLabels
        (ZerothHomotopy.mk emptyComponentIntersectionPoint) :=
  interMemberPreimageMapWithDecidableEq_classical_mk boolToUnit duplicateUnitCover
    emptyComponentLabels emptyComponentIntersectionPoint

/-- Injectivity still holds for the empty component-label finset. -/
theorem emptyImage_map_injective :
    Function.Injective
      (interMemberPreimageMapWithDecidableEq boolToUnit duplicateUnitCover
        emptyComponentLabels) :=
  interMemberPreimageMapWithDecidableEq_injective boolToUnit duplicateUnitCover
    emptyComponentLabels

end

end TDA.Mapper.MultiNerveRefinementDecidableEqExamples
