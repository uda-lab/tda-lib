import TDA.Topology.MultiNerveMapDecidableEq
import TDA.Topology.MultiNerveExamples

/-!
# Caller-instance multinerve-map examples

The duplicate Boolean family is sent to a one-member family by a constant selector. The
source cell has a proper singleton face, while the target image support is a singleton.
-/

namespace TDA.Topology.MultiNerveMapDecidableEqExamples

open Finset
open TDA.Topology.MultiNerveCell
open TDA.Topology.MultiNerveExamples (duplicateFamily duplicateCell)

noncomputable section

/-- A one-member full family on the one-point space. -/
def singletonTargetFamily : CoverFamily Unit Unit := fun _ => Set.univ

/-- The constant selector merges both Boolean labels into the target label. -/
def mergeDuplicateLabels : Refinement duplicateFamily singletonTargetFamily where
  selector _ := ()
  subset _ := Set.subset_univ _

/-- The duplicate-label cell supported on both source labels. -/
def duplicatePairCell : MultiNerveCell duplicateFamily :=
  duplicateCell {false, true} (by simp)

/-- The singleton support is a proper face of the duplicate pair support. -/
theorem sourceFace_is_proper :
    ({false} : Finset Bool) ⊂ ({false, true} : Finset Bool) := by
  decide

/-- The proper source face inclusion commutes with the caller-instance refinement maps. -/
theorem faceMap_commutes_with_sourceFace :
    faceMap singletonTargetFamily
        (Finset.image_subset_image (show
          ({false} : Finset Bool) ⊆ {false, true} by simp))
        (refinementFaceMapWithDecidableEq mergeDuplicateLabels {false, true}
          duplicatePairCell.component) =
      refinementFaceMapWithDecidableEq mergeDuplicateLabels {false}
        (faceMap duplicateFamily
          (show ({false} : Finset Bool) ⊆ {false, true} by simp)
          duplicatePairCell.component) := by
  exact refinementFaceMapWithDecidableEq_faceMap mergeDuplicateLabels
    (show ({false} : Finset Bool) ⊆ {false, true} by simp) duplicatePairCell.component

/-- The caller-instance face map agrees with the classical interface at a representative. -/
theorem faceMap_classical_representative
    (x : interMember duplicateFamily {false, true}) :
    refinementFaceMapClassicalTransport mergeDuplicateLabels
      {false, true}
      (refinementFaceMapWithDecidableEq mergeDuplicateLabels {false, true}
        (ZerothHomotopy.mk x)) =
      refinementFaceMap mergeDuplicateLabels {false, true} (ZerothHomotopy.mk x) :=
  refinementFaceMapWithDecidableEq_classical_mk mergeDuplicateLabels {false, true} x

/-- The two-label cell maps to the singleton support and its transported component. -/
theorem mergedCell_formula :
    multiNerveMapWithDecidableEq mergeDuplicateLabels duplicatePairCell =
      MultiNerveCell.mk
        (duplicatePairCell.support.image mergeDuplicateLabels.selector)
        (duplicatePairCell.support_nonempty.image mergeDuplicateLabels.selector)
        (refinementFaceMapWithDecidableEq mergeDuplicateLabels duplicatePairCell.support
          duplicatePairCell.component) := by
  rcases duplicatePairCell with ⟨⟨σ, hσ⟩, c⟩
  exact multiNerveMapWithDecidableEq_mk mergeDuplicateLabels σ hσ c

/-- The merged cell has the singleton target support. -/
theorem mergedCell_support_is_singleton :
    (multiNerveMapWithDecidableEq mergeDuplicateLabels duplicatePairCell).support = {()} := by
  rw [support_multiNerveMapWithDecidableEq]
  simp [duplicatePairCell, duplicateCell, mergeDuplicateLabels]

/-- The cell map keeps a nonempty support after the two labels merge. -/
theorem mergedCell_has_nonempty_support :
    (multiNerveMapWithDecidableEq mergeDuplicateLabels duplicatePairCell).support.Nonempty := by
  rw [mergedCell_support_is_singleton]
  simp

end

end TDA.Topology.MultiNerveMapDecidableEqExamples
