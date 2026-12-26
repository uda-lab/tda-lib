import TDA.Sheaf.EuclideanOrthantImage
import TDA.Sheaf.OrthantLocalizationExamples
import TDA.Sheaf.NormedBandWitness

/-! # The plane line module and its zero Euclidean image -/

noncomputable section

open CategoryTheory Limits TopCat DerivedCategory
open TDA.Persistence TDA.Sheaf.OrthantSheaf
open TDA.Sheaf.OrthantLocalizationExamples TDA.Sheaf.NormedBand
open TDA.Sheaf.EuclideanOrthantImage
open scoped ZeroObject NNReal

namespace TDA.Sheaf.EuclideanOrthantImageExamples

attribute [local instance] HasDerivedCategory.standard

variable (k : Type) [Field k]

/-- The nonzero line module has no radius-zero coordinate witness against zero. -/
theorem no_zero_coordinateWitness_lineModule :
    ¬ Nonempty (CoordinateInterleaving 0 (lineModule (k := k)) 0) := by
  rintro ⟨w⟩
  exact not_isZero_lineModule ((isZero_zero _).of_iso w.toIso)

private theorem isZero_image_lineModule :
    IsZero ((ofModule 2 k).obj (lineModule (k := k))) :=
  (inverseImage 2 k).map_isZero isZero_orthantQ_lineModule

/-- Both Euclidean images in the line-module comparison have empty closed support. -/
theorem closedSupports_lineModule_zero :
    closedSupport 2 k ((ofModule 2 k).obj (lineModule (k := k))) = ∅ ∧
      closedSupport 2 k ((ofModule 2 k).obj 0) = ∅ :=
  ⟨closedSupport_eq_empty_of_isZero 2 k (isZero_image_lineModule k),
    closedSupport_eq_empty_of_isZero 2 k ((ofModule 2 k).map_isZero (isZero_zero _))⟩

/-- The line-module and zero images both have proper positive-orthant support. -/
example : hasProperImagePresentation 2 k ((ofModule 2 k).obj (lineModule (k := k))) ∧
    hasProperImagePresentation 2 k ((ofModule 2 k).obj 0) := by
  constructor
  · apply (hasProperImagePresentation_iff 2 k _).mpr
    exact ⟨(ofModule 2 k).obj_mem_essImage _, fun _ => by
      rw [(closedSupports_lineModule_zero k).1, Set.empty_inter]; exact isCompact_empty⟩
  · apply (hasProperImagePresentation_iff 2 k _).mpr
    exact ⟨(ofModule 2 k).obj_mem_essImage _, fun _ => by
      rw [(closedSupports_lineModule_zero k).2, Set.empty_inter]; exact isCompact_empty⟩

private theorem exists_zeroWitness (r : ℝ≥0)
    {F G : Plus (TopologicalSheaf (ModuleCat.{0} k) (space (Fin 2 → ℝ)))}
    (hF : IsZero F) (hG : IsZero G) :
    ∃ w : Witness k (Fin 2 → ℝ) r.coe_nonneg F G, w.hom = 0 ∧ w.inv = 0 :=
  ⟨⟨0, 0, hF.eq_of_tgt _ _, hG.eq_of_tgt _ _⟩, rfl, rfl⟩

/-- The zero arrows give a band witness at every radius between the Euclidean images
of the plane line module and zero. -/
noncomputable def imageWitness_lineModule_zero (r : ℝ≥0) :
    Witness k (Fin 2 → ℝ) r.coe_nonneg
      ((ofModule 2 k).obj (lineModule (k := k))) ((ofModule 2 k).obj 0) :=
  (exists_zeroWitness k r (isZero_image_lineModule k)
    ((ofModule 2 k).map_isZero (isZero_zero _))).choose

/-- At zero the image admits a band witness and both closed supports are empty,
while the original coordinate modules admit no witness. -/
example :
    Nonempty (Witness k (Fin 2 → ℝ) (le_refl (0 : ℝ))
        ((ofModule 2 k).obj (lineModule (k := k))) ((ofModule 2 k).obj 0)) ∧
      closedSupport 2 k ((ofModule 2 k).obj (lineModule (k := k))) = ∅ ∧
      closedSupport 2 k ((ofModule 2 k).obj 0) = ∅ ∧
      ¬ Nonempty (CoordinateInterleaving 0 (lineModule (k := k)) 0) :=
  ⟨⟨imageWitness_lineModule_zero k 0⟩, (closedSupports_lineModule_zero k).1,
    (closedSupports_lineModule_zero k).2, no_zero_coordinateWitness_lineModule k⟩

end TDA.Sheaf.EuclideanOrthantImageExamples
