import TDA.Sheaf.OrthantBandSourceShift
import TDA.Sheaf.OrthantPullbackFullyFaithful

/-! # Recovery of image maps and the radius-zero source transition -/

noncomputable section

open CategoryTheory TopCat DerivedCategory
open scoped NNReal

namespace TDA.Sheaf.EuclideanOrthantImage

open OrthantSheaf NormedBand

attribute [local instance] HasDerivedCategory.standard
variable (k : Type) [Field k]

/-- A Euclidean map between two inverse images in dimension three recovers its orthant map. -/
example {F G : TopologicalSheaf (ModuleCat.{0} k) (orthantSpace 3)}
    (f : (inverseImage 3 k).obj F ⟶ (inverseImage 3 k).obj G) :
    (inverseImage 3 k).map ((fullyFaithfulInverseImage 3 k).preimage f) = f :=
  (fullyFaithfulInverseImage 3 k).map_preimage f

/-- At positive radius, the plane band is the inverse image of the orthant source shift. -/
example (F : TopologicalSheaf (ModuleCat.{0} k) (orthantSpace 2)) :
    ((inverseImage 2 k ⋙ T k (Fin 2 → ℝ) 1).obj F) ≅
      ((sourceShift (ModuleCat.{0} k) 1 ⋙ inverseImage 2 k).obj F) :=
  (bandSourceShiftIso 2 k 1).app F

/-- At radius one in the plane, the source transition corresponds to the band augmentation. -/
example (F : TopologicalSheaf (ModuleCat.{0} k) (orthantSpace 2)) :
    (bandSourceShiftIso 2 k 1).hom.app F ≫ (inverseImage 2 k).map (sourceTransition 1 F) =
      (aug k (Fin 2 → ℝ) (1 : ℝ≥0).coe_nonneg).app ((inverseImage 2 k).obj F) :=
  bandSourceShiftIso_aug 2 k 1 F

/-- In the plane at radius zero, the source transition corresponds to the diagonal unit. -/
example (F : TopologicalSheaf (ModuleCat.{0} k) (orthantSpace 2)) :
    (bandSourceShiftIso 2 k 0).hom.app F ≫ (inverseImage 2 k).map (sourceTransition 0 F) =
      (T0Iso k (Fin 2 → ℝ)).hom.app ((inverseImage 2 k).obj F) :=
  bandSourceShiftIso_zero 2 k F

end TDA.Sheaf.EuclideanOrthantImage
