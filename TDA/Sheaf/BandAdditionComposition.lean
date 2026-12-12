import TDA.Sheaf.BandAdditionChain
import TDA.Sheaf.CorrespondenceCompositionTransport

/-!
# Composition of ordinary correspondences in addition coordinates

The central pullback and the sum map of closed cylinders give the product of
ordinary derived correspondences. The base-change mate and the sum-radius
restriction specify its maps.
-/

set_option autoImplicit false

noncomputable section

open CategoryTheory Limits Topology

namespace TDA.Sheaf.BandConvolution.AdditionChain

variable (k : Type) [Field k] [HasDerivedCategory (realLine.Sheaf (ModuleCat.{0} k))]
  [∀ a : ℝ, HasDerivedCategory ((additionCylinder a).Sheaf (ModuleCat.{0} k))]
  [∀ a b : ℝ, HasDerivedCategory ((Space a b).Sheaf (ModuleCat.{0} k))]

set_option quotPrecheck false in
local notation "Dℝ" => DerivedCategory.Plus (realLine.Sheaf (ModuleCat.{0} k))

/-- The ordinary derived correspondence on the addition chain. -/
abbrev chainPlus (a b : ℝ) : Dℝ ⥤ Dℝ :=
  pullbackPlus k (first a b ≫ additionCylinderInput a) ⋙
    pushforwardPlus k (second a b ≫ additionCylinderOutput b)

/-- Restriction from the sum-radius cylinder via the sum of increments. -/
def totalRestr (a b : ℝ) : additionCylinderCorrespondence k (a + b) ⟶ chainPlus k a b :=
  corrRestr k (total a b) (additionCylinderInput (a + b)) (additionCylinderOutput (a + b)) ≫
    eqToHom (congrArg₂ (fun l r => pullbackPlus k l ⋙ pushforwardPlus k r)
      (total_input a b) (total_output a b))

/-- The canonical base-change map from the twofold correspondence to the chain. -/
abbrev toChain (a b : ℝ) :
    additionCylinderCorrespondence k a ⋙ additionCylinderCorrespondence k b ⟶ chainPlus k a b :=
  corrCompToChain k (additionCylinderInput a) (additionCylinderOutput a)
    (additionCylinderInput b) (additionCylinderOutput b) (first a b) (second a b) (first_output a b)

/-- In addition coordinates the chain map is restriction along the second projection
followed by direct image of the first transported counit. -/
theorem toChain_app (a b : ℝ) (M : Dℝ) :
    (toChain k a b).app M =
      (corrRestr k (second a b) (additionCylinderInput b) (additionCylinderOutput b)).app
        ((additionCylinderCorrespondence k a).obj M) ≫
        (pushforwardPlus k (second a b ≫ additionCylinderOutput b)).map
          (chainCounit k (additionCylinderInput a) (additionCylinderOutput a) (first a b)
            (second a b ≫ additionCylinderInput b) (first_output a b) M) :=
  corrCompToChain_app k (additionCylinderInput a) (additionCylinderOutput a)
    (additionCylinderInput b) (additionCylinderOutput b) (first a b) (second a b)
    (first_output a b) M

/-- Proper base change makes the comparison with the chain an isomorphism. -/
theorem isIso_toChain (a b : ℝ) : IsIso (toChain k a b) := by
  have : IsIso (baseChange k (first_output a b)) :=
    isIso_baseChange_of_isProperMap k (isProperMap_additionCylinderOutput a)
      (isPullback_first_second a b)
  exact isIso_corrCompToChain k (additionCylinderInput a) (additionCylinderOutput a)
    (additionCylinderInput b) (additionCylinderOutput b) (first a b) (second a b) (first_output a b)

variable [HasDerivedCategory (pt.Sheaf (ModuleCat.{0} k))]
  [∀ u v : ℝ, HasDerivedCategory ((TopCat.of (Set.Icc u v)).Sheaf (ModuleCat.{0} k))]

/-- The sum-radius restriction is invertible when the two increment bounds are nonnegative. -/
theorem isIso_totalRestr {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IsIso (totalRestr k a b) := by
  have : IsIso (derivedUnit k (total a b)) :=
    (intervalFibration a b).isIso_derivedUnit k (fibre_nonempty ha hb)
  have : IsIso
      (corrRestr k (total a b) (additionCylinderInput (a + b)) (additionCylinderOutput (a + b))) :=
    isIso_corrRestr_of_isIso_derivedUnit k _ _ _
  unfold totalRestr
  infer_instance

/-- The product of ordinary addition correspondences, by base change and the
inverse of the restriction from the sum radius. -/
def cylinderCompPlus {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    additionCylinderCorrespondence k a ⋙ additionCylinderCorrespondence k b ≅
      additionCylinderCorrespondence k (a + b) :=
  haveI := isIso_toChain k a b
  haveI := isIso_totalRestr k ha hb
  asIso (toChain k a b) ≪≫ (asIso (totalRestr k a b)).symm

/-- Composing the product with sum-radius restriction gives the base-change map. -/
theorem cylinderCompPlus_hom_totalRestr {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (cylinderCompPlus k ha hb).hom ≫ totalRestr k a b = toChain k a b := by
  simp [cylinderCompPlus]

end TDA.Sheaf.BandConvolution.AdditionChain
