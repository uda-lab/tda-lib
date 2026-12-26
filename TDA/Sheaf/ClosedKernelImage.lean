import TDA.Sheaf.ClosedExternalTensor
import TDA.Sheaf.DerivedProperSupport
import TDA.Sheaf.CorrespondenceRestrictionSquare

/-!
# Proper-support images of a closed scalar kernel

Let `f : X × Y ⟶ Z` be proper on `A × Y`, where `A` is closed in `X`. External tensor with
the scalar sheaf on `A` followed by `Rf_!` is the correspondence on `A × Y` with input the
second projection and output the restriction of `f`. The comparison commutes with restriction
to a smaller closed first factor.
-/

set_option autoImplicit false

noncomputable section

open CategoryTheory Limits Topology

namespace TDA.Sheaf.ClosedKernelImage

variable (k : Type) [Field k] {X Y Z : TopCat.{0}} (f : TopCat.of (X × Y) ⟶ Z)
  {A B : Set X}
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) Y)]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (TopCat.of (X × Y)))]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) Z)]

set_option quotPrecheck false in
local notation "D[" W "]" => DerivedCategory.Plus (TopologicalSheaf (ModuleCat.{0} k) W)

local notation "π₂(" A ")" => TopCat.prodSnd (X := TopCat.of A) (Y := Y)
local notation "ι(" A ")" => closedCylinderInclusion A Y

/-- External tensor with the constant scalar sheaf on a closed set followed by `Rf_!`. -/
def imagePlus (hA : IsClosed A) : D[Y] ⥤ D[Z] :=
  externalTensorLeftPlus k (Y := Y) (locallyClosedConstant k A hA.isLocallyClosed) ⋙
    pushforwardWithProperSupportPlus k f

/-- Restriction of the scalar kernel to a smaller closed first factor. -/
def restrict (hA : IsClosed A) (hB : IsClosed B) (h : A ⊆ B) :
    imagePlus k f hB ⟶ imagePlus k f hA :=
  Functor.whiskerRight (externalTensorLeftPlusMap k (Y := Y) (closedKernelRestrict k hA hB h))
    (pushforwardWithProperSupportPlus k f)

variable [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (closedCylinder A Y))]

private abbrev inclusion (hA : IsClosed A) :=
  Functor.whiskerLeft (externalTensorLeftPlus k (Y := Y) (locallyClosedConstant k A
    hA.isLocallyClosed)) (pushforwardWithProperSupportPlusToPushforward k f)

private theorem isIso_inclusion (hA : IsClosed A) (hf : IsProperMap (ι(A) ≫ f)) :
    IsIso (inclusion k f hA) := by
  apply (NatTrans.isIso_iff_isIso_app _).2
  intro F
  let R := pushforwardWithProperSupportPlusToPushforward k f
  let e := (closedKernelExternalTensorPlusIso (l := k) (Y := Y) hA).app F
  exact (NatTrans.isIso_app_iff_of_iso R e).2
    (isIso_pushforwardWithProperSupportPlusToPushforward_app_pushforwardPlus k ι(A) f
      (isClosedEmbedding_closedCylinderInclusion hA) hf ((pullbackPlus k π₂(A)).obj F))

private def ordinaryIso (hA : IsClosed A) :
    externalTensorLeftPlus k (Y := Y) (locallyClosedConstant k A hA.isLocallyClosed) ⋙
      pushforwardPlus k f ≅ pullbackPlus k π₂(A) ⋙ pushforwardPlus k (ι(A) ≫ f) :=
  Functor.isoWhiskerRight (closedKernelExternalTensorPlusIso (l := k) hA) _ ≪≫
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ (pushforwardPlusCompIso k ι(A) f).symm

/-- If the output map is proper on the closed cylinder, its proper-support image on the
closed scalar kernel is computed by the ordinary correspondence on that cylinder. -/
def isoCylinder (hA : IsClosed A) (hf : IsProperMap (ι(A) ≫ f)) :
    imagePlus k f hA ≅ pullbackPlus k π₂(A) ⋙ pushforwardPlus k (ι(A) ≫ f) :=
  @asIso _ _ _ _ (inclusion k f hA) (isIso_inclusion k f hA hf) ≪≫ ordinaryIso k f hA

private theorem ordinaryIso_hom_app (hA : IsClosed A) (F : D[Y]) :
    (ordinaryIso k f hA).hom.app F =
      (pushforwardPlus k f).map ((closedKernelExternalTensorPlusIso (l := k) hA).hom.app F) ≫
        (pushforwardPlusCompIso k ι(A) f).inv.app ((pullbackPlus k π₂(A)).obj F) := by
  let x := (pushforwardPlus k f).map ((closedKernelExternalTensorPlusIso (l := k) hA).hom.app F)
  let y := (pushforwardPlusCompIso k ι(A) f).inv.app ((pullbackPlus k π₂(A)).obj F)
  change x ≫ 𝟙 _ ≫ y = x ≫ y
  exact congrArg (x ≫ ·) (Category.id_comp y)

variable [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (closedCylinder B Y))]

/-- The cylinder comparison carries scalar restriction to restriction of correspondences. -/
theorem isoCylinder_restrict (hA : IsClosed A) (hB : IsClosed B) (h : A ⊆ B)
    (ha : IsProperMap (ι(A) ≫ f)) (hb : IsProperMap (ι(B) ≫ f)) :
    restrict k f hA hB h ≫ (isoCylinder k f hA ha).hom =
      (isoCylinder k f hB hb).hom ≫ corrRestr k (closedCylinderMap h Y) π₂(B) (ι(B) ≫ f) := by
  let η := externalTensorLeftPlusMap k (Y := Y) (closedKernelRestrict k hA hB h)
  let R := pushforwardPlus k f
  have hι : restrict k f hA hB h ≫ inclusion k f hA =
      inclusion k f hB ≫ Functor.whiskerRight η R :=
    NatTrans.ext (funext fun F =>
      (pushforwardWithProperSupportPlusToPushforward k f).naturality (η.app F))
  have ho : Functor.whiskerRight η R ≫ (ordinaryIso k f hA).hom =
      (ordinaryIso k f hB).hom ≫ corrRestr k (closedCylinderMap h Y) π₂(B) (ι(B) ≫ f) := by
    refine NatTrans.ext (funext fun F => ?_)
    let θa := (closedKernelExternalTensorPlusIso (l := k) (Y := Y) hA).hom.app F
    let θb := (closedKernelExternalTensorPlusIso (l := k) (Y := Y) hB).hom.app F
    let ρ := η.app F
    let j := closedCylinderMap h Y
    let g := (corrRestr k j π₂(B) ι(B)).app F
    let ca := (pushforwardPlusCompIso k ι(A) f).inv.app ((pullbackPlus k π₂(A)).obj F)
    let cb := (pushforwardPlusCompIso k ι(B) f).inv.app ((pullbackPlus k π₂(B)).obj F)
    let t := (corrRestr k j π₂(B) (ι(B) ≫ f)).app F
    have hθ : ρ ≫ θa = θb ≫ g := NatTrans.congr_app
      (closedKernelExternalTensorPlusIso_restrict (l := k) (Y := Y) hA hB h) F
    have hp : R.map g ≫ ca = cb ≫ t :=
      BandConvolution.corrRestr_postcompose_app k j π₂(B) ι(B) f F
    simp only [NatTrans.comp_app, Functor.whiskerRight_app, ordinaryIso_hom_app]
    change R.map ρ ≫ R.map θa ≫ ca = (R.map θb ≫ cb) ≫ t
    exact (R.map_comp_assoc ρ θa ca).symm.trans
      ((congrArg (fun m => R.map m ≫ ca) hθ).trans
        ((R.map_comp_assoc θb g ca).trans
          ((congrArg (R.map θb ≫ ·) hp).trans (Category.assoc _ _ _).symm)))
  let i := inclusion k f hB
  let a := (ordinaryIso k f hA).hom
  let b := (ordinaryIso k f hB).hom
  let r := corrRestr k (closedCylinderMap h Y) π₂(B) (ι(B) ≫ f)
  exact (Category.assoc _ _ a).symm.trans ((congrArg (· ≫ a) hι).trans
    ((Category.assoc i _ a).trans ((congrArg (i ≫ ·) ho).trans (Category.assoc i b r).symm)))

end TDA.Sheaf.ClosedKernelImage
