import TDA.Sheaf.BandAdditionComposition
import TDA.Sheaf.CorrespondenceCompositionTransport

/-!
# Shear compatibility for composition

The shear of the twofold closed correspondence intertwines both the sum-radius
restriction and the central base-change mate.
-/

set_option autoImplicit false

noncomputable section

open CategoryTheory

namespace TDA.Sheaf.BandConvolution.AdditionChain

variable (k : Type) [Field k] [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) realLine)]

set_option quotPrecheck false in
local notation "C[" p ", " q "]" => pullbackPlus k p ⋙ pushforwardPlus k q

set_option quotPrecheck false in
local notation "Dℝ" => DerivedCategory.Plus (TopologicalSheaf (ModuleCat.{0} k) realLine)

private theorem restrictionAlongTwo
    {A B Z : TopCat.{0}}
    [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) A)]
    [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) B)]
    [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) Z)]
    (j : B ⟶ A) (i : Z ⟶ B) (u v : A ⟶ realLine)
    (uB vB : B ⟶ realLine) (uZ vZ : Z ⟶ realLine)
    (hju : j ≫ u = uB) (hjv : j ≫ v = vB) (hiu : i ≫ uB = uZ) (hiv : i ≫ vB = vZ) :
    (corrRestr k j u v ≫ eqToHom (congrArg₂ (fun l r => C[l, r]) hju hjv)) ≫
      corrRestr k i uB vB ≫ eqToHom (congrArg₂ (fun l r => C[l, r]) hiu hiv) =
    corrRestr k (i ≫ j) u v ≫ eqToHom (congrArg₂ (fun l r => C[l, r])
      ((congrArg (i ≫ ·) hju).trans hiu) ((congrArg (i ≫ ·) hjv).trans hiv)) := by
  subst uB
  subst vB
  subst uZ
  subst vZ
  simp only [eqToHom_refl, Category.comp_id]
  exact corrRestr_comp k i j u v

private theorem restrictionPathCast
    {A Z : TopCat.{0}}
    [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) A)]
    [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) Z)]
    {j j' : Z ⟶ A} (h : j = j') (u v : A ⟶ realLine) (uZ vZ : Z ⟶ realLine)
    (hju : j ≫ u = uZ) (hjv : j ≫ v = vZ) (hju' : j' ≫ u = uZ) (hjv' : j' ≫ v = vZ) :
    corrRestr k j u v ≫ eqToHom (congrArg₂ (fun l r => C[l, r]) hju hjv) =
      corrRestr k j' u v ≫ eqToHom (congrArg₂ (fun l r => C[l, r]) hju' hjv') := by
  subst j'
  rfl

private theorem restrictionSquare
    {A B H Z : TopCat.{0}}
    [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) A)]
    [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) B)]
    [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) H)]
    [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) Z)]
    (j : B ⟶ A) (i : Z ⟶ B) (t : H ⟶ A) (d : Z ⟶ H)
    (h : d ≫ t = i ≫ j)
    (u v : A ⟶ realLine) (uB vB : B ⟶ realLine) (uH vH : H ⟶ realLine)
    (uZ vZ : Z ⟶ realLine)
    (hju : j ≫ u = uB) (hjv : j ≫ v = vB)
    (htu : t ≫ u = uH) (htv : t ≫ v = vH)
    (hiu : i ≫ uB = uZ) (hiv : i ≫ vB = vZ)
    (hdu : d ≫ uH = uZ) (hdv : d ≫ vH = vZ) :
    (corrRestr k j u v ≫ eqToHom (congrArg₂ (fun l r => C[l, r]) hju hjv)) ≫
      corrRestr k i uB vB ≫ eqToHom (congrArg₂ (fun l r => C[l, r]) hiu hiv) =
    (corrRestr k t u v ≫ eqToHom (congrArg₂ (fun l r => C[l, r]) htu htv)) ≫
      corrRestr k d uH vH ≫ eqToHom (congrArg₂ (fun l r => C[l, r]) hdu hdv) :=
  (restrictionAlongTwo k j i u v uB vB uZ vZ hju hjv hiu hiv).trans
    ((restrictionPathCast k h.symm u v uZ vZ ((congrArg (i ≫ ·) hju).trans hiu)
      ((congrArg (i ≫ ·) hjv).trans hiv) ((congrArg (d ≫ ·) htu).trans hdu)
      ((congrArg (d ≫ ·) htv).trans hdv)).trans
      (restrictionAlongTwo k t d u v uH vH uZ vZ htu htv hdu hdv).symm)

variable
  [∀ a : ℝ, HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (additionCylinder a))]
  [∀ a b : ℝ, HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (Space a b))]
  [∀ a : ℝ, HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (D a))]
  [∀ a b : ℝ, HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (Z a b))]

private theorem chainShearInput (a b : ℝ) :
    (TopCat.isoOfHomeo (shearChain a b)).hom ≫ first a b ≫ additionCylinderInput a =
      pr₁₂ a b ≫ p a := by
  rw [← Category.assoc, shearChain_first, Category.assoc, bandToAdditionCylinder_input]

private theorem chainShearOutput (a b : ℝ) :
    (TopCat.isoOfHomeo (shearChain a b)).hom ≫ second a b ≫ additionCylinderOutput b =
      pr₂₃ a b ≫ q b := by
  rw [← Category.assoc, shearChain_second, Category.assoc, bandToAdditionCylinder_output]

private abbrev chainShearRestriction (a b : ℝ) :=
  corrRestrAlong k (TopCat.isoOfHomeo (shearChain a b)).hom
    (first a b ≫ additionCylinderInput a) (second a b ≫ additionCylinderOutput b)
    (chainShearInput a b) (chainShearOutput a b)

/-- The shear of the chain induces the corresponding restriction isomorphism. -/
def shearChainPlus (a b : ℝ) :
    chainPlus k a b ≅ C[(pr₁₂ a b ≫ p a), (pr₂₃ a b ≫ q b)] :=
  asIso (chainShearRestriction k a b)

omit [∀ a : ℝ, HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (additionCylinder a))]
  [∀ a b : ℝ, HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (Space a b))] in
private theorem bandSumRestr_expanded (a b : ℝ) :
    TCompRestr k a b =
      corrRestr k (pr₁₃ a b) (p (a + b)) (q (a + b)) ≫
        eqToHom (congrArg₂ (fun l r => C[l, r]) (pr₁₃_p a b) (pr₁₃_q a b)) :=
  (TCompRestr_eq k a b).trans (Category.comp_id _).symm

omit [∀ a : ℝ, HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (D a))]
  [∀ a b : ℝ, HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (Z a b))] in
private theorem totalRestr_expanded (a b : ℝ) :
    totalRestr k a b =
      corrRestr k (total a b) (additionCylinderInput (a + b)) (additionCylinderOutput (a + b)) ≫
        eqToHom (congrArg₂ (fun l r => C[l, r]) (total_input a b) (total_output a b)) := by
  simp only [totalRestr, congrIsoOfEq₂_hom]

omit [∀ a : ℝ, HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (additionCylinder a))]
  [∀ a : ℝ, HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (D a))] in
private theorem shearChainPlus_hom (a b : ℝ) :
    (shearChainPlus k a b).hom =
      corrRestr k (TopCat.isoOfHomeo (shearChain a b)).hom
        (first a b ≫ additionCylinderInput a) (second a b ≫ additionCylinderOutput b) ≫
        eqToHom (congrArg₂ (fun l r => C[l, r]) (chainShearInput a b) (chainShearOutput a b)) := by
  rw [shearChainPlus, asIso_hom]
  exact congrArg (corrRestr k (TopCat.isoOfHomeo (shearChain a b)).hom
    (first a b ≫ additionCylinderInput a) (second a b ≫ additionCylinderOutput b) ≫ ·)
    (congrIsoOfEq₂_hom (fun l r => C[l, r]) (chainShearInput a b) (chainShearOutput a b))

/-- The shears intertwine restriction from the sum radius. -/
theorem shear_totalRestr (a b : ℝ) :
    (additionCylinderIsoBand k (a + b)).hom ≫ TCompRestr k a b =
      totalRestr k a b ≫ (shearChainPlus k a b).hom := by
  have h := restrictionSquare (A := additionCylinder (a + b)) (B := D (a + b))
    (H := Space a b) (Z := Z a b) k
    (bandToAdditionCylinder (a + b)).hom (pr₁₃ a b) (total a b)
    (TopCat.isoOfHomeo (shearChain a b)).hom (shearChain_total a b)
    (additionCylinderInput (a + b)) (additionCylinderOutput (a + b)) (p (a + b)) (q (a + b))
    (first a b ≫ additionCylinderInput a) (second a b ≫ additionCylinderOutput b)
    (pr₁₂ a b ≫ p a) (pr₂₃ a b ≫ q b)
    (bandToAdditionCylinder_input (a + b)) (bandToAdditionCylinder_output (a + b))
    (total_input a b) (total_output a b) (pr₁₃_p a b) (pr₁₃_q a b)
    (chainShearInput a b) (chainShearOutput a b)
  have left := congrArg₂ (· ≫ ·) (additionCylinderIsoBand_hom_eq_corrRestr k (a + b))
    (bandSumRestr_expanded k a b)
  have right := congrArg₂ (· ≫ ·) (totalRestr_expanded k a b) (shearChainPlus_hom k a b)
  exact NatTrans.ext (funext fun M =>
    (NatTrans.congr_app left M).trans
      ((NatTrans.congr_app h M).trans (NatTrans.congr_app right M).symm))

variable
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) pt)]
  [∀ l r : ℝ, HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (TopCat.of (Set.Icc l r)))]

set_option quotPrecheck false in
local notation "j(" a ")" => (bandToAdditionCylinder a).hom
set_option quotPrecheck false in
local notation "d(" a "," b ")" => (TopCat.isoOfHomeo (shearChain a b)).hom
local notation "u(" a ")" => additionCylinderInput a
local notation "v(" a ")" => additionCylinderOutput a

private theorem restrictedSquare (a b : ℝ) :
    pr₁₂ a b ≫ j(a) ≫ v(a) = pr₂₃ a b ≫ j(b) ≫ u(b) := calc
  _ = d(a,b) ≫ first a b ≫ v(a) :=
    (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ v(a)) (shearChain_first a b).symm).trans (Category.assoc _ _ _))
  _ = d(a,b) ≫ second a b ≫ u(b) := congrArg (d(a,b) ≫ ·) (first_output a b)
  _ = _ :=
    (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ u(b)) (shearChain_second a b)).trans (Category.assoc _ _ _))

private abbrev cylinderToBand (a : ℝ) :=
  corrRestrAlong k j(a) u(a) v(a)
    (bandToAdditionCylinder_input a) (bandToAdditionCylinder_output a)

omit [∀ a b : ℝ, HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (Space a b))]
  [∀ a b : ℝ, HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (Z a b))]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) pt)]
  [∀ l r : ℝ, HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (TopCat.of (Set.Icc l r)))] in
private theorem cylinderToBand_eq (a : ℝ) :
    (additionCylinderIsoBand k a).hom = cylinderToBand k a := by
  simpa only [cylinderToBand, corrRestrAlong, corrCast, congrIsoOfEq₂_hom] using
    additionCylinderIsoBand_hom_eq_corrRestr k a

private abbrev bandToChain (a b : ℝ) :=
  corrCompToChain k (p a) (q a) (p b) (q b) (pr₁₂ a b) (pr₂₃ a b) (pr₁₂_q a b)

omit [∀ a : ℝ, HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (additionCylinder a))]
  [∀ a b : ℝ, HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (Space a b))] in
private theorem bandProductToChain {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (TComp k ha hb).hom ≫ TCompRestr k a b = bandToChain k a b :=
  NatTrans.ext (funext fun M =>
    (TComp_hom_app_TCompRestr k ha hb M).trans
      (corrCompToChain_app_whisker k (p a) (q a) (p b) (q b)
        (pr₁₂ a b) (pr₂₃ a b) (pr₁₂_q a b) M).symm)

omit [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) pt)]
  [∀ l r : ℝ, HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (TopCat.of (Set.Icc l r)))] in
private theorem shearToChainGeneric (a b : ℝ) :
    (cylinderToBand k a ◫ cylinderToBand k b) ≫ bandToChain k a b =
      toChain k a b ≫ (shearChainPlus k a b).hom :=
  corrCompToChain_naturality (A := additionCylinder a) (A' := D a)
    (B := additionCylinder b) (B' := D b) (H := Space a b) (H' := Z a b)
    (X := realLine) (Y := realLine) (Z := realLine) k
    u(a) v(a) u(b) v(b) (p a) (q a) (p b) (q b)
    (first a b) (second a b) (pr₁₂ a b) (pr₂₃ a b) j(a) j(b) d(a,b)
    (shearChain_first a b).symm (shearChain_second a b).symm
    (bandToAdditionCylinder_input a) (bandToAdditionCylinder_output a)
    (bandToAdditionCylinder_input b) (bandToAdditionCylinder_output b)
    (chainShearInput a b) (chainShearOutput a b) (first_output a b)
    (restrictedSquare a b) (pr₁₂_q a b)

/-- Restricting after the band product gives the same central map as shearing the chain. -/
theorem shear_toChain {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ((additionCylinderIsoBand k a).hom ◫ (additionCylinderIsoBand k b).hom) ≫
      (TComp k ha hb).hom ≫ TCompRestr k a b =
        toChain k a b ≫ (shearChainPlus k a b).hom :=
  (congrArg₂ (· ≫ ·)
    (congrArg₂ (· ◫ ·) (cylinderToBand_eq k a) (cylinderToBand_eq k b))
    (bandProductToChain k ha hb)).trans (shearToChainGeneric k a b)

/-- The independent product on addition cylinders agrees under the shear
with the product of band correspondences. -/
theorem shear_cylinderCompPlus {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ((additionCylinderIsoBand k a).hom ◫ (additionCylinderIsoBand k b).hom) ≫
      (TComp k ha hb).hom =
      (cylinderCompPlus k ha hb).hom ≫ (additionCylinderIsoBand k (a + b)).hom := by
  have := isIso_TCompRestr k ha hb
  apply (cancel_mono (TCompRestr k a b)).mp
  rw [Category.assoc, shear_toChain k ha hb, Category.assoc, shear_totalRestr k a b,
    reassoc_of% cylinderCompPlus_hom_totalRestr k ha hb]

end TDA.Sheaf.BandConvolution.AdditionChain

namespace TDA.Sheaf.BandConvolution

/-- Pasting two comparisons of convolution factors carries their product square to the
composite comparison. -/
theorem compareConvolutionProducts {C : Type*} [Category* C]
    {T₁ T₂ T₃ S₁ S₂ S₃ C₁ C₂ C₃ : C ⥤ C}
    (s₁ : S₁ ≅ T₁) (s₂ : S₂ ≅ T₂) (s₃ : S₃ ≅ T₃)
    (c₁ : C₁ ≅ S₁) (c₂ : C₂ ≅ S₂) (c₃ : C₃ ≅ S₃)
    (μ : S₁ ⋙ S₂ ≅ S₃) (ν : T₁ ⋙ T₂ ≅ T₃)
    (h : (s₁.hom ◫ s₂.hom) ≫ ν.hom = μ.hom ≫ s₃.hom) :
    ν.hom ≫ (s₃.symm ≪≫ c₃.symm).hom =
      ((s₁.symm ≪≫ c₁.symm).hom ◫ (s₂.symm ≪≫ c₂.symm).hom) ≫
        (NatIso.hcomp c₁ c₂ ≪≫ μ ≪≫ c₃.symm).hom := by
  let S := NatIso.hcomp s₁ s₂
  let E := NatIso.hcomp c₁ c₂
  have h' : ν.hom ≫ s₃.inv = S.inv ≫ μ.hom := by
    change S.hom ≫ ν.hom = μ.hom ≫ s₃.hom at h
    simpa only [Category.assoc, Iso.hom_inv_id, Category.comp_id, Iso.inv_hom_id_assoc]
      using congrArg (fun m => S.inv ≫ m ≫ s₃.inv) h
  have hex : ((s₁.inv ≫ c₁.inv) ◫ (s₂.inv ≫ c₂.inv)) = S.inv ≫ E.inv :=
    NatTrans.exchange _ _ _ _
  change ν.hom ≫ (s₃.inv ≫ c₃.inv) =
    ((s₁.inv ≫ c₁.inv) ◫ (s₂.inv ≫ c₂.inv)) ≫ E.hom ≫ μ.hom ≫ c₃.inv
  rw [hex, Category.assoc, Iso.inv_hom_id_assoc, reassoc_of% h']

variable (k : Type) [Field k]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) realLine)]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (TopCat.of (ℝ × ℝ)))]
  [∀ a : ℝ, HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (additionCylinder a))]
  [∀ a b : ℝ, HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (AdditionChain.Space a b))]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) pt)]
  [∀ l r : ℝ, HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (TopCat.of (Set.Icc l r)))]

/-- The convolution product from proper base change of the closed chain in addition
coordinates and the interval-fibre unit of the map adding its two increments. -/
def convolutionCompPlus {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    convolutionPlus k a ⋙ convolutionPlus k b ≅ convolutionPlus k (a + b) :=
  NatIso.hcomp (convolutionPlusIsoAdditionCylinder k a)
      (convolutionPlusIsoAdditionCylinder k b) ≪≫
    AdditionChain.cylinderCompPlus k ha hb ≪≫
      (convolutionPlusIsoAdditionCylinder k (a + b)).symm

variable [∀ a : ℝ, HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (D a))]
  [∀ a b : ℝ, HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (Z a b))]

/-- The band-to-convolution comparison commutes with the independent product
in addition coordinates. -/
theorem bandIsoConvolutionPlus_comp {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (TComp k ha hb).hom ≫ (bandIsoConvolutionPlus k (a + b)).hom =
      ((bandIsoConvolutionPlus k a).hom ◫ (bandIsoConvolutionPlus k b).hom) ≫
        (convolutionCompPlus k ha hb).hom :=
  compareConvolutionProducts (additionCylinderIsoBand k a) (additionCylinderIsoBand k b)
    (additionCylinderIsoBand k (a + b)) (convolutionPlusIsoAdditionCylinder k a)
    (convolutionPlusIsoAdditionCylinder k b) (convolutionPlusIsoAdditionCylinder k (a + b))
    (AdditionChain.cylinderCompPlus k ha hb) (TComp k ha hb)
    (AdditionChain.shear_cylinderCompPlus k ha hb)

end TDA.Sheaf.BandConvolution
