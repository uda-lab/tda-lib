import TDA.Sheaf.ClosedKernelImage
import TDA.Sheaf.BandBaseChange

/-!
# Real-line convolution by a closed interval kernel

Convolution applies external tensor with the closed-interval scalar kernel
followed by derived direct image with proper support along addition. On the
kernel cylinder, addition is proper. The shear gives a natural comparison with
the band correspondence, compatible with scalar restriction and the unit at
radius zero.
-/

set_option autoImplicit false

noncomputable section

open CategoryTheory Limits Topology
open TDA.Sheaf

namespace TDA.Sheaf.BandConvolution

section Transport
variable (k : Type) [Ring k] {A B C X Y : TopCat.{0}}
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) A)]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) B)]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) C)]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) X)]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) Y)]

private abbrev correspondence (p : A ⟶ X) (q : A ⟶ Y) :=
  pullbackPlus k p ⋙ pushforwardPlus k q

private def corrRestrTo (j : A ⟶ B) (p : B ⟶ X) (q : B ⟶ Y)
    (p' : A ⟶ X) (q' : A ⟶ Y) (hp : j ≫ p = p') (hq : j ≫ q = q') :
    correspondence k p q ⟶ correspondence k p' q' :=
  corrRestr k j p q ≫ (congrIsoOfEq₂ (correspondence k) hp hq).hom

private def corrRestrToIso (j : A ⟶ B) [IsIso j] (p : B ⟶ X) (q : B ⟶ Y)
    (p' : A ⟶ X) (q' : A ⟶ Y) (hp : j ≫ p = p') (hq : j ≫ q = q') :
    correspondence k p q ≅ correspondence k p' q' :=
  asIso (corrRestr k j p q) ≪≫ congrIsoOfEq₂ (correspondence k) hp hq

private theorem corrRestrToIso_hom (j : A ⟶ B) [IsIso j] (p : B ⟶ X) (q : B ⟶ Y)
    (p' : A ⟶ X) (q' : A ⟶ Y) (hp : j ≫ p = p') (hq : j ≫ q = q') :
    (corrRestrToIso k j p q p' q' hp hq).hom = corrRestrTo k j p q p' q' hp hq := by
  simp only [corrRestrToIso, Iso.trans_hom, asIso_hom, corrRestrTo]

private theorem derivedUnit_comp_corrRestr (j : A ⟶ B) (r : B ⟶ X) :
    derivedUnit k r ≫ corrRestr k j r r = derivedUnit k (j ≫ r) := by
  apply NatTrans.ext
  funext F
  rw [NatTrans.comp_app, corrRestr_app, derivedUnit_comp_app']
  have h := (pushforwardPlusCompIso k j r).inv.naturality
    ((pullbackPlusCompIso k j r).hom.app F)
  change (pushforwardPlus k r).map
      ((pushforwardPlus k j).map ((pullbackPlusCompIso k j r).hom.app F)) ≫
      (pushforwardPlusCompIso k j r).inv.app _ =
    (pushforwardPlusCompIso k j r).inv.app _ ≫
      (pushforwardPlus k (j ≫ r)).map ((pullbackPlusCompIso k j r).hom.app F) at h
  erw [h]
  rfl

private theorem derivedUnit_corrRestrTo (j : A ⟶ B)
    (r t : B ⟶ X) (hr : t = r) (p q : A ⟶ X)
    (hp : j ≫ r = p) (hq : j ≫ t = q) :
    derivedUnit k r ≫ eqToHom (congrArg (correspondence k r) hr.symm) ≫
      corrRestrTo k j r t p q hp hq =
    derivedUnit k q ≫ Functor.whiskerRight
      (eqToHom (congrArg (pullbackPlus k)
        (hq.symm.trans ((congrArg (fun x => j ≫ x) hr).trans hp))))
      (pushforwardPlus k q) := by
  subst t
  subst p
  subst q
  simp only [corrRestrTo, congrIsoOfEq₂_hom, eqToHom_refl, Category.comp_id, Category.id_comp]
  erw [Functor.whiskerRight_id', Category.comp_id]
  exact derivedUnit_comp_corrRestr k j r

end Transport

/-- The ambient addition map for convolution on the real line. -/
def additionMap : TopCat.of (ℝ × ℝ) ⟶ realLine :=
  TopCat.ofHom ⟨fun z => z.1 + z.2, continuous_fst.add continuous_snd⟩

/-- The cylinder cut out by the kernel interval in the first addition coordinate. -/
abbrev additionCylinder (a : ℝ) : TopCat.{0} :=
  closedCylinder (X := realLine) (Set.Icc (-a) a) realLine

/-- The closed embedding of the kernel cylinder into the ambient product. -/
abbrev additionCylinderInclusion (a : ℝ) : additionCylinder a ⟶ TopCat.of (ℝ × ℝ) :=
  closedCylinderInclusion (X := realLine) (Set.Icc (-a) a) realLine

/-- The second coordinate of the kernel cylinder. -/
abbrev additionCylinderInput (a : ℝ) : additionCylinder a ⟶ realLine :=
  TopCat.prodSnd (X := TopCat.of (Set.Icc (-a) a)) (Y := realLine)

/-- Addition restricted to the kernel cylinder. -/
abbrev additionCylinderOutput (a : ℝ) : additionCylinder a ⟶ realLine :=
  additionCylinderInclusion a ≫ additionMap

/-- Inclusion of cylinders along an inequality of radii. -/
abbrev additionCylinderMap {a b : ℝ} (h : a ≤ b) : additionCylinder a ⟶ additionCylinder b :=
  closedCylinderMap (X := realLine) (Set.Icc_subset_Icc (neg_le_neg h) h) realLine

/-- The shear from band coordinates to addition coordinates. -/
abbrev bandToAdditionCylinder (a : ℝ) : D a ≅ additionCylinder a :=
  TopCat.isoOfHomeo (shear a)

/-- The shear identifies the first band projection with the cylinder input. -/
theorem bandToAdditionCylinder_input (a : ℝ) :
    (bandToAdditionCylinder a).hom ≫ additionCylinderInput a = p a := rfl

/-- The shear identifies the second band projection with the cylinder output. -/
theorem bandToAdditionCylinder_output (a : ℝ) :
    (bandToAdditionCylinder a).hom ≫ additionCylinderOutput a = q a :=
  TopCat.ext fun z => (add_comm _ _).trans (shear_add a z)

private theorem bandToAdditionCylinder_restrict {a b : ℝ} (h : a ≤ b) :
    incl h ≫ (bandToAdditionCylinder b).hom =
      (bandToAdditionCylinder a).hom ≫ additionCylinderMap h := rfl

private def cylinderOutputCoordinate (a : ℝ) :
    (Set.Icc (-a) a × ℝ) ≃ₜ (Set.Icc (-a) a × ℝ) where
  toFun z := (z.1, (z.1 : ℝ) + z.2)
  invFun z := (z.1, z.2 - (z.1 : ℝ))
  left_inv z := by ext <;> simp
  right_inv z := by ext <;> simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- Addition on the kernel cylinder is proper. In output coordinates it is the
projection with compact interval factor. -/
theorem isProperMap_additionCylinderOutput (a : ℝ) :
    IsProperMap (additionCylinderOutput a) := by
  exact isProperMap_snd_of_compactSpace.comp (cylinderOutputCoordinate a).isProperMap

private theorem additionCylinderOutput_zero :
    additionCylinderOutput 0 = additionCylinderInput 0 :=
  TopCat.ext fun z => by
    have h : (z.1 : ℝ) = 0 :=
      le_antisymm z.1.property.2 (by simpa using z.1.property.1)
    exact (congrArg (· + z.2) h).trans (zero_add _)

private def zeroCylinderInputHomeo : (Set.Icc (-(0 : ℝ)) 0 × ℝ) ≃ₜ ℝ where
  toFun := Prod.snd
  invFun x := (⟨0, by simp⟩, x)
  left_inv z := by
    have h : (z.1 : ℝ) = 0 :=
      le_antisymm z.1.property.2 (by simpa using z.1.property.1)
    exact Prod.ext (Subtype.ext h.symm) rfl
  right_inv _ := rfl
  continuous_toFun := continuous_snd
  continuous_invFun := continuous_const.prodMk continuous_id

variable (k : Type) [Field k]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) realLine)]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (TopCat.of (ℝ × ℝ)))]
  [∀ a : ℝ, HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (additionCylinder a))]
  [∀ a : ℝ, HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (D a))]

set_option quotPrecheck false in
local notation "DLine" => DerivedCategory.Plus (TopologicalSheaf (ModuleCat.{0} k) realLine)

private abbrev kernelSheaf (a : ℝ) :=
  locallyClosedConstant k (X := realLine) (Set.Icc (-a) a) isClosed_Icc.isLocallyClosed

private abbrev kernelExternal (a : ℝ) :=
  externalTensorLeftPlus k (Y := realLine) (kernelSheaf k a)

/-- Bounded-below convolution with the closed-interval kernel, using the derived
proper-support direct image along ambient addition. -/
def convolutionPlus (a : ℝ) : DLine ⥤ DLine :=
  kernelExternal k a ⋙ pushforwardWithProperSupportPlus k additionMap

private abbrev kernelExternalRestr {a b : ℝ} (h : a ≤ b) :=
  externalTensorLeftPlusMap k (Y := realLine)
    (closedKernelRestrict k (X := realLine) isClosed_Icc isClosed_Icc
      (Set.Icc_subset_Icc (neg_le_neg h) h))

/-- The radius map is induced by restriction of the scalar kernel. -/
def convolutionRestr {a b : ℝ} (h : a ≤ b) : convolutionPlus k b ⟶ convolutionPlus k a :=
  Functor.whiskerRight (kernelExternalRestr k h) (pushforwardWithProperSupportPlus k additionMap)

/-- The correspondence in addition coordinates. -/
abbrev additionCylinderCorrespondence (a : ℝ) : DLine ⥤ DLine :=
  pullbackPlus k (additionCylinderInput a) ⋙ pushforwardPlus k (additionCylinderOutput a)

/-- Restriction of the correspondence in addition coordinates. -/
abbrev additionCylinderRestr {a b : ℝ} (h : a ≤ b) :
    additionCylinderCorrespondence k b ⟶ additionCylinderCorrespondence k a :=
  corrRestr k (additionCylinderMap h) (additionCylinderInput b) (additionCylinderOutput b)

/-- The proper-support comparison identifies ambient convolution with the
correspondence on the closed kernel cylinder. -/
def convolutionPlusIsoAdditionCylinder (a : ℝ) :
    convolutionPlus k a ≅ additionCylinderCorrespondence k a :=
  ClosedKernelImage.isoCylinder k additionMap (X := realLine) (Y := realLine)
    (A := Set.Icc (-a) a) isClosed_Icc (isProperMap_additionCylinderOutput a)

/-- Shearing the band gives the addition-coordinate correspondence. -/
def additionCylinderIsoBand (a : ℝ) : additionCylinderCorrespondence k a ≅ T k a :=
  corrRestrToIso k (bandToAdditionCylinder a).hom (additionCylinderInput a)
    (additionCylinderOutput a) (p a) (q a)
    (bandToAdditionCylinder_input a) (bandToAdditionCylinder_output a)

omit [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (TopCat.of (ℝ × ℝ)))] in
private theorem additionCylinderIsoBand_hom (a : ℝ) :
    (additionCylinderIsoBand k a).hom =
      corrRestrTo k (bandToAdditionCylinder a).hom (additionCylinderInput a)
        (additionCylinderOutput a) (p a) (q a)
        (bandToAdditionCylinder_input a) (bandToAdditionCylinder_output a) :=
  corrRestrToIso_hom k (bandToAdditionCylinder a).hom (additionCylinderInput a)
    (additionCylinderOutput a) (p a) (q a)
    (bandToAdditionCylinder_input a) (bandToAdditionCylinder_output a)

omit [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (TopCat.of (ℝ × ℝ)))] in
/-- The shear isomorphism is restriction along the shear with the identified endpoint maps. -/
theorem additionCylinderIsoBand_hom_eq_corrRestr (a : ℝ) :
    (additionCylinderIsoBand k a).hom =
      corrRestr k (bandToAdditionCylinder a).hom (additionCylinderInput a)
        (additionCylinderOutput a) ≫
      eqToHom (congrArg₂ (fun l r => pullbackPlus k l ⋙ pushforwardPlus k r)
        (bandToAdditionCylinder_input a) (bandToAdditionCylinder_output a)) := by
  simpa only [corrRestrTo, congrIsoOfEq₂_hom] using additionCylinderIsoBand_hom k a

/-- The band correspondence agrees with the convolution by the closed-interval kernel. -/
def bandIsoConvolutionPlus (a : ℝ) : T k a ≅ convolutionPlus k a :=
  (additionCylinderIsoBand k a).symm ≪≫ (convolutionPlusIsoAdditionCylinder k a).symm

/-- The derived stalk at `y` of radius-`a` convolution is derived sections of the input
restricted to the closed interval `[y - a, y + a]`, naturally in the input. -/
def convolutionPlusStalkIso [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) pt)]
    (a y : ℝ)
    [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (TopCat.of (Set.Icc (y - a) (y + a))))] :
    convolutionPlus k a ⋙ pullbackPlus k (ptAt y) ≅
      pullbackPlus k (subspaceInclusion (X := realLine) (Set.Icc (y - a) (y + a))) ⋙
        pushforwardPlus k (toPt (TopCat.of (Set.Icc (y - a) (y + a)))) := by
  let F := pullbackPlus k (p a)
  let G := pushforwardPlus k (q a)
  let H := pullbackPlus k (ptAt y)
  let J := pullbackPlus k (fibreEmb a y)
  let R := pushforwardPlus k (toPt (TopCat.of (Set.Icc (y - a) (y + a))))
  have hp : fibreEmb a y ≫ p a =
      subspaceInclusion (X := realLine) (Set.Icc (y - a) (y + a)) := rfl
  exact Functor.isoWhiskerRight (bandIsoConvolutionPlus k a).symm H ≪≫
    Functor.associator F G H ≪≫ Functor.isoWhiskerLeft F (stalkFormula k a y) ≪≫
    (Functor.associator F J R).symm ≪≫
    Functor.isoWhiskerRight
      (pullbackPlusCompIso k (fibreEmb a y) (p a) ≪≫ pullbackPlusCongrIso k hp) R

private def zeroCylinderIso : additionCylinderCorrespondence k 0 ≅ 𝟭 DLine := by
  let e : additionCylinder 0 ≅ realLine := TopCat.isoOfHomeo zeroCylinderInputHomeo
  have he : e.hom = additionCylinderInput 0 := TopCat.ext fun _ => rfl
  have : IsIso (additionCylinderInput 0) := he ▸ e.isIso_hom
  let f := derivedUnit k (additionCylinderInput 0) ≫
    (congrIsoOfEq (correspondence k (additionCylinderInput 0))
      additionCylinderOutput_zero.symm).hom
  have : IsIso f :=
    (asIso (derivedUnit k (additionCylinderInput 0)) ≪≫
      congrIsoOfEq (correspondence k (additionCylinderInput 0))
        additionCylinderOutput_zero.symm).isIso_hom
  exact (asIso f).symm

omit [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (TopCat.of (ℝ × ℝ)))]
  [∀ a : ℝ, HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (D a))] in
private theorem zeroCylinderIso_inv : (zeroCylinderIso k).inv =
    derivedUnit k (additionCylinderInput 0) ≫
      eqToHom (congrArg (correspondence k (additionCylinderInput 0))
        additionCylinderOutput_zero.symm) := by
  simp only [zeroCylinderIso, Iso.symm_inv, asIso_hom, congrIsoOfEq_hom]

/-- At radius zero the convolution unit comes from the second-coordinate homeomorphism. -/
def convolutionZeroIso : convolutionPlus k 0 ≅ 𝟭 DLine :=
  convolutionPlusIsoAdditionCylinder k 0 ≪≫ zeroCylinderIso k

omit [∀ a : ℝ, HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (D a))] in
/-- The comparison with the addition-coordinate correspondence respects scalar restriction. -/
theorem convolutionPlusIsoAdditionCylinder_restrict {a b : ℝ} (h : a ≤ b) :
    convolutionRestr k h ≫ (convolutionPlusIsoAdditionCylinder k a).hom =
      (convolutionPlusIsoAdditionCylinder k b).hom ≫ additionCylinderRestr k h :=
  ClosedKernelImage.isoCylinder_restrict k (X := realLine) (Y := realLine) additionMap
    (A := Set.Icc (-a) a) (B := Set.Icc (-b) b) isClosed_Icc isClosed_Icc
    (Set.Icc_subset_Icc (neg_le_neg h) h)
    (isProperMap_additionCylinderOutput a) (isProperMap_additionCylinderOutput b)

omit [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (TopCat.of (ℝ × ℝ)))] in
/-- Shearing commutes with inclusion of nested radius cylinders. -/
theorem additionCylinderIsoBand_restrict {a b : ℝ} (h : a ≤ b) :
    additionCylinderRestr k h ≫ (additionCylinderIsoBand k a).hom =
      (additionCylinderIsoBand k b).hom ≫ restr k h := by
  let sa := (bandToAdditionCylinder a).hom
  let sb := (bandToAdditionCylinder b).hom
  let ra := additionCylinderInput a
  let rb := additionCylinderInput b
  let ta := additionCylinderOutput a
  let tb := additionCylinderOutput b
  let j := additionCylinderMap h
  have he := corrRestrAlong_comp_eq k sa j (incl h) sb
    (bandToAdditionCylinder_restrict h).symm rb tb ra ta (p b) (q b) (p a) (q a)
    rfl rfl (bandToAdditionCylinder_input b) (bandToAdditionCylinder_output b)
    (bandToAdditionCylinder_input a) (bandToAdditionCylinder_output a) (incl_p h) (incl_q h)
  have hl : corrRestrTo k j rb tb ra ta rfl rfl = additionCylinderRestr k h :=
    Category.comp_id _
  have hr : corrRestrTo k (incl h) (p b) (q b) (p a) (q a) (incl_p h) (incl_q h) =
      restr k h := Category.comp_id _
  let φ := corrRestrTo k sa ra ta (p a) (q a)
    (bandToAdditionCylinder_input a) (bandToAdditionCylinder_output a)
  let ψ := corrRestrTo k sb rb tb (p b) (q b)
    (bandToAdditionCylinder_input b) (bandToAdditionCylinder_output b)
  rw [additionCylinderIsoBand_hom, additionCylinderIsoBand_hom]
  exact (congrArg (· ≫ φ) hl).symm.trans (he.trans (congrArg (ψ ≫ ·) hr))

private theorem invertComparisonSquare {C : Type*} [Category* C]
    {A A' B B' : C} (e : A ≅ B) (e' : A' ≅ B') (f : A ⟶ A') (g : B ⟶ B')
    (h : f ≫ e'.hom = e.hom ≫ g) : g ≫ e'.inv = e.inv ≫ f := by
  have he := congrArg (fun m => e.inv ≫ m ≫ e'.inv) h
  simpa only [Category.assoc, Iso.hom_inv_id, Iso.hom_inv_id_assoc,
    Iso.inv_hom_id_assoc, Category.comp_id]
    using he.symm

/-- The band-to-convolution isomorphism carries the band radius maps to scalar restriction. -/
theorem bandIsoConvolutionPlus_restr {a b : ℝ} (h : a ≤ b) :
    restr k h ≫ (bandIsoConvolutionPlus k a).hom =
      (bandIsoConvolutionPlus k b).hom ≫ convolutionRestr k h := by
  have hb := invertComparisonSquare (additionCylinderIsoBand k b) (additionCylinderIsoBand k a)
    _ _ (additionCylinderIsoBand_restrict k h)
  have hc := invertComparisonSquare (convolutionPlusIsoAdditionCylinder k b)
    (convolutionPlusIsoAdditionCylinder k a) _ _ (convolutionPlusIsoAdditionCylinder_restrict k h)
  simp only [bandIsoConvolutionPlus, Iso.trans_hom, Iso.symm_hom, Category.assoc]
  rw [reassoc_of% hb, hc]

omit [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (TopCat.of (ℝ × ℝ)))] in
private theorem zeroCylinderIso_inv_comp_band :
    (zeroCylinderIso k).inv ≫ (additionCylinderIsoBand k 0).hom = (T0Iso k).inv := by
  let r := additionCylinderInput 0
  let t := additionCylinderOutput 0
  let j := (bandToAdditionCylinder 0).hom
  rw [zeroCylinderIso_inv, additionCylinderIsoBand_hom, Category.assoc, T0Iso_inv]
  have h := derivedUnit_corrRestrTo k j r t additionCylinderOutput_zero
    (p 0) (q 0) (bandToAdditionCylinder_input 0) (bandToAdditionCylinder_output 0)
  exact h

private theorem composeUnitComparisons {C : Type*} [Category* C] {A B D E : C}
    (d : A ≅ B) (c : B ≅ D) (u : B ≅ E) (t : D ≅ E)
    (h : u.inv ≫ c.hom = t.inv) :
    (c.symm ≪≫ d.symm).hom ≫ (d ≪≫ u).hom = t.hom := by
  have he : c.symm ≪≫ u = t := Iso.symm_eq_iff.mp (Iso.ext h)
  simpa only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id_assoc]
    using congrArg Iso.hom he

/-- At radius zero the two comparison maps identify the convolution unit with
the unit of the band correspondence. -/
theorem bandIsoConvolutionPlus_unit :
    (bandIsoConvolutionPlus k 0).hom ≫ (convolutionZeroIso k).hom = (T0Iso k).hom :=
  composeUnitComparisons (convolutionPlusIsoAdditionCylinder k 0)
    (additionCylinderIsoBand k 0) (zeroCylinderIso k) (T0Iso k) (zeroCylinderIso_inv_comp_band k)

end TDA.Sheaf.BandConvolution
