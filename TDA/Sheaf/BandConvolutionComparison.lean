import TDA.Sheaf.ClosedExternalTensor
import TDA.Sheaf.DerivedProperSupport
import TDA.Sheaf.CorrespondenceCompositionTransport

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

section Composition

variable (k : Type) [Ring k] {S T X Y Z : TopCat.{0}}
  [HasDerivedCategory (S.Sheaf (ModuleCat.{0} k))]
  [HasDerivedCategory (T.Sheaf (ModuleCat.{0} k))]
  [HasDerivedCategory (X.Sheaf (ModuleCat.{0} k))]
  [HasDerivedCategory (Y.Sheaf (ModuleCat.{0} k))]
  [HasDerivedCategory (Z.Sheaf (ModuleCat.{0} k))]

/-- Postcomposing the output leg commutes with restriction of a correspondence. -/
theorem corrRestr_postcompose_app (j : S ⟶ T) (p : T ⟶ X) (q : T ⟶ Y)
    (s : Y ⟶ Z) (F : DerivedCategory.Plus (X.Sheaf (ModuleCat.{0} k))) :
    (pushforwardPlus k s).map ((corrRestr k j p q).app F) ≫
        (pushforwardPlusCompIso k (j ≫ q) s).inv.app ((pullbackPlus k (j ≫ p)).obj F) =
      (pushforwardPlusCompIso k q s).inv.app ((pullbackPlus k p).obj F) ≫
        (corrRestr k j p (q ≫ s)).app F := by
  let u := (derivedUnit k j).app ((pullbackPlus k p).obj F)
  let v := (pullbackPlusCompIso k j p).hom.app F
  let R := pushforwardPlus k s
  let Q := pushforwardPlus k q
  let Qj := pushforwardPlus k (j ≫ q)
  let d := pushforwardPlusCompIso k q s
  let e := pushforwardPlusCompIso k (j ≫ q) s
  have hu := d.inv.naturality u
  have hv := e.inv.naturality v
  change R.map (Q.map u) ≫ d.inv.app _ =
    d.inv.app _ ≫ (pushforwardPlus k (q ≫ s)).map u at hu
  change R.map (Qj.map v) ≫ e.inv.app _ =
    e.inv.app _ ≫ (pushforwardPlus k ((j ≫ q) ≫ s)).map v at hv
  rw [corrRestr_app, corrRestr_app]
  simp only [Functor.map_comp, Category.assoc]
  change R.map (Q.map u) ≫ R.map
      ((pushforwardPlusCompIso k j q).inv.app _) ≫
      R.map (Qj.map v) ≫ e.inv.app _ =
    d.inv.app _ ≫ (pushforwardPlus k (q ≫ s)).map u ≫
      (pushforwardPlusCompIso k j (q ≫ s)).inv.app _ ≫
      (pushforwardPlus k (j ≫ q ≫ s)).map v
  erw [hv, reassoc_of% (pushforwardPlusCompIso_inv_assoc_app k j q s
    ((pullbackPlus k j).obj ((pullbackPlus k p).obj F))), reassoc_of% hu]
  rfl

end Composition

section Transport
variable (k : Type) [Ring k] {A B C X Y : TopCat.{0}}
  [HasDerivedCategory (A.Sheaf (ModuleCat.{0} k))]
  [HasDerivedCategory (B.Sheaf (ModuleCat.{0} k))]
  [HasDerivedCategory (C.Sheaf (ModuleCat.{0} k))]
  [HasDerivedCategory (X.Sheaf (ModuleCat.{0} k))]
  [HasDerivedCategory (Y.Sheaf (ModuleCat.{0} k))]

private abbrev correspondence (p : A ⟶ X) (q : A ⟶ Y) :=
  pullbackPlus k p ⋙ pushforwardPlus k q

private def corrRestrTo (j : A ⟶ B) (p : B ⟶ X) (q : B ⟶ Y)
    (p' : A ⟶ X) (q' : A ⟶ Y) (hp : j ≫ p = p') (hq : j ≫ q = q') :
    correspondence k p q ⟶ correspondence k p' q' :=
  corrRestr k j p q ≫ eqToHom (congrArg₂ (correspondence k) hp hq)

private def corrRestrToIso (j : A ⟶ B) [IsIso j] (p : B ⟶ X) (q : B ⟶ Y)
    (p' : A ⟶ X) (q' : A ⟶ Y) (hp : j ≫ p = p') (hq : j ≫ q = q') :
    correspondence k p q ≅ correspondence k p' q' :=
  asIso (corrRestr k j p q) ≪≫ eqToIso (congrArg₂ (correspondence k) hp hq)

private theorem corrRestrToIso_hom (j : A ⟶ B) [IsIso j] (p : B ⟶ X) (q : B ⟶ Y)
    (p' : A ⟶ X) (q' : A ⟶ Y) (hp : j ≫ p = p') (hq : j ≫ q = q') :
    (corrRestrToIso k j p q p' q' hp hq).hom = corrRestrTo k j p q p' q' hp hq := by
  simp only [corrRestrToIso, Iso.trans_hom, asIso_hom, eqToIso.hom, corrRestrTo]

private theorem corrRestrTo_comp (i : A ⟶ B) (j : B ⟶ C)
    (p : C ⟶ X) (q : C ⟶ Y) (p' : B ⟶ X) (q' : B ⟶ Y)
    (p'' : A ⟶ X) (q'' : A ⟶ Y)
    (hp : j ≫ p = p') (hq : j ≫ q = q')
    (hi : i ≫ p' = p'') (hj : i ≫ q' = q'') :
    corrRestrTo k j p q p' q' hp hq ≫ corrRestrTo k i p' q' p'' q'' hi hj =
      corrRestrTo k (i ≫ j) p q p'' q''
        (by rw [Category.assoc, hp, hi]) (by rw [Category.assoc, hq, hj]) := by
  subst p'
  subst q'
  subst p''
  subst q''
  simp only [corrRestrTo, eqToHom_refl, Category.comp_id]
  exact corrRestr_comp k i j p q

private theorem corrRestrTo_congr {i j : A ⟶ B} (h : i = j)
    (p : B ⟶ X) (q : B ⟶ Y) (p' : A ⟶ X) (q' : A ⟶ Y)
    (hi : i ≫ p = p') (hj : i ≫ q = q') (ki : j ≫ p = p') (kj : j ≫ q = q') :
    corrRestrTo k i p q p' q' hi hj = corrRestrTo k j p q p' q' ki kj := by
  subst j
  rfl

/-- Restricting along two equal composites agrees after identifying the legs. -/
theorem corrRestrAlong_comp_eq {D : TopCat.{0}}
    [HasDerivedCategory (D.Sheaf (ModuleCat.{0} k))]
    (i : A ⟶ B) (j : B ⟶ D) (i' : A ⟶ C) (j' : C ⟶ D)
    (h : i ≫ j = i' ≫ j') (r : D ⟶ X) (t : D ⟶ Y)
    (p : B ⟶ X) (q : B ⟶ Y) (p' : C ⟶ X) (q' : C ⟶ Y)
    (u : A ⟶ X) (v : A ⟶ Y)
    (hr : j ≫ r = p) (ht : j ≫ t = q)
    (hr' : j' ≫ r = p') (ht' : j' ≫ t = q')
    (hu : i ≫ p = u) (hv : i ≫ q = v)
    (hu' : i' ≫ p' = u) (hv' : i' ≫ q' = v) :
    corrRestrAlong k j r t hr ht ≫ corrRestrAlong k i p q hu hv =
      corrRestrAlong k j' r t hr' ht' ≫ corrRestrAlong k i' p' q' hu' hv' := by
  have h₁ := corrRestrTo_comp k i j r t p q u v hr ht hu hv
  have h₂ := corrRestrTo_comp k i' j' r t p' q' u v hr' ht' hu' hv'
  have h₃ := corrRestrTo_congr k h r t u v
    (by rw [Category.assoc, hr, hu]) (by rw [Category.assoc, ht, hv])
    (by rw [Category.assoc, hr', hu']) (by rw [Category.assoc, ht', hv'])
  exact h₁.trans (h₃.trans h₂.symm)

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
  simp only [corrRestrTo, eqToHom_refl, Category.comp_id, Category.id_comp]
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
  [HasDerivedCategory (realLine.Sheaf (ModuleCat.{0} k))]
  [HasDerivedCategory ((TopCat.of (ℝ × ℝ)).Sheaf (ModuleCat.{0} k))]
  [∀ a : ℝ, HasDerivedCategory ((additionCylinder a).Sheaf (ModuleCat.{0} k))]
  [∀ a : ℝ, HasDerivedCategory ((D a).Sheaf (ModuleCat.{0} k))]

set_option quotPrecheck false in
local notation "DLine" => DerivedCategory.Plus (realLine.Sheaf (ModuleCat.{0} k))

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

private def kernelCylinderIso (a : ℝ) :
    kernelExternal k a ≅ pullbackPlus k (additionCylinderInput a) ⋙
      pushforwardPlus k (additionCylinderInclusion a) :=
  closedKernelExternalTensorPlusIso (l := k) (X := realLine) (Y := realLine)
    (A := Set.Icc (-a) a) isClosed_Icc

private abbrev ordinaryConvolution (a : ℝ) : DLine ⥤ DLine :=
  kernelExternal k a ⋙ pushforwardPlus k additionMap

private def convolutionInclusion (a : ℝ) : convolutionPlus k a ⟶ ordinaryConvolution k a :=
  Functor.whiskerLeft (kernelExternal k a)
    (pushforwardWithProperSupportPlusToPushforward k additionMap)

omit [∀ a : ℝ, HasDerivedCategory ((D a).Sheaf (ModuleCat.{0} k))] in
private theorem isIso_convolutionInclusion (a : ℝ) : IsIso (convolutionInclusion k a) := by
  apply (NatTrans.isIso_iff_isIso_app _).2
  intro F
  let R := pushforwardWithProperSupportPlusToPushforward k additionMap
  let e := (kernelCylinderIso k a).app F
  let i := additionCylinderInclusion a
  change IsIso (R.app ((kernelExternal k a).obj F))
  exact (NatTrans.isIso_app_iff_of_iso R e).2
    (isIso_pushforwardWithProperSupportPlusToPushforward_app_pushforwardPlus k i additionMap
      (isClosedEmbedding_closedCylinderInclusion (Y := realLine) isClosed_Icc)
      (isProperMap_additionCylinderOutput a) ((pullbackPlus k (additionCylinderInput a)).obj F))

private def ordinaryConvolutionIsoCylinder (a : ℝ) :
    ordinaryConvolution k a ≅ additionCylinderCorrespondence k a :=
  Functor.isoWhiskerRight (kernelCylinderIso k a) (pushforwardPlus k additionMap) ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (pullbackPlus k (additionCylinderInput a))
      (pushforwardPlusCompIso k (additionCylinderInclusion a) additionMap).symm

/-- The proper-support comparison identifies ambient convolution with the
correspondence on the closed kernel cylinder. -/
def convolutionPlusIsoAdditionCylinder (a : ℝ) :
    convolutionPlus k a ≅ additionCylinderCorrespondence k a :=
  @asIso _ _ _ _ (convolutionInclusion k a) (isIso_convolutionInclusion k a) ≪≫
    ordinaryConvolutionIsoCylinder k a

/-- Shearing the band gives the addition-coordinate correspondence. -/
def additionCylinderIsoBand (a : ℝ) : additionCylinderCorrespondence k a ≅ T k a :=
  corrRestrToIso k (bandToAdditionCylinder a).hom (additionCylinderInput a)
    (additionCylinderOutput a) (p a) (q a)
    (bandToAdditionCylinder_input a) (bandToAdditionCylinder_output a)

omit [HasDerivedCategory ((TopCat.of (ℝ × ℝ)).Sheaf (ModuleCat.{0} k))] in
private theorem additionCylinderIsoBand_hom (a : ℝ) :
    (additionCylinderIsoBand k a).hom =
      corrRestrTo k (bandToAdditionCylinder a).hom (additionCylinderInput a)
        (additionCylinderOutput a) (p a) (q a)
        (bandToAdditionCylinder_input a) (bandToAdditionCylinder_output a) :=
  corrRestrToIso_hom k (bandToAdditionCylinder a).hom (additionCylinderInput a)
    (additionCylinderOutput a) (p a) (q a)
    (bandToAdditionCylinder_input a) (bandToAdditionCylinder_output a)

omit [HasDerivedCategory ((TopCat.of (ℝ × ℝ)).Sheaf (ModuleCat.{0} k))] in
/-- The shear isomorphism is restriction along the shear with the identified endpoint maps. -/
theorem additionCylinderIsoBand_hom_eq_corrRestr (a : ℝ) :
    (additionCylinderIsoBand k a).hom =
      corrRestr k (bandToAdditionCylinder a).hom (additionCylinderInput a)
        (additionCylinderOutput a) ≫
      eqToHom (congrArg₂ (fun l r => pullbackPlus k l ⋙ pushforwardPlus k r)
        (bandToAdditionCylinder_input a) (bandToAdditionCylinder_output a)) :=
  additionCylinderIsoBand_hom k a

/-- The band correspondence agrees with the convolution by the closed-interval kernel. -/
def bandIsoConvolutionPlus (a : ℝ) : T k a ≅ convolutionPlus k a :=
  (additionCylinderIsoBand k a).symm ≪≫ (convolutionPlusIsoAdditionCylinder k a).symm

private def zeroCylinderIso : additionCylinderCorrespondence k 0 ≅ 𝟭 DLine := by
  let e : additionCylinder 0 ≅ realLine := TopCat.isoOfHomeo zeroCylinderInputHomeo
  have he : e.hom = additionCylinderInput 0 := TopCat.ext fun _ => rfl
  have : IsIso (additionCylinderInput 0) := he ▸ e.isIso_hom
  let f := derivedUnit k (additionCylinderInput 0) ≫
    eqToHom (congrArg (correspondence k (additionCylinderInput 0))
      additionCylinderOutput_zero.symm)
  have : IsIso f :=
    (asIso (derivedUnit k (additionCylinderInput 0)) ≪≫
      eqToIso (congrArg (correspondence k (additionCylinderInput 0))
        additionCylinderOutput_zero.symm)).isIso_hom
  exact (asIso f).symm

omit [HasDerivedCategory ((TopCat.of (ℝ × ℝ)).Sheaf (ModuleCat.{0} k))]
  [∀ a : ℝ, HasDerivedCategory ((D a).Sheaf (ModuleCat.{0} k))] in
private theorem zeroCylinderIso_inv : (zeroCylinderIso k).inv =
    derivedUnit k (additionCylinderInput 0) ≫
      eqToHom (congrArg (correspondence k (additionCylinderInput 0))
        additionCylinderOutput_zero.symm) :=
  rfl

/-- At radius zero the convolution unit comes from the second-coordinate homeomorphism. -/
def convolutionZeroIso : convolutionPlus k 0 ≅ 𝟭 DLine :=
  convolutionPlusIsoAdditionCylinder k 0 ≪≫ zeroCylinderIso k

omit [∀ a : ℝ, HasDerivedCategory ((D a).Sheaf (ModuleCat.{0} k))] in
private theorem ordinaryConvolutionIsoCylinder_hom_app (a : ℝ) (F : DLine) :
    (ordinaryConvolutionIsoCylinder k a).hom.app F =
      (pushforwardPlus k additionMap).map ((kernelCylinderIso k a).hom.app F) ≫
        (pushforwardPlusCompIso k (additionCylinderInclusion a) additionMap).inv.app
          ((pullbackPlus k (additionCylinderInput a)).obj F) := by
  let x := (pushforwardPlus k additionMap).map ((kernelCylinderIso k a).hom.app F)
  let y := (pushforwardPlusCompIso k (additionCylinderInclusion a) additionMap).inv.app
    ((pullbackPlus k (additionCylinderInput a)).obj F)
  change x ≫ 𝟙 _ ≫ y = x ≫ y
  exact congrArg (x ≫ ·) (Category.id_comp y)

omit [∀ a : ℝ, HasDerivedCategory ((D a).Sheaf (ModuleCat.{0} k))] in
private theorem ordinaryConvolutionIsoCylinder_restrict {a b : ℝ} (h : a ≤ b) :
    Functor.whiskerRight (kernelExternalRestr k h) (pushforwardPlus k additionMap) ≫
      (ordinaryConvolutionIsoCylinder k a).hom =
    (ordinaryConvolutionIsoCylinder k b).hom ≫ additionCylinderRestr k h := by
  apply NatTrans.ext
  funext F
  let R := pushforwardPlus k additionMap
  let ia := additionCylinderInclusion a
  let ib := additionCylinderInclusion b
  let j := additionCylinderMap h
  let pa := additionCylinderInput a
  let pb := additionCylinderInput b
  let ta := additionCylinderOutput a
  let tb := additionCylinderOutput b
  let ρ := (kernelExternalRestr k h).app F
  let θa := (kernelCylinderIso k a).hom.app F
  let θb := (kernelCylinderIso k b).hom.app F
  let g := (corrRestr k j pb ib).app F
  let ca := (pushforwardPlusCompIso k ia additionMap).inv.app ((pullbackPlus k pa).obj F)
  let cb := (pushforwardPlusCompIso k ib additionMap).inv.app ((pullbackPlus k pb).obj F)
  let t := (corrRestr k j pb tb).app F
  have hθ : ρ ≫ θa = θb ≫ (corrRestr k j pb ib).app F :=
    NatTrans.congr_app
      (closedKernelExternalTensorPlusIso_restrict (l := k) (X := realLine) (Y := realLine)
        (A := Set.Icc (-a) a) (B := Set.Icc (-b) b) isClosed_Icc isClosed_Icc
        (Set.Icc_subset_Icc (neg_le_neg h) h)) F
  have hpost : R.map g ≫ ca = cb ≫ t := corrRestr_postcompose_app k j pb ib additionMap F
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, ordinaryConvolutionIsoCylinder_hom_app]
  change R.map ρ ≫ R.map θa ≫ ca = (R.map θb ≫ cb) ≫ t
  exact (R.map_comp_assoc ρ θa ca).symm.trans
    ((congrArg (fun f => R.map f ≫ ca) hθ).trans
      ((R.map_comp_assoc θb g ca).trans
        ((congrArg (R.map θb ≫ ·) hpost).trans (Category.assoc _ _ _).symm)))

omit [∀ a : ℝ, HasDerivedCategory ((D a).Sheaf (ModuleCat.{0} k))]
  [∀ a : ℝ, HasDerivedCategory ((additionCylinder a).Sheaf (ModuleCat.{0} k))] in
private theorem convolutionInclusion_restrict {a b : ℝ} (h : a ≤ b) :
    convolutionRestr k h ≫ convolutionInclusion k a =
      convolutionInclusion k b ≫
        Functor.whiskerRight (kernelExternalRestr k h) (pushforwardPlus k additionMap) := by
  apply NatTrans.ext
  funext F
  exact (pushforwardWithProperSupportPlusToPushforward k additionMap).naturality
    ((kernelExternalRestr k h).app F)

omit [∀ a : ℝ, HasDerivedCategory ((D a).Sheaf (ModuleCat.{0} k))] in
/-- The comparison with the addition-coordinate correspondence respects scalar restriction. -/
theorem convolutionPlusIsoAdditionCylinder_restrict {a b : ℝ} (h : a ≤ b) :
    convolutionRestr k h ≫ (convolutionPlusIsoAdditionCylinder k a).hom =
      (convolutionPlusIsoAdditionCylinder k b).hom ≫ additionCylinderRestr k h := by
  change convolutionRestr k h ≫
      convolutionInclusion k a ≫ (ordinaryConvolutionIsoCylinder k a).hom =
    (convolutionInclusion k b ≫ (ordinaryConvolutionIsoCylinder k b).hom) ≫
      additionCylinderRestr k h
  let i := convolutionInclusion k b
  let d := (ordinaryConvolutionIsoCylinder k b).hom
  let e := (ordinaryConvolutionIsoCylinder k a).hom
  let r := additionCylinderRestr k h
  exact (Category.assoc _ _ e).symm.trans
    ((congrArg (· ≫ e) (convolutionInclusion_restrict k h)).trans
      ((Category.assoc i _ e).trans
        ((congrArg (i ≫ ·) (ordinaryConvolutionIsoCylinder_restrict k h)).trans
          (Category.assoc i d r).symm)))

omit [HasDerivedCategory ((TopCat.of (ℝ × ℝ)).Sheaf (ModuleCat.{0} k))] in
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

omit [HasDerivedCategory ((TopCat.of (ℝ × ℝ)).Sheaf (ModuleCat.{0} k))] in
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
