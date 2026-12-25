import TDA.Sheaf.ProperSupport
import TDA.Sheaf.DerivedStalks
import TDA.Sheaf.BandAmplitude

/-!
# Derived direct image with proper support

The bounded-below derived functor of direct image with proper support composes
with ordinary direct image along closed embeddings. The canonical map into
derived ordinary direct image is invertible on a common closed proper support.
-/

set_option autoImplicit false

noncomputable section

open CategoryTheory Limits Opposite Set TopologicalSpace Topology
open TopCat.Presheaf

namespace TDA.Sheaf

variable (k : Type) [Ring k] {S X Y : TopCat.{0}}

set_option quotPrecheck false in
local notation "Sh[" X "]" => TopCat.Sheaf (ModuleCat.{0} k) X

set_option quotPrecheck false in
local notation "f₁[" f "]" => TopCat.Sheaf.pushforward (ModuleCat.{0} k) f

set_option quotPrecheck false in
local notation "pre[" f ", " U "]" => (Opens.map f).obj U

section Underived

variable (i : S ⟶ X) (f : X ⟶ Y)

private def supportHomeomorphClosedEmbedding (hi : IsClosedEmbedding i)
    (F : Sh[S]) (U : Opens Y) (s : ((f₁[i ≫ f]).obj F).presheaf.obj (op U)) :
    sectionGermSupport k F pre[i ≫ f, U] s ≃ₜ
      sectionGermSupport k ((f₁[i]).obj F) pre[f, U] s := by
  let A := sectionGermSupport k F pre[i ≫ f, U] s
  let B := sectionGermSupport k ((f₁[i]).obj F) pre[f, U] s
  let j : A → B := fun x =>
    ⟨⟨i x.val.val, x.val.property⟩,
      (mem_sectionGermSupport_pushforward_iff k i hi.isEmbedding F pre[f, U] s x.val).mp
        x.property⟩
  have he : IsEmbedding j := by
    apply (IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal).of_comp_iff.mp
    exact hi.isEmbedding.comp (IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal)
  have hsurj : Function.Surjective j := by
    intro y
    have hy : y.val.val ∈ Set.range i := by
      by_contra hy
      exact y.property ((ModuleCat.subsingleton_of_isZero
        (isZero_stalk_pushforward_of_notMem_range k hi.isClosed_range hy F)).elim _ _)
    obtain ⟨x, hx⟩ := hy
    have hxU : x ∈ pre[i ≫ f, U] := show f (i x) ∈ U from hx.symm ▸ y.val.property
    have hy' : (⟨i x, hxU⟩ : pre[f, U]) = y.val := Subtype.ext hx
    refine ⟨⟨⟨x, hxU⟩, (mem_sectionGermSupport_pushforward_iff k i hi.isEmbedding F
      pre[f, U] s ⟨x, hxU⟩).mpr ?_⟩, Subtype.ext hy'⟩
    exact hy'.symm ▸ y.property
  exact he.toHomeomorphOfSurjective hsurj

private theorem properSupportSections_comp_eq (hi : IsClosedEmbedding i)
    (F : Sh[S]) (U : Opens Y) :
    properSupportSections k f ((f₁[i]).obj F) U = properSupportSections k (i ≫ f) F U := by
  apply SetLike.ext
  intro s
  let e := supportHomeomorphClosedEmbedding k i f hi F U s
  erw [mem_properSupportSections_iff, mem_properSupportSections_iff]
  constructor
  · intro h
    exact h.comp e.isProperMap
  · intro h
    have he := h.comp e.symm.isProperMap
    convert he using 1
    funext y
    apply Subtype.ext
    exact congrArg (fun z : sectionGermSupport k ((f₁[i]).obj F) pre[f, U] s =>
      f z.val.val) (e.apply_symm_apply y).symm

/-- Composition of proper-support direct image with the direct image of a closed embedding. -/
def pushforwardWithProperSupportCompClosedEmbeddingIso (hi : IsClosedEmbedding i) :
    f₁[i] ⋙ pushforwardWithProperSupport k f ≅ pushforwardWithProperSupport k (i ≫ f) := by
  let e (F : Sh[S]) (U : (Opens Y)ᵒᵖ) :
      ((f₁[i] ⋙ pushforwardWithProperSupport k f).obj F).presheaf.obj U ≅
        ((pushforwardWithProperSupport k (i ≫ f)).obj F).presheaf.obj U :=
    (LinearEquiv.ofEq _ _ (properSupportSections_comp_eq k i f hi F U.unop)).toModuleIso
  let e' (F : Sh[S]) :
      ((f₁[i] ⋙ pushforwardWithProperSupport k f).obj F).presheaf ≅
        ((pushforwardWithProperSupport k (i ≫ f)).obj F).presheaf :=
    NatIso.ofComponents (e F) (by intro U V a; ext s : 2; rfl)
  let c (F : Sh[S]) :
      (f₁[i] ⋙ pushforwardWithProperSupport k f).obj F ≅
        (pushforwardWithProperSupport k (i ≫ f)).obj F :=
    { hom := ObjectProperty.homMk (e' F).hom
      inv := ObjectProperty.homMk (e' F).inv
      hom_inv_id := CategoryTheory.Sheaf.hom_ext (e' F).hom_inv_id
      inv_hom_id := CategoryTheory.Sheaf.hom_ext (e' F).inv_hom_id }
  refine NatIso.ofComponents c ?_
  intro F G a
  apply CategoryTheory.Sheaf.hom_ext
  apply NatTrans.ext
  funext U
  apply ConcreteCategory.hom_ext
  intro s
  rfl

/-- The closed-embedding comparison intertwines the inclusions into ordinary direct image. -/
theorem pushforwardWithProperSupportCompClosedEmbeddingIso_inclusion (hi : IsClosedEmbedding i) :
    (pushforwardWithProperSupportCompClosedEmbeddingIso k i f hi).inv ≫
        Functor.whiskerLeft f₁[i] (pushforwardWithProperSupportInclusion k f) =
      pushforwardWithProperSupportInclusion k (i ≫ f) ≫ (pushforwardCompIso k i f).inv := by
  apply NatTrans.ext
  funext F
  apply CategoryTheory.Sheaf.hom_ext
  apply NatTrans.ext
  funext U
  apply ConcreteCategory.hom_ext
  intro s
  rfl

end Underived

variable [HasDerivedCategory (S.Sheaf (ModuleCat.{0} k))]
  [HasDerivedCategory (X.Sheaf (ModuleCat.{0} k))] [HasDerivedCategory (Y.Sheaf (ModuleCat.{0} k))]

/-- The bounded-below right derived functor of direct image with proper support. -/
abbrev pushforwardWithProperSupportPlus (f : X ⟶ Y) :
    DerivedCategory.Plus Sh[X] ⥤ DerivedCategory.Plus Sh[Y] :=
  (pushforwardWithProperSupport k f).rightDerivedFunctorPlus

/-- The derived natural inclusion induced by the inclusion of properly supported sections. -/
def pushforwardWithProperSupportPlusToPushforward (f : X ⟶ Y) :
    pushforwardWithProperSupportPlus k f ⟶ pushforwardPlus k f :=
  (pushforwardWithProperSupportInclusion k f).rightDerivedFunctorPlus

/-- The derived inclusion for a proper map is an isomorphism. -/
def pushforwardWithProperSupportPlusIsoPushforward (f : X ⟶ Y) (hf : IsProperMap f) :
    pushforwardWithProperSupportPlus k f ≅ pushforwardPlus k f where
  hom := pushforwardWithProperSupportPlusToPushforward k f
  inv := (pushforwardWithProperSupportIsoPushforward k f hf).inv.rightDerivedFunctorPlus
  hom_inv_id := by
    change (pushforwardWithProperSupportIsoPushforward k f hf).hom.rightDerivedFunctorPlus ≫
      (pushforwardWithProperSupportIsoPushforward k f hf).inv.rightDerivedFunctorPlus = _
    rw [← NatTrans.rightDerivedFunctorPlus_comp, Iso.hom_inv_id,
      NatTrans.rightDerivedFunctorPlus_id]
  inv_hom_id := by
    change (pushforwardWithProperSupportIsoPushforward k f hf).inv.rightDerivedFunctorPlus ≫
      (pushforwardWithProperSupportIsoPushforward k f hf).hom.rightDerivedFunctorPlus = _
    rw [← NatTrans.rightDerivedFunctorPlus_comp, Iso.inv_hom_id,
      NatTrans.rightDerivedFunctorPlus_id]

section GenericComposition

variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
  [Abelian C] [Abelian D] [Abelian E] [EnoughInjectives C] [EnoughInjectives D]
  [HasDerivedCategory C] [HasDerivedCategory D] [HasDerivedCategory E]
  {F : C ⥤ D} {G G' : D ⥤ E} {H H' : C ⥤ E}
  [F.Additive] [G.Additive] [G'.Additive] [H.Additive] [H'.Additive]

private abbrev derivedCompComparison (e : F ⋙ G ≅ H) :
    H.rightDerivedFunctorPlus ⟶ F.rightDerivedFunctorPlus ⋙ G.rightDerivedFunctorPlus :=
  Functor.natTransOfIsRightDerivedFunctorComp (mapCochainComplexPlusCompIso e)
    DerivedCategory.Plus.Q DerivedCategory.Plus.Q DerivedCategory.Plus.Q
    (CochainComplex.Plus.quasiIso _) F.rightDerivedFunctorPlusUnit
    G.rightDerivedFunctorPlusUnit H.rightDerivedFunctorPlusUnit

private theorem derivedCompComparison_naturality (e : F ⋙ G ≅ H) (d : F ⋙ G' ≅ H')
    (a : G ⟶ G') (b : H ⟶ H')
    (h : e.inv ≫ Functor.whiskerLeft F a = b ≫ d.inv) :
    derivedCompComparison e ≫ Functor.whiskerLeft F.rightDerivedFunctorPlus
      a.rightDerivedFunctorPlus =
      b.rightDerivedFunctorPlus ≫ derivedCompComparison d := by
  apply Functor.rightDerived_ext _ H.rightDerivedFunctorPlusUnit (CochainComplex.Plus.quasiIso _)
  apply NatTrans.ext
  funext K
  let K' := F.mapCochainComplexPlus.obj K
  let r := F.rightDerivedFunctorPlusUnit.app K
  let ec := (mapCochainComplexPlusCompIso e).inv.app K
  let dc := (mapCochainComplexPlusCompIso d).inv.app K
  have hcomp : ec ≫ a.mapCochainComplexPlus.app K' = b.mapCochainComplexPlus.app K ≫ dc := by
    apply (CochainComplex.Plus.ι _).map_injective
    apply HomologicalComplex.hom_ext
    intro n
    exact congrArg (fun t => t.app (K.obj.X n)) h
  change H.rightDerivedFunctorPlusUnit.app K ≫
      (derivedCompComparison e).app (DerivedCategory.Plus.Q.obj K) ≫
      a.rightDerivedFunctorPlus.app (F.rightDerivedFunctorPlus.obj (DerivedCategory.Plus.Q.obj K)) =
    H.rightDerivedFunctorPlusUnit.app K ≫ b.rightDerivedFunctorPlus.app
      (DerivedCategory.Plus.Q.obj K) ≫ (derivedCompComparison d).app (DerivedCategory.Plus.Q.obj K)
  rw [Functor.comp_natTransOfIsRightDerivedFunctorComp_app_assoc,
    b.rightDerivedFunctorPlus_fac_app_assoc, Functor.comp_natTransOfIsRightDerivedFunctorComp_app]
  change DerivedCategory.Plus.Q.map ec ≫ G.rightDerivedFunctorPlusUnit.app K' ≫
      G.rightDerivedFunctorPlus.map r ≫ a.rightDerivedFunctorPlus.app _ =
    DerivedCategory.Plus.Q.map (b.mapCochainComplexPlus.app K) ≫ DerivedCategory.Plus.Q.map dc ≫
      G'.rightDerivedFunctorPlusUnit.app K' ≫ G'.rightDerivedFunctorPlus.map r
  rw [a.rightDerivedFunctorPlus.naturality, a.rightDerivedFunctorPlus_fac_app_assoc,
    ← Functor.map_comp_assoc, ← Functor.map_comp_assoc, hcomp]

end GenericComposition

section Composition

variable (i : S ⟶ X) (f : X ⟶ Y) (hi : IsClosedEmbedding i)

private def pushforwardWithProperSupportPlusCompClosedEmbedding :
    pushforwardWithProperSupportPlus k (i ≫ f) ⟶
      pushforwardPlus k i ⋙ pushforwardWithProperSupportPlus k f :=
  Functor.natTransOfIsRightDerivedFunctorComp
    (mapCochainComplexPlusCompIso (pushforwardWithProperSupportCompClosedEmbeddingIso k i f hi))
    DerivedCategory.Plus.Q DerivedCategory.Plus.Q DerivedCategory.Plus.Q
    (CochainComplex.Plus.quasiIso _)
    (f₁[i]).rightDerivedFunctorPlusUnit
    (pushforwardWithProperSupport k f).rightDerivedFunctorPlusUnit
    (pushforwardWithProperSupport k (i ≫ f)).rightDerivedFunctorPlusUnit

private theorem isIso_rightDerivedComp_of_preservesInjectives
    {C D E : Type*} [Category* C] [Category* D] [Category* E]
    [Abelian C] [Abelian D] [Abelian E] [EnoughInjectives C] [EnoughInjectives D]
    [HasDerivedCategory C] [HasDerivedCategory D] [HasDerivedCategory E]
    (F : C ⥤ D) (G : D ⥤ E) (H : C ⥤ E) [F.Additive] [G.Additive] [H.Additive]
    (c : F ⋙ G ≅ H) (hF : ∀ J : C, Injective J → Injective (F.obj J)) :
    IsIso (Functor.natTransOfIsRightDerivedFunctorComp
      (mapCochainComplexPlusCompIso c)
      DerivedCategory.Plus.Q DerivedCategory.Plus.Q DerivedCategory.Plus.Q
      (CochainComplex.Plus.quasiIso _) F.rightDerivedFunctorPlusUnit
      G.rightDerivedFunctorPlusUnit H.rightDerivedFunctorPlusUnit) := by
  let t := Functor.natTransOfIsRightDerivedFunctorComp
    (mapCochainComplexPlusCompIso c)
    DerivedCategory.Plus.Q DerivedCategory.Plus.Q DerivedCategory.Plus.Q
    (CochainComplex.Plus.quasiIso _) F.rightDerivedFunctorPlusUnit
    G.rightDerivedFunctorPlusUnit H.rightDerivedFunctorPlusUnit
  change IsIso t
  rw [NatTrans.isIso_iff_isIso_app]
  intro A
  obtain ⟨n, hn⟩ := A.property
  have : A.IsGE n := (A.isGE_ι_obj_iff n).1 hn
  obtain ⟨L, _, ⟨e⟩⟩ := DerivedCategory.Plus.exists_injective_nonempty_iso A n
  refine (NatTrans.isIso_app_iff_of_iso t e).mp ?_
  let K := (InjectiveObject.ι C).mapCochainComplexPlus.obj L
  have h₁ : ∀ m, Injective (K.obj.X m) := fun m => (L.obj.X m).property
  have h₂ : ∀ m, Injective ((F.mapCochainComplexPlus.obj K).obj.X m) :=
    fun m => hF (K.obj.X m) (h₁ m)
  exact Functor.isIso_natTransOfIsRightDerivedFunctorComp_app
    (mapCochainComplexPlusCompIso c)
    DerivedCategory.Plus.Q DerivedCategory.Plus.Q DerivedCategory.Plus.Q
    (CochainComplex.Plus.quasiIso _) F.rightDerivedFunctorPlusUnit
    G.rightDerivedFunctorPlusUnit H.rightDerivedFunctorPlusUnit K
    (isIso_rightDerivedFunctorPlusUnit_app_of_injective H K)
    (isIso_rightDerivedFunctorPlusUnit_app_of_injective F K)
    (isIso_rightDerivedFunctorPlusUnit_app_of_injective G (F.mapCochainComplexPlus.obj K))

private theorem isIso_pushforwardWithProperSupportPlusCompClosedEmbedding :
    IsIso (pushforwardWithProperSupportPlusCompClosedEmbedding k i f hi) :=
  isIso_rightDerivedComp_of_preservesInjectives f₁[i] (pushforwardWithProperSupport k f)
    (pushforwardWithProperSupport k (i ≫ f))
    (pushforwardWithProperSupportCompClosedEmbeddingIso k i f hi)
    (fun J hJ => by
      letI := hJ
      exact Injective.injective_of_adjoint (TopCat.Sheaf.pullbackPushforwardAdjunction _ i) J)

/-- The derived composition of proper-support direct image with closed direct image. -/
def pushforwardWithProperSupportPlusCompClosedEmbeddingIso :
    pushforwardWithProperSupportPlus k (i ≫ f) ≅
      pushforwardPlus k i ⋙ pushforwardWithProperSupportPlus k f :=
  @asIso _ _ _ _ _ (isIso_pushforwardWithProperSupportPlusCompClosedEmbedding k i f hi)

/-- The closed-embedding composition commutes with the canonical derived inclusions. -/
theorem pushforwardWithProperSupportPlusCompClosedEmbeddingIso_inclusion :
    (pushforwardWithProperSupportPlusCompClosedEmbeddingIso k i f hi).hom ≫
        Functor.whiskerLeft (pushforwardPlus k i)
          (pushforwardWithProperSupportPlusToPushforward k f) =
      pushforwardWithProperSupportPlusToPushforward k (i ≫ f) ≫
        (pushforwardPlusCompIso k i f).hom := by
  apply derivedCompComparison_naturality
    (pushforwardWithProperSupportCompClosedEmbeddingIso k i f hi) (pushforwardCompIso k i f)
  exact pushforwardWithProperSupportCompClosedEmbeddingIso_inclusion k i f hi

include hi in
/-- When the composite with a closed embedding is proper, the derived inclusion is
invertible on the derived direct image along that embedding. -/
theorem isIso_pushforwardWithProperSupportPlusToPushforward_app_pushforwardPlus
    (hf : IsProperMap (i ≫ f)) (F : DerivedCategory.Plus Sh[S]) :
    IsIso ((pushforwardWithProperSupportPlusToPushforward k f).app
      ((pushforwardPlus k i).obj F)) := by
  let c := pushforwardWithProperSupportPlusCompClosedEmbeddingIso k i f hi
  let e := pushforwardWithProperSupportPlusIsoPushforward k (i ≫ f) hf
  let d := pushforwardPlusCompIso k i f
  have h : c.hom.app F ≫
      (pushforwardWithProperSupportPlusToPushforward k f).app ((pushforwardPlus k i).obj F) =
      e.hom.app F ≫ d.hom.app F :=
    congrArg (fun a => a.app F)
      (pushforwardWithProperSupportPlusCompClosedEmbeddingIso_inclusion k i f hi)
  exact IsIso.of_isIso_fac_left h

end Composition

section ClosedSupport

variable (i : S ⟶ X) (hi : IsClosedEmbedding i)
include hi

omit [HasDerivedCategory (S.Sheaf (ModuleCat.{0} k))]
  [HasDerivedCategory (X.Sheaf (ModuleCat.{0} k))] in
private theorem isIso_sheafUnit_of_closedSupport (F : Sh[X])
    (hF : ∀ x ∉ Set.range i, IsZero (F.presheaf.stalk x)) :
    IsIso ((TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{0} k) i).unit.app F) := by
  let a := (TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{0} k) i).unit.app F
  refine (TopCat.Presheaf.isIso_iff_stalkFunctor_map_iso a).mpr fun x => ?_
  by_cases hx : x ∈ Set.range i
  · obtain ⟨z, rfl⟩ := hx
    let E := (TopCat.Sheaf.pullback (ModuleCat.{0} k) i).obj F
    let c := (stalkPushforwardNatIso k hi.isEmbedding z).app E
    let d := stalkPullbackSheafIso k i F z
    let G := stalkFunctor (ModuleCat.{0} k) (i z)
    have h : G.map a.hom ≫ c.hom = d.hom := by
      apply ConcreteCategory.hom_ext
      intro t
      obtain ⟨U, hU, s, rfl⟩ := F.presheaf.exists_germ_eq t
      have he := stalkFunctor_map_germ_apply U (i z) hU a.hom s
      refine (congrArg c.hom he).trans ?_
      refine (ConcreteCategory.congr_hom
        (TopCat.Presheaf.stalkPushforward_germ (ModuleCat.{0} k) i E.presheaf U z hU) _).trans ?_
      exact (stalkPullbackSheafIso_unit k i F U z hU s).symm
    have : IsIso (G.map a.hom ≫ c.hom) := h.symm ▸ d.isIso_hom
    have : IsIso c.hom := c.isIso_hom
    exact @IsIso.of_isIso_comp_right _ _ _ _ _ (G.map a.hom) c.hom c.isIso_hom inferInstance
  · exact isIso_of_source_target_iso_zero _
      (hF x hx).isoZero (isZero_stalk_pushforward_of_notMem_range k hi.isClosed_range hx _).isoZero

/-- Every cohomology stalk of a bounded-below direct image along a closed embedding
vanishes outside the image. -/
theorem isZero_stalk_homology_pushforwardPlus_of_notMem_range (G : DerivedCategory.Plus Sh[S])
    (n : ℤ) {x : X} (hx : x ∉ Set.range i) :
    IsZero (((DerivedCategory.Plus.homologyFunctor _ n).obj
      ((pushforwardPlus k i).obj G)).presheaf.stalk x) := by
  let R := f₁[i]
  let stalk := TopCat.Sheaf.forget (ModuleCat.{0} k) X ⋙ stalkFunctor (ModuleCat.{0} k) x
  let := preservesFiniteColimits_pushforward_of_isClosedEmbedding k hi
  obtain ⟨e⟩ := nonempty_homology_rightDerivedFunctorPlus_of_exact R G n
  exact (isZero_stalk_pushforward_of_notMem_range k hi.isClosed_range hx _).of_iso
    (stalk.mapIso e)

/-- Cohomology supported in the closed image makes the derived restriction unit invertible. -/
theorem isIso_derivedUnit_of_closedSupport (G : DerivedCategory.Plus Sh[X])
    (hG : ∀ (n : ℤ) (x : X), x ∉ Set.range i →
      IsZero (((DerivedCategory.Plus.homologyFunctor _ n).obj G).presheaf.stalk x)) :
    IsIso ((derivedUnit k i).app G) := by
  let P := TopCat.Sheaf.pullback (ModuleCat.{0} k) i
  let R := f₁[i]
  let a := (TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{0} k) i).unit
  have : PreservesFiniteColimits R := preservesFiniteColimits_pushforward_of_isClosedEmbedding k hi
  have := Localization.essSurj (DerivedCategory.Plus.Q (C := Sh[X]))
    (CochainComplex.Plus.quasiIso _)
  let e := DerivedCategory.Plus.Q.objObjPreimageIso G
  let K := DerivedCategory.Plus.Q.objPreimage G
  have hK (n : ℤ) (x : X) (hx : x ∉ Set.range i) :
      IsZero ((K.obj.homology n).presheaf.stalk x) := by
    let eH := (DerivedCategory.homologyFunctorFactors Sh[X] n).app K.obj
    let H := DerivedCategory.Plus.homologyFunctor Sh[X] n
    exact (hG n x hx).of_iso
      ((TopCat.Sheaf.forget (ModuleCat.{0} k) X ⋙ stalkFunctor (ModuleCat.{0} k) x).mapIso
        ((H.mapIso e).symm ≪≫ eH).symm)
  rw [← NatTrans.isIso_app_iff_of_iso _ e]
  erw [derivedUnit_app_Q]
  suffices hquasi : QuasiIso ((unitCochain k i).app K).hom by
    have : IsIso (DerivedCategory.Plus.Q.map ((unitCochain k i).app K)) :=
      Localization.inverts DerivedCategory.Plus.Q (CochainComplex.Plus.quasiIso _) _
        ((CochainComplex.Plus.quasiIso_iff _ _).2 hquasi)
    infer_instance
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  let C := K.obj.sc n
  have hn : IsIso (a.app C.homology) := isIso_sheafUnit_of_closedSupport k i hi _ (hK n)
  change IsIso (ShortComplex.homologyMap (C.mapNatTrans a))
  rw [ShortComplex.homologyMap_mapNatTrans]
  infer_instance

/-- The actual derived inclusion is invertible when all cohomology stalks are supported
in a common closed subspace proper over the target. -/
theorem isIso_pushforwardWithProperSupportPlusToPushforward_of_closedSupport
    (f : X ⟶ Y) (hf : IsProperMap (i ≫ f)) (G : DerivedCategory.Plus Sh[X])
    (hG : ∀ (n : ℤ) (x : X), x ∉ Set.range i →
      IsZero (((DerivedCategory.Plus.homologyFunctor _ n).obj G).presheaf.stalk x)) :
    IsIso ((pushforwardWithProperSupportPlusToPushforward k f).app G) := by
  have hu := isIso_derivedUnit_of_closedSupport k i hi G hG
  let F := (pullbackPlus k i).obj G
  let e : G ≅ (pushforwardPlus k i).obj F := asIso ((derivedUnit k i).app G)
  exact (NatTrans.isIso_app_iff_of_iso (pushforwardWithProperSupportPlusToPushforward k f) e).mpr
    (isIso_pushforwardWithProperSupportPlusToPushforward_app_pushforwardPlus k i f hi hf F)

end ClosedSupport

end TDA.Sheaf
