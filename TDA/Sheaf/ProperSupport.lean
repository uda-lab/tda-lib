import Mathlib.Topology.LocalAtTarget
import TDA.Sheaf.FlasqueAcyclic
import TDA.Sheaf.OpenExtensionByZero

/-!
# Direct image with proper support

A section over the preimage of an open set has proper support when the map from
its nonzero germ locus to that open set is proper. These sections form a left
exact direct image functor, with a natural inclusion into ordinary direct image.
-/

set_option autoImplicit false

noncomputable section

open CategoryTheory Limits Opposite Set TopologicalSpace Topology
open TopCat.Presheaf

namespace TDA.Sheaf

variable (k : Type) [Ring k] {X Y : TopCat.{0}}

set_option quotPrecheck false in
local notation "Sh[" X "]" => TopologicalSheaf (ModuleCat.{0} k) X

set_option quotPrecheck false in
local notation "f₁" => TopologicalSheaf.pushforward (ModuleCat.{0} k)

set_option quotPrecheck false in
local notation "pre[" f ", " U "]" => (Opens.map f).obj U

/-- The locus of nonzero germs of a section, in the relative topology of its domain. -/
def sectionGermSupport (F : Sh[X]) (V : Opens X) (s : F.presheaf.obj (op V)) : Set V :=
  {x | F.presheaf.germ V x x.property s ≠ 0}

/-- Zero germs persist on a neighbourhood, so the relative germ support is closed. -/
theorem isClosed_sectionGermSupport (F : Sh[X]) (V : Opens X)
    (s : F.presheaf.obj (op V)) : IsClosed (sectionGermSupport k F V s) := by
  refine IsClosed.mk (isOpen_iff_mem_nhds.mpr ?_)
  intro x hx
  have hz : F.presheaf.germ V x x.property s = F.presheaf.germ V x x.property 0 := by
    rw [map_zero]
    exact not_not.mp hx
  obtain ⟨W, hxW, i, j, h⟩ := F.presheaf.germ_eq x x.property x.property s 0 hz
  rw [map_zero] at h
  refine Filter.mem_of_superset ((W.isOpen.preimage continuous_subtype_val).mem_nhds hxW)
    fun y hy => ?_
  change ¬ F.presheaf.germ V y y.property s ≠ 0
  rw [← F.presheaf.germ_res_apply i y hy s, h, map_zero, not_not]

/-- Restriction pulls the germ support back along the open inclusion. -/
theorem sectionGermSupport_res (F : Sh[X]) {V W : Opens X} (i : W ⟶ V)
    (s : F.presheaf.obj (op V)) :
    sectionGermSupport k F W (F.presheaf.map i.op s) =
      (fun x : W => (⟨x, leOfHom i x.property⟩ : V)) ⁻¹' sectionGermSupport k F V s := by
  ext x
  change (F.presheaf.germ W x x.property (F.presheaf.map i.op s) ≠ 0) ↔
    (F.presheaf.germ V x (leOfHom i x.property) s ≠ 0)
  rw [F.presheaf.germ_res_apply]

private theorem isProperMap_restrict_subset {A B : Type*}
    [TopologicalSpace A] [TopologicalSpace B] {g : A → B} {S T : Set A}
    (hT : IsProperMap fun x : T => g x) (hS : IsClosed S) (hST : S ⊆ T) :
    IsProperMap fun x : S => g x := by
  have he : IsEmbedding (Set.inclusion hST) :=
    IsEmbedding.subtypeVal.of_comp_iff.mp IsEmbedding.subtypeVal
  have hr : range (Set.inclusion hST) = Subtype.val ⁻¹' S := by
    ext x
    exact ⟨fun ⟨y, hy⟩ => hy ▸ y.property, fun hx => ⟨⟨x, hx⟩, rfl⟩⟩
  exact hT.comp (IsClosedEmbedding.mk he (hr ▸ hS.preimage continuous_subtype_val)).isProperMap

private theorem isProperMap_of_union {A B : Type*}
    [TopologicalSpace A] [TopologicalSpace B] {g : A → B} (hg : Continuous g)
    {S T : Set A} (hS : IsProperMap fun x : S => g x) (hT : IsProperMap fun x : T => g x) :
    IsProperMap fun x : (S ∪ T : Set A) => g x := by
  let i : S → (S ∪ T : Set A) := Set.inclusion subset_union_left
  let j : T → (S ∪ T : Set A) := Set.inclusion subset_union_right
  let q : (S ∪ T : Set A) → B := fun x => g x
  have hi : Continuous i := continuous_subtype_val.subtype_mk _
  have hj : Continuous j := continuous_subtype_val.subtype_mk _
  have himage (D : Set (S ∪ T : Set A)) : q '' D =
      (q ∘ i) '' (i ⁻¹' D) ∪ (q ∘ j) '' (j ⁻¹' D) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      rcases x.property with h | h
      · exact Or.inl ⟨⟨x, h⟩, hx, rfl⟩
      · exact Or.inr ⟨⟨x, h⟩, hx, rfl⟩
    · rintro (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
      · exact ⟨i x, hx, rfl⟩
      · exact ⟨j x, hx, rfl⟩
  refine isProperMap_iff_isClosedMap_and_compact_fibers.mpr
    ⟨hg.comp continuous_subtype_val, ?_, fun y => ?_⟩
  · intro D hD
    rw [himage]
    exact (hS.isClosedMap _ (hD.preimage hi)).union (hT.isClosedMap _ (hD.preimage hj))
  · have hfibre : q ⁻¹' {y} =
        i '' ((q ∘ i) ⁻¹' {y}) ∪ j '' ((q ∘ j) ⁻¹' {y}) := by
      ext x
      constructor
      · intro hx
        rcases x.property with h | h
        · exact Or.inl ⟨⟨x, h⟩, hx, rfl⟩
        · exact Or.inr ⟨⟨x, h⟩, hx, rfl⟩
      · rintro (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩) <;> exact hx
    rw [hfibre]
    exact ((hS.isCompact_preimage isCompact_singleton).image hi).union
      ((hT.isCompact_preimage isCompact_singleton).image hj)

private theorem isProperMap_of_openCover {A B J : Type*}
    [TopologicalSpace A] [TopologicalSpace B] {g : A → B} (hg : Continuous g)
    {W : J → Opens B} (hW : IsOpenCover W)
    (h : ∀ j, IsProperMap ((W j : Set B).restrictPreimage g)) : IsProperMap g := by
  refine isProperMap_iff_isClosedMap_and_compact_fibers.mpr
    ⟨hg, hW.isClosedMap_iff_restrictPreimage.mpr (fun j => (h j).isClosedMap), fun y => ?_⟩
  obtain ⟨j, hy⟩ := hW.exists_mem y
  have hc := (h j).isCompact_preimage (isCompact_singleton (x := (⟨y, hy⟩ : W j)))
  rw [IsEmbedding.subtypeVal.isCompact_iff, image_val_preimage_restrictPreimage,
    image_singleton] at hc
  exact hc

variable (f : X ⟶ Y)

private abbrev restrictedMap (U : Opens Y) : pre[f, U] → U :=
  (U : Set Y).restrictPreimage f

private theorem continuous_restrictedMap (U : Opens Y) : Continuous (restrictedMap f U) :=
  f.hom.continuous.restrictPreimage

private abbrev supportMap (F : Sh[X]) (U : Opens Y)
    (s : ((f₁ f).obj F).presheaf.obj (op U)) :
    sectionGermSupport k F pre[f, U] s → U :=
  fun x => restrictedMap f U x

/-- Sections whose relative germ support maps properly to the target open. -/
def properSupportSections (F : Sh[X]) (U : Opens Y) :
    Submodule k (((f₁ f).obj F).presheaf.obj (op U)) where
  carrier := {s | IsProperMap (supportMap k f F U s)}
  zero_mem' := by
    have he : sectionGermSupport k F pre[f, U] 0 = ∅ := by
      ext x
      simp [sectionGermSupport]
    change IsProperMap (fun x : sectionGermSupport k F pre[f, U] 0 => restrictedMap f U x)
    rw [he]
    exact isProperMap_iff_isClosedMap_and_compact_fibers.mpr
      ⟨(continuous_restrictedMap f U).comp continuous_subtype_val,
        fun s _ => by simp [Set.eq_empty_of_isEmpty s],
        fun _ => by convert isCompact_empty using 1; exact Set.eq_empty_of_isEmpty _⟩
  add_mem' := by
    intro s t hs ht
    have hsub : sectionGermSupport k F pre[f, U] (s + t) ⊆
        sectionGermSupport k F pre[f, U] s ∪ sectionGermSupport k F pre[f, U] t := by
      intro x hx
      change (F.presheaf.germ _ x x.property
        ((s : F.presheaf.obj (op pre[f, U])) + t) ≠ 0) at hx
      by_cases hsx : F.presheaf.germ _ x x.property s = 0
      · right
        intro htx
        exact hx (by erw [map_add, hsx, htx, add_zero])
      · exact Or.inl hsx
    exact isProperMap_restrict_subset
      (isProperMap_of_union (continuous_restrictedMap f U) hs ht)
      (isClosed_sectionGermSupport k F _ _) hsub
  smul_mem' := by
    intro a s hs
    refine isProperMap_restrict_subset hs (isClosed_sectionGermSupport k F _ _) ?_
    intro x hx h
    change (F.presheaf.germ _ x x.property
      (a • (s : F.presheaf.obj (op pre[f, U]))) ≠ 0) at hx
    exact hx (by
      erw [(F.presheaf.germ _ x x.property).hom.map_smul, h, smul_zero])

/-- Membership in the submodule is properness of the map from the germ support. -/
theorem mem_properSupportSections_iff (F : Sh[X]) (U : Opens Y)
    (s : ((f₁ f).obj F).presheaf.obj (op U)) :
    s ∈ properSupportSections k f F U ↔
      IsProperMap (fun x : sectionGermSupport k F pre[f, U] s =>
        (⟨f x.val.val, x.val.property⟩ : U)) :=
  Iff.rfl

private def relativeOpen {U : Opens Y} (V : Opens Y) : Opens U :=
  ⟨Subtype.val ⁻¹' (V : Set Y), V.isOpen.preimage continuous_subtype_val⟩

private def relativeOpenHomeomorph {U V : Opens Y} (i : V ⟶ U) :
    V ≃ₜ relativeOpen V (U := U) where
  toFun y := ⟨⟨y, leOfHom i y.property⟩, y.property⟩
  invFun y := ⟨y.val.val, y.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
  continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _

private def restrictionSupportHomeomorph (F : Sh[X]) {U V : Opens Y} (i : V ⟶ U)
    (s : F.presheaf.obj (op pre[f, U])) :
    sectionGermSupport k F pre[f, V] (F.presheaf.map ((Opens.map f).map i).op s) ≃ₜ
      (supportMap k f F U s ⁻¹' ((relativeOpen V (U := U)) : Set U)) := by
  let S := sectionGermSupport k F pre[f, V] (F.presheaf.map ((Opens.map f).map i).op s)
  let T := supportMap k f F U s ⁻¹' ((relativeOpen V (U := U)) : Set U)
  have h (x : pre[f, V]) : x ∈ S ↔
      (⟨x.val, leOfHom i x.property⟩ : pre[f, U]) ∈ sectionGermSupport k F pre[f, U] s :=
    Set.ext_iff.mp (sectionGermSupport_res k F ((Opens.map f).map i) s) x
  let forward (x : S) : T :=
    ⟨⟨⟨x.val.val, leOfHom i x.val.property⟩, (h x.val).mp x.property⟩, x.val.property⟩
  let inverse (x : T) : S :=
    ⟨⟨x.val.val.val, x.property⟩, (h ⟨x.val.val.val, x.property⟩).mpr x.val.property⟩
  refine
    { toFun := forward
      invFun := inverse
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := ?_
      continuous_invFun := ?_ }
  · exact ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _).subtype_mk _
      |>.subtype_mk _
  · exact ((continuous_subtype_val.comp
      (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _).subtype_mk _

private theorem isProperMap_support_res_iff (F : Sh[X]) {U V : Opens Y} (i : V ⟶ U)
    (s : ((f₁ f).obj F).presheaf.obj (op U)) :
    (((f₁ f).obj F).presheaf.map i.op s) ∈ properSupportSections k f F V ↔
      IsProperMap (((relativeOpen V (U := U)) : Set U).restrictPreimage
        (supportMap k f F U s)) := by
  let e := restrictionSupportHomeomorph k f F i s
  let d := relativeOpenHomeomorph i
  constructor
  · intro h
    exact d.isProperMap.comp (h.comp e.symm.isProperMap)
  · intro h
    exact d.symm.isProperMap.comp (h.comp e.isProperMap)

/-- Restricting a properly supported section to a smaller open preserves proper support. -/
theorem res_mem_properSupportSections (F : Sh[X]) {U V : Opens Y} (i : V ⟶ U)
    {s : ((f₁ f).obj F).presheaf.obj (op U)} (hs : s ∈ properSupportSections k f F U) :
    ((f₁ f).obj F).presheaf.map i.op s ∈ properSupportSections k f F V :=
  (isProperMap_support_res_iff k f F i s).mpr
    (IsProperMap.restrictPreimage hs ((relativeOpen V (U := U)) : Set U))

private def properSupportPresheaf (F : Sh[X]) : Y.Presheaf (ModuleCat.{0} k) where
  obj U := ModuleCat.of k (properSupportSections k f F U.unop)
  map i := ModuleCat.ofHom
    ((((f₁ f).obj F).presheaf.map i).hom.comp
      (properSupportSections k f F _).subtype |>.codRestrict (properSupportSections k f F _)
      fun s => res_mem_properSupportSections k f F i.unop s.property)
  map_id U := by
    ext s : 2
    apply Subtype.ext
    change (((f₁ f).obj F).presheaf.map (𝟙 U)) s.val = s.val
    rw [((f₁ f).obj F).presheaf.map_id]
    rfl
  map_comp i j := by
    ext s : 2
    apply Subtype.ext
    change (((f₁ f).obj F).presheaf.map (i ≫ j)) s.val =
      (((f₁ f).obj F).presheaf.map j) ((((f₁ f).obj F).presheaf.map i) s.val)
    rw [((f₁ f).obj F).presheaf.map_comp]
    rfl

private theorem isSheaf_properSupportPresheaf (F : Sh[X]) :
    (properSupportPresheaf k f F).IsSheaf := by
  apply (isSheaf_iff_isSheafUniqueGluing _).2
  intro J V sf hsf
  let G := (f₁ f).obj F
  obtain ⟨s, hs, huniq⟩ := IsSheaf.isSheafUniqueGluing G.property V (fun j => (sf j).val)
    (fun i j => congrArg Subtype.val (hsf i j))
  let U := iSup V
  have hcover : IsOpenCover (fun j => relativeOpen (V j) (U := U)) := by
    apply IsOpenCover.mk
    apply top_unique
    intro x _
    obtain ⟨j, hj⟩ := Opens.mem_iSup.mp x.property
    exact Opens.mem_iSup.mpr ⟨j, hj⟩
  have hp : s ∈ properSupportSections k f F U := by
    apply isProperMap_of_openCover
      ((continuous_restrictedMap f U).comp continuous_subtype_val) hcover
    intro j
    apply (isProperMap_support_res_iff k f F (Opens.leSupr V j) s).mp
    exact (hs j).symm ▸ (sf j).property
  exact ⟨⟨s, hp⟩, fun j => Subtype.ext (hs j),
    fun t ht => Subtype.ext (huniq t.val fun j => congrArg Subtype.val (ht j))⟩

private def properSupportSheaf (F : Sh[X]) : Sh[Y] :=
  ⟨properSupportPresheaf k f F, isSheaf_properSupportPresheaf k f F⟩

private theorem support_map_subset {F G : Sh[X]} (a : F ⟶ G) (V : Opens X)
    (s : F.presheaf.obj (op V)) :
    sectionGermSupport k G V (a.hom.app (op V) s) ⊆ sectionGermSupport k F V s := by
  intro x hx h
  apply hx
  rw [← stalkFunctor_map_germ_apply V x x.property a.hom, h]
  exact ((stalkFunctor (ModuleCat.{0} k) x.val).map a.hom).hom.map_zero

private def properSupportMap {F G : Sh[X]} (a : F ⟶ G) :
    properSupportSheaf k f F ⟶ properSupportSheaf k f G where
  hom :=
    { app := fun U => ModuleCat.ofHom
        ((((f₁ f).map a).hom.app U).hom.comp (properSupportSections k f F U.unop).subtype
          |>.codRestrict (properSupportSections k f G U.unop) fun s =>
            isProperMap_restrict_subset s.property (isClosed_sectionGermSupport k G _ _)
              (support_map_subset k a _ s.val))
      naturality := fun U V i => by
        ext s : 2
        exact Subtype.ext (ConcreteCategory.congr_hom (((f₁ f).map a).hom.naturality i) s.val) }

/-- The direct image functor whose sections have proper relative germ support. -/
def pushforwardWithProperSupport : Sh[X] ⥤ Sh[Y] where
  obj := properSupportSheaf k f
  map := properSupportMap k f
  map_id F := by
    apply CategoryTheory.Sheaf.hom_ext
    apply NatTrans.ext
    funext U
    apply ConcreteCategory.hom_ext
    intro s
    apply Subtype.ext
    change ((f₁ f).map (𝟙 F)).hom.app U s.val = s.val
    rw [(f₁ f).map_id]
    rfl
  map_comp a b := by
    apply CategoryTheory.Sheaf.hom_ext
    apply NatTrans.ext
    funext U
    apply ConcreteCategory.hom_ext
    intro s
    apply Subtype.ext
    change ((f₁ f).map (a ≫ b)).hom.app U s.val =
      ((f₁ f).map b).hom.app U (((f₁ f).map a).hom.app U s.val)
    rw [(f₁ f).map_comp]
    rfl

/-- Sections of the proper-support direct image identify with the submodule of such sections. -/
def pushforwardWithProperSupportSectionsIso (F : Sh[X]) (U : Opens Y) :
    ((pushforwardWithProperSupport k f).obj F).presheaf.obj (op U) ≅
      ModuleCat.of k (properSupportSections k f F U) := Iso.refl _

/-- Forgetting the support condition gives a natural inclusion into ordinary direct image. -/
def pushforwardWithProperSupportInclusion : pushforwardWithProperSupport k f ⟶ f₁ f where
  app F := ObjectProperty.homMk
    { app := fun U => ModuleCat.ofHom (properSupportSections k f F U.unop).subtype
      naturality := fun U V i => by ext s : 2; rfl }
  naturality F G a := by
    apply CategoryTheory.Sheaf.hom_ext
    apply NatTrans.ext
    funext U
    apply ConcreteCategory.hom_ext
    intro s
    rfl

/-- The direct image with proper support is additive. -/
instance pushforwardWithProperSupport_additive : (pushforwardWithProperSupport k f).Additive where
  map_add {F G} a b := by
    apply CategoryTheory.Sheaf.hom_ext
    apply NatTrans.ext
    funext U
    apply ConcreteCategory.hom_ext
    intro s
    apply Subtype.ext
    change ((f₁ f).map (a + b)).hom.app U s.val =
      ((f₁ f).map a).hom.app U s.val + ((f₁ f).map b).hom.app U s.val
    rw [Functor.map_add]
    rfl

private theorem support_map_eq_of_mono {F G : Sh[X]} (a : F ⟶ G) [Mono a] (V : Opens X)
    (s : F.presheaf.obj (op V)) :
    sectionGermSupport k G V (a.hom.app (op V) s) = sectionGermSupport k F V s := by
  refine Set.Subset.antisymm (support_map_subset k a V s) ?_
  intro x hx ha
  apply hx
  let E := TopologicalSheaf.forget (ModuleCat.{0} k) X ⋙ stalkFunctor (ModuleCat.{0} k) x.val
  have hm : Mono (E.map a) := Functor.map_mono E a
  apply (ModuleCat.mono_iff_injective _).mp hm
  change ((stalkFunctor (ModuleCat.{0} k) x.val).map a.hom)
    (F.presheaf.germ V x x.property s) = _
  exact (stalkFunctor_map_germ_apply V x x.property a.hom s).trans
    (ha.trans (E.map a).hom.map_zero.symm)

/-- The direct image with proper support preserves finite limits. -/
instance pushforwardWithProperSupport_preservesFiniteLimits :
    PreservesFiniteLimits (pushforwardWithProperSupport k f) := by
  let P := pushforwardWithProperSupport k f
  change PreservesFiniteLimits P
  apply ((Functor.preservesFiniteLimits_tfae P).out 2 4).mp
  rintro S ⟨he, hm⟩
  let T := S.map P
  have hinj (U : (Opens Y)ᵒᵖ) : Function.Injective (T.f.hom.app U) := by
    let E := TopologicalSheaf.forget (ModuleCat.{0} k) X
    have hmono : Mono (E.map S.f) := Functor.map_mono E S.f
    have hmono' := (NatTrans.mono_iff_mono_app (E.map S.f)).mp hmono (op pre[f, U.unop])
    intro s t h
    apply Subtype.ext
    exact (ModuleCat.mono_iff_injective _).mp hmono' (congrArg Subtype.val h)
  refine ⟨?_, ?_⟩
  · refine (TopCat.Sheaf.exact_iff_stalkFunctor_map_exact T).2 ?_
    intro y
    rw [ShortComplex.moduleCat_exact_iff]
    intro t ht
    obtain ⟨U, hy, s, rfl⟩ := T.X₂.presheaf.exists_germ_eq t
    change ((stalkFunctor (ModuleCat.{0} k) y).map T.g.hom) _ = 0 at ht
    have ht' := (stalkFunctor_map_germ_apply U y hy T.g.hom s).symm.trans
      (ht.trans (T.X₃.presheaf.germ U y hy).hom.map_zero.symm)
    obtain ⟨V, hyV, i, j, hV⟩ :=
      T.X₃.presheaf.germ_eq y hy hy _ 0 ht'
    rw [map_zero] at hV
    let sV := T.X₂.presheaf.map i.op s
    have hz : T.g.hom.app (op V) sV = 0 :=
      (ConcreteCategory.congr_hom (T.g.hom.naturality i.op) s).trans hV
    obtain ⟨r, hr⟩ := sections_exact_of_left_exact (U := pre[f, V])
      he sV.val (congrArg Subtype.val hz)
    have hp : r ∈ properSupportSections k f S.X₁ V := by
      change IsProperMap (supportMap k f S.X₁ V r)
      have hS := (support_map_eq_of_mono k S.f pre[f, V] r).symm
      rw [hr] at hS
      let proper (Z : Set pre[f, V]) := IsProperMap (fun x : Z => restrictedMap f V x)
      have hsV : proper (sectionGermSupport k S.X₂ pre[f, V] sV.val) := sV.property
      exact Eq.mp (congrArg proper hS.symm) hsV
    refine ⟨T.X₁.presheaf.germ V y hyV ⟨r, hp⟩, ?_⟩
    change ((stalkFunctor (ModuleCat.{0} k) y).map T.f.hom) _ = _
    have hfs : T.f.hom.app (op V) ⟨r, hp⟩ = sV := Subtype.ext hr
    exact (stalkFunctor_map_germ_apply V y hyV T.f.hom ⟨r, hp⟩).trans
      ((congrArg (T.X₂.presheaf.germ V y hyV) hfs).trans
        (T.X₂.presheaf.germ_res_apply i y hyV s))
  · apply (TopologicalSheaf.forget (ModuleCat.{0} k) Y).mono_of_mono_map
    change Mono T.f.hom
    exact (NatTrans.mono_iff_mono_app _).mpr fun U =>
      (ModuleCat.mono_iff_injective _).mpr (hinj U)

/-- Every section of the direct image of a proper map has proper support. -/
theorem mem_properSupportSections_of_isProperMap (hf : IsProperMap f) (F : Sh[X]) (U : Opens Y)
    (s : ((f₁ f).obj F).presheaf.obj (op U)) : s ∈ properSupportSections k f F U :=
  (hf.restrictPreimage (U : Set Y)).restrict (isClosed_sectionGermSupport k F _ _)

/-- For a proper map the natural inclusion into the ordinary direct image is an isomorphism. -/
def pushforwardWithProperSupportIsoPushforward (hf : IsProperMap f) :
    pushforwardWithProperSupport k f ≅ f₁ f := by
  let a := pushforwardWithProperSupportInclusion k f
  have : IsIso a := (NatTrans.isIso_iff_isIso_app _).mpr fun F => by
    have : IsIso ((TopologicalSheaf.forget (ModuleCat.{0} k) Y).map (a.app F)) :=
      (NatTrans.isIso_iff_isIso_app (a.app F).hom).mpr fun U =>
      (ConcreteCategory.isIso_iff_bijective _).mpr ⟨Subtype.val_injective,
        fun s => ⟨⟨s, mem_properSupportSections_of_isProperMap k f hf F U.unop s⟩, rfl⟩⟩
    exact isIso_of_reflects_iso _ (TopologicalSheaf.forget (ModuleCat.{0} k) Y)
  exact asIso a

/-- The proper-map comparison uses the natural inclusion. -/
@[simp] theorem pushforwardWithProperSupportIsoPushforward_hom (hf : IsProperMap f) :
    (pushforwardWithProperSupportIsoPushforward k f hf).hom =
      pushforwardWithProperSupportInclusion k f := rfl

/-- At a point in the image of an embedding, nonzero germs of pushed-forward sections
are exactly the nonzero germs of the original section. -/
theorem mem_sectionGermSupport_pushforward_iff (hf : IsEmbedding f) (F : Sh[X]) (U : Opens Y)
    (s : ((f₁ f).obj F).presheaf.obj (op U)) (x : pre[f, U]) :
    x ∈ sectionGermSupport k F pre[f, U] s ↔
      (⟨f x.val, x.property⟩ : U) ∈ sectionGermSupport k ((f₁ f).obj F) U s := by
  let g := F.presheaf.stalkPushforward (ModuleCat.{0} k) f x.val
  have hg : IsIso g :=
    stalkPushforward.stalkPushforward_iso_of_isInducing
      (ModuleCat.{0} k) hf.isInducing F.presheaf x.val
  have h := ConcreteCategory.congr_hom
    (TopCat.Presheaf.stalkPushforward_germ (ModuleCat.{0} k) f F.presheaf U x.val x.property) s
  change (F.presheaf.germ _ x.val x.property s ≠ 0) ↔
    (((f₁ f).obj F).presheaf.germ U (f x.val) x.property s ≠ 0)
  rw [← h]
  change g (((f₁ f).obj F).presheaf.germ U (f x.val) x.property s) ≠ 0 ↔ _
  let t := ((f₁ f).obj F).presheaf.germ U (f x.val) x.property s
  change g t ≠ 0 ↔ t ≠ 0
  have hginj := ((ConcreteCategory.isIso_iff_bijective g).mp hg).injective
  exact not_congr ⟨fun hz => hginj (hz.trans g.hom.map_zero.symm),
    fun hz => (congrArg g.hom hz).trans g.hom.map_zero⟩

private theorem mem_range_supportMap_iff (hf : IsEmbedding f) (F : Sh[X]) (U : Opens Y)
    (s : ((f₁ f).obj F).presheaf.obj (op U)) (x : pre[f, U]) :
    restrictedMap f U x ∈ Set.range (supportMap k f F U s) ↔
      restrictedMap f U x ∈ sectionGermSupport k ((f₁ f).obj F) U s := by
  have h₁ : restrictedMap f U x ∈ Set.range (supportMap k f F U s) ↔
      x ∈ sectionGermSupport k F pre[f, U] s := by
    constructor
    · rintro ⟨z, hz⟩
      have : z.val = x := Subtype.ext (hf.injective (congrArg Subtype.val hz))
      exact this ▸ z.property
    · exact fun hx => ⟨⟨x, hx⟩, rfl⟩
  exact h₁.trans (mem_sectionGermSupport_pushforward_iff k f hf F U s x)

/-- For an open embedding, proper support is precisely vanishing of the direct-image germs
outside the image. -/
theorem mem_properSupportSections_iff_mem_extensionByZeroSections (hf : IsOpenEmbedding f)
    (F : Sh[X]) (U : Opens Y) (s : ((f₁ f).obj F).presheaf.obj (op U)) :
    s ∈ properSupportSections k f F U ↔ s ∈ extensionByZeroSections k (j := f) F U := by
  let A := Set.range (supportMap k f F U s)
  have hin : ∀ y : U, y.val ∈ Set.range f →
      (y ∈ A ↔ y ∈ sectionGermSupport k ((f₁ f).obj F) U s) := by
    rintro ⟨_, hy⟩ ⟨x, rfl⟩
    exact mem_range_supportMap_iff k f hf.isEmbedding F U s ⟨x, hy⟩
  have hout : ∀ y : U, y.val ∉ Set.range f → y ∉ A := by
    rintro y hy ⟨z, rfl⟩
    exact hy ⟨z.val.val, rfl⟩
  constructor
  · intro hs
    have ha : IsClosed A := (show IsProperMap (supportMap k f F U s) from hs).isClosed_range
    rw [mem_extensionByZeroSections_iff]
    intro y hy hyf
    let V : Opens Y := ⟨Subtype.val '' Aᶜ,
      U.isOpen.isOpenEmbedding_subtypeVal.isOpenMap _ ha.isOpen_compl⟩
    let i : V ⟶ U := homOfLE (by rintro _ ⟨z, _, rfl⟩; exact z.property)
    refine ⟨V, ⟨⟨y, hy⟩, hout ⟨y, hy⟩ hyf, rfl⟩, i, ?_⟩
    change F.presheaf.map ((Opens.map f).map i).op s = 0
    apply TopCat.Presheaf.section_ext F
    intro x hx
    refine (F.presheaf.germ_res_apply ((Opens.map f).map i) x hx s).trans
      (Eq.trans ?_ (F.presheaf.germ pre[f, V] x hx).hom.map_zero.symm)
    by_contra hg
    obtain ⟨z, hz, hzx⟩ := (show f x ∈ V from hx)
    exact hz ⟨⟨⟨x, leOfHom i hx⟩, hg⟩, Subtype.ext hzx.symm⟩
  · intro hs
    have eqSupport : A = sectionGermSupport k ((f₁ f).obj F) U s := by
      ext y
      by_cases hy : y.val ∈ Set.range f
      · exact hin y hy
      · exact iff_of_false (hout y hy) (not_not.mpr (hs y.val y.property hy))
    have he : IsEmbedding (supportMap k f F U s) :=
      (hf.isEmbedding.restrictPreimage (U : Set Y)).comp IsEmbedding.subtypeVal
    have hc : IsClosed A := eqSupport.symm ▸ isClosed_sectionGermSupport k ((f₁ f).obj F) U s
    exact (IsClosedEmbedding.mk he hc).isProperMap

/-- Along an open embedding, proper-support direct image agrees with extension by zero. -/
def pushforwardWithProperSupportIsoExtensionByZero (hf : IsOpenEmbedding f) :
    pushforwardWithProperSupport k f ≅ extensionByZeroFunctor k hf := by
  let e (F : Sh[X]) (U : (Opens Y)ᵒᵖ) :
      ((pushforwardWithProperSupport k f).obj F).presheaf.obj U ≅
        ((extensionByZeroFunctor k hf).obj F).presheaf.obj U :=
    (LinearEquiv.ofEq _ _ (SetLike.ext fun s =>
      mem_properSupportSections_iff_mem_extensionByZeroSections k f hf F U.unop s)).toModuleIso
  let e' (F : Sh[X]) :
      ((pushforwardWithProperSupport k f).obj F).presheaf ≅
        ((extensionByZeroFunctor k hf).obj F).presheaf :=
    NatIso.ofComponents (e F) (by intro U V i; ext s : 2; rfl)
  let c (F : Sh[X]) :
      (pushforwardWithProperSupport k f).obj F ≅ (extensionByZeroFunctor k hf).obj F :=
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

/-- The open-embedding comparison intertwines the two inclusions into direct image. -/
theorem pushforwardWithProperSupportIsoExtensionByZero_inclusion (hf : IsOpenEmbedding f)
    (F : Sh[X]) :
    (pushforwardWithProperSupportIsoExtensionByZero k f hf).hom.app F ≫
        extensionByZeroInclusion k hf F =
      (pushforwardWithProperSupportInclusion k f).app F := by
  apply CategoryTheory.Sheaf.hom_ext
  apply NatTrans.ext
  funext U
  apply ConcreteCategory.hom_ext
  intro s
  rfl

end TDA.Sheaf
