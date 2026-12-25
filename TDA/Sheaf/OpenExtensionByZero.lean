import TDA.Sheaf.ClosedEmbedding

/-!
# Extension by zero along an open embedding

An extended section is a section of the direct image with zero germ at every
point outside the image. The inclusion into the direct image identifies stalks
at points in the image. The extended sheaf has zero stalk elsewhere.
-/

set_option autoImplicit false

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace Topology
open TopCat.Presheaf

namespace TDA.Sheaf

variable (k : Type) [Ring k] {X Y : TopCat.{0}} {j : X ⟶ Y}

set_option quotPrecheck false in
local notation "Sh[" X "]" => TopologicalSheaf (ModuleCat.{0} k) X

set_option quotPrecheck false in
local notation "j₁" => TopologicalSheaf.pushforward (ModuleCat.{0} k) j

/-- Sections of the direct image whose germs vanish outside the image. -/
def extensionByZeroSections (F : Sh[X]) (U : Opens Y) :
    Submodule k (((j₁).obj F).presheaf.obj (op U)) where
  carrier := {s | ∀ x, ∀ hx : x ∈ U, x ∉ Set.range j →
    ((j₁).obj F).presheaf.germ U x hx s = 0}
  zero_mem' := fun _ _ _ => map_zero _
  add_mem' := by
    intro s t hs ht x hx hj
    rw [map_add, hs x hx hj, ht x hx hj, add_zero]
  smul_mem' := by
    intro a s hs x hx hj
    rw [map_smul, hs x hx hj, smul_zero]

/-- A section is supported in the image if it restricts to zero near each omitted point. -/
theorem mem_extensionByZeroSections_iff (F : Sh[X]) (U : Opens Y)
    (s : ((j₁).obj F).presheaf.obj (op U)) :
    s ∈ extensionByZeroSections k (j := j) F U ↔
      ∀ x ∈ U, x ∉ Set.range j → ∃ (V : Opens Y) (_ : x ∈ V) (i : V ⟶ U),
        ((j₁).obj F).presheaf.map i.op s = 0 := by
  let G := ((j₁).obj F).presheaf
  constructor
  · intro hs x hx hj
    have h : G.germ U x hx s = G.germ U x hx 0 := (hs x hx hj).trans (map_zero _).symm
    obtain ⟨V, hxV, i, l, hl⟩ := G.germ_eq x hx hx s 0 h
    exact ⟨V, hxV, i, hl.trans (G.map l.op).hom.map_zero⟩
  · intro hs x hx hj
    obtain ⟨V, hxV, i, hi⟩ := hs x hx hj
    change G.germ U x hx s = 0
    rw [← G.germ_res_apply i x hxV s, hi, map_zero]

private def extensionByZeroPresheaf (F : Sh[X]) : Y.Presheaf (ModuleCat.{0} k) where
  obj U := ModuleCat.of k (extensionByZeroSections k (j := j) F U.unop)
  map f := ModuleCat.ofHom
    ((((j₁).obj F).presheaf.map f).hom.comp
      (extensionByZeroSections k (j := j) F _).subtype |>.codRestrict
      (extensionByZeroSections k (j := j) F _) fun s x hx hj => by
        change ((j₁).obj F).presheaf.germ _ x hx (((j₁).obj F).presheaf.map f.unop.op s.val) = 0
        rw [((j₁).obj F).presheaf.germ_res_apply f.unop x hx]
        exact s.property x (leOfHom f.unop hx) hj)
  map_id U := by
    ext s : 2
    apply Subtype.ext
    change (((j₁).obj F).presheaf.map (𝟙 U)) s.val = s.val
    rw [((j₁).obj F).presheaf.map_id]
    rfl
  map_comp f g := by
    ext s : 2
    apply Subtype.ext
    change (((j₁).obj F).presheaf.map (f ≫ g)) s.val =
      (((j₁).obj F).presheaf.map g) ((((j₁).obj F).presheaf.map f) s.val)
    rw [((j₁).obj F).presheaf.map_comp]
    rfl

private theorem isSheaf_extensionByZeroPresheaf (F : Sh[X]) :
    (extensionByZeroPresheaf k (j := j) F).IsSheaf := by
  apply (isSheaf_iff_isSheafUniqueGluing _).2
  intro ι U sf hsf
  let G := (j₁).obj F
  have hG : G.presheaf.IsSheaf := G.property
  obtain ⟨s, hs, huniq⟩ := IsSheaf.isSheafUniqueGluing hG U (fun i => (sf i).val)
    (fun i l => congrArg Subtype.val (hsf i l))
  have hj : s ∈ extensionByZeroSections k (j := j) F (iSup U) := by
    intro x hx hj
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hx
    have he := congrArg (G.presheaf.germ (U i) x hi) (hs i)
    rw [G.presheaf.germ_res_apply (Opens.leISup U i) x hi] at he
    exact he.trans ((sf i).property x hi hj)
  exact ⟨⟨s, hj⟩, fun i => Subtype.ext (hs i),
    fun t ht => Subtype.ext (huniq t.val fun i => congrArg Subtype.val (ht i))⟩

/-- Extension by zero of a sheaf of modules along an open embedding. -/
def extensionByZero (_hj : IsOpenEmbedding j) (F : Sh[X]) : Sh[Y] :=
  ⟨extensionByZeroPresheaf k (j := j) F, isSheaf_extensionByZeroPresheaf k (j := j) F⟩

/-- Sections of the extension by zero form the submodule of supported sections. -/
def extensionByZeroSectionsIso (hj : IsOpenEmbedding j) (F : Sh[X]) (U : Opens Y) :
    (extensionByZero k hj F).presheaf.obj (op U) ≅
      ModuleCat.of k (extensionByZeroSections k (j := j) F U) :=
  Iso.refl _

/-- The inclusion of the extension by zero into the direct image. -/
def extensionByZeroInclusion (hj : IsOpenEmbedding j) (F : Sh[X]) :
    extensionByZero k hj F ⟶ (j₁).obj F :=
  ObjectProperty.homMk
    { app := fun U => ModuleCat.ofHom (extensionByZeroSections k (j := j) F U.unop).subtype
      naturality := by
        intro U V f
        ext s : 2
        rfl }

private def extensionByZeroMap (hj : IsOpenEmbedding j) {F G : Sh[X]} (f : F ⟶ G) :
    extensionByZero k hj F ⟶ extensionByZero k hj G := by
  let α := ((j₁).map f).hom
  refine ObjectProperty.homMk
    { app := fun U => ModuleCat.ofHom
        ((α.app U).hom.comp (extensionByZeroSections k (j := j) F U.unop).subtype |>.codRestrict
          (extensionByZeroSections k (j := j) G U.unop) fun s x hx hjx => ?_)
      naturality := ?_ }
  · change ((j₁).obj G).presheaf.germ U.unop x hx (α.app U s.val) = 0
    rw [← stalkFunctor_map_germ_apply U.unop x hx α, s.property x hx hjx]
    exact ((stalkFunctor (ModuleCat.{0} k) x).map α).hom.map_zero
  · intro U V i
    ext s : 2
    exact Subtype.ext (ConcreteCategory.congr_hom (α.naturality i) s.val)

/-- Extension by zero is functorial in the sheaf on the open subspace. -/
def extensionByZeroFunctor (hj : IsOpenEmbedding j) : Sh[X] ⥤ Sh[Y] where
  obj := extensionByZero k hj
  map := extensionByZeroMap k hj
  map_id F := by
    apply CategoryTheory.Sheaf.hom_ext
    apply NatTrans.ext
    funext U
    apply ConcreteCategory.hom_ext
    intro s
    apply Subtype.ext
    change ((j₁).map (𝟙 F)).hom.app U s.val = s.val
    rw [(j₁).map_id]
    rfl
  map_comp f g := by
    apply CategoryTheory.Sheaf.hom_ext
    apply NatTrans.ext
    funext U
    apply ConcreteCategory.hom_ext
    intro s
    apply Subtype.ext
    change ((j₁).map (f ≫ g)).hom.app U s.val =
      ((j₁).map g).hom.app U (((j₁).map f).hom.app U s.val)
    rw [(j₁).map_comp]
    rfl

private theorem injective_stalk_extensionByZeroInclusion (hj : IsOpenEmbedding j) (F : Sh[X])
    (x : Y) : Function.Injective ((stalkFunctor (ModuleCat.{0} k) x).map
      (extensionByZeroInclusion k hj F).hom) :=
  stalkFunctor_map_injective_of_app_injective
    (f := (extensionByZeroInclusion k hj F).hom) (fun _ => Subtype.val_injective) x

/-- Inside the image, the inclusion of the extension by zero induces an isomorphism on stalks. -/
theorem isIso_stalk_extensionByZeroInclusion (hj : IsOpenEmbedding j) (F : Sh[X])
    {x : Y} (hx : x ∈ Set.range j) : IsIso ((stalkFunctor (ModuleCat.{0} k) x).map
      (extensionByZeroInclusion k hj F).hom) := by
  apply (ConcreteCategory.isIso_iff_bijective _).2
  refine ⟨injective_stalk_extensionByZeroInclusion k hj F x, ?_⟩
  let G := (j₁).obj F
  intro a
  obtain ⟨U, hxU, s, rfl⟩ := G.presheaf.exists_germ_eq a
  let V : Opens Y := U ⊓ ⟨Set.range j, hj.isOpen_range⟩
  let i : V ⟶ U := homOfLE inf_le_left
  have hxV : x ∈ V := ⟨hxU, hx⟩
  let t : extensionByZeroSections k (j := j) F V :=
    ⟨G.presheaf.map i.op s, fun y hy hyj => (hyj hy.2).elim⟩
  refine ⟨(extensionByZero k hj F).presheaf.germ V x hxV t, ?_⟩
  exact (stalkFunctor_map_germ_apply V x hxV (extensionByZeroInclusion k hj F).hom t).trans
    (G.presheaf.germ_res_apply i x hxV s)

/-- The stalk of the extension by zero at an image point is the original stalk. -/
def stalkExtensionByZeroIso (hj : IsOpenEmbedding j) (F : Sh[X]) (x : X) :
    (extensionByZero k hj F).presheaf.stalk (j x) ≅ F.presheaf.stalk x :=
  @asIso _ _ _ _ _ (isIso_stalk_extensionByZeroInclusion k hj F (Set.mem_range_self x)) ≪≫
    (stalkPushforwardNatIso k hj.isEmbedding x).app F

/-- The extension by zero has zero stalk at each point outside the image. -/
theorem isZero_stalk_extensionByZero (hj : IsOpenEmbedding j) (F : Sh[X])
    {x : Y} (hx : x ∉ Set.range j) : IsZero ((extensionByZero k hj F).presheaf.stalk x) := by
  let P := (extensionByZero k hj F).presheaf
  let φ := (stalkFunctor (ModuleCat.{0} k) x).map (extensionByZeroInclusion k hj F).hom
  have hzero : ∀ a : P.stalk x, a = 0 := by
    intro a
    obtain ⟨U, hxU, s, rfl⟩ := P.exists_germ_eq a
    apply injective_stalk_extensionByZeroInclusion k hj F x
    change φ (P.germ U x hxU s) = φ 0
    rw [map_zero, show φ (P.germ U x hxU s) = _ from
      stalkFunctor_map_germ_apply U x hxU (extensionByZeroInclusion k hj F).hom s]
    exact s.property x hxU hx
  let : Subsingleton (P.stalk x) := ⟨fun a b => (hzero a).trans (hzero b).symm⟩
  exact ModuleCat.isZero_of_subsingleton _

end TDA.Sheaf
