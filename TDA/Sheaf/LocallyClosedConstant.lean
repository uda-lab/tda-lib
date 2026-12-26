import TDA.Sheaf.ConstantSheaf
import TDA.Sheaf.OpenExtensionByZero
import Mathlib.Topology.LocallyClosed
import Mathlib.Topology.LocallyConstant.Algebra
import Mathlib.Topology.Sheaves.LocalPredicate

/-!
# Constant sheaves on locally closed subsets

The inclusion of a locally closed set factors through its closure. The constant sheaf
on the set extends by zero to the closure and is pushed forward to the ambient space.
Locally constant scalar functions give a section model for this construction.
-/

set_option autoImplicit false

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace Topology
open TopCat.Presheaf

namespace TDA.Sheaf

variable (k : Type) [Ring k] {X : TopCat.{0}}

set_option quotPrecheck false in
local notation "Sh[" X "]" => TopologicalSheaf (ModuleCat.{0} k) X

private def locallyConstantPresheaf (X : TopCat.{0}) : X.Presheaf (ModuleCat.{0} k) where
  obj U := ModuleCat.of k (LocallyConstant U.unop k)
  map f := ModuleCat.ofHom (LocallyConstant.comapₗ k ((Opens.toTopCat X).map f.unop).hom)
  map_id U := by
    apply ModuleCat.hom_ext
    ext s x
    rfl
  map_comp f g := by
    apply ModuleCat.hom_ext
    ext s x
    rfl

private theorem isSheaf_locallyConstantPresheaf (X : TopCat.{0}) :
    (locallyConstantPresheaf k X).IsSheaf := by
  let : TopologicalSpace k := ⊥
  let : DiscreteTopology k := discreteTopology_bot k
  let F := TopCat.sheafToTop (X := X) (TopCat.of k)
  let e : locallyConstantPresheaf k X ⋙ forget (ModuleCat.{0} k) ≅ F.presheaf :=
    NatIso.ofComponents (fun U => Equiv.toIso
      { toFun := fun s =>
          let t : LocallyConstant U.unop k := s
          TopCat.ofHom ⟨t, t.isLocallyConstant.continuous⟩
        invFun := fun s =>
          let t : (Opens.toTopCat X).obj U.unop ⟶ TopCat.of k := s
          ⟨t.hom, (IsLocallyConstant.iff_continuous _).2 t.hom.continuous⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }) (by
          intro U V f
          rfl)
  exact (isSheaf_iff_isSheaf_comp' (forget (ModuleCat.{0} k)) _).2
    (isSheaf_of_iso e.symm F.property)

/-- The sheaf of locally constant scalar functions. -/
def locallyConstantScalarSheaf (X : TopCat.{0}) : Sh[X] :=
  ⟨locallyConstantPresheaf k X, isSheaf_locallyConstantPresheaf k X⟩

private def constantToLocallyConstant (X : TopCat.{0}) :
    ((CategoryTheory.Functor.const (Opens X)ᵒᵖ).obj (ModuleCat.of k k)) ⟶
      locallyConstantPresheaf k X where
  app U := ModuleCat.ofHom (LocallyConstant.constₗ k)
  naturality U V f := by
    apply ModuleCat.hom_ext
    rfl

private theorem isIso_stalk_constantToLocallyConstant (x : X) :
    IsIso ((stalkFunctor (ModuleCat.{0} k) x).map (constantToLocallyConstant k X)) := by
  let P := (locallyConstantScalarSheaf k X).presheaf
  let C : X.Presheaf (ModuleCat.{0} k) :=
    (CategoryTheory.Functor.const (Opens X)ᵒᵖ).obj (ModuleCat.of k k)
  let φ : C ⟶ P := constantToLocallyConstant k X
  apply (ConcreteCategory.isIso_iff_bijective _).2
  constructor
  · intro a b hab
    obtain ⟨U, hxU, a, rfl⟩ := C.exists_germ_eq a
    obtain ⟨V, hxV, b, rfl⟩ := C.exists_germ_eq b
    have h : P.germ U x hxU (φ.app (op U) a) = P.germ V x hxV (φ.app (op V) b) :=
      (stalkFunctor_map_germ_apply U x hxU φ a).symm.trans
        (hab.trans (stalkFunctor_map_germ_apply V x hxV φ b))
    obtain ⟨W, hxW, i, j, hw⟩ := P.germ_eq x hxU hxV _ _ h
    have hab' : a = b := congrArg (fun s : LocallyConstant W k => s ⟨x, hxW⟩) hw
    have ha : C.germ W x hxW a = C.germ U x hxU a := C.germ_res_apply i x hxW a
    have hb : C.germ W x hxW b = C.germ V x hxV b := C.germ_res_apply j x hxW b
    rw [← ha, ← hb, hab']
  · intro b
    obtain ⟨U, hxU, s, rfl⟩ := P.exists_germ_eq b
    change LocallyConstant U k at s
    let y : U := ⟨x, hxU⟩
    obtain ⟨W, hW, hyW, hconst⟩ := s.isLocallyConstant.exists_open y
    let V : Opens X := ⟨Subtype.val '' W, U.isOpen.isOpenEmbedding_subtypeVal.isOpenMap W hW⟩
    have hxV : x ∈ V := ⟨y, hyW, rfl⟩
    let i : V ⟶ U := homOfLE (by rintro _ ⟨z, _, rfl⟩; exact z.2)
    have hres : P.map i.op s = φ.app (op V) (s y) := by
      apply LocallyConstant.ext
      rintro ⟨z, ⟨z', hz', rfl⟩⟩
      exact hconst z' hz'
    have he := P.germ_res_apply i x hxV s
    rw [hres] at he
    exact ⟨C.germ V x hxV (s y), (stalkFunctor_map_germ_apply V x hxV φ (s y)).trans he⟩

/-- The constant scalar sheaf is represented by locally constant functions. -/
def constantScalarSheafIso (X : TopCat.{0}) :
    (constantSheaf (Opens.grothendieckTopology X) (ModuleCat.{0} k)).obj (ModuleCat.of k k) ≅
      locallyConstantScalarSheaf k X := by
  let J := Opens.grothendieckTopology X
  let F := locallyConstantScalarSheaf k X
  let φ := constantToLocallyConstant k X
  let f : (constantSheaf J (ModuleCat.{0} k)).obj (ModuleCat.of k k) ⟶ F :=
    ObjectProperty.homMk (sheafifyLift J φ F.property)
  have hf : ∀ x, IsIso ((stalkFunctor (ModuleCat.{0} k) x).map f.hom) := by
    intro x
    let G := stalkFunctor (ModuleCat.{0} k) x
    let η := toSheafify J ((CategoryTheory.Functor.const (Opens X)ᵒᵖ).obj (ModuleCat.of k k))
    have h : η ≫ f.hom = φ := toSheafify_sheafifyLift J φ F.property
    have he : IsIso (G.map η) :=
      stalkFunctor_map_unit_toSheafify_isIso x (ModuleCat.{0} k) _
    have hc : IsIso (G.map η ≫ G.map f.hom) := by
      have hm := congrArg (fun g => G.map g) h
      erw [G.map_comp] at hm
      exact hm.symm ▸ isIso_stalk_constantToLocallyConstant k x
    exact @IsIso.of_isIso_comp_left _ _ _ _ _ (G.map η) (G.map f.hom) he hc
  exact @asIso _ _ _ _ f ((isIso_iff_stalkFunctor_map_iso f).2 hf)

/-- Inclusion of a subset into its closure. -/
def inclusionClosure (I : Set X) : TopCat.of I ⟶ TopCat.of (closure I) :=
  TopCat.ofHom (ContinuousMap.inclusion subset_closure)

/-- A locally closed subset is open in its closure. -/
theorem isOpenEmbedding_inclusionClosure {I : Set X} (hI : IsLocallyClosed I) :
    IsOpenEmbedding (inclusionClosure I) :=
  IsOpenEmbedding.inclusion subset_closure hI.isOpen_preimage_val_closure

/-- The constant sheaf on a locally closed subset, extended by zero to its closure and
pushed forward to the ambient space. -/
def locallyClosedConstant (I : Set X) (hI : IsLocallyClosed I) : Sh[X] :=
  (TopologicalSheaf.pushforward (ModuleCat.{0} k) (subspaceInclusion (closure I))).obj
    (extensionByZero k (isOpenEmbedding_inclusionClosure hI)
      (locallyConstantScalarSheaf k (TopCat.of I)))

/-- The locally constant scalar model agrees with extending Mathlib's constant sheaf by
zero to the closure and pushing it forward along the closed inclusion. -/
def locallyClosedConstantIso (I : Set X) (hI : IsLocallyClosed I) :
    (TopologicalSheaf.pushforward (ModuleCat.{0} k) (subspaceInclusion (closure I))).obj
      (extensionByZero k (isOpenEmbedding_inclusionClosure hI)
        ((constantSheaf (Opens.grothendieckTopology (TopCat.of I)) (ModuleCat.{0} k)).obj
          (ModuleCat.of k k))) ≅ locallyClosedConstant k I hI :=
  (extensionByZeroFunctor k (isOpenEmbedding_inclusionClosure hI) ⋙
    TopologicalSheaf.pushforward (ModuleCat.{0} k) (subspaceInclusion (closure I))).mapIso
      (constantScalarSheafIso k (TopCat.of I))

/-- The open in the subspace `I` obtained by taking the preimage of an ambient open. -/
abbrev locallyClosedConstantDomain (I : Set X) (U : Opens X) : Opens (TopCat.of I) :=
  (Opens.map (subspaceInclusion I)).obj U

/-- The ambient set of points where a locally constant function on the given domain is nonzero. -/
def locallyClosedConstantSupport {I : Set X} {U : Opens X}
    (f : LocallyConstant (locallyClosedConstantDomain I U) k) : Set X :=
  {x | ∃ (hx : x ∈ I) (hxU : x ∈ U), f ⟨⟨x, hx⟩, hxU⟩ ≠ 0}

/-- The locally constant function underlying a section on an ambient open. -/
def locallyClosedConstantToFunction {I : Set X} (hI : IsLocallyClosed I) (U : Opens X) :
    (locallyClosedConstant k I hI).presheaf.obj (op U) →ₗ[k]
      LocallyConstant (locallyClosedConstantDomain I U) k :=
  (extensionByZeroSections k (j := inclusionClosure I) (locallyConstantScalarSheaf k (TopCat.of I))
    ((Opens.map (subspaceInclusion (closure I))).obj U)).subtype

/-- A section is determined by its underlying locally constant function. -/
theorem locallyClosedConstantToFunction_injective {I : Set X}
    (hI : IsLocallyClosed I) (U : Opens X) :
    Function.Injective (locallyClosedConstantToFunction k hI U) :=
  Subtype.val_injective

private theorem mem_range_inclusionClosure {I : Set X} (x : closure I) :
    x ∈ Set.range (inclusionClosure I) ↔ x.val ∈ I :=
  ⟨by rintro ⟨y, rfl⟩; exact y.property, fun hx => ⟨⟨x.val, hx⟩, Subtype.ext rfl⟩⟩

private theorem mem_extensionByZeroSections_locallyConstant_iff {I : Set X} {U : Opens X}
    (f : LocallyConstant (locallyClosedConstantDomain I U) k) :
    f ∈ extensionByZeroSections k (j := inclusionClosure I)
        (locallyConstantScalarSheaf k (TopCat.of I))
        ((Opens.map (subspaceInclusion (closure I))).obj U) ↔
      closure (locallyClosedConstantSupport k f) ∩ (U : Set X) ⊆ I := by
  let F := locallyConstantScalarSheaf k (TopCat.of I)
  let i := subspaceInclusion (closure I)
  let j := inclusionClosure I
  let V₀ := (Opens.map i).obj U
  let S := locallyClosedConstantSupport k f
  have hSI : S ⊆ I := fun _ ⟨hx, _, _⟩ => hx
  refine (mem_extensionByZeroSections_iff k (j := j) F V₀ f).trans ?_
  constructor
  · rintro h x ⟨hxc, hxU⟩
    by_contra hxI
    let z : closure I := ⟨x, closure_mono hSI hxc⟩
    have hz : z ∉ Set.range j := mt (mem_range_inclusionClosure z).1 hxI
    obtain ⟨V, hzV, a, ha⟩ := h z (show z ∈ V₀ from hxU) hz
    obtain ⟨W, hW, hVW⟩ := isOpen_induced_iff.mp V.isOpen
    have hxW : x ∈ W := show z ∈ Subtype.val ⁻¹' W from hVW.symm ▸ hzV
    obtain ⟨y, hyW, hyI, hyU, hy⟩ := mem_closure_iff.1 hxc W hW hxW
    have hyV : j ⟨y, hyI⟩ ∈ V := by
      change j ⟨y, hyI⟩ ∈ (V : Set (closure I))
      rw [← hVW]
      exact hyW
    have hzero := congrArg (fun t : LocallyConstant ((Opens.map j).obj V) k =>
      t ⟨⟨y, hyI⟩, hyV⟩) ha
    exact hy hzero
  · intro h x hxV hxj
    have hxI : x.val ∉ I := mt (mem_range_inclusionClosure x).2 hxj
    have hxS : x.val ∉ closure S := fun hx => hxI (h ⟨hx, hxV⟩)
    let W : Opens X := ⟨(closure S)ᶜ, isClosed_closure.isOpen_compl⟩
    let V := V₀ ⊓ (Opens.map i).obj W
    refine ⟨V, ⟨hxV, hxS⟩, homOfLE inf_le_left, ?_⟩
    change (LocallyConstant.comap (((Opens.toTopCat (TopCat.of I)).map
      ((Opens.map j).map (homOfLE (inf_le_left : V ≤ V₀)))).hom) f) = 0
    apply LocallyConstant.ext
    intro y
    by_contra hy
    have hsy : y.val.val ∈ S := ⟨y.val.property, y.property.1, hy⟩
    exact y.property.2 (subset_closure hsy)

/-- The ambient closure of a section's support stays in the subset within its domain of
definition. -/
theorem locallyClosedConstantToFunction_supported {I : Set X} (hI : IsLocallyClosed I)
    (U : Opens X) (s : (locallyClosedConstant k I hI).presheaf.obj (op U)) :
    closure (locallyClosedConstantSupport k (locallyClosedConstantToFunction k hI U s)) ∩
      (U : Set X) ⊆ I :=
  (mem_extensionByZeroSections_locallyConstant_iff k _).1 s.property

/-- A locally constant function whose support has the required closure gives a section. -/
def locallyClosedConstantSection {I : Set X} (hI : IsLocallyClosed I) (U : Opens X)
    (f : LocallyConstant (locallyClosedConstantDomain I U) k)
    (hf : closure (locallyClosedConstantSupport k f) ∩ (U : Set X) ⊆ I) :
    (locallyClosedConstant k I hI).presheaf.obj (op U) :=
  ⟨f, (mem_extensionByZeroSections_locallyConstant_iff k f).2 hf⟩

/-- The section defined by a supported function has that underlying function. -/
@[simp]
theorem locallyClosedConstantToFunction_section {I : Set X} (hI : IsLocallyClosed I)
    (U : Opens X) (f : LocallyConstant (locallyClosedConstantDomain I U) k)
    (hf : closure (locallyClosedConstantSupport k f) ∩ (U : Set X) ⊆ I) :
    locallyClosedConstantToFunction k hI U (locallyClosedConstantSection k hI U f hf) = f :=
  rfl

/-- Restriction in the sheaf acts by restriction of the underlying function. -/
theorem locallyClosedConstantToFunction_map_apply {I : Set X} (hI : IsLocallyClosed I)
    {U V : Opens X} (i : U ⟶ V) (s : (locallyClosedConstant k I hI).presheaf.obj (op V))
    (x : locallyClosedConstantDomain I U) :
    locallyClosedConstantToFunction k hI U ((locallyClosedConstant k I hI).presheaf.map i.op s) x =
      locallyClosedConstantToFunction k hI V s ⟨x.val, i.le x.property⟩ :=
  rfl

set_option quotPrecheck false in
local notation "Mod" => ModuleCat.{0} k

private def scalarStalkEval (x : X) :
    (locallyConstantScalarSheaf k X).presheaf.stalk x ⟶ ModuleCat.of k k := by
  let F : (OpenNhds x)ᵒᵖ ⥤ Mod :=
    (OpenNhds.inclusion x).op ⋙ (locallyConstantScalarSheaf k X).presheaf
  exact colimit.desc F ⟨ModuleCat.of k k,
    { app := fun U =>
        ModuleCat.ofHom (FunLike.evalLinearMap k (LocallyConstant U.unop.1 k) ⟨x, U.unop.property⟩)
      naturality := by intro U V i; ext s; rfl }⟩

private theorem germ_scalarStalkEval (U : Opens X) (x : X) (hx : x ∈ U) :
    (locallyConstantScalarSheaf k X).presheaf.germ U x hx ≫ scalarStalkEval k x =
      ModuleCat.ofHom (FunLike.evalLinearMap k (LocallyConstant U k) ⟨x, hx⟩) := by
  let F : (OpenNhds x)ᵒᵖ ⥤ Mod :=
    (OpenNhds.inclusion x).op ⋙ (locallyConstantScalarSheaf k X).presheaf
  exact colimit.ι_desc (F := F) _ (op (⟨U, hx⟩ : OpenNhds x))

private theorem isIso_scalarStalkEval (x : X) : IsIso (scalarStalkEval k x) := by
  let C : X.Presheaf Mod := (Functor.const (Opens X)ᵒᵖ).obj (ModuleCat.of k k)
  let T := stalkFunctor Mod x
  let η := T.map (constantToLocallyConstant k X)
  let a := C.Γgerm x
  have ha : IsIso a := (ConcreteCategory.isIso_iff_bijective _).2 (by
    constructor
    · intro s t h
      obtain ⟨V, hxV, i, j, he⟩ := C.germ_eq x (Opens.mem_top x) (Opens.mem_top x) s t h
      exact he
    · intro t
      obtain ⟨U, hx, s, rfl⟩ := C.exists_germ_eq t
      exact ⟨s, (C.germ_res_apply (homOfLE le_top) x hx s).symm⟩)
  have hη : IsIso η := isIso_stalk_constantToLocallyConstant k x
  have h : (a ≫ η) ≫ scalarStalkEval k x = 𝟙 _ := by
    change C.germ ⊤ x (Opens.mem_top x) ≫ T.map (constantToLocallyConstant k X) ≫
      scalarStalkEval k x = _
    erw [stalkFunctor_map_germ_assoc, germ_scalarStalkEval]
    rfl
  have : IsIso ((a ≫ η) ≫ scalarStalkEval k x) := h.symm ▸ inferInstanceAs (IsIso (𝟙 _))
  have : IsIso (a ≫ η) := (@asIso _ _ _ _ a ha ≪≫ @asIso _ _ _ _ η hη).isIso_hom
  exact IsIso.of_isIso_comp_left (a ≫ η) (scalarStalkEval k x)

/-- Evaluating a locally constant function gives the scalar of its stalk germ. -/
def locallyConstantScalarStalkIso (x : X) :
    (locallyConstantScalarSheaf k X).presheaf.stalk x ≅ ModuleCat.of k k :=
  @asIso _ _ _ _ (scalarStalkEval k x) (isIso_scalarStalkEval k x)

/-- The stalk evaluation sends the germ of a section to its value at the point. -/
theorem germ_locallyConstantScalarStalkIso (U : Opens X) (x : X) (hx : x ∈ U) :
    (locallyConstantScalarSheaf k X).presheaf.germ U x hx ≫
      (locallyConstantScalarStalkIso k x).hom =
    ModuleCat.ofHom (FunLike.evalLinearMap k (LocallyConstant U k) ⟨x, hx⟩) :=
  germ_scalarStalkEval k U x hx

end TDA.Sheaf
