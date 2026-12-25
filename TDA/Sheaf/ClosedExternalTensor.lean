import TDA.Sheaf.SheafTensor
import TDA.Sheaf.LocallyClosedConstantMaps
import TDA.Sheaf.ClosedEmbedding
import TDA.Sheaf.BandIntervalMaps

/-!
# External tensor products with a closed scalar kernel

On a closed cylinder, a kernel section gives a locally constant scalar function.
Multiplying the pulled-back second section by this function defines the comparison
with closed direct image. At a point on the cylinder the stalk comparison is scalar
multiplication. Outside the cylinder both stalks vanish. The comparison respects the
specified scalar restriction, which becomes the inclusion unit on the bounded-below
derived category.
-/

set_option autoImplicit false

noncomputable section

open CategoryTheory Limits Opposite MonoidalCategory TopologicalSpace Topology
open TopCat.Presheaf

namespace TDA.Sheaf

variable (k : Type) [CommRing k] {X Y : TopCat.{0}}

set_option quotPrecheck false in
local notation "Mod" => ModuleCat.{0} k

/-- The product of the closed-subspace factor with the second space. -/
abbrev closedCylinder (A : Set X) (Y : TopCat.{0}) : TopCat.{0} := TopCat.of (A × Y)

/-- Inclusion of the cylinder into the ambient product. -/
def closedCylinderInclusion (A : Set X) (Y : TopCat.{0}) :
    closedCylinder A Y ⟶ TopCat.of (X × Y) :=
  TopCat.ofHom ⟨Prod.map (subspaceInclusion A) id, continuous_subtype_val.prodMap continuous_id⟩

/-- For two nested closed subsets, the inclusion of their cylinders. -/
def closedCylinderMap {A B : Set X} (h : A ⊆ B) (Y : TopCat.{0}) :
    closedCylinder A Y ⟶ closedCylinder B Y :=
  TopCat.ofHom ⟨Prod.map (Set.inclusion h) id, (continuous_inclusion h).prodMap continuous_id⟩

private abbrev cylinderSnd (A : Set X) (Y : TopCat.{0}) : closedCylinder A Y ⟶ Y :=
  TopCat.prodSnd (X := TopCat.of A)

/-- A closed first factor gives a closed embedding of its cylinder. -/
theorem isClosedEmbedding_closedCylinderInclusion {A : Set X} (hA : IsClosed A) :
    IsClosedEmbedding (closedCylinderInclusion A Y) := by
  exact hA.isClosedEmbedding_subtypeVal.prodMap IsClosedEmbedding.id

private def closedKernelScalarHom {A : Set X} (hA : IsClosed A) :
    locallyClosedConstant k A hA.isLocallyClosed ⟶
      (TopologicalSheaf.pushforward Mod (subspaceInclusion A)).obj
        (locallyConstantScalarSheaf k (TopCat.of A)) :=
  ObjectProperty.homMk
    { app := fun U => ModuleCat.ofHom (locallyClosedConstantToFunction k hA.isLocallyClosed U.unop)
      naturality := by
        intro U V f
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro s
        apply LocallyConstant.ext
        intro x
        rfl }

private def closedKernelScalarIso {A : Set X} (hA : IsClosed A) :
    locallyClosedConstant k A hA.isLocallyClosed ≅
      (TopologicalSheaf.pushforward Mod (subspaceInclusion A)).obj
        (locallyConstantScalarSheaf k (TopCat.of A)) := by
  let φ := closedKernelScalarHom k hA
  have hφ : IsIso φ.hom := (NatTrans.isIso_iff_isIso_app _).2 fun U =>
    (ConcreteCategory.isIso_iff_bijective _).2
      ⟨locallyClosedConstantToFunction_injective k hA.isLocallyClosed U.unop, fun s =>
        let hsubset : locallyClosedConstantSupport k s ⊆ A := fun _ hz => hz.choose
        let hs : closure (locallyClosedConstantSupport k s) ∩ (U.unop : Set X) ⊆ A :=
          fun _ hx => closure_minimal hsubset hA hx.1
        ⟨locallyClosedConstantSection k hA.isLocallyClosed U.unop s hs,
          locallyClosedConstantToFunction_section k hA.isLocallyClosed U.unop s hs⟩⟩
  have : IsIso ((TopologicalSheaf.forget Mod X).map φ) := hφ
  have : IsIso φ := isIso_of_reflects_iso φ (TopologicalSheaf.forget Mod X)
  exact asIso φ

/-- The closed kernel is the direct image of the constant sheaf on the subspace. -/
def locallyClosedConstantIsoClosedPushforward {A : Set X} (hA : IsClosed A) :
    locallyClosedConstant k A hA.isLocallyClosed ≅
      (TopologicalSheaf.pushforward Mod (subspaceInclusion A)).obj
        ((constantSheaf (Opens.grothendieckTopology (TopCat.of A)) Mod).obj (ModuleCat.of k k)) :=
  closedKernelScalarIso k hA ≪≫
    (TopologicalSheaf.pushforward Mod (subspaceInclusion A)).mapIso
      (constantScalarSheafIso k (TopCat.of A)).symm

private def cylinderFirstDomain {A : Set X} (U : Opens X) :
    C(((Opens.map (closedCylinderInclusion A Y)).obj
      ((Opens.map (TopCat.prodFst : TopCat.of (X × Y) ⟶ X)).obj U)),
      locallyClosedConstantDomain A U) where
  toFun z := ⟨z.val.1, z.property⟩
  continuous_toFun := (continuous_fst.comp continuous_subtype_val).subtype_mk _

private def closedKernelToCylinder {A : Set X} (hA : IsClosed A) :
    locallyClosedConstant k A hA.isLocallyClosed ⟶
      ((TopologicalSheaf.pushforward Mod (closedCylinderInclusion A Y) ⋙
        TopologicalSheaf.pushforward Mod (TopCat.prodFst : TopCat.of (X × Y) ⟶ X)).obj
          (locallyConstantScalarSheaf k (closedCylinder A Y))) :=
  ObjectProperty.homMk
    { app := fun U => ModuleCat.ofHom
        ((LocallyConstant.comapₗ k (cylinderFirstDomain (Y := Y) U.unop)).comp
          (locallyClosedConstantToFunction k hA.isLocallyClosed U.unop))
      naturality := by
        intro U V f
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro s
        apply LocallyConstant.ext
        intro z
        rfl }

private def closedKernelPullbackToCylinder {A : Set X} (hA : IsClosed A) :
    (TopologicalSheaf.pullback Mod (TopCat.prodFst : TopCat.of (X × Y) ⟶ X)).obj
        (locallyClosedConstant k A hA.isLocallyClosed) ⟶
      (TopologicalSheaf.pushforward Mod (closedCylinderInclusion A Y)).obj
        (locallyConstantScalarSheaf k (closedCylinder A Y)) :=
  ((TopologicalSheaf.pullbackPushforwardAdjunction Mod TopCat.prodFst).homEquiv _ _).symm
    (closedKernelToCylinder k hA)

private def transposeAlongAdjunction {C D E : Type*} [Category* C] [Category* D] [Category* E]
    {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R) {F : E ⥤ C} {G : E ⥤ D}
    (u : F ⟶ G ⋙ R) : F ⋙ L ⟶ G where
  app e := (adj.homEquiv _ _).symm (u.app e)
  naturality e e' g := by
    change L.map (F.map g) ≫ (adj.homEquiv _ _).symm (u.app e') =
      (adj.homEquiv _ _).symm (u.app e) ≫ G.map g
    rw [← adj.homEquiv_naturality_left_symm, ← adj.homEquiv_naturality_right_symm]
    exact congrArg (adj.homEquiv (F.obj e) (G.obj e')).symm (u.naturality g)

private def pullbackToCylinderNat (A : Set X) (Y : TopCat.{0}) :
    TopologicalSheaf.pullback Mod (TopCat.prodSnd (X := X) (Y := Y)) ⟶
      TopologicalSheaf.pullback Mod (cylinderSnd A Y) ⋙
        TopologicalSheaf.pushforward Mod (closedCylinderInclusion A Y) :=
  transposeAlongAdjunction (TopologicalSheaf.pullbackPushforwardAdjunction Mod TopCat.prodSnd)
    (F := 𝟭 _) (G := TopologicalSheaf.pullback Mod (cylinderSnd A Y) ⋙
      TopologicalSheaf.pushforward Mod (closedCylinderInclusion A Y))
    (TopologicalSheaf.pullbackPushforwardAdjunction Mod (cylinderSnd A Y)).unit

private abbrev pullbackToCylinder {A : Set X} (G : TopologicalSheaf Mod Y) :=
  (pullbackToCylinderNat k A Y).app G

private abbrev scalarStalkEval (x : X) :=
  (locallyConstantScalarStalkIso k x).hom

private theorem germ_scalarStalkEval (U : Opens X) (x : X) (hx : x ∈ U) :
    (locallyConstantScalarSheaf k X).presheaf.germ U x hx ≫ scalarStalkEval k x =
      ModuleCat.ofHom (FunLike.evalLinearMap k (LocallyConstant U k) ⟨x, hx⟩) :=
  germ_locallyConstantScalarStalkIso k U x hx

private theorem isIso_scalarStalkEval (x : X) : IsIso (scalarStalkEval k x) :=
  (locallyConstantScalarStalkIso k x).isIso_hom

private theorem germ_pullbackMate {Z : TopCat.{0}} (i : Z ⟶ X) (p : X ⟶ Y)
    {F : TopologicalSheaf Mod Y} {G : TopologicalSheaf Mod Z}
    (u : F ⟶ (TopologicalSheaf.pushforward Mod (i ≫ p)).obj G)
    (U : Opens Y) (z : Z) (hz : p (i z) ∈ U) :
    let φ := ((TopologicalSheaf.pullbackPushforwardAdjunction Mod p).homEquiv
      F ((TopologicalSheaf.pushforward Mod i).obj G)).symm u
    F.presheaf.germ U (p (i z)) hz ≫ (stalkPullbackSheafIso k p F (i z)).hom ≫
      (stalkFunctor Mod (i z)).map φ.hom ≫ G.presheaf.stalkPushforward Mod i z =
    u.hom.app (op U) ≫ G.presheaf.germ ((Opens.map (i ≫ p)).obj U) z hz := by
  dsimp only
  let adj := TopologicalSheaf.pullbackPushforwardAdjunction Mod p
  let H := (TopologicalSheaf.pushforward Mod i).obj G
  let φ := (adj.homEquiv F H).symm u
  have h := (adj.homEquiv_apply_eq φ u).2 rfl
  have hun : adj.unit.app F ≫ (TopologicalSheaf.pushforward Mod p).map φ = u := h
  have hh := congrArg (fun (f : F ⟶ (TopologicalSheaf.pushforward Mod p).obj H) =>
    f.hom.app (op U)) hun
  let a := (adj.unit.app F).hom.app (op U)
  let V := (Opens.map p).obj U
  let b := φ.hom.app (op V)
  let g := G.presheaf.germ ((Opens.map (i ≫ p)).obj U) z hz
  refine (germ_stalkPullbackSheafIso_hom_assoc k p F U (i z) hz _).trans ?_
  refine (Category.assoc a _ _).trans ?_
  refine (congrArg (a ≫ ·) (stalkFunctor_map_germ_assoc V (i z) hz φ.hom _)).trans ?_
  exact (congrArg (a ≫ b ≫ ·) (stalkPushforward_germ Mod i G.presheaf V z hz)).trans
    ((Category.assoc a b g).symm.trans (congrArg (· ≫ g) hh))

private def scalarOpen {U : Opens X} (a : LocallyConstant U k) (r : k) : Opens X :=
  ⟨Subtype.val '' a ⁻¹' {r},
    U.isOpen.isOpenEmbedding_subtypeVal.isOpenMap _ (a.isLocallyConstant.isOpen_fiber r)⟩

private def scalarOpenInclusion {U : Opens X} (a : LocallyConstant U k) (r : k) :
    scalarOpen k a r ⟶ U :=
  homOfLE (by rintro _ ⟨z, _, rfl⟩; exact z.2)

omit [CommRing k] in
private theorem scalarOpen_mem {U : Opens X} (a : LocallyConstant U k) {z : X} (hz : z ∈ U) :
    z ∈ scalarOpen k a (a ⟨z, hz⟩) :=
  ⟨⟨z, hz⟩, rfl, rfl⟩

private theorem exists_smul_locallyConstant (F : TopologicalSheaf Mod X) {U : Opens X}
    (a : LocallyConstant U k) (s : F.presheaf.obj (op U)) :
    ∃ t : F.presheaf.obj (op U), ∀ x (hx : x ∈ U),
      F.presheaf.germ U x hx t = a ⟨x, hx⟩ • F.presheaf.germ U x hx s := by
  let V := scalarOpen k a
  let inc := scalarOpenInclusion k a
  let t (r : k) : F.presheaf.obj (op (V r)) := r • F.presheaf.map (inc r).op s
  have hc : U ≤ ⨆ r, V r := by
    intro x hx
    exact Opens.mem_iSup.mpr ⟨a ⟨x, hx⟩, scalarOpen_mem k a hx⟩
  have hcompat : TopCat.Presheaf.IsCompatible F.presheaf V t := by
    intro i j
    apply section_ext F _ _ _
    intro x hx
    have hi : a ⟨x, (inc i).le hx.1⟩ = i := by
      obtain ⟨z, hz, rfl⟩ := hx.1
      exact hz
    have hj : a ⟨x, (inc j).le hx.2⟩ = j := by
      obtain ⟨z, hz, rfl⟩ := hx.2
      exact hz
    have hij := hi.symm.trans hj
    subst j
    rfl
  obtain ⟨q, hq, -⟩ := F.existsUnique_gluing' V U inc hc t hcompat
  refine ⟨q, fun x hx => ?_⟩
  let r := a ⟨x, hx⟩
  have hr : x ∈ V r := scalarOpen_mem k a hx
  calc
    _ = F.presheaf.germ (V r) x hr (F.presheaf.map (inc r).op q) :=
      (F.presheaf.germ_res_apply (inc r) x hr q).symm
    _ = F.presheaf.germ (V r) x hr (t r) := congrArg _ (hq r)
    _ = _ := by
      change (F.presheaf.germ (V r) x hr).hom (r • F.presheaf.map (inc r).op s) = _
      rw [LinearMap.map_smul]
      exact congrArg (r • ·) (F.presheaf.germ_res_apply (inc r) x hr s)

private def mulSection (F : TopologicalSheaf Mod X) {U : Opens X}
    (a : LocallyConstant U k) (s : F.presheaf.obj (op U)) :
    F.presheaf.obj (op U) :=
  (exists_smul_locallyConstant k F a s).choose

private theorem germ_mulSection (F : TopologicalSheaf Mod X) {U : Opens X}
    (a : LocallyConstant U k) (s : F.presheaf.obj (op U)) (x : X) (hx : x ∈ U) :
    F.presheaf.germ U x hx (mulSection k F a s) =
      a ⟨x, hx⟩ • F.presheaf.germ U x hx s :=
  (exists_smul_locallyConstant k F a s).choose_spec x hx

private def mulSectionLinear (F : TopologicalSheaf Mod X) (U : Opens X) :
    LocallyConstant U k →ₗ[k] (F.presheaf.obj (op U) →ₗ[k] F.presheaf.obj (op U)) where
  toFun a :=
    { toFun := mulSection k F a
      map_add' s t := by
        apply section_ext F _ _ _
        intro x hx
        simp only [germ_mulSection, map_add, smul_add]
      map_smul' r s := by
        apply section_ext F _ _ _
        intro x hx
        simp only [RingHom.id_apply, germ_mulSection, map_smul]
        exact smul_comm _ _ _ }
  map_add' a b := by
    ext s : 1
    apply section_ext F _ _ _
    intro x hx
    change F.presheaf.germ U x hx (mulSection k F (a + b) s) =
      F.presheaf.germ U x hx (mulSection k F a s + mulSection k F b s)
    simp only [germ_mulSection, map_add, LocallyConstant.add_apply, add_smul]
  map_smul' r a := by
    ext s : 1
    apply section_ext F _ _ _
    intro x hx
    change F.presheaf.germ U x hx (mulSection k F (r • a) s) =
      F.presheaf.germ U x hx (r • mulSection k F a s)
    simp only [germ_mulSection, map_smul, LocallyConstant.smul_apply, smul_assoc]

private theorem map_mulSection {Z : TopCat.{0}} (f : Z ⟶ X)
    {F : TopologicalSheaf Mod X} {G : TopologicalSheaf Mod Z} (φ : F ⟶ (TopologicalSheaf.pushforward Mod f).obj G)
    {U : Opens X} (a : LocallyConstant U k) (s : F.presheaf.obj (op U)) :
    φ.hom.app (op U) (mulSection k F a s) =
      mulSection k G
        (LocallyConstant.comap ⟨fun z : (Opens.map f).obj U => ⟨f z.val, z.property⟩,
          (f.hom.continuous.comp continuous_subtype_val).subtype_mk _⟩ a)
        (φ.hom.app (op U) s) := by
  let V := (Opens.map f).obj U
  apply section_ext G V _ _
  intro z hz
  let P := (TopologicalSheaf.pushforward Mod f).obj G
  let S := stalkFunctor Mod (f z)
  let m := S.map φ.hom ≫ G.presheaf.stalkPushforward Mod f z
  have h (t : F.presheaf.obj (op U)) :
      G.presheaf.germ V z hz (φ.hom.app (op U) t) = m (F.presheaf.germ U (f z) hz t) := by
    have hp := ConcreteCategory.congr_hom (stalkPushforward_germ Mod f G.presheaf U z hz)
      (φ.hom.app (op U) t)
    change (G.presheaf.stalkPushforward Mod f z)
      (P.presheaf.germ U (f z) hz (φ.hom.app (op U) t)) = _ at hp
    have hg := stalkFunctor_map_germ_apply U (f z) hz φ.hom t
    exact hp.symm.trans (congrArg (G.presheaf.stalkPushforward Mod f z) hg.symm)
  erw [h, germ_mulSection k F a s (f z) hz, germ_mulSection, h]
  exact m.hom.map_smul _ _

private theorem res_mulSection (F : TopologicalSheaf Mod X) {U V : Opens X}
    (i : V ⟶ U) (a : LocallyConstant U k) (s : F.presheaf.obj (op U)) :
    F.presheaf.map i.op (mulSection k F a s) =
      mulSection k F (LocallyConstant.comap ((Opens.toTopCat X).map i).hom a)
        (F.presheaf.map i.op s) := by
  apply section_ext F V _ _
  intro z hz
  rw [F.presheaf.germ_res_apply i z hz, germ_mulSection, germ_mulSection,
    F.presheaf.germ_res_apply i z hz]
  rfl

private abbrev firstPull (X Y : TopCat.{0}) :=
  TopologicalSheaf.pullback Mod (TopCat.prodFst (X := X) (Y := Y))

private abbrev secondPull (X Y : TopCat.{0}) :=
  TopologicalSheaf.pullback Mod (TopCat.prodSnd (X := X) (Y := Y))

private abbrev cylinderPull (A : Set X) (Y : TopCat.{0}) :=
  TopologicalSheaf.pullback Mod (cylinderSnd A Y)

private abbrev cylinderPush (A : Set X) (Y : TopCat.{0}) :=
  TopologicalSheaf.pushforward Mod (closedCylinderInclusion A Y)

private abbrev rawClosedTensor {A : Set X} (hA : IsClosed A) (G : TopologicalSheaf Mod Y) :=
  (presheafTensor k (TopCat.of (X × Y))).obj
    (((firstPull k X Y).obj (locallyClosedConstant k A hA.isLocallyClosed)).presheaf,
      ((secondPull k X Y).obj G).presheaf)

private abbrev restrictedOpen (A : Set X) (U : Opens (TopCat.of (X × Y))) :=
  (Opens.map (closedCylinderInclusion A Y)).obj U

private def closedPairingApp {A : Set X} (hA : IsClosed A) (G : TopologicalSheaf Mod Y)
    (U : Opens (TopCat.of (X × Y))) :
    (rawClosedTensor k hA G).obj (op U) ⟶
      (((cylinderPull k A Y ⋙ cylinderPush k A Y).obj G).presheaf.obj (op U)) :=
  ((closedKernelPullbackToCylinder k hA).hom.app (op U) ⊗ₘ
      (pullbackToCylinder k (A := A) G).hom.app (op U)) ≫
    ModuleCat.ofHom (TensorProduct.lift
      (mulSectionLinear k ((cylinderPull k A Y).obj G) (restrictedOpen A U)))

private theorem closedPairingApp_tmul {A : Set X} (hA : IsClosed A) (G : TopologicalSheaf Mod Y)
    (U : Opens (TopCat.of (X × Y)))
    (a : ((firstPull k X Y).obj (locallyClosedConstant k A hA.isLocallyClosed)).presheaf.obj (op U))
    (g : ((secondPull k X Y).obj G).presheaf.obj (op U)) :
    closedPairingApp k hA G U (TensorProduct.tmul k a g) =
      mulSection k ((cylinderPull k A Y).obj G)
        ((closedKernelPullbackToCylinder k hA).hom.app (op U) a)
        ((pullbackToCylinder k (A := A) G).hom.app (op U) g) := by
  rfl

private def closedPairing {A : Set X} (hA : IsClosed A) (G : TopologicalSheaf Mod Y) :
    rawClosedTensor k hA G ⟶
      ((cylinderPush k A Y).obj ((cylinderPull k A Y).obj G)).presheaf := by
  let i := closedCylinderInclusion A Y
  let E := (firstPull k X Y).obj (locallyClosedConstant k A hA.isLocallyClosed)
  let H := (secondPull k X Y).obj G
  let F := (cylinderPull k A Y).obj G
  let α := closedKernelPullbackToCylinder k (Y := Y) hA
  let β := pullbackToCylinder k (A := A) G
  refine ⟨fun U => closedPairingApp k hA G U.unop, ?_⟩
  intro U V f
  apply ModuleCat.hom_ext
  apply TensorProduct.ext'
  intro a g
  change closedPairingApp k hA G V.unop
      ((E.presheaf.map f ⊗ₘ H.presheaf.map f) (TensorProduct.tmul k a g)) =
    F.presheaf.map ((Opens.map i).map f.unop).op
      (closedPairingApp k hA G U.unop (TensorProduct.tmul k a g))
  have ha := ConcreteCategory.congr_hom (α.hom.naturality f) a
  have hg := ConcreteCategory.congr_hom (β.hom.naturality f) g
  change α.hom.app V (E.presheaf.map f a) = _ at ha
  change β.hom.app V (H.presheaf.map f g) =
    F.presheaf.map ((Opens.map i).map f.unop).op (β.hom.app U g) at hg
  erw [ModuleCat.MonoidalCategory.tensorHom_tmul, closedPairingApp_tmul,
    closedPairingApp_tmul, res_mulSection]
  exact congrArg₂ (mulSection k F) ha hg

/-- The stalk of the closed scalar kernel at a point of its closed support. -/
def closedKernelStalkIso {A : Set X} (hA : IsClosed A) (x : A) :
    (locallyClosedConstant k A hA.isLocallyClosed).presheaf.stalk x.val ≅ ModuleCat.of k k :=
  let S := TopologicalSheaf.forget Mod X ⋙ stalkFunctor Mod x.val
  let e := stalkPushforwardNatIso k (f := subspaceInclusion A)
    hA.isClosedEmbedding_subtypeVal.isEmbedding x
  have h := isIso_scalarStalkEval k (X := TopCat.of A) x
  S.mapIso (closedKernelScalarIso k hA) ≪≫
    e.app (locallyConstantScalarSheaf k (TopCat.of A)) ≪≫
    @asIso _ _ _ _ (scalarStalkEval k (X := TopCat.of A) x) h

/-- The scalar of a germ in the closed kernel is its locally constant value. -/
theorem germ_closedKernelStalkIso {A : Set X} (hA : IsClosed A)
    (x : A) (U : Opens X) (hx : x.val ∈ U) :
    (locallyClosedConstant k A hA.isLocallyClosed).presheaf.germ U x.val hx ≫
        (closedKernelStalkIso k hA x).hom =
      ModuleCat.ofHom ((FunLike.evalLinearMap k (LocallyConstant (locallyClosedConstantDomain A U) k)
        ⟨x, hx⟩).comp
        (locallyClosedConstantToFunction k hA.isLocallyClosed U)) := by
  let i := subspaceInclusion A
  let F := locallyConstantScalarSheaf k (TopCat.of A)
  let V := (Opens.map i).obj U
  change _ ≫ (stalkFunctor Mod x.val).map (closedKernelScalarHom k hA).hom ≫
    F.presheaf.stalkPushforward Mod i x ≫ scalarStalkEval k (X := TopCat.of A) x = _
  erw [stalkFunctor_map_germ_assoc U x.val hx (closedKernelScalarHom k hA).hom,
    stalkPushforward_germ_assoc Mod i F.presheaf U x hx, germ_scalarStalkEval k V x hx]
  rfl

private def scalarFactorStalkMap {A : Set X} (hA : IsClosed A) (z : closedCylinder A Y) :
    ((firstPull k X Y).obj (locallyClosedConstant k A hA.isLocallyClosed)).presheaf.stalk
      (closedCylinderInclusion A Y z) ⟶ ModuleCat.of k k :=
  let i := closedCylinderInclusion A Y
  let L := locallyConstantScalarSheaf k (closedCylinder A Y)
  (stalkFunctor Mod (i z)).map (closedKernelPullbackToCylinder k hA).hom ≫
    L.presheaf.stalkPushforward Mod i z ≫ scalarStalkEval k z

private theorem scalarFactorStalkMap_eq {A : Set X} (hA : IsClosed A)
    (z : closedCylinder A Y) :
    (stalkPullbackSheafIso k (TopCat.prodFst (X := X) (Y := Y))
        (locallyClosedConstant k A hA.isLocallyClosed) (closedCylinderInclusion A Y z)).hom ≫
      scalarFactorStalkMap k hA z = (closedKernelStalkIso k hA z.1).hom := by
  let i := closedCylinderInclusion A Y
  let p := TopCat.prodFst (X := X) (Y := Y)
  let L := locallyConstantScalarSheaf k (closedCylinder A Y)
  let F := locallyClosedConstant k A hA.isLocallyClosed
  let e := stalkPullbackSheafIso k p F (i z)
  apply stalk_hom_ext F.presheaf
  intro U hz
  let V := (Opens.map (i ≫ p)).obj U
  let u := closedKernelToCylinder k (Y := Y) hA
  change _ ≫ e.hom ≫ (stalkFunctor Mod (i z)).map (closedKernelPullbackToCylinder k hA).hom ≫
    L.presheaf.stalkPushforward Mod i z ≫ scalarStalkEval k z = _
  refine ((reassoc_of% (germ_pullbackMate k i p u U z hz)) (scalarStalkEval k z)).trans ?_
  exact (congrArg (u.hom.app (op U) ≫ ·) (germ_scalarStalkEval k V z hz)).trans
    (germ_closedKernelStalkIso k hA z.1 U hz).symm

private theorem isIso_scalarFactorStalkMap {A : Set X} (hA : IsClosed A)
    (z : closedCylinder A Y) : IsIso (scalarFactorStalkMap k hA z) := by
  let e := stalkPullbackSheafIso k (TopCat.prodFst (X := X) (Y := Y))
    (locallyClosedConstant k A hA.isLocallyClosed) (closedCylinderInclusion A Y z)
  have : IsIso (e.hom ≫ scalarFactorStalkMap k hA z) :=
    (scalarFactorStalkMap_eq k hA z).symm ▸ (closedKernelStalkIso k hA z.1).isIso_hom
  have : IsIso e.hom := e.isIso_hom
  exact IsIso.of_isIso_comp_left e.hom _

private def secondFactorStalkMap {A : Set X} (G : TopologicalSheaf Mod Y) (z : closedCylinder A Y) :
    ((secondPull k X Y).obj G).presheaf.stalk (closedCylinderInclusion A Y z) ⟶
      ((cylinderPull k A Y).obj G).presheaf.stalk z :=
  let i := closedCylinderInclusion A Y
  (stalkFunctor Mod (i z)).map (pullbackToCylinder k (A := A) G).hom ≫
    ((cylinderPull k A Y).obj G).presheaf.stalkPushforward Mod i z

private theorem secondFactorStalkMap_eq {A : Set X} (G : TopologicalSheaf Mod Y)
    (z : closedCylinder A Y) :
    (stalkPullbackSheafIso k (TopCat.prodSnd (X := X) (Y := Y)) G
        (closedCylinderInclusion A Y z)).hom ≫ secondFactorStalkMap k G z =
      (stalkPullbackSheafIso k (cylinderSnd A Y) G z).hom := by
  let i := closedCylinderInclusion A Y
  let p := TopCat.prodSnd (X := X) (Y := Y)
  let r := cylinderSnd A Y
  let e := stalkPullbackSheafIso k p G (i z)
  apply stalk_hom_ext G.presheaf
  intro U hz
  let u := (TopologicalSheaf.pullbackPushforwardAdjunction Mod r).unit.app G
  change _ ≫ e.hom ≫ (stalkFunctor Mod (i z)).map (pullbackToCylinder k (A := A) G).hom ≫
    ((cylinderPull k A Y).obj G).presheaf.stalkPushforward Mod i z = _
  exact (germ_pullbackMate k i p u U z hz).trans
    (germ_stalkPullbackSheafIso_hom k r G U z hz).symm

private theorem isIso_secondFactorStalkMap {A : Set X} (G : TopologicalSheaf Mod Y)
    (z : closedCylinder A Y) : IsIso (secondFactorStalkMap k G z) := by
  let e := stalkPullbackSheafIso k (TopCat.prodSnd (X := X) (Y := Y)) G
    (closedCylinderInclusion A Y z)
  have : IsIso (e.hom ≫ secondFactorStalkMap k G z) :=
    (secondFactorStalkMap_eq k G z).symm ▸
      (stalkPullbackSheafIso k (cylinderSnd A Y) G z).isIso_hom
  have : IsIso e.hom := e.isIso_hom
  exact IsIso.of_isIso_comp_left e.hom _

private theorem pullbackToCylinder_natural {A : Set X} {G H : TopologicalSheaf Mod Y}
    (f : G ⟶ H) :
    (secondPull k X Y).map f ≫ pullbackToCylinder k (A := A) H =
      pullbackToCylinder k (A := A) G ≫ (cylinderPull k A Y ⋙ cylinderPush k A Y).map f := by
  exact (pullbackToCylinderNat k A Y).naturality f

private abbrev kernelExt {A : Set X} (hA : IsClosed A) (Y : TopCat.{0}) :=
  externalTensorLeft k Y (locallyClosedConstant k A hA.isLocallyClosed)

private theorem externalTensor_map_toSheafify {E E' : TopologicalSheaf Mod X} {G G' : TopologicalSheaf Mod Y}
    (f : E ⟶ E') (g : G ⟶ G') :
    let P := TopCat.of (X × Y)
    let p := firstPull k X Y
    let q := secondPull k X Y
    let T := presheafTensor k P
    let t : T.obj ((p.obj E).presheaf, (q.obj G).presheaf) ⟶
        T.obj ((p.obj E').presheaf, (q.obj G').presheaf) :=
      T.map ((p.map f).hom, (q.map g).hom)
    ((externalTensor k X Y).map (X := (E, G)) (Y := (E', G')) (f, g)).hom =
      sheafifyMap (Opens.grothendieckTopology P) t :=
  rfl

private def closedKernelTensorAt {A : Set X} (hA : IsClosed A) (G : TopologicalSheaf Mod Y) :
    (kernelExt k hA Y).obj G ⟶ (cylinderPull k A Y ⋙ cylinderPush k A Y).obj G :=
  ObjectProperty.homMk (sheafifyLift (Opens.grothendieckTopology (TopCat.of (X × Y)))
    (closedPairing k hA G) ((cylinderPull k A Y ⋙ cylinderPush k A Y).obj G).property)

private theorem closedKernelTensorAt_fac {A : Set X} (hA : IsClosed A) (G : TopologicalSheaf Mod Y) :
    toSheafTensor k
        ((firstPull k X Y).obj (locallyClosedConstant k A hA.isLocallyClosed))
        ((secondPull k X Y).obj G) ≫ (closedKernelTensorAt k hA G).hom =
      closedPairing k hA G :=
  toSheafify_sheafifyLift _ _ _

private theorem closedKernelTensorAt_natural {A : Set X} (hA : IsClosed A)
    {G H : TopologicalSheaf Mod Y} (f : G ⟶ H) :
    (kernelExt k hA Y).map f ≫ closedKernelTensorAt k hA H =
      closedKernelTensorAt k hA G ≫ (cylinderPull k A Y ⋙ cylinderPush k A Y).map f := by
  let P := TopCat.of (X × Y)
  let J := Opens.grothendieckTopology P
  let L := firstPull k X Y
  let E₀ := locallyClosedConstant k A hA.isLocallyClosed
  let E := L.obj E₀
  let R := secondPull k X Y
  let S := cylinderPull k A Y
  let C := S ⋙ cylinderPush k A Y
  let e := L.map (𝟙 E₀)
  let u : rawClosedTensor k hA G ⟶ rawClosedTensor k hA H :=
    (presheafTensor k P).map (e.hom, (R.map f).hom)
  have hu : ((kernelExt k hA Y).map f).hom = sheafifyMap J u :=
    externalTensor_map_toSheafify k (𝟙 E₀) f
  apply (TopologicalSheaf.faithful_forget Mod P).map_injective
  apply sheafify_hom_ext J _ _ (C.obj H).property
  change toSheafTensor k E (R.obj G) ≫ ((kernelExt k hA Y).map f).hom ≫
    (closedKernelTensorAt k hA H).hom =
    toSheafTensor k E (R.obj G) ≫ (closedKernelTensorAt k hA G).hom ≫ (C.map f).hom
  erw [← Category.assoc, hu, ← toSheafify_naturality J u, Category.assoc,
    closedKernelTensorAt_fac, ← Category.assoc, closedKernelTensorAt_fac]
  apply NatTrans.ext
  funext U
  apply ModuleCat.hom_ext
  apply TensorProduct.ext'
  intro a g
  change closedPairingApp k hA H U.unop
      ((e.hom.app U ⊗ₘ (R.map f).hom.app U) (TensorProduct.tmul k a g)) =
    (S.map f).hom.app (op (restrictedOpen A U.unop))
      (closedPairingApp k hA G U.unop (TensorProduct.tmul k a g))
  let α := closedKernelPullbackToCylinder k (Y := Y) hA
  let β (F : TopologicalSheaf Mod Y) := pullbackToCylinder k (A := A) F
  let g' := β G
  have hb := congrArg (fun (φ : R.obj G ⟶ C.obj H) => φ.hom.app U)
    (pullbackToCylinder_natural k (A := A) f)
  have hbg := ConcreteCategory.congr_hom hb g
  change (β H).hom.app U ((R.map f).hom.app U g) =
    (S.map f).hom.app (op (restrictedOpen A U.unop)) (g'.hom.app U g) at hbg
  have he : e.hom.app U a = a :=
    congrArg (fun (z : E ⟶ E) => z.hom.app U a) (L.map_id E₀)
  erw [ModuleCat.MonoidalCategory.tensorHom_tmul, he,
    closedPairingApp_tmul, closedPairingApp_tmul, hbg]
  exact (map_mulSection k (𝟙 (closedCylinder A Y)) (S.map f)
    (α.hom.app U a) (g'.hom.app U g)).symm

private theorem germ_map_stalkPushforward {Z : TopCat.{0}} (i : Z ⟶ X)
    {E : TopologicalSheaf Mod X} {F : TopologicalSheaf Mod Z} (f : E ⟶ (TopologicalSheaf.pushforward Mod i).obj F)
    (U : Opens X) (z : Z) (hz : i z ∈ U) :
    E.presheaf.germ U (i z) hz ≫ (stalkFunctor Mod (i z)).map f.hom ≫
      F.presheaf.stalkPushforward Mod i z =
    f.hom.app (op U) ≫ F.presheaf.germ ((Opens.map i).obj U) z hz :=
  (stalkFunctor_map_germ_assoc U (i z) hz f.hom _).trans
    (congrArg (f.hom.app (op U) ≫ ·) (stalkPushforward_germ Mod i F.presheaf U z hz))

private theorem closedPairing_germ_eq {A : Set X} (hA : IsClosed A)
    (G : TopologicalSheaf Mod Y) (U : Opens (TopCat.of (X × Y))) (z : closedCylinder A Y)
    (hz : closedCylinderInclusion A Y z ∈ U) :
    let i := closedCylinderInclusion A Y
    let F := (cylinderPull k A Y).obj G
    let E := (firstPull k X Y).obj (locallyClosedConstant k A hA.isLocallyClosed)
    let H := (secondPull k X Y).obj G
    (closedPairing k hA G).app (op U) ≫ F.presheaf.germ ((Opens.map i).obj U) z hz =
      (E.presheaf.germ U (i z) hz ⊗ₘ H.presheaf.germ U (i z) hz) ≫
      (scalarFactorStalkMap k hA z ⊗ₘ secondFactorStalkMap k G z) ≫
      (λ_ (F.presheaf.stalk z)).hom := by
  dsimp only
  let i := closedCylinderInclusion A Y
  let V := (Opens.map i).obj U
  let F := (cylinderPull k A Y).obj G
  let E := (firstPull k X Y).obj (locallyClosedConstant k A hA.isLocallyClosed)
  let H := (secondPull k X Y).obj G
  let α := closedKernelPullbackToCylinder k (Y := Y) hA
  let β := pullbackToCylinder k (A := A) G
  let u := (λ_ (F.presheaf.stalk z)).hom
  let m := scalarFactorStalkMap k hA z
  let n := secondFactorStalkMap k G z
  apply ModuleCat.hom_ext
  apply TensorProduct.ext'
  intro a b
  change F.presheaf.germ V z hz (closedPairingApp k hA G U (TensorProduct.tmul k a b)) =
    u ((m ⊗ₘ n) ((E.presheaf.germ U (i z) hz ⊗ₘ H.presheaf.germ U (i z) hz)
      (TensorProduct.tmul k a b)))
  let a' := α.hom.app (op U) a
  let b' := β.hom.app (op U) b
  let ga := E.presheaf.germ U (i z) hz a
  let gb := H.presheaf.germ U (i z) hz b
  have hh : u ((m ⊗ₘ n) ((E.presheaf.germ U (i z) hz ⊗ₘ H.presheaf.germ U (i z) hz)
      (TensorProduct.tmul k a b))) = (m ga) • (n gb) :=
    (congrArg u (ModuleCat.MonoidalCategory.tensorHom_tmul m n ga gb)).trans
      (ModuleCat.MonoidalCategory.leftUnitor_hom_apply _ _)
  have hα := ((reassoc_of% (germ_map_stalkPushforward k i α U z hz))
    (scalarStalkEval k z)).trans
      (congrArg (α.hom.app (op U) ≫ ·) (germ_scalarStalkEval k V z hz))
  have hβ := germ_map_stalkPushforward k i β U z hz
  refine (congrArg (F.presheaf.germ V z hz) (closedPairingApp_tmul k hA G U a b)).trans ?_
  refine (germ_mulSection k F a' b' z hz).trans ?_
  exact (congrArg₂ (· • ·) (ConcreteCategory.congr_hom hα a).symm
    (ConcreteCategory.congr_hom hβ b).symm).trans hh.symm

private theorem closedKernelTensorAt_stalk {A : Set X} (hA : IsClosed A)
    (G : TopologicalSheaf Mod Y) (z : closedCylinder A Y) :
    let i := closedCylinderInclusion A Y
    let F := (cylinderPull k A Y).obj G
    (stalkFunctor Mod (i z)).map (closedKernelTensorAt k hA G).hom ≫
      F.presheaf.stalkPushforward Mod i z =
    (stalkSheafTensorIso k ((firstPull k X Y).obj (locallyClosedConstant k A hA.isLocallyClosed))
      ((secondPull k X Y).obj G) (i z)).hom ≫
      (scalarFactorStalkMap k hA z ⊗ₘ secondFactorStalkMap k G z) ≫
      (λ_ (F.presheaf.stalk z)).hom := by
  dsimp only
  let i := closedCylinderInclusion A Y
  let F := (cylinderPull k A Y).obj G
  let E := (firstPull k X Y).obj (locallyClosedConstant k A hA.isLocallyClosed)
  let H := (secondPull k X Y).obj G
  let η := toSheafTensor k E H
  let S := stalkFunctor Mod (i z)
  let u := (λ_ (F.presheaf.stalk z)).hom
  let m := scalarFactorStalkMap k hA z
  let n := secondFactorStalkMap k G z
  let h : IsIso (S.map η) := stalkFunctor_map_unit_toSheafify_isIso (i z) Mod _
  apply (cancel_epi (S.map η)).1
  apply stalk_hom_ext (rawClosedTensor k hA G)
  intro U hz
  have hη := (stalkFunctor_map_germ_assoc U (i z) hz η
    (stalkSheafTensorIso k E H (i z)).hom).trans (toSheafTensor_germ k E H U (i z) hz)
  have hfac : S.map η ≫ S.map (closedKernelTensorAt k hA G).hom =
      S.map (closedPairing k hA G) :=
    (S.map_comp _ _).symm.trans (congrArg S.map (closedKernelTensorAt_fac k hA G))
  change (rawClosedTensor k hA G).germ U (i z) hz ≫ S.map η ≫
      S.map (closedKernelTensorAt k hA G).hom ≫ F.presheaf.stalkPushforward Mod i z =
    (rawClosedTensor k hA G).germ U (i z) hz ≫ S.map η ≫
      (stalkSheafTensorIso k E H (i z)).hom ≫ (m ⊗ₘ n) ≫ u
  erw [reassoc_of% hfac, stalkFunctor_map_germ_assoc U (i z) hz (closedPairing k hA G),
    stalkPushforward_germ]
  refine (closedPairing_germ_eq k hA G U z hz).trans ?_
  simpa only [Category.assoc] using (congrArg (fun g => g ≫ (m ⊗ₘ n) ≫ u) hη).symm

/-- Outside the closed cylinder, the external tensor with the closed kernel has zero stalk. -/
theorem isZero_stalk_externalTensor_closedKernel {A : Set X} (hA : IsClosed A)
    (G : TopologicalSheaf Mod Y) (x : X) (y : Y) (hx : x ∉ A) :
    IsZero (((externalTensor k X Y).obj
      (locallyClosedConstant k A hA.isLocallyClosed, G)).presheaf.stalk (x, y)) := by
  have hK : IsZero ((locallyClosedConstant k A hA.isLocallyClosed).presheaf.stalk x) := by
    have h₀ := isZero_stalk_pushforward_of_notMem_range k (f := subspaceInclusion A)
      hA.isClosedEmbedding_subtypeVal.isClosed_range (y := x)
      (fun ⟨z, hz⟩ => hx (hz ▸ z.property)) (locallyConstantScalarSheaf k (TopCat.of A))
    exact h₀.of_iso ((TopologicalSheaf.forget Mod X ⋙ stalkFunctor Mod x).mapIso
      (closedKernelScalarIso k hA))
  have hT := Functor.map_isZero (tensorRight (G.presheaf.stalk y)) hK
  exact hT.of_iso (stalkExternalTensorIso k (locallyClosedConstant k A hA.isLocallyClosed) G x y)

private theorem isIso_closedKernelTensorAt {A : Set X} (hA : IsClosed A)
    (G : TopologicalSheaf Mod Y) : IsIso (closedKernelTensorAt k hA G) := by
  apply (isIso_iff_stalkFunctor_map_iso _).2
  intro x
  let i := closedCylinderInclusion A Y
  let F := (cylinderPull k A Y).obj G
  let hi := isClosedEmbedding_closedCylinderInclusion (Y := Y) hA
  by_cases hx : x ∈ Set.range i
  · obtain ⟨z, rfl⟩ := hx
    let e := (stalkPushforwardNatIso k hi.isEmbedding z).app F
    let S := stalkFunctor Mod (i z)
    have hθ := closedKernelTensorAt_stalk k hA G z
    let α := scalarFactorStalkMap k hA z
    let β := secondFactorStalkMap k G z
    let t := tensorIso (@asIso _ _ _ _ α (isIso_scalarFactorStalkMap k hA z))
      (@asIso _ _ _ _ β (isIso_secondFactorStalkMap k G z))
    let E := (firstPull k X Y).obj (locallyClosedConstant k A hA.isLocallyClosed)
    let H := (secondPull k X Y).obj G
    let c := stalkSheafTensorIso k E H (i z) ≪≫ t ≪≫ λ_ (F.presheaf.stalk z)
    have h : IsIso (S.map (closedKernelTensorAt k hA G).hom ≫ e.hom) := by
      change IsIso (S.map (closedKernelTensorAt k hA G).hom ≫
        F.presheaf.stalkPushforward Mod i z)
      exact hθ.symm ▸ c.isIso_hom
    exact @IsIso.of_isIso_comp_right _ _ _ _ _
      (S.map (closedKernelTensorAt k hA G).hom) e.hom e.isIso_hom h
  · have hxA : x.1 ∉ A := fun h => hx ⟨(⟨x.1, h⟩, x.2), rfl⟩
    have hS := isZero_stalk_externalTensor_closedKernel k hA G x.1 x.2 hxA
    have hF := isZero_stalk_pushforward_of_notMem_range k hi.isClosed_range hx F
    exact isIso_of_source_target_iso_zero _ hS.isoZero hF.isoZero

/-- The external tensor with the closed kernel identifies with the closed direct image
of the inverse image under the second projection. -/
def closedKernelExternalTensorIso {A : Set X} (hA : IsClosed A) (Y : TopCat.{0}) :
    externalTensorLeft k Y (locallyClosedConstant k A hA.isLocallyClosed) ≅
      TopologicalSheaf.pullback Mod (TopCat.prodSnd (X := TopCat.of A) (Y := Y)) ⋙
        TopologicalSheaf.pushforward Mod (closedCylinderInclusion A Y) :=
  NatIso.ofComponents (fun G =>
    @asIso _ _ _ _ (closedKernelTensorAt k hA G) (isIso_closedKernelTensorAt k hA G))
    (fun f => closedKernelTensorAt_natural k hA f)

/-- On the closed cylinder the comparison sends a pure tensor of stalk elements
to multiplication by the scalar given by the first germ. -/
theorem closedKernelExternalTensorIso_stalk_tmul {A : Set X} (hA : IsClosed A)
    (G : TopologicalSheaf Mod Y) (x : A) (y : Y)
    (a : (locallyClosedConstant k A hA.isLocallyClosed).presheaf.stalk x.val)
    (v : G.presheaf.stalk y) :
    let i := closedCylinderInclusion A Y
    let z : closedCylinder A Y := (x, y)
    let r := TopCat.prodSnd (X := TopCat.of A) (Y := Y)
    let F := (TopologicalSheaf.pullback Mod r).obj G
    let K := locallyClosedConstant k A hA.isLocallyClosed
    ((stalkExternalTensorIso k K G x.val y).inv ≫
        (stalkFunctor Mod (i z)).map ((closedKernelExternalTensorIso k hA Y).hom.app G).hom ≫
        F.presheaf.stalkPushforward Mod i z ≫ (stalkPullbackSheafIso k r G z).inv)
      (TensorProduct.tmul k a v) = (closedKernelStalkIso k hA x).hom a • v := by
  dsimp only
  let z : closedCylinder A Y := (x, y)
  let i := closedCylinderInclusion A Y
  let r := cylinderSnd A Y
  let E₀ := locallyClosedConstant k A hA.isLocallyClosed
  let E := (firstPull k X Y).obj E₀
  let H := (secondPull k X Y).obj G
  let t := stalkSheafTensorIso k E H (i z)
  let e := stalkExternalTensorIso k E₀ G x.val y
  let α := stalkPullbackSheafIso k (TopCat.prodFst (X := X) (Y := Y)) E₀ (i z)
  let β := stalkPullbackSheafIso k (TopCat.prodSnd (X := X) (Y := Y)) G (i z)
  let ε := stalkPullbackSheafIso k r G z
  let m := scalarFactorStalkMap k hA z
  let n := secondFactorStalkMap k G z
  let av := TensorProduct.tmul k a v
  have ht : e.inv ≫ t.hom = α.hom ⊗ₘ β.hom := by
    change (((α.hom ⊗ₘ β.hom) ≫ t.inv) ≫ t.hom) = _
    exact (Category.assoc _ _ _).trans
      ((congrArg ((α.hom ⊗ₘ β.hom) ≫ ·) t.inv_hom_id).trans (Category.comp_id _))
  have hv : t.hom (e.inv av) = TensorProduct.tmul k (α.hom a) (β.hom v) :=
    (ConcreteCategory.congr_hom ht av).trans
      (ModuleCat.MonoidalCategory.tensorHom_tmul α.hom β.hom a v)
  have hs := ConcreteCategory.congr_hom (closedKernelTensorAt_stalk k hA G z) (e.inv av)
  have hraw : (λ_ (((cylinderPull k A Y).obj G).presheaf.stalk z)).hom
      ((m ⊗ₘ n) (t.hom (e.inv av))) = (m (α.hom a)) • (n (β.hom v)) :=
    (congrArg (fun b => (λ_ (((cylinderPull k A Y).obj G).presheaf.stalk z)).hom ((m ⊗ₘ n) b))
      hv).trans ((congrArg ((λ_ (((cylinderPull k A Y).obj G).presheaf.stalk z)).hom)
        (ModuleCat.MonoidalCategory.tensorHom_tmul m n _ _)).trans
      (ModuleCat.MonoidalCategory.leftUnitor_hom_apply _ _))
  have ha := ConcreteCategory.congr_hom (scalarFactorStalkMap_eq k hA z) a
  have hb := ConcreteCategory.congr_hom (secondFactorStalkMap_eq k G z) v
  have hv' : ε.inv (n (β.hom v)) = v :=
    (congrArg ε.inv hb).trans (ConcreteCategory.congr_hom ε.hom_inv_id v)
  refine (congrArg ε.inv (hs.trans hraw)).trans ?_
  exact (ε.inv.hom.map_smul _ _).trans (congrArg₂ (· • ·) ha hv')

private def scalarRestrictAlong {Z : TopCat.{0}} (f : Z ⟶ X) :
    locallyConstantScalarSheaf k X ⟶
      (TopologicalSheaf.pushforward Mod f).obj (locallyConstantScalarSheaf k Z) :=
  ObjectProperty.homMk
    { app := fun U => ModuleCat.ofHom (LocallyConstant.comapₗ k
        ⟨fun z : (Opens.map f).obj U.unop => ⟨f z.val, z.property⟩,
          (f.hom.continuous.comp continuous_subtype_val).subtype_mk _⟩)
      naturality := by
        intro U V i
        apply ModuleCat.hom_ext
        rfl }

/-- Scalar restriction for two closed subsets of the same space. -/
abbrev closedKernelRestrict {A B : Set X} (hA : IsClosed A) (hB : IsClosed B) (h : A ⊆ B) :
    locallyClosedConstant k B hB.isLocallyClosed ⟶ locallyClosedConstant k A hA.isLocallyClosed :=
  locallyClosedConstantRestrict k hA.isLocallyClosed hB.isLocallyClosed h
    (hA.preimage continuous_subtype_val)

private theorem closedKernelPullbackToCylinder_restrict {A B : Set X}
    (hA : IsClosed A) (hB : IsClosed B) (h : A ⊆ B) :
    (firstPull k X Y).map (closedKernelRestrict k hA hB h) ≫ closedKernelPullbackToCylinder k hA =
    closedKernelPullbackToCylinder k hB ≫
      (cylinderPush k B Y).map (scalarRestrictAlong k (closedCylinderMap h Y)) := by
  let p := TopCat.prodFst (X := X) (Y := Y)
  let adj := TopologicalSheaf.pullbackPushforwardAdjunction Mod p
  let E := locallyClosedConstant k B hB.isLocallyClosed
  let L := locallyConstantScalarSheaf k (closedCylinder A Y)
  let ι := closedCylinderMap h Y
  let u := (cylinderPush k B Y).map (scalarRestrictAlong k ι)
  apply (adj.homEquiv E ((cylinderPush k A Y).obj L)).injective
  change adj.homEquiv _ _ ((firstPull k X Y).map (closedKernelRestrict k hA hB h) ≫
      (adj.homEquiv _ _).symm (closedKernelToCylinder k hA)) =
    adj.homEquiv _ _ ((adj.homEquiv _ _).symm (closedKernelToCylinder k hB) ≫ u)
  rw [adj.homEquiv_naturality_left, adj.homEquiv_naturality_right,
    Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  apply (TopologicalSheaf.forget Mod X).map_injective
  apply NatTrans.ext
  funext U
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro s
  apply LocallyConstant.ext
  intro z
  exact locallyClosedConstantRestrict_app_apply k hA.isLocallyClosed hB.isLocallyClosed h
    (hA.preimage continuous_subtype_val) U.unop s (cylinderFirstDomain (Y := Y) U.unop z)

private def pullbackToSubCylinder {A B : Set X} (h : A ⊆ B) (G : TopologicalSheaf Mod Y) :
    (cylinderPull k B Y).obj G ⟶
      (TopologicalSheaf.pushforward Mod (closedCylinderMap h Y)).obj ((cylinderPull k A Y).obj G) :=
  let j := closedCylinderMap h Y
  (TopologicalSheaf.pullbackPushforwardAdjunction Mod j).unit.app ((cylinderPull k B Y).obj G) ≫
    (TopologicalSheaf.pushforward Mod j).map ((pullbackCompIso k j (cylinderSnd B Y)).hom.app G)

private theorem pullbackToCylinder_restrict {A B : Set X} (h : A ⊆ B) (G : TopologicalSheaf Mod Y) :
    pullbackToCylinder k (A := A) G =
      pullbackToCylinder k (A := B) G ≫
        (cylinderPush k B Y).map (pullbackToSubCylinder k h G) := by
  let p := TopCat.prodSnd (X := X) (Y := Y)
  let j := closedCylinderMap h Y
  let rB := cylinderSnd B Y
  let rA := cylinderSnd A Y
  let adj := TopologicalSheaf.pullbackPushforwardAdjunction Mod p
  let adjA := TopologicalSheaf.pullbackPushforwardAdjunction Mod rA
  let adjB := TopologicalSheaf.pullbackPushforwardAdjunction Mod rB
  let u := (cylinderPush k B Y).map (pullbackToSubCylinder k h G)
  let C := cylinderPull k A Y ⋙ cylinderPush k A Y
  let D := cylinderPull k B Y ⋙ cylinderPush k B Y
  let hA : G ⟶ (TopologicalSheaf.pushforward Mod p).obj (C.obj G) := adjA.unit.app G
  let hB : G ⟶ (TopologicalSheaf.pushforward Mod p).obj (D.obj G) := adjB.unit.app G
  refine Eq.trans ?_ (adj.homEquiv_naturality_right_symm hB u)
  change (adj.homEquiv _ _).symm hA =
    (adj.homEquiv _ _).symm (hB ≫ (TopologicalSheaf.pushforward Mod p).map u)
  apply congrArg (adj.homEquiv G (C.obj G)).symm
  have he := unit_pullbackCompIso_hom_app k j rB G
  change adjA.unit.app G = adjB.unit.app G ≫ (TopologicalSheaf.pushforward Mod rB).map
    (pullbackToSubCylinder k h G)
  rw [pullbackToSubCylinder, Functor.map_comp]
  exact he.symm

/-- Restriction of the pushed-forward constant sheaves on two nested closed subsets. -/
def closedConstantPushforwardRestrict {A B : Set X} (h : A ⊆ B) :
    (TopologicalSheaf.pushforward Mod (subspaceInclusion B)).obj
        ((constantSheaf (Opens.grothendieckTopology (TopCat.of B)) Mod).obj (ModuleCat.of k k)) ⟶
      (TopologicalSheaf.pushforward Mod (subspaceInclusion A)).obj
        ((constantSheaf (Opens.grothendieckTopology (TopCat.of A)) Mod).obj (ModuleCat.of k k)) :=
  let j : TopCat.of A ⟶ TopCat.of B := TopCat.ofHom (ContinuousMap.inclusion h)
  let iB := TopologicalSheaf.pushforward Mod (subspaceInclusion B)
  let iA := TopologicalSheaf.pushforward Mod (subspaceInclusion A)
  iB.map (constantScalarSheafIso k (TopCat.of B)).hom ≫
    iB.map (scalarRestrictAlong k j) ≫ iA.map (constantScalarSheafIso k (TopCat.of A)).inv

private theorem closedKernelScalarIso_restrict {A B : Set X}
    (hA : IsClosed A) (hB : IsClosed B) (h : A ⊆ B) :
    closedKernelRestrict k hA hB h ≫ (closedKernelScalarIso k hA).hom =
      (closedKernelScalarIso k hB).hom ≫
        (TopologicalSheaf.pushforward Mod (subspaceInclusion B)).map
          (scalarRestrictAlong k (TopCat.ofHom (ContinuousMap.inclusion h) :
            TopCat.of A ⟶ TopCat.of B)) := by
  apply (TopologicalSheaf.forget Mod X).map_injective
  apply NatTrans.ext
  funext U
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro s
  apply LocallyConstant.ext
  intro z
  exact locallyClosedConstantRestrict_app_apply k hA.isLocallyClosed hB.isLocallyClosed h
    (hA.preimage continuous_subtype_val) U.unop s z

/-- The closed-case direct-image formula carries scalar restriction to restriction of
the pushed-forward constant sheaves. -/
theorem locallyClosedConstantIsoClosedPushforward_restrict {A B : Set X}
    (hA : IsClosed A) (hB : IsClosed B) (h : A ⊆ B) :
    closedKernelRestrict k hA hB h ≫ (locallyClosedConstantIsoClosedPushforward k hA).hom =
      (locallyClosedConstantIsoClosedPushforward k hB).hom ≫
        closedConstantPushforwardRestrict k h := by
  let iB := TopologicalSheaf.pushforward Mod (subspaceInclusion B)
  let iA := TopologicalSheaf.pushforward Mod (subspaceInclusion A)
  let eB := iB.mapIso (constantScalarSheafIso k (TopCat.of B))
  let eA := iA.mapIso (constantScalarSheafIso k (TopCat.of A))
  let j : TopCat.of A ⟶ TopCat.of B := TopCat.ofHom (ContinuousMap.inclusion h)
  let r := iB.map (scalarRestrictAlong k j)
  change closedKernelRestrict k hA hB h ≫ (closedKernelScalarIso k hA).hom ≫ eA.inv =
    ((closedKernelScalarIso k hB).hom ≫ eB.inv) ≫ eB.hom ≫ r ≫ eA.inv
  erw [← Category.assoc, closedKernelScalarIso_restrict, Category.assoc,
    Category.assoc, eB.inv_hom_id_assoc]
  rfl

/-- Pairing with the closed kernel commutes with restriction along nested closed cylinders. -/
theorem closedKernelExternalTensorIso_restrict {A B : Set X}
    (hA : IsClosed A) (hB : IsClosed B) (h : A ⊆ B) :
    externalTensorLeftMap k Y (closedKernelRestrict k hA hB h) ≫
      (closedKernelExternalTensorIso k hA Y).hom =
    (closedKernelExternalTensorIso k hB Y).hom ≫
      BandConvolution.corrSheaf k (closedCylinderMap h Y)
        (TopCat.prodSnd (X := TopCat.of B) (Y := Y)) (closedCylinderInclusion B Y) := by
  apply NatTrans.ext
  funext G
  let P := TopCat.of (X × Y)
  let J := Opens.grothendieckTopology P
  let L := firstPull k X Y
  let R := secondPull k X Y
  let K := locallyClosedConstant k B hB.isLocallyClosed
  let E := L.obj K
  let H := R.obj G
  let ρ := closedKernelRestrict k hA hB h
  let j := closedCylinderMap h Y
  let π := pullbackToSubCylinder k h G
  let C := cylinderPull k A Y ⋙ cylinderPush k A Y
  let φ := (cylinderPush k B Y).map π
  let e := R.map (𝟙 G)
  let t : rawClosedTensor k hB G ⟶ rawClosedTensor k hA G :=
    (presheafTensor k P).map ((L.map ρ).hom, e.hom)
  have ht : ((externalTensorLeftMap k Y ρ).app G).hom = sheafifyMap J t :=
    externalTensor_map_toSheafify k ρ (𝟙 G)
  have hφ : (BandConvolution.corrSheaf k j (cylinderSnd B Y)
      (closedCylinderInclusion B Y)).app G = φ := by
    change _ = (cylinderPush k B Y).map
      ((TopologicalSheaf.pullbackPushforwardAdjunction Mod j).unit.app
          ((cylinderPull k B Y).obj G) ≫
        (TopologicalSheaf.pushforward Mod j).map ((pullbackCompIso k j (cylinderSnd B Y)).hom.app G))
    rw [Functor.map_comp]
    rfl
  change (externalTensorLeftMap k Y ρ).app G ≫ (closedKernelExternalTensorIso k hA Y).hom.app G =
    (closedKernelExternalTensorIso k hB Y).hom.app G ≫
      (BandConvolution.corrSheaf k j (cylinderSnd B Y) (closedCylinderInclusion B Y)).app G
  erw [hφ]
  apply (TopologicalSheaf.faithful_forget Mod P).map_injective
  apply sheafify_hom_ext J _ _ (C.obj G).property
  change toSheafTensor k E H ≫ ((externalTensorLeftMap k Y ρ).app G).hom ≫
      (closedKernelTensorAt k hA G).hom =
    toSheafTensor k E H ≫ (closedKernelTensorAt k hB G).hom ≫ φ.hom
  erw [← Category.assoc, ht, ← toSheafify_naturality J t, Category.assoc,
    closedKernelTensorAt_fac, ← Category.assoc, closedKernelTensorAt_fac]
  apply NatTrans.ext
  funext U
  apply ModuleCat.hom_ext
  apply TensorProduct.ext'
  intro a g
  let V := restrictedOpen B U.unop
  let α := closedKernelPullbackToCylinder k (Y := Y) hB
  let β := pullbackToCylinder k (A := B) G
  let α' := closedKernelPullbackToCylinder k (Y := Y) hA
  let β' := pullbackToCylinder k (A := A) G
  have hα := ConcreteCategory.congr_hom
    (congrArg (fun (f : E ⟶ _) => f.hom.app U)
      (closedKernelPullbackToCylinder_restrict k (Y := Y) hA hB h)) a
  have hβ := ConcreteCategory.congr_hom
    (congrArg (fun (f : H ⟶ _) => f.hom.app U) (pullbackToCylinder_restrict k h G)) g
  change closedPairingApp k hA G U.unop
      (((L.map ρ).hom.app U ⊗ₘ e.hom.app U) (TensorProduct.tmul k a g)) =
    π.hom.app (op V) (closedPairingApp k hB G U.unop (TensorProduct.tmul k a g))
  have ha : α'.hom.app U ((L.map ρ).hom.app U a) =
      (scalarRestrictAlong k j).hom.app (op V) (α.hom.app U a) := hα
  have hg : β'.hom.app U g = π.hom.app (op V) (β.hom.app U g) := hβ
  have he : e.hom.app U g = g :=
    congrArg (fun (z : H ⟶ H) => z.hom.app U g) (R.map_id G)
  erw [ModuleCat.MonoidalCategory.tensorHom_tmul, he,
    closedPairingApp_tmul, closedPairingApp_tmul, ha, hg]
  exact (map_mulSection k j π (α.hom.app U a) (β.hom.app U g)).symm

section Derived

variable {l : Type} [Field l] {X Y : TopCat.{0}} {A B : Set X}
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} l) Y)]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} l) (TopCat.of (X × Y)))]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} l) (closedCylinder A Y))]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} l) (closedCylinder B Y))]

private def closedTensorPlusComparison (hA : IsClosed A) :
    externalTensorLeftPlus l (Y := Y) (locallyClosedConstant l A hA.isLocallyClosed) ⟶
      pullbackPlus l (cylinderSnd A Y) ⋙ pushforwardPlus l (closedCylinderInclusion A Y) :=
  Functor.natTransOfIsRightDerivedFunctorComp
    (mapCochainComplexPlusCompIso (closedKernelExternalTensorIso l hA Y).symm)
    DerivedCategory.Plus.Q DerivedCategory.Plus.Q DerivedCategory.Plus.Q
    (CochainComplex.Plus.quasiIso _)
    (cylinderPull l A Y).rightDerivedFunctorPlusUnit
    (cylinderPush l A Y).rightDerivedFunctorPlusUnit
    (kernelExt l hA Y).rightDerivedFunctorPlusUnit

private theorem isIso_closedTensorPlusComparison (hA : IsClosed A) :
    IsIso (closedTensorPlusComparison (l := l) (Y := Y) hA) := by
  let e := mapCochainComplexPlusCompIso (closedKernelExternalTensorIso l hA Y).symm
  let F := cylinderPush l A Y
  have : PreservesFiniteColimits F :=
    preservesFiniteColimits_pushforward_of_isClosedEmbedding l
      (isClosedEmbedding_closedCylinderInclusion (Y := Y) hA)
  have : PreservesFiniteLimits F := by
    change PreservesFiniteLimits (TopologicalSheaf.pushforward _ (closedCylinderInclusion A Y))
    infer_instance
  have := Localization.essSurj (DerivedCategory.Plus.Q (C := TopologicalSheaf (ModuleCat.{0} l) Y))
    (CochainComplex.Plus.quasiIso _)
  rw [NatTrans.isIso_iff_isIso_app]
  intro R
  rw [← NatTrans.isIso_app_iff_of_iso _ (DerivedCategory.Plus.Q.objObjPreimageIso R)]
  exact Functor.isIso_natTransOfIsRightDerivedFunctorComp_app e _ _ _ _ _ _ _ _

/-- The derived closed-kernel comparison is the termwise sheaf comparison on a
bounded-below complex. -/
def closedKernelExternalTensorPlusIso (hA : IsClosed A) :
    externalTensorLeftPlus l (Y := Y) (locallyClosedConstant l A hA.isLocallyClosed) ≅
      pullbackPlus l (TopCat.prodSnd (X := TopCat.of A) (Y := Y)) ⋙
        pushforwardPlus l (closedCylinderInclusion A Y) :=
  @asIso _ _ _ _ (closedTensorPlusComparison hA) (isIso_closedTensorPlusComparison hA)

private theorem closedKernelExternalTensorPlusIso_fac (hA : IsClosed A)
    (K : CochainComplex.Plus (TopologicalSheaf (ModuleCat.{0} l) Y)) :
    (kernelExt l hA Y).rightDerivedFunctorPlusUnit.app K ≫
      (closedKernelExternalTensorPlusIso (l := l) hA).hom.app (DerivedCategory.Plus.Q.obj K) =
    DerivedCategory.Plus.Q.map ((NatTrans.mapCochainComplexPlus
      (closedKernelExternalTensorIso l hA Y).hom).app K) ≫
      BandConvolution.corrComparison l (cylinderSnd A Y) (closedCylinderInclusion A Y) K :=
  Functor.comp_natTransOfIsRightDerivedFunctorComp_app
    (mapCochainComplexPlusCompIso (closedKernelExternalTensorIso l hA Y).symm)
    DerivedCategory.Plus.Q DerivedCategory.Plus.Q DerivedCategory.Plus.Q
    (CochainComplex.Plus.quasiIso _)
    (cylinderPull l A Y).rightDerivedFunctorPlusUnit
    (cylinderPush l A Y).rightDerivedFunctorPlusUnit
    (kernelExt l hA Y).rightDerivedFunctorPlusUnit K

/-- Under the closed-kernel comparison, the derived scalar restriction is the derived unit
of the inclusion of cylinders, transported by the inverse- and direct-image composition
isomorphisms. -/
theorem closedKernelExternalTensorPlusIso_restrict
    (hA : IsClosed A) (hB : IsClosed B) (h : A ⊆ B) :
    externalTensorLeftPlusMap l (Y := Y) (closedKernelRestrict l hA hB h) ≫
      (closedKernelExternalTensorPlusIso (l := l) hA).hom =
    (closedKernelExternalTensorPlusIso (l := l) hB).hom ≫
      corrRestr l (closedCylinderMap h Y)
        (TopCat.prodSnd (X := TopCat.of B) (Y := Y)) (closedCylinderInclusion B Y) := by
  let η := (kernelExt l hB Y).rightDerivedFunctorPlusUnit
  let τ := externalTensorLeftMap l Y (closedKernelRestrict l hA hB h)
  let j := closedCylinderMap h Y
  let p := cylinderSnd B Y
  let q := closedCylinderInclusion B Y
  let σ := BandConvolution.corrSheaf l j p q
  let θA := (closedKernelExternalTensorIso l hA Y).hom
  let θB := (closedKernelExternalTensorIso l hB Y).hom
  let Q := DerivedCategory.Plus.Q (C := TopologicalSheaf (ModuleCat.{0} l) Y)
  let W := CochainComplex.Plus.quasiIso (TopologicalSheaf (ModuleCat.{0} l) Y)
  let Q' := DerivedCategory.Plus.Q (C := TopologicalSheaf (ModuleCat.{0} l) (TopCat.of (X × Y)))
  apply Functor.rightDerived_ext _ η W _ _ _
  apply NatTrans.ext
  funext K
  change η.app K ≫ τ.rightDerivedFunctorPlus.app (Q.obj K) ≫
        (closedKernelExternalTensorPlusIso (l := l) hA).hom.app (Q.obj K) =
    η.app K ≫ (closedKernelExternalTensorPlusIso (l := l) hB).hom.app (Q.obj K) ≫
      (corrRestr l j p q).app (Q.obj K)
  let a := (closedKernelExternalTensorPlusIso (l := l) hA).hom.app (Q.obj K)
  let b := (corrRestr l j p q).app (Q.obj K)
  let t := τ.mapCochainComplexPlus.app K
  let f := θA.mapCochainComplexPlus.app K
  let g := θB.mapCochainComplexPlus.app K
  let r := σ.mapCochainComplexPlus.app K
  let c := BandConvolution.corrComparison l (j ≫ p) (j ≫ q) K
  have hcochain : t ≫ f = g ≫ r :=
    congrArg (fun u => (NatTrans.mapCochainComplexPlus u).app K)
      (closedKernelExternalTensorIso_restrict l (Y := Y) hA hB h)
  have hL := (τ.rightDerivedFunctorPlus_fac_app_assoc K a).trans
    (congrArg (Q'.map t ≫ ·) (closedKernelExternalTensorPlusIso_fac hA K))
  have hR := ((reassoc_of% (closedKernelExternalTensorPlusIso_fac hB K)) b).trans
    (congrArg (Q'.map g ≫ ·) (BandConvolution.corrComparison_restr l j p q K))
  exact hL.trans ((Q'.map_comp_assoc t f c).symm.trans
    ((congrArg (fun m => Q'.map m ≫ c) hcochain).trans
      ((Q'.map_comp_assoc g r c).trans hR.symm)))

end Derived

end TDA.Sheaf
