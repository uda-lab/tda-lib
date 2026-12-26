import TDA.Sheaf.FlasqueAcyclic
import TDA.Sheaf.RightDerivedHomologyNaturality

/-!
# Derived sections on opens

For a sheaf of modules on a space `X`, taking sections over an open `U` is a left exact
functor. Its right derived functor on bounded below complexes is `derivedSections`.
Inclusions of opens induce restriction transformations, and flasque complexes compute
these functors by taking sections termwise. The value on an open agrees with derived
global sections on the open subspace. Sections of a derived direct image on an open
identify with sections on its preimage, compatibly with restriction and composition.
-/

set_option autoImplicit false

noncomputable section

open CategoryTheory DerivedCategory Limits Opposite TopologicalSpace

namespace TDA.Sheaf

variable (k : Type) [Ring k]

set_option quotPrecheck false in
local notation "Mod" => ModuleCat.{0} k
set_option quotPrecheck false in
local notation "Sh[" X "]" => TopologicalSheaf (ModuleCat.{0} k) X
local notation "η" => Functor.rightDerivedFunctorPlusUnit

variable {X Y Z : TopCat.{0}}

/-- Sections of a sheaf of modules over the open `U`. -/
abbrev openSections (U : Opens X) : Sh[X] ⥤ Mod :=
  TopologicalSheaf.forget Mod X ⋙ (evaluation (Opens X)ᵒᵖ Mod).obj (op U)

/-- Taking sections over an open is additive. -/
instance openSections_additive (U : Opens X) : (openSections k U).Additive where
  map_add := rfl

/-- Evaluation of sheaves over an open preserves finite limits. -/
instance openSections_preservesFiniteLimits (U : Opens X) :
    PreservesFiniteLimits (openSections k U) := by
  let F := TopologicalSheaf.forget Mod X
  let E := (evaluation (Opens X)ᵒᵖ Mod).obj (op U)
  have : PreservesFiniteLimits E := inferInstance
  exact comp_preservesFiniteLimits F E

/-- The natural restriction of sections along `V ≤ U`. -/
def openSectionsRestr {U V : Opens X} (h : V ≤ U) : openSections k U ⟶ openSections k V where
  app F := F.presheaf.map (homOfLE h).op
  naturality _ _ f := (f.hom.naturality (homOfLE h).op).symm

/-- Flasque sheaves form an acyclic class for taking sections over any open. -/
theorem acyclicClass_openSections (U : Opens X) :
    AcyclicClass (openSections k U) (fun F => TopCat.Sheaf.IsFlasque F) := by
  have := pushforward_additive k (toPt X)
  let h := acyclicClass_isFlasque (k := k) (toPt X)
  refine
    { zero := h.zero
      quot := h.quot
      retract := h.retract
      injective := h.injective
      shortExact := ?_ }
  intro S hS hF
  have : TopCat.Sheaf.IsFlasque S.X₁ := hF
  have := hS.mono_f
  refine ShortComplex.ShortExact.mk'
    (hS.exact.map_of_mono_of_preservesKernel (openSections k U) inferInstance inferInstance) ?_ ?_
  · change Mono ((openSections k U).map S.f)
    infer_instance
  · exact epi_of_shortExact hS U

section Open

variable [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) X)]
  [HasDerivedCategory (ModuleCat.{0} k)]

/-- The right derived functor of sections over `U` on the bounded below derived category. -/
abbrev derivedSections (U : Opens X) : Plus (Sh[X]) ⥤ Plus Mod :=
  (openSections k U).rightDerivedFunctorPlus

/-- The canonical derived restriction from sections on `U` to sections on `V ≤ U`. -/
def derivedSectionsRestr {U V : Opens X} (h : V ≤ U) :
    derivedSections k U ⟶ derivedSections k V :=
  (openSectionsRestr k h).rightDerivedFunctorPlus

/-- Restriction to the same open is the identity. -/
@[simp]
theorem derivedSectionsRestr_id (U : Opens X) :
    derivedSectionsRestr k (le_rfl : U ≤ U) = 𝟙 _ := by
  have h : openSectionsRestr k (le_rfl : U ≤ U) = 𝟙 _ := by
    apply NatTrans.ext
    funext F
    exact F.presheaf.map_id _
  simp [derivedSectionsRestr, h]

/-- Restricting via an intermediate open is restriction along the composite inclusion. -/
@[reassoc]
theorem derivedSectionsRestr_comp {U V W : Opens X} (h : V ≤ U) (h' : W ≤ V) :
    derivedSectionsRestr k h ≫ derivedSectionsRestr k h' =
      derivedSectionsRestr k (h'.trans h) := by
  have he : openSectionsRestr k h ≫ openSectionsRestr k h' =
      openSectionsRestr k (h'.trans h) := by
    apply NatTrans.ext
    funext F
    exact (F.presheaf.map_comp (homOfLE h).op (homOfLE h').op).symm
  simp only [derivedSectionsRestr, ← NatTrans.rightDerivedFunctorPlus_comp, he]

/-- The termwise restriction on a complex intertwines its two derived-sections comparisons. -/
@[reassoc]
theorem derivedSectionsRestr_fac_app {U V : Opens X} (h : V ≤ U)
    (K : CochainComplex.Plus (Sh[X])) :
    (η (openSections k U)).app K ≫ (derivedSectionsRestr k h).app (Plus.Q.obj K) =
      Plus.Q.map ((openSectionsRestr k h).mapCochainComplexPlus.app K) ≫
        (η (openSections k V)).app K :=
  (openSectionsRestr k h).rightDerivedFunctorPlus_fac_app K

/-- The comparison from termwise sections to derived sections is invertible
on flasque complexes. -/
theorem isIso_derivedSections_comparison_of_isFlasque (U : Opens X)
    (K : CochainComplex.Plus (Sh[X])) [∀ n, TopCat.Sheaf.IsFlasque (K.obj.X n)] :
    IsIso ((η (openSections k U)).app K) :=
  isIso_rightDerivedFunctorPlusUnit_app_of_acyclicClass (acyclicClass_openSections k U) K
    (fun _ => inferInstance)

/-- Degree-zero derived sections of a single sheaf are its ordinary sections, naturally. -/
def derivedSectionsH0Iso (U : Opens X) :
    Plus.singleFunctor (Sh[X]) 0 ⋙ derivedSections k U ⋙ Plus.homologyFunctor Mod 0 ≅
      openSections k U :=
  homologyZeroRightDerivedSingleIso (openSections k U)

/-- Under the degree-zero identification, derived restriction is ordinary restriction. -/
@[reassoc]
theorem derivedSectionsH0Iso_restrict {U V : Opens X} (h : V ≤ U) (F : Sh[X]) :
    (Plus.homologyFunctor Mod 0).map
        ((derivedSectionsRestr k h).app ((Plus.singleFunctor _ 0).obj F)) ≫
      (derivedSectionsH0Iso k V).hom.app F =
    (derivedSectionsH0Iso k U).hom.app F ≫ (openSectionsRestr k h).app F := by
  simp only [derivedSectionsH0Iso, derivedSectionsRestr]
  apply ((homologyZeroRightDerivedSingleIso (openSections k U)).app F).inv_comp_eq.mp
  change (homologyZeroRightDerivedSingleIso (openSections k U)).inv.app F ≫ _ = _
  simpa only [Iso.inv_hom_id_app, Category.comp_id] using
    homologyZeroRightDerivedSingleIso_inv_naturality_assoc (openSectionsRestr k h) F
      ((homologyZeroRightDerivedSingleIso (openSections k V)).hom.app F)

end Open

section Comparison

variable [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) X)]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) Y)]
  [HasDerivedCategory (ModuleCat.{0} k)]

private def sectionsCompComparison (F : Sh[X] ⥤ Sh[Y]) [F.Additive]
    (U : Opens X) (V : Opens Y) (e : F ⋙ openSections k V ≅ openSections k U) :
    derivedSections k U ⟶ F.rightDerivedFunctorPlus ⋙ derivedSections k V :=
  Functor.natTransOfIsRightDerivedFunctorComp (mapCochainComplexPlusCompIso e)
    Plus.Q Plus.Q Plus.Q (CochainComplex.Plus.quasiIso _)
    (η F) (η (openSections k V)) (η (openSections k U))

private theorem isIso_sectionsCompComparison (F : Sh[X] ⥤ Sh[Y]) [F.Additive]
    (U : Opens X) (V : Opens Y) (e : F ⋙ openSections k V ≅ openSections k U)
    (hF : ∀ (A : Sh[X]) [Injective A], TopCat.Sheaf.IsFlasque (F.obj A)) :
    IsIso (sectionsCompComparison k F U V e) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro A
  obtain ⟨i, hi⟩ := A.property
  have : A.IsGE i := (A.isGE_ι_obj_iff i).1 hi
  obtain ⟨L, _, ⟨a⟩⟩ := Plus.exists_injective_nonempty_iso A i
  rw [← NatTrans.isIso_app_iff_of_iso _ a]
  let K := (InjectiveObject.ι (Sh[X])).mapCochainComplexPlus.obj L
  have (n : ℤ) : Injective (K.obj.X n) := (L.obj.X n).property
  have (n : ℤ) : TopCat.Sheaf.IsFlasque (K.obj.X n) :=
    isFlasque_of_injective k (K.obj.X n).toMathlib
  have (n : ℤ) : TopCat.Sheaf.IsFlasque ((F.mapCochainComplexPlus.obj K).obj.X n) :=
    hF (K.obj.X n)
  have := isIso_rightDerivedFunctorPlusUnit_app_of_injective F K
  have := isIso_derivedSections_comparison_of_isFlasque k U K
  have := isIso_derivedSections_comparison_of_isFlasque k V (F.mapCochainComplexPlus.obj K)
  exact Functor.isIso_natTransOfIsRightDerivedFunctorComp_app _ _ _ _ _ _ _ _ K

private def pushforwardSectionsComparison (f : X ⟶ Y) (I : Opens Y) :
    derivedSections k ((Opens.map f).obj I) ⟶ pushforwardPlus k f ⋙ derivedSections k I :=
  sectionsCompComparison k (TopologicalSheaf.pushforward Mod f) _ I (Iso.refl _)

/-- Derived sections of a direct image are naturally the derived sections on the preimage. -/
def derivedSectionsPushforwardIso (f : X ⟶ Y) (I : Opens Y) :
    pushforwardPlus k f ⋙ derivedSections k I ≅ derivedSections k ((Opens.map f).obj I) := by
  haveI : IsIso (pushforwardSectionsComparison k f I) :=
    isIso_sectionsCompComparison k (TopologicalSheaf.pushforward Mod f) _ I (Iso.refl _)
      (fun A hA =>
        letI : Injective A := hA
        haveI : TopCat.Sheaf.IsFlasque A := isFlasque_of_injective k A.toMathlib
        TopCat.Sheaf.IsFlasque.pushforward_isFlasque A f)
  exact (asIso (pushforwardSectionsComparison k f I)).symm

/-- The inverse direct-image isomorphism is characterized by the termwise section comparisons. -/
@[reassoc]
theorem derivedSectionsPushforwardIso_inv_fac_app (f : X ⟶ Y) (I : Opens Y)
    (K : CochainComplex.Plus (Sh[X])) :
    (η (openSections k ((Opens.map f).obj I))).app K ≫
        (derivedSectionsPushforwardIso k f I).inv.app (Plus.Q.obj K) =
      (η (openSections k I)).app ((TopologicalSheaf.pushforward Mod f).mapCochainComplexPlus.obj K) ≫
        (derivedSections k I).map ((η (TopologicalSheaf.pushforward Mod f)).app K) := by
  let e : TopologicalSheaf.pushforward Mod f ⋙ openSections k I ≅
      openSections k ((Opens.map f).obj I) := Iso.refl _
  have h := Functor.comp_natTransOfIsRightDerivedFunctorComp_app (mapCochainComplexPlusCompIso e)
    Plus.Q Plus.Q Plus.Q (CochainComplex.Plus.quasiIso _)
    (η (TopologicalSheaf.pushforward Mod f)) (η (openSections k I))
    (η (openSections k ((Opens.map f).obj I))) K
  change _ ≫ (pushforwardSectionsComparison k f I).app _ = _
  have he : (mapCochainComplexPlusCompIso e).inv.app K = 𝟙 _ := rfl
  have hq : Plus.Q.map ((mapCochainComplexPlusCompIso e).inv.app K) = 𝟙 _ := by
    rw [he]
    exact Plus.Q.map_id _
  refine h.trans ?_
  rw [hq]
  exact Category.id_comp _

private theorem restrict_pushforward (f : X ⟶ Y) {I J : Opens Y} (h : J ≤ I) :
    (derivedSectionsPushforwardIso k f I).inv ≫
        Functor.whiskerLeft (pushforwardPlus k f) (derivedSectionsRestr k h) =
      derivedSectionsRestr k ((Opens.map f).monotone h) ≫
        (derivedSectionsPushforwardIso k f J).inv := by
  apply Functor.rightDerived_ext _ (η (openSections k ((Opens.map f).obj I)))
    (CochainComplex.Plus.quasiIso _) _ _ _
  apply NatTrans.ext
  funext K
  let F := TopologicalSheaf.pushforward Mod f
  let B := F.mapCochainComplexPlus.obj K
  let m := (η F).app K
  let δ := derivedSectionsRestr k h
  let u := (η (openSections k I)).app B
  let v := (η (openSections k J)).app B
  let r := Plus.Q.map ((openSectionsRestr k h).mapCochainComplexPlus.app B)
  let ρ := derivedSectionsRestr k ((Opens.map f).monotone h)
  let eI := (derivedSectionsPushforwardIso k f I).inv.app (Plus.Q.obj K)
  let eJ := (derivedSectionsPushforwardIso k f J).inv.app (Plus.Q.obj K)
  let a := (η (openSections k ((Opens.map f).obj I))).app K
  let b := (η (openSections k ((Opens.map f).obj J))).app K
  change a ≫ eI ≫ δ.app ((pushforwardPlus k f).obj (Plus.Q.obj K)) =
    a ≫ ρ.app (Plus.Q.obj K) ≫ eJ
  let t := δ.app ((pushforwardPlus k f).obj (Plus.Q.obj K))
  let t' := δ.app (Plus.Q.obj B)
  let mI := (derivedSections k I).map m
  let mJ := (derivedSections k J).map m
  have hleft : a ≫ eI ≫ t = r ≫ b ≫ eJ :=
    (Category.assoc a eI t).symm.trans <|
      (congrArg (· ≫ t) (derivedSectionsPushforwardIso_inv_fac_app k f I K)).trans <|
      (Category.assoc u mI t).trans <|
      (congrArg (u ≫ ·) (δ.naturality m)).trans <|
      (Category.assoc u t' mJ).symm.trans <|
      (congrArg (· ≫ mJ) (derivedSectionsRestr_fac_app k h B)).trans <|
      (Category.assoc r v mJ).trans <|
      congrArg (r ≫ ·) (derivedSectionsPushforwardIso_inv_fac_app k f J K).symm
  have hright : a ≫ ρ.app (Plus.Q.obj K) ≫ eJ = r ≫ b ≫ eJ :=
    (Category.assoc _ _ _).symm.trans <|
      (congrArg (· ≫ eJ) (derivedSectionsRestr_fac_app k ((Opens.map f).monotone h) K)).trans <|
      Category.assoc r b eJ
  exact hleft.trans hright.symm

/-- The direct-image isomorphism intertwines the derived restrictions for nested opens. -/
@[reassoc]
theorem derivedSectionsPushforwardIso_restrict (f : X ⟶ Y) {I J : Opens Y} (h : J ≤ I) :
    Functor.whiskerLeft (pushforwardPlus k f) (derivedSectionsRestr k h) ≫
        (derivedSectionsPushforwardIso k f J).hom =
      (derivedSectionsPushforwardIso k f I).hom ≫
        derivedSectionsRestr k ((Opens.map f).monotone h) := by
  apply (derivedSectionsPushforwardIso k f I).inv_comp_eq.mp
  rw [← Category.assoc, restrict_pushforward, Category.assoc, Iso.inv_hom_id, Category.comp_id]

end Comparison

section Composition

variable [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) X)]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) Y)]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) Z)]
  [HasDerivedCategory (ModuleCat.{0} k)]

private theorem pushforward_iso_inv_comp (f : X ⟶ Y) (g : Y ⟶ Z) (I : Opens Z) :
    (derivedSectionsPushforwardIso k (f ≫ g) I).inv ≫
        Functor.whiskerRight (pushforwardPlusCompIso k f g).hom (derivedSections k I) =
      (derivedSectionsPushforwardIso k f ((Opens.map g).obj I)).inv ≫
        Functor.whiskerLeft (pushforwardPlus k f) (derivedSectionsPushforwardIso k g I).inv ≫
        (Functor.associator _ _ _).inv := by
  apply Functor.rightDerived_ext _ (η (openSections k ((Opens.map (f ≫ g)).obj I)))
    (CochainComplex.Plus.quasiIso _) _ _ _
  apply NatTrans.ext
  funext K
  let F := TopologicalSheaf.pushforward Mod f
  let G := TopologicalSheaf.pushforward Mod g
  let B := F.mapCochainComplexPlus.obj K
  let I' := (Opens.map g).obj I
  let R := derivedSections k I
  let S := derivedSections k I'
  let m := (η F).app K
  let n := (η G).app B
  let p := (η (TopologicalSheaf.pushforward Mod (f ≫ g))).app K
  let c := (pushforwardPlusComp k f g).app (Plus.Q.obj K)
  let u := (η (openSections k I)).app (G.mapCochainComplexPlus.obj B)
  let v := (η (openSections k I')).app B
  let e := (derivedSectionsPushforwardIso k g I).inv
  let a := (η (openSections k ((Opens.map (f ≫ g)).obj I))).app K
  let e₁ := (derivedSectionsPushforwardIso k (f ≫ g) I).inv.app (Plus.Q.obj K)
  let e₂ := (derivedSectionsPushforwardIso k f I').inv.app (Plus.Q.obj K)
  change a ≫ e₁ ≫ R.map c =
    a ≫ e₂ ≫ e.app ((pushforwardPlus k f).obj (Plus.Q.obj K)) ≫ 𝟙 _
  rw [Category.comp_id]
  let m' := (pushforwardPlus k g).map m
  let t := e.app ((pushforwardPlus k f).obj (Plus.Q.obj K))
  let t' := e.app (Plus.Q.obj B)
  have hleft : a ≫ e₁ ≫ R.map c = u ≫ R.map n ≫ R.map m' :=
    (Category.assoc a e₁ (R.map c)).symm.trans <|
      (congrArg (· ≫ R.map c)
        (derivedSectionsPushforwardIso_inv_fac_app k (f ≫ g) I K)).trans <|
      (Category.assoc u (R.map p) (R.map c)).trans <|
      (congrArg (u ≫ ·) (R.map_comp p c).symm).trans <|
      (congrArg (fun d => u ≫ R.map d) (pushforwardPlusComp_fac_app k f g K)).trans <|
      congrArg (u ≫ ·) (R.map_comp n m')
  have hright : a ≫ e₂ ≫ t = u ≫ R.map n ≫ R.map m' :=
    (Category.assoc a e₂ t).symm.trans <|
      (congrArg (· ≫ t) (derivedSectionsPushforwardIso_inv_fac_app k f I' K)).trans <|
      (Category.assoc v (S.map m) t).trans <|
      (congrArg (v ≫ ·) (e.naturality m)).trans <|
      (Category.assoc v t' (R.map m')).symm.trans <|
      (congrArg (· ≫ R.map m') (derivedSectionsPushforwardIso_inv_fac_app k g I B)).trans <|
      Category.assoc u (R.map n) (R.map m')
  exact hleft.trans hright.symm

/-- Taking sections of the derived direct image of a composite agrees with taking the two
successive preimages after the derived direct-image composition isomorphism. -/
theorem derivedSectionsPushforwardIso_comp (f : X ⟶ Y) (g : Y ⟶ Z) (I : Opens Z) :
    derivedSectionsPushforwardIso k (f ≫ g) I =
      Functor.isoWhiskerRight (pushforwardPlusCompIso k f g) (derivedSections k I) ≪≫
        Functor.associator _ _ _ ≪≫
        Functor.isoWhiskerLeft (pushforwardPlus k f) (derivedSectionsPushforwardIso k g I) ≪≫
        derivedSectionsPushforwardIso k f ((Opens.map g).obj I) := by
  let c := Functor.isoWhiskerRight (pushforwardPlusCompIso k f g) (derivedSections k I)
  apply Iso.ext_inv
  refine (c.eq_comp_inv.2 (pushforward_iso_inv_comp k f g I)).trans ?_
  let a := (derivedSectionsPushforwardIso k f ((Opens.map g).obj I)).inv
  let b := Functor.whiskerLeft (pushforwardPlus k f) (derivedSectionsPushforwardIso k g I).inv
  let d := (Functor.associator (pushforwardPlus k f) (pushforwardPlus k g)
    (derivedSections k I)).inv
  change (a ≫ (b ≫ d)) ≫ c.inv = ((a ≫ b) ≫ d) ≫ c.inv
  exact congrArg (· ≫ c.inv) (Category.assoc a b d).symm

end Composition

private theorem isFlasque_restrict_open (U : Opens X) (F : Sh[X]) [TopCat.Sheaf.IsFlasque F] :
    TopCat.Sheaf.IsFlasque ((TopologicalSheaf.pullback Mod U.inclusion').obj F) := by
  let F' := (U.isOpenEmbedding.sheafPullback Mod).obj F
  have : TopCat.Sheaf.IsFlasque F' := by
    constructor
    intro V W i
    change Epi (F.presheaf.map (U.isOpenEmbedding.functor.op.map i))
    infer_instance
  exact isFlasque_of_iso ((U.isOpenEmbedding.sheafPullbackIso Mod).symm.app F)

section Subspace

variable [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) pt)]
  [HasDerivedCategory (ModuleCat.{0} k)]

/-- Derived sections on a whole space are the derived direct image to the point followed by
derived sections at the top open of the point. -/
def derivedGlobalSectionsIso (X : TopCat.{0}) [HasDerivedCategory (Sh[X])] :
    derivedSections k (⊤ : Opens X) ≅
      pushforwardPlus k (toPt X) ⋙ derivedSections k (⊤ : Opens pt) :=
  (derivedSectionsPushforwardIso k (toPt X) ⊤).symm

variable [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) X)]

/-- Derived sections over an open are derived global sections of the derived restriction to
its open subspace. -/
def derivedSectionsOpenIso (U : Opens X)
    [HasDerivedCategory (Sh[(Opens.toTopCat X).obj U])] :
    derivedSections k U ≅ pullbackPlus k U.inclusion' ⋙
      (pushforwardPlus k (toPt ((Opens.toTopCat X).obj U)) ⋙
        derivedSections k (⊤ : Opens pt)) := by
  let F := TopologicalSheaf.pullback Mod U.inclusion'
  let e := pullbackOpenSectionsIso k U
  haveI : IsIso (sectionsCompComparison k F U ⊤ e) :=
    isIso_sectionsCompComparison k F U ⊤ e
      (fun A hA =>
        letI : Injective A := hA
        haveI : TopCat.Sheaf.IsFlasque A := isFlasque_of_injective k A.toMathlib
        isFlasque_restrict_open k U A)
  exact asIso (sectionsCompComparison k F U ⊤ e) ≪≫
    Functor.isoWhiskerLeft (pullbackPlus k U.inclusion') (derivedGlobalSectionsIso k _)

end Subspace

/-- On the point the sections functor is exact, since the germ at its unique point is
an isomorphism on global sections. -/
instance openSections_point_preservesFiniteColimits :
    PreservesFiniteColimits (openSections k (⊤ : Opens pt)) := by
  classical
  let S := TopologicalSheaf.forget Mod pt ⋙ TopCat.Presheaf.stalkFunctor Mod PUnit.unit
  let adj := stalkSkyscraperSheafAdjunction (X := pt) (C := Mod) PUnit.unit
  have : PreservesColimits S := adj.leftAdjoint_preservesColimits
  let e : openSections k (⊤ : Opens pt) ≅ S :=
    NatIso.ofComponents (fun F => by
      let g := F.presheaf.germ ⊤ (PUnit.unit : pt) trivial
      have h : IsIso g :=
        (ConcreteCategory.isIso_iff_bijective _).2 (germ_top_bijective F PUnit.unit)
      exact @asIso _ _ _ _ g h)
      (fun f => (TopCat.Presheaf.stalkFunctor_map_germ ⊤ PUnit.unit trivial f.hom).symm)
  exact preservesFiniteColimits_of_natIso e.symm

end TDA.Sheaf
