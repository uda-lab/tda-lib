import TDA.Sheaf.BandWindowSections
import TDA.Sheaf.BandCompositionUnit

/-!
# Successive convolution on a window

The comparison on successive thickenings agrees with the band composition isomorphism.
On the whole line this follows from the augmentation law. Restricting the input to the
thickened window and pushing it back to the line reduces the general case to the whole line.
-/

set_option autoImplicit false

noncomputable section

open CategoryTheory Limits DerivedCategory TopologicalSpace Opposite

namespace TDA.Sheaf.BandConvolution

/-- Thickening an open first by `s` and then by `r` thickens it by `r + s`. -/
theorem bandOpen_bandOpen {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (I : Opens realLine) :
    bandOpen r (bandOpen s I) = bandOpen (r + s) I := by
  apply le_antisymm
  · rintro x ⟨y, ⟨z, hz, hyz⟩, hxy⟩
    exact ⟨z, hz, (dist_triangle _ _ _).trans (add_le_add hxy hyz)⟩
  · rintro x ⟨z, hz, hxz⟩
    let v : D (r + s) := ⟨(x, z), hxz⟩
    let π := intervalFibration_pr₁₃ r s
    let y := π.e v ⟨π.lo v, le_rfl, lo_le_hi_pr₁₃ hr hs v⟩
    have he : pr₁₃ r s y = v := π.apply_e v _
    have h := y.2
    have hx : y.1.1 = x := congrArg (fun z : D (r + s) => z.1.1) he
    have hz' : y.1.2.2 = z := congrArg (fun z : D (r + s) => z.1.2) he
    exact ⟨y.1.2.1, ⟨z, hz, hz' ▸ h.2⟩, hx ▸ h.1⟩

variable (k : Type) [Ring k]

set_option quotPrecheck false in
local notation "Mod" => ModuleCat.{0} k
local notation "Sh" => TopologicalSheaf Mod realLine
local notation "Γ" => derivedSections k
local notation "ρ" => derivedSectionsRestr k
local notation "η" => Functor.rightDerivedFunctorPlusUnit

private abbrev onWindow (U : Opens realLine) : Sh ⥤ Sh :=
  U.isOpenEmbedding.sheafPullback Mod ⋙ TopologicalSheaf.pushforward Mod U.inclusion'

private instance (U : Opens realLine) : (onWindow k U).Additive where map_add := rfl

private def toWindow (U : Opens realLine) : 𝟭 Sh ⟶ onWindow k U where
  app F := ⟨{
    app V := F.presheaf.map (homOfLE ((Opens.functor_map_eq_inf _ _).le.trans inf_le_left)).op
    naturality _ _ _ := presheaf_map_comp_map_eq F.presheaf _ _ _ _ }⟩
  naturality _ _ f := by
    apply (sheafToPresheaf _ _).map_injective
    apply NatTrans.ext
    funext V
    exact (f.hom.naturality _).symm

private theorem isIso_complex {C : Type*} [Category C] [Abelian C]
    {K L : CochainComplex.Plus C} (f : K ⟶ L) (h : ∀ i, IsIso (f.hom.f i)) : IsIso f := by
  have : ∀ i, IsIso (((CochainComplex.Plus.ι _).map f).f i) := h
  have : IsIso ((CochainComplex.Plus.ι _).map f) := HomologicalComplex.Hom.isIso_of_components _
  exact isIso_of_fully_faithful (CochainComplex.Plus.ι _) _

variable [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) realLine)]
  [HasDerivedCategory (ModuleCat.{0} k)]

private theorem extendWindow (U : Opens realLine) (L : Plus Sh) :
    ∃ (M : Plus Sh) (f : L ⟶ M), IsIso ((Γ U).map f) ∧ IsIso ((ρ (le_top : U ≤ ⊤)).app M) := by
  have := openSections_additive k U
  have := openSections_additive k (⊤ : Opens realLine)
  obtain ⟨n, hn⟩ := L.property
  have : L.IsGE n := (L.isGE_ι_obj_iff n).1 hn
  obtain ⟨B, _, ⟨e⟩⟩ := Plus.exists_injective_nonempty_iso L n
  let K := (InjectiveObject.ι Sh).mapCochainComplexPlus.obj B
  let K' := (onWindow k U).mapCochainComplexPlus.obj K
  let m := (toWindow k U).mapCochainComplexPlus.app K
  have hInjective (i : ℤ) : Injective (K.obj.X i) := (B.obj.X i).property
  have (i : ℤ) : TopCat.Sheaf.IsFlasque (K.obj.X i) :=
    @isFlasque_of_injective k _ _ (K.obj.X i).toMathlib
      (TopologicalSheaf.injectiveToMathlib (K.obj.X i) (h := hInjective i))
  have (i : ℤ) : TopCat.Sheaf.IsFlasque (K'.obj.X i) := by
    constructor
    intro V W j
    change Epi ((K.obj.X i).presheaf.map _)
    infer_instance
  have := isIso_derivedSections_comparison_of_isFlasque k U K
  have := isIso_derivedSections_comparison_of_isFlasque k U K'
  have := isIso_derivedSections_comparison_of_isFlasque k ⊤ K'
  refine ⟨Plus.Q.obj K', e.inv ≫ Plus.Q.map m, ?_, ?_⟩
  · have : IsIso ((openSections k U).mapCochainComplexPlus.map m) := by
      apply isIso_complex
      intro i
      let h : U.isOpenEmbedding.functor.obj ((Opens.map U.inclusion').obj U) ≤ U :=
        (Opens.functor_map_eq_inf _ _).le.trans inf_le_left
      have := homOfLE_isIso_of_eq h (by simp)
      exact inferInstanceAs (IsIso ((K.obj.X i).presheaf.map (homOfLE h).op))
    have hf : Plus.Q.map ((openSections k U).mapCochainComplexPlus.map m) ≫
        (η (openSections k U)).app K' = (η (openSections k U)).app K ≫ (Γ U).map (Plus.Q.map m) :=
      (η (openSections k U)).naturality m
    have : IsIso ((Γ U).map (Plus.Q.map m)) := IsIso.of_isIso_fac_left hf.symm
    rw [Functor.map_comp]
    infer_instance
  · let t := openSectionsRestr k (le_top : U ≤ ⊤)
    have : IsIso (t.mapCochainComplexPlus.app K') := by
      apply isIso_complex
      intro i
      let V := U.isOpenEmbedding.functor.obj ((Opens.map U.inclusion').obj U)
      let W := U.isOpenEmbedding.functor.obj ((Opens.map U.inclusion').obj ⊤)
      let h : V ≤ W := U.isOpenEmbedding.functor.monotone ((Opens.map U.inclusion').monotone le_top)
      have := homOfLE_isIso_of_eq h (by simp [V, W])
      exact inferInstanceAs (IsIso ((K.obj.X i).presheaf.map (homOfLE h).op))
    exact IsIso.of_isIso_fac_left (derivedSectionsRestr_fac_app k (le_top : U ≤ ⊤) K')

variable [∀ a : ℝ, HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (D a))]
  {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s)

private def successive (I : Opens realLine) (hI : (I : Set ℝ).OrdConnected) :
    (T k r ⋙ T k s) ⋙ Γ I ⟶ Γ (bandOpen (r + s) I) :=
  Functor.whiskerLeft (T k r) (bandWindowSectionsIso k hs I hI).hom ≫
    (bandWindowSectionsIso k hr _ (ordConnected_bandOpen s hI)).hom ≫
    ρ (bandOpen_bandOpen hr hs I).ge

private theorem successive_res {I J : Opens realLine} (h : J ≤ I)
    (hI : (I : Set ℝ).OrdConnected) (hJ : (J : Set ℝ).OrdConnected) (L : Plus Sh) :
    (ρ h).app ((T k r ⋙ T k s).obj L) ≫ (successive k hr hs J hJ).app L =
      (successive k hr hs I hI).app L ≫ (ρ (bandOpen_mono_right (r + s) h)).app L := by
  have h₁ := NatTrans.congr_app (bandWindowSectionsIso_restrict k hs h hI hJ) ((T k r).obj L)
  have h₂ := NatTrans.congr_app (bandWindowSectionsIso_restrict k hr (bandOpen_mono_right s h)
    (ordConnected_bandOpen s hI) (ordConnected_bandOpen s hJ)) L
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app] at h₁ h₂
  have comp {U V W : Opens realLine} (a : V ≤ U) (b : W ≤ V) :
      (ρ a).app L ≫ (ρ b).app L = (ρ (b.trans a)).app L :=
    NatTrans.congr_app (derivedSectionsRestr_comp k a b) L
  let j := bandOpen_mono_right s h
  have he : (ρ (bandOpen_mono_right r j)).app L ≫ (ρ (bandOpen_bandOpen hr hs J).ge).app L =
      (ρ (bandOpen_bandOpen hr hs I).ge).app L ≫ (ρ (bandOpen_mono_right (r + s) h)).app L :=
    (comp _ _).trans (comp _ _).symm
  exact ((CommSq.mk h₁).vert_comp ((CommSq.mk h₂).vert_comp (CommSq.mk he))).w

private theorem hom_aug {a : ℝ} (ha : 0 ≤ a) (I : Opens realLine)
    (hI : (I : Set ℝ).OrdConnected) (L : Plus Sh) :
    (bandWindowSectionsIso k ha I hI).hom.app L ≫ (ρ (le_bandOpen ha I)).app L =
      (Γ I).map ((aug k ha).app L) := by
  exact (NatTrans.congr_app ((bandWindowSectionsIso k ha I hI).inv_comp_eq.mp
    (bandWindowSectionsIso_aug k ha I hI)) L).symm

private theorem compose_restrictions {C : Type*} [Category C] {X Y Z A B C' D : C}
    {u : X ⟶ Y} {v : Y ⟶ Z} {e : Z ⟶ A} {t : A ⟶ B} {r : Z ⟶ C'} {s : C' ⟶ B}
    {w : Y ⟶ C'} {m : X ⟶ D} {i : D ⟶ C'} {a : D ⟶ B}
    (he : e ≫ t = r ≫ s) (hr : v ≫ r = w) (hn : u ≫ w = m ≫ i) (hs : i ≫ s = a) :
    (u ≫ v ≫ e) ≫ t = m ≫ a := by
  simp only [Category.assoc, he, reassoc_of% hr, reassoc_of% hn, hs]

variable [∀ a b : ℝ, HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (Z a b))]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) pt)]
  [∀ a b : ℝ, HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (TopCat.of (Set.Icc a b)))]

private def combined (I : Opens realLine) (hI : (I : Set ℝ).OrdConnected) :
    (T k r ⋙ T k s) ⋙ Γ I ≅ Γ (bandOpen (r + s) I) :=
  Functor.isoWhiskerRight (TComp k hr hs) (Γ I) ≪≫ bandWindowSectionsIso k (add_nonneg hr hs) I hI

private theorem combined_res {I J : Opens realLine} (h : J ≤ I)
    (hI : (I : Set ℝ).OrdConnected) (hJ : (J : Set ℝ).OrdConnected) (L : Plus Sh) :
    (ρ h).app ((T k r ⋙ T k s).obj L) ≫ (combined k hr hs J hJ).hom.app L =
      (combined k hr hs I hI).hom.app L ≫ (ρ (bandOpen_mono_right (r + s) h)).app L := by
  let c := (TComp k hr hs).hom.app L
  have he := NatTrans.congr_app (bandWindowSectionsIso_restrict k (add_nonneg hr hs) h hI hJ) L
  change _ ≫ (Γ J).map c ≫ _ = ((Γ I).map c ≫ _) ≫ _
  rw [← Category.assoc, ← (ρ h).naturality c, Category.assoc, Category.assoc]
  exact congrArg (_ ≫ ·) he

private theorem comp_to_original (I : Opens realLine) (hI : (I : Set ℝ).OrdConnected)
    (L : Plus Sh) :
    (combined k hr hs I hI).hom.app L ≫ (ρ (le_bandOpen (add_nonneg hr hs) I)).app L =
      (successive k hr hs I hI).app L ≫ (ρ (le_bandOpen (add_nonneg hr hs) I)).app L := by
  let V := bandOpen s I
  let a := (aug k hr).app L
  have he : (ρ (bandOpen_bandOpen hr hs I).ge).app L ≫
      (ρ (le_bandOpen (add_nonneg hr hs) I)).app L =
      (ρ (le_bandOpen hr V)).app L ≫ (ρ (le_bandOpen hs I)).app L :=
    NatTrans.congr_app ((derivedSectionsRestr_comp k _ _).trans
      (derivedSectionsRestr_comp k _ _).symm) L
  have hn := (bandWindowSectionsIso k hs I hI).hom.naturality a
  have ha := NatTrans.congr_app (hcomp_aug_TComp_hom k hr hs) L
  let c := (TComp k hr hs).hom.app L
  let a' := (aug k (add_nonneg hr hs)).app L
  have ha' : c ≫ a' = (T k s).map a ≫ (aug k hs).app L := by
    calc
      _ = (aug k hs).app ((T k r).obj L) ≫ a := by simpa [NatTrans.hcomp_app] using ha.symm
      _ = _ := ((aug k hs).naturality a).symm
  calc
    _ = (Γ I).map c ≫ (Γ I).map a' :=
      (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (hom_aug k (add_nonneg hr hs) I hI L))
    _ = (Γ I).map ((T k s).map a) ≫ (Γ I).map ((aug k hs).app L) :=
      ((Γ I).map_comp _ _).symm.trans ((congrArg (Γ I).map ha').trans ((Γ I).map_comp _ _))
    _ = _ := (compose_restrictions he (hom_aug k hr V (ordConnected_bandOpen s hI) L) hn.symm
      (hom_aug k hs I hI L)).symm

/-- The single comparison through `TComp` equals the two successive comparisons, after
identifying the twice-thickened open with the thickening at the sum of the radii. -/
theorem bandWindowSectionsIso_comp (I : Opens realLine) (hI : (I : Set ℝ).OrdConnected) :
    Functor.whiskerRight (TComp k hr hs).hom (Γ I) ≫
        (bandWindowSectionsIso k (add_nonneg hr hs) I hI).hom =
      Functor.whiskerLeft (T k r) (bandWindowSectionsIso k hs I hI).hom ≫
        (bandWindowSectionsIso k hr (bandOpen s I) (ordConnected_bandOpen s hI)).hom ≫
        ρ (bandOpen_bandOpen hr hs I).ge := by
  change (combined k hr hs I hI).hom = successive k hr hs I hI
  apply NatTrans.ext
  funext L
  let W := bandOpen (r + s) I
  let Wt := bandOpen (r + s) ⊤
  let j := bandOpen_mono_right (r + s) (le_top : I ≤ ⊤)
  obtain ⟨M, f, hf, ht⟩ := extendWindow k W L
  let E := combined k hr hs I hI
  let b := successive k hr hs I hI
  have htop : (combined k hr hs ⊤ Set.ordConnected_univ).hom.app M =
      (successive k hr hs ⊤ Set.ordConnected_univ).app M := by
    have hinv {U V : Opens realLine} (h : U ≤ V) (he : U = V) : IsIso (ρ h) := by
      subst V
      rw [derivedSectionsRestr_id]
      infer_instance
    let i := le_bandOpen (add_nonneg hr hs) (⊤ : Opens realLine)
    have := hinv i (top_unique i).symm
    exact (cancel_mono ((ρ i).app M)).1 (comp_to_original k hr hs _ Set.ordConnected_univ M)
  have hfac : (ρ (le_top : Wt ≤ ⊤)).app M ≫ (ρ j).app M =
      (ρ (le_top : W ≤ ⊤)).app M := NatTrans.congr_app (derivedSectionsRestr_comp k _ _) M
  have := epi_of_epi_fac hfac
  let t := (ρ (le_top : I ≤ ⊤)).app ((T k r ⋙ T k s).obj M)
  have h₁ := combined_res k hr hs (le_top : I ≤ ⊤) Set.ordConnected_univ hI M
  have h₂ := successive_res k hr hs (le_top : I ≤ ⊤) Set.ordConnected_univ hI M
  have : Epi (t ≫ E.hom.app M) := by rw [show t ≫ E.hom.app M = _ from h₁]; infer_instance
  have := (epi_comp_iff_of_isIso t (E.hom.app M)).1 this
  have hm : E.hom.app M = b.app M :=
    (cancel_epi t).1 (h₁.trans ((congrArg (· ≫ _) htop).trans h₂.symm))
  apply (cancel_mono ((Γ W).map f)).1
  exact (E.hom.naturality f).symm.trans <| (congrArg (_ ≫ ·) hm).trans (b.naturality f)

end TDA.Sheaf.BandConvolution
