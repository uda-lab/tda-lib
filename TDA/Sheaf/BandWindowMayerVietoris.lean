import TDA.Sheaf.BandWindowSections
import TDA.Sheaf.OpenMayerVietoris
import TDA.Reeb.IntervalMayerVietorisDistance

/-!
# Mayer–Vietoris under band thickening

For two order-connected opens with order-connected union, thickening preserves the
intersection and union. The derived comparison preserves the Mayer–Vietoris boundary.
On a termwise thickened injective model, restrictions to disconnected opens can separate
pieces with overlapping thickenings. A map to an injective model gives the comparison
on the four windows of the square.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open CategoryTheory DerivedCategory Limits TopologicalSpace HomologicalComplex
open TDA.Reeb
open scoped NNReal

namespace TDA.Sheaf.BandConvolution

/-- The band thickening of an open interval is its interval thickening. -/
theorem bandOpen_toOpens (ε : ℝ≥0) (I : OpenInterval) :
    bandOpen ε I.toOpens = (OpenInterval.thicken ε I).toOpens := by
  ext x
  change x ∈ bandOpen (ε : ℝ) I.toOpens ↔ (x : ℝ) ∈ OpenInterval.thicken ε I
  rw [mem_bandOpen, OpenInterval.mem_thicken]
  rfl

/-- Band thickening distributes over the union of two opens. -/
theorem bandOpen_sup (r : ℝ) (U V : Opens realLine) :
    bandOpen r (U ⊔ V) = bandOpen r U ⊔ bandOpen r V := by
  ext x
  change (∃ y, (y ∈ U ∨ y ∈ V) ∧ dist x y ≤ r) ↔
    (∃ y ∈ U, dist x y ≤ r) ∨ (∃ y ∈ V, dist x y ≤ r)
  aesop

/-- For order-connected opens with order-connected union, band thickening preserves
their intersection. -/
theorem bandOpen_inf {ε : ℝ≥0} {U V : Opens realLine}
    (hU : (U : Set ℝ).OrdConnected) (hV : (V : Set ℝ).OrdConnected)
    (hUV : ((U ⊔ V : Opens realLine) : Set ℝ).OrdConnected) :
    bandOpen ε (U ⊓ V) = bandOpen ε U ⊓ bandOpen ε V := by
  let A : OpenInterval := ⟨U, U.isOpen, hU⟩
  let B : OpenInterval := ⟨V, V.isOpen, hV⟩
  let C : OpenInterval := ⟨↑(U ⊔ V), (U ⊔ V).isOpen, hUV⟩
  let Q : IntervalMVSquare := ⟨A ⊓ B, A, B, C, rfl, rfl⟩
  have h : (Q.sw).toOpens = U ⊓ V := OpenInterval.toOpens_inf A B
  calc
    bandOpen ε (U ⊓ V) = (OpenInterval.thicken ε Q.sw).toOpens :=
      h ▸ bandOpen_toOpens ε Q.sw
    _ = (OpenInterval.thicken ε A).toOpens ⊓ (OpenInterval.thicken ε B).toOpens :=
      Opens.ext (Q.thicken ε).inter_eq.symm
    _ = bandOpen ε U ⊓ bandOpen ε V := by rw [← bandOpen_toOpens, ← bandOpen_toOpens]; rfl

variable (k : Type) [Ring k]

set_option quotPrecheck false in
local notation "Mod" => ModuleCat.{0} k
local notation "Sh" => TopologicalSheaf Mod realLine
local notation "Γ" => derivedSections k
local notation "ρ" => derivedSectionsRestr k
local notation "η" => Functor.rightDerivedFunctorPlusUnit

variable [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) realLine)]
  [∀ r : ℝ, HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (D r))]
  [HasDerivedCategory (ModuleCat.{0} k)]

/-- The window comparison in degree `i`, with the thickened open written as `A`. -/
def bandWindowCohomologyIso {r : ℝ} (hr : 0 ≤ r) (W : Opens realLine)
    (hW : (W : Set ℝ).OrdConnected) {A : Opens realLine} (hA : bandOpen r W = A)
    (i : ℤ) : T k r ⋙ openCohomology k W i ≅ openCohomology k A i :=
  Functor.isoWhiskerRight
    (bandWindowSectionsIso k hr W hW ≪≫ eqToIso (congrArg Γ hA))
    (Plus.homologyFunctor Mod i)

omit [∀ r : ℝ, HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (D r))]
  [HasDerivedCategory (ModuleCat.{0} k)] in
private theorem exists_injectiveModel (F : Plus Sh) :
    ∃ K : CochainComplex.Plus Sh,
      (∀ i, Injective (K.obj.X i)) ∧ Nonempty (Plus.Q.obj K ≅ F) := by
  obtain ⟨i, hi⟩ := F.property
  have : F.IsGE i := (F.isGE_ι_obj_iff i).1 hi
  obtain ⟨L, _, ⟨e⟩⟩ := Plus.exists_injective_nonempty_iso F i
  exact ⟨(InjectiveObject.ι Sh).mapCochainComplexPlus.obj L,
    fun n => (L.obj.X n).property, ⟨e⟩⟩

omit [∀ r : ℝ, HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (D r))]
  [HasDerivedCategory (ModuleCat.{0} k)] in
private theorem exists_lift {K M : CochainComplex.Plus Sh} (hM : ∀ i, Injective (M.obj.X i))
    (a : Plus.Q.obj K ⟶ Plus.Q.obj M) :
    ∃ f : K ⟶ M, Plus.Q.map f = a := by
  let e := Plus.quotientCompQhIso Sh
  let q := HomotopyCategory.Plus.quotient Sh
  obtain ⟨i, hi⟩ := M.property
  let : M.obj.IsStrictlyGE i := hi
  let : ∀ n, Injective (M.obj.X n) := hM
  have : CochainComplex.IsKInjective M.obj := CochainComplex.isKInjective_of_injective M.obj i
  obtain ⟨b, hb⟩ := (Plus.Qh_map_bijective_of_isKInjective (q.obj K) (q.obj M)
    (inferInstanceAs (CochainComplex.IsKInjective M.obj))).surjective
      ((e.app K).hom ≫ a ≫ (e.app M).inv)
  obtain ⟨f, rfl⟩ := q.map_surjective b
  have h := e.hom.naturality f
  change Plus.Qh.map (q.map f) ≫ (e.app M).hom = (e.app K).hom ≫ Plus.Q.map f at h
  simp only [hb, Category.assoc, Iso.inv_hom_id, Category.comp_id] at h
  exact ⟨f, ((cancel_epi _).1 h).symm⟩

section Models

private local instance (W : Opens realLine) : (openSections k W).Additive :=
  openSections_additive k W

private abbrev termSections (W : Opens realLine) :=
  (openSections k W).mapCochainComplexPlus

private abbrev termRestr {W Z : Opens realLine} (h : Z ≤ W) (L : CochainComplex.Plus Sh) :=
  ((openSectionsRestr k h).mapHomologicalComplex (.up ℤ)).app L.obj

private def windowModelMap {r : ℝ} {K M : CochainComplex.Plus Sh}
    (a : (thickening k r).mapCochainComplexPlus.obj K ⟶ M)
    (W : Opens realLine) (hW : (W : Set ℝ).OrdConnected)
    {A : Opens realLine} (hA : bandOpen r W = A) :
    (termSections k A).obj K ⟶ (termSections k W).obj M :=
  eqToHom (congrArg (fun B => (termSections k B).obj K) hA.symm) ≫
    (mapCochainComplexPlusCompIso (F := thickening k r) (G := openSections k W)
      (H := openSections k (bandOpen r W)) (thickeningSectionsNatIso k r W hW)).inv.app K ≫
    (termSections k W).map a

omit [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) realLine)]
  [∀ r : ℝ, HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (D r))]
  [HasDerivedCategory (ModuleCat.{0} k)] in
private theorem windowModelMap_restrict {r : ℝ} {K M : CochainComplex.Plus Sh}
    (a : (thickening k r).mapCochainComplexPlus.obj K ⟶ M)
    {W Z A B : Opens realLine} (j : Z ≤ W) (l : B ≤ A)
    (hW : (W : Set ℝ).OrdConnected) (hZ : (Z : Set ℝ).OrdConnected)
    (hA : bandOpen r W = A) (hB : bandOpen r Z = B) :
    termRestr k l K ≫ (windowModelMap k a Z hZ hB).hom =
      (windowModelMap k a W hW hA).hom ≫ termRestr k j M := by
  subst A
  subst B
  ext i : 1
  change (K.obj.X i).presheaf.map (homOfLE l).op ≫
      (thickeningSectionsIso k r (K.obj.X i) Z hZ).inv ≫ _ =
    ((thickeningSectionsIso k r (K.obj.X i) W hW).inv ≫ _) ≫
      (M.obj.X i).presheaf.map (homOfLE j).op
  rw [Category.assoc, ← thickeningSectionsIso_inv_map_assoc k r (K.obj.X i) j hZ hW]
  exact congrArg (_ ≫ ·) ((a.hom.f i).hom.naturality (homOfLE j).op)

private theorem windowModelMap_comparison {r : ℝ} {K M : CochainComplex.Plus Sh}
    (a : (thickening k r).mapCochainComplexPlus.obj K ⟶ M) (hr : 0 ≤ r) (W : Opens realLine)
    (hW : (W : Set ℝ).OrdConnected) {A : Opens realLine} (hA : bandOpen r W = A)
    (e : Plus.Q.obj M ≅ (T k r).obj (Plus.Q.obj K))
    (ha : Plus.Q.map a ≫ e.hom = corrComparison k (p r) (q r) K) (i : ℤ) :
    openCohomologyComparison k A K i ≫
        (bandWindowCohomologyIso k hr W hW hA i).inv.app (Plus.Q.obj K) =
      homologyMap (windowModelMap k a W hW hA).hom i ≫ openCohomologyComparison k W M i ≫
        (openCohomology k W i).map e.hom := by
  subst A
  let G := openSections k W
  let H := Plus.homologyFunctor Mod i
  let m := (mapCochainComplexPlusCompIso (F := thickening k r) (G := G)
    (H := openSections k (bandOpen r W)) (thickeningSectionsNatIso k r W hW)).inv.app K
  have hη := (η G).naturality a
  change Plus.Q.map ((termSections k W).map a) ≫ (η G).app M =
    (η G).app _ ≫ (Γ W).map (Plus.Q.map a) at hη
  have h := bandWindowSectionsIso_inv_fac k hr W hW K
  change _ ≫ (bandWindowSectionsIso k hr W hW).inv.app (Plus.Q.obj K) =
    Plus.Q.map m ≫ (η G).app _ ≫ _ at h
  have hmodel : windowModelMap k a W hW rfl = m ≫ (termSections k W).map a := by
    simp only [windowModelMap, eqToHom_refl, Category.id_comp, m, G]
  have hc := (DerivedCategory.homologyFunctorFactors Mod i).inv.naturality
    (windowModelMap k a W hW rfl).hom
  change homologyMap (windowModelMap k a W hW rfl).hom i ≫ _ =
    _ ≫ H.map (Plus.Q.map (windowModelMap k a W hW rfl)) at hc
  have ht : Plus.Q.map (windowModelMap k a W hW rfl) ≫ (η G).app M ≫ (Γ W).map e.hom =
      Plus.Q.map m ≫ (η G).app _ ≫ (Γ W).map (corrComparison k (p r) (q r) K) := by
    rw [hmodel, Functor.map_comp_assoc, reassoc_of% hη, ← Functor.map_comp, ha]
  simp only [openCohomologyComparison, bandWindowCohomologyIso, Iso.trans_inv, eqToIso.inv,
    eqToHom_refl, Category.id_comp, Functor.isoWhiskerRight_inv,
    Functor.whiskerRight_app, Functor.comp_map, Category.assoc]
  rw [← H.map_comp, h, ← ht, H.map_comp, H.map_comp]
  exact ((reassoc_of% hc) _).symm


private def windowSequenceMap {r : ℝ} {K M : CochainComplex.Plus Sh}
    (a : (thickening k r).mapCochainComplexPlus.obj K ⟶ M) {U V : Opens realLine}
    (hU : (U : Set ℝ).OrdConnected) (hV : (V : Set ℝ).OrdConnected)
    (hS : bandOpen r (U ⊓ V) = bandOpen r U ⊓ bandOpen r V)
    (hN : ((U ⊔ V : Opens realLine) : Set ℝ).OrdConnected) :
    openMVSequence k (bandOpen r U) (bandOpen r V) K.obj ⟶ openMVSequence k U V M.obj := by
  let s := (windowModelMap k a (U ⊓ V) (hU.inter hV) hS).hom
  let n := (windowModelMap k a (U ⊔ V) hN (bandOpen_sup r U V)).hom
  let u := (windowModelMap k a U hU rfl).hom
  let v := (windowModelMap k a V hV rfl).hom
  refine ShortComplex.homMk n (biprod.map u v) s ?_ ?_
  · change n ≫ biprod.lift (termRestr k le_sup_left M) (termRestr k le_sup_right M) =
      biprod.lift (termRestr k le_sup_left K) (termRestr k le_sup_right K) ≫ biprod.map u v
    apply biprod.hom_ext
    · rw [Category.assoc, biprod.lift_fst, Category.assoc]
      erw [biprod.map_fst, biprod.lift_fst_assoc]
      exact (windowModelMap_restrict k a le_sup_left le_sup_left hN hU
        (bandOpen_sup r U V) rfl).symm
    · rw [Category.assoc, biprod.lift_snd, Category.assoc]
      erw [biprod.map_snd, biprod.lift_snd_assoc]
      exact (windowModelMap_restrict k a le_sup_right le_sup_right hN hV
        (bandOpen_sup r U V) rfl).symm
  · change biprod.map u v ≫ biprod.desc (termRestr k inf_le_left M)
        (-termRestr k inf_le_right M) =
      biprod.desc (termRestr k inf_le_left K) (-termRestr k inf_le_right K) ≫ s
    apply biprod.hom_ext' <;> simp only [biprod.inl_map_assoc, biprod.inr_map_assoc,
      biprod.inl_desc, biprod.inr_desc, biprod.inl_desc_assoc, biprod.inr_desc_assoc,
      Preadditive.comp_neg, Preadditive.neg_comp, neg_inj]
    · exact (windowModelMap_restrict k a inf_le_left inf_le_left hU (hU.inter hV) rfl hS).symm
    · exact (windowModelMap_restrict k a inf_le_right inf_le_right hV (hU.inter hV) rfl hS).symm

end Models

section Boundary

variable {ε : ℝ≥0} {U V : Opens realLine}
  (hU : (U : Set ℝ).OrdConnected) (hV : (V : Set ℝ).OrdConnected)
  (hN : ((U ⊔ V : Opens realLine) : Set ℝ).OrdConnected)

local notation "eS" => bandWindowCohomologyIso k ε.coe_nonneg (U ⊓ V) (hU.inter hV)
  (bandOpen_inf hU hV hN)
local notation "eN" => bandWindowCohomologyIso k ε.coe_nonneg (U ⊔ V) hN (bandOpen_sup ε U V)
local notation "δ" => openMVδ k U V
local notation "δ'" => openMVδ k (bandOpen ε U) (bandOpen ε V)

private theorem windowBoundary_model (K : CochainComplex.Plus Sh)
    (hK : ∀ i, Injective (K.obj.X i)) (i : ℤ) :
    (eS i).inv.app (Plus.Q.obj K) ≫ δ ((T k ε).obj (Plus.Q.obj K)) i =
      δ' (Plus.Q.obj K) i ≫ (eN (i + 1)).inv.app (Plus.Q.obj K) := by
  let F := Plus.Q.obj K
  obtain ⟨M, hM, ⟨e⟩⟩ := exists_injectiveModel k ((T k ε).obj F)
  let c := corrComparison k (p ε) (q ε) K
  obtain ⟨a, ha'⟩ := exists_lift k hM (c ≫ e.inv)
  have ha : Plus.Q.map a ≫ e.hom = c := by
    rw [ha', Category.assoc, Iso.inv_hom_id, Category.comp_id]
  let (j : ℤ) : TopCat.Sheaf.IsFlasque (K.obj.X j) :=
    @isFlasque_of_injective k _ _ (K.obj.X j).toMathlib
      (TopologicalSheaf.injectiveToMathlib (K.obj.X j) (h := hK j))
  let (j : ℤ) : TopCat.Sheaf.IsFlasque (M.obj.X j) :=
    @isFlasque_of_injective k _ _ (M.obj.X j).toMathlib
      (TopologicalSheaf.injectiveToMathlib (M.obj.X j) (h := hM j))
  let σ := windowSequenceMap k a hU hV (bandOpen_inf (ε := ε) hU hV hN) hN
  have hbottom := (CommSq.mk (openMVδ_fac k U V M i)).flip
  have hmap := CommSq.mk
    (HomologySequence.δ_naturality σ (openMVSequence_shortExact k _ _ K.obj)
      (openMVSequence_shortExact k _ _ M.obj) i (i + 1) rfl)
  have he := (CommSq.mk (openMVδ_naturality k U V e.hom i)).flip
  have hn := windowModelMap_comparison k a ε.coe_nonneg (U ⊔ V) hN (bandOpen_sup ε U V)
    e ha (i + 1)
  have hs := windowModelMap_comparison k a ε.coe_nonneg (U ⊓ V) (hU.inter hV)
    (bandOpen_inf hU hV hN) e ha i
  apply (cancel_epi (openCohomologyComparison k _ K i)).1
  rw [← Category.assoc, hs, Category.assoc, reassoc_of% (openMVδ_fac k _ _ K i), hn]
  exact (hmap.vert_comp (hbottom.vert_comp he)).w.symm

/-- The inverse window comparisons commute with the signed Mayer–Vietoris boundary
for order-connected opens with order-connected union. -/
theorem bandWindowCohomologyIso_inv_openMVδ (F : Plus Sh) (i : ℤ) :
    (eS i).inv.app F ≫ δ ((T k ε).obj F) i =
      δ' F i ≫ (eN (i + 1)).inv.app F := by
  obtain ⟨K, hK, ⟨e⟩⟩ := exists_injectiveModel k F
  apply (cancel_epi ((openCohomology k (bandOpen ε U ⊓ bandOpen ε V) i).map e.hom)).1
  have hs := (eS i).inv.naturality e.hom
  have hn := (eN (i + 1)).inv.naturality e.hom
  change (openCohomology k (bandOpen ε U ⊓ bandOpen ε V) i).map e.hom ≫
    (eS i).inv.app F = (eS i).inv.app (Plus.Q.obj K) ≫
    (openCohomology k (U ⊓ V) i).map ((T k ε).map e.hom) at hs
  change (openCohomology k (bandOpen ε U ⊔ bandOpen ε V) (i + 1)).map e.hom ≫
    (eN (i + 1)).inv.app F = (eN (i + 1)).inv.app (Plus.Q.obj K) ≫
    (openCohomology k (U ⊔ V) (i + 1)).map ((T k ε).map e.hom) at hn
  let b := (openCohomology k (U ⊔ V) (i + 1)).map ((T k ε).map e.hom)
  let c := (openCohomology k (bandOpen ε U ⊔ bandOpen ε V) (i + 1)).map e.hom
  calc
    _ = (eS i).inv.app (Plus.Q.obj K) ≫
          (openCohomology k (U ⊓ V) i).map ((T k ε).map e.hom) ≫ δ ((T k ε).obj F) i :=
      (reassoc_of% hs) _
    _ = (eS i).inv.app (Plus.Q.obj K) ≫ δ ((T k ε).obj (Plus.Q.obj K)) i ≫ b :=
      congrArg (_ ≫ ·) (openMVδ_naturality k U V ((T k ε).map e.hom) i)
    _ = δ' (Plus.Q.obj K) i ≫ (eN (i + 1)).inv.app (Plus.Q.obj K) ≫ b :=
      (reassoc_of% (windowBoundary_model k (ε := ε) hU hV hN K hK i)) _
    _ = δ' (Plus.Q.obj K) i ≫ c ≫ (eN (i + 1)).inv.app F := congrArg (_ ≫ ·) hn.symm
    _ = _ := (openMVδ_naturality_assoc k _ _ e.hom i _).symm

end Boundary

end TDA.Sheaf.BandConvolution
