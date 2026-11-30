import TDA.Sheaf.BandWindowMayerVietoris
import TDA.Sheaf.BandWindowSectionsComp
import TDA.Sheaf.IntervalHomologyDual
import TDA.Reeb.GeometricEnlargement

/-!
# From band convolution to interval Mayer–Vietoris interleavings

A band witness induces restrictions on derived interval sections. Taking the dual in
each degree gives a covariant interleaving. Evaluation then identifies it with the
interleaving on singular homology, including its signed Mayer–Vietoris boundary.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open CategoryTheory DerivedCategory TopologicalSpace Opposite
open TDA.Reeb OpenInterval TDA.Sheaf.SingularCochains TDA.Topology.DualCochains
open scoped NNReal ENNReal

namespace TDA.Sheaf.BandConvolution

variable (k : Type) [Field k]

set_option quotPrecheck false in
local notation "Mod" => ModuleCat.{0} k
local notation "Sh" => realLine.Sheaf Mod
local notation "Γ" => derivedSections (X := realLine) k
local notation "Coh" => openCohomology (X := realLine) k
local notation "ρ" => derivedSectionsRestr (X := realLine) k
local notation "H" n => Plus.homologyFunctor Mod n

variable [HasDerivedCategory (realLine.Sheaf (ModuleCat.{0} k))]
  [HasDerivedCategory (ModuleCat.{0} k)]
  [∀ a : ℝ, HasDerivedCategory ((D a).Sheaf (ModuleCat.{0} k))]
  [∀ a b : ℝ, HasDerivedCategory ((Z a b).Sheaf (ModuleCat.{0} k))]
  [HasDerivedCategory (pt.Sheaf (ModuleCat.{0} k))]
  [∀ u v : ℝ, HasDerivedCategory ((TopCat.of (Set.Icc u v)).Sheaf (ModuleCat.{0} k))]

variable {ε : ℝ≥0}

private abbrev namedWindowIso (ε : ℝ≥0) (W : Opens realLine) (hW : (W : Set ℝ).OrdConnected)
    {A : Opens realLine} (hA : bandOpen ε W = A) : T k ε ⋙ Γ W ≅ Γ A :=
  bandWindowSectionsIso k ε.coe_nonneg W hW ≪≫ eqToIso (congrArg Γ hA)

omit [∀ a b : ℝ, HasDerivedCategory ((Z a b).Sheaf (ModuleCat.{0} k))]
  [HasDerivedCategory (pt.Sheaf (ModuleCat.{0} k))]
  [∀ u v : ℝ, HasDerivedCategory ((TopCat.of (Set.Icc u v)).Sheaf (ModuleCat.{0} k))] in
private theorem namedWindowIso_inv_restrict (ε : ℝ≥0) {W Z A B : Opens realLine}
    (hW : (W : Set ℝ).OrdConnected) (hZ : (Z : Set ℝ).OrdConnected)
    (hA : bandOpen ε W = A) (hB : bandOpen ε Z = B) (j : Z ≤ W) (l : B ≤ A) :
    ρ l ≫ (namedWindowIso k ε Z hZ hB).inv =
      (namedWindowIso k ε W hW hA).inv ≫ Functor.whiskerLeft (T k ε) (ρ j) := by
  subst A
  subst B
  simp only [namedWindowIso, eqToIso_refl, Iso.trans_refl]
  apply (cancel_epi (bandWindowSectionsIso k ε.coe_nonneg W hW).hom).1
  have h := bandWindowSectionsIso_restrict k ε.coe_nonneg j hW hZ
  rw [Iso.hom_inv_id_assoc, ← reassoc_of% h,
    Iso.hom_inv_id, Category.comp_id]

private theorem namedWindowIso_comp (ε : ℝ≥0) (W : Opens realLine)
    (hW : (W : Set ℝ).OrdConnected) {A B C : Opens realLine}
    (hA : bandOpen ε W = A) (hB : bandOpen ε A = B) (hC : bandOpen (ε + ε : ℝ≥0) W = C)
    (hA' : (A : Set ℝ).OrdConnected) (j : C ≤ B) :
    Functor.whiskerRight (TComp k ε.coe_nonneg ε.coe_nonneg).hom (Γ W) ≫
        (namedWindowIso k (ε + ε) W hW hC).hom =
      Functor.whiskerLeft (T k ε) (namedWindowIso k ε W hW hA).hom ≫
        (namedWindowIso k ε A hA' hB).hom ≫ ρ j := by
  subst A
  subst B
  subst C
  simpa only [namedWindowIso, eqToIso_refl, Iso.trans_refl] using
    bandWindowSectionsIso_comp k ε.coe_nonneg ε.coe_nonneg W hW

omit [∀ a b : ℝ, HasDerivedCategory ((Z a b).Sheaf (ModuleCat.{0} k))]
  [HasDerivedCategory (pt.Sheaf (ModuleCat.{0} k))]
  [∀ u v : ℝ, HasDerivedCategory ((TopCat.of (Set.Icc u v)).Sheaf (ModuleCat.{0} k))] in
private theorem namedWindowIso_aug (ε : ℝ≥0) (W : Opens realLine)
    (hW : (W : Set ℝ).OrdConnected) {A : Opens realLine} (hA : bandOpen ε W = A) (j : W ≤ A) :
    (namedWindowIso k ε W hW hA).inv ≫ Functor.whiskerRight (aug k ε.coe_nonneg) (Γ W) =
      ρ j := by
  subst A
  simpa only [namedWindowIso, eqToIso_refl, Iso.trans_refl] using
    bandWindowSectionsIso_aug k ε.coe_nonneg W hW

private abbrev windowIso (ε : ℝ≥0) (I : OpenInterval) :
    T k ε ⋙ Γ I.toOpens ≅ Γ (thicken ε I).toOpens :=
  namedWindowIso k ε I.toOpens I.ordConnected (bandOpen_toOpens ε I)

private def windowPull {F G : Plus Sh} (a : (T k ε).obj F ⟶ G) (I : OpenInterval) :
    (Γ (thicken ε I).toOpens).obj F ⟶ (Γ I.toOpens).obj G :=
  (windowIso k ε I).inv.app F ≫ (Γ I.toOpens).map a

private def windowCohomologyPull {F G : Plus Sh} (a : (T k ε).obj F ⟶ G) (n : ℤ)
    (I : OpenInterval) :
    (Coh (thicken ε I).toOpens n).obj F ⟶ (Coh I.toOpens n).obj G :=
  (H n).map (windowPull k a I)


omit [∀ a b : ℝ, HasDerivedCategory ((Z a b).Sheaf (ModuleCat.{0} k))]
  [HasDerivedCategory (pt.Sheaf (ModuleCat.{0} k))]
  [∀ u v : ℝ, HasDerivedCategory ((TopCat.of (Set.Icc u v)).Sheaf (ModuleCat.{0} k))] in
private theorem windowPull_restrict {F G : Plus Sh} (a : (T k ε).obj F ⟶ G)
    {I J : OpenInterval} (j : J ≤ I) :
    (ρ (toOpens_monotone (thicken_mono (ε := ε) j))).app F ≫ windowPull k a J =
      windowPull k a I ≫ (ρ (toOpens_monotone j)).app G := by
  have h := NatTrans.congr_app
    (namedWindowIso_inv_restrict k ε I.ordConnected J.ordConnected
      (bandOpen_toOpens ε I) (bandOpen_toOpens ε J)
      (toOpens_monotone j) (toOpens_monotone (thicken_mono j))) F
  change _ ≫ (windowIso k ε J).inv.app F =
    (windowIso k ε I).inv.app F ≫ (ρ (toOpens_monotone j)).app ((T k ε).obj F) at h
  simp only [windowPull, reassoc_of% h, Category.assoc]
  exact congrArg (_ ≫ ·) ((ρ (toOpens_monotone j)).naturality a).symm

private theorem windowPull_comp {F G : Plus Sh} (a : (T k ε).obj F ⟶ G)
    (b : (T k ε).obj G ⟶ F)
    (h : (TComp k ε.coe_nonneg ε.coe_nonneg).inv.app F ≫ (T k ε).map a ≫ b =
      (aug k (add_nonneg ε.coe_nonneg ε.coe_nonneg)).app F) (I : OpenInterval) :
    windowPull k a (thicken ε I) ≫ windowPull k b I =
      (ρ (toOpens_monotone ((le_thicken ε I).trans (le_thicken ε (thicken ε I))))).app F := by
  let W := I.toOpens
  let A := (thicken ε I).toOpens
  let u := (windowIso k ε I).app ((T k ε).obj F)
  let v := (windowIso k ε (thicken ε I)).app F
  let z := (windowIso k (ε + ε) I).app F
  let t := (Γ W).mapIso ((TComp k ε.coe_nonneg ε.coe_nonneg).app F)
  let r := (ρ (toOpens_monotone (thicken_thicken' ε ε I).ge)).app F
  have hc : t.hom ≫ z.hom = u.hom ≫ v.hom ≫ r :=
    NatTrans.congr_app (namedWindowIso_comp k ε W I.ordConnected
      (bandOpen_toOpens ε I) (bandOpen_toOpens ε (thicken ε I)) (bandOpen_toOpens (ε + ε) I)
      (thicken ε I).ordConnected (toOpens_monotone (thicken_thicken' ε ε I).ge)) F
  have hi : v.inv ≫ u.inv = r ≫ z.inv ≫ t.inv := by
    apply (cancel_epi (u.hom ≫ v.hom)).1
    simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id]
    rw [← reassoc_of% hc, Iso.hom_inv_id_assoc, Iso.hom_inv_id]
    rfl
  have ha : (Γ A).map a ≫ (windowIso k ε I).inv.app G =
      u.inv ≫ (Γ W).map ((T k ε).map a) := (windowIso k ε I).inv.naturality a
  have haug : z.inv ≫ (Γ W).map ((aug k (add_nonneg ε.coe_nonneg ε.coe_nonneg)).app F) =
      (ρ (toOpens_monotone (le_thicken (ε + ε) I))).app F :=
    NatTrans.congr_app (namedWindowIso_aug k (ε + ε) W I.ordConnected
      (bandOpen_toOpens (ε + ε) I) (toOpens_monotone (le_thicken (ε + ε) I))) F
  calc
    _ = v.inv ≫ ((Γ A).map a ≫ (windowIso k ε I).inv.app G) ≫ (Γ W).map b := by
      simp only [windowPull, Category.assoc, v, A, W]
      rfl
    _ = (v.inv ≫ u.inv) ≫ (Γ W).map ((T k ε).map a ≫ b) := by
      rw [ha, Functor.map_comp, Category.assoc, Category.assoc]
    _ = r ≫ (z.inv ≫ (Γ W).map ((aug k (add_nonneg ε.coe_nonneg ε.coe_nonneg)).app F)) := by
      rw [hi]
      simp only [Category.assoc, t, Functor.mapIso_inv]
      rw [← (Γ W).map_comp]
      exact congrArg (fun c => r ≫ z.inv ≫ (Γ W).map c) h
    _ = _ := haug ▸ NatTrans.congr_app (derivedSectionsRestr_comp k _ _) F

private def windowDualMap {F G : Plus Sh} (a : (T k ε).obj F ⟶ G) (n : ℤ) :
    intervalSectionDual k G n ⟶ (smoothing ε).obj (intervalSectionDual k F n) where
  app I := (moduleDual k).map (windowCohomologyPull k a n I).op
  naturality I J j := by
    let D := moduleDual k
    change D.map ((H n).map ((ρ (toOpens_monotone j.le)).app G)).op ≫
        D.map ((H n).map (windowPull k a J)).op =
      D.map ((H n).map (windowPull k a I)).op ≫
        D.map ((H n).map ((ρ (toOpens_monotone (thicken_mono (ε := ε) j.le))).app F)).op
    rw [← D.map_comp, ← D.map_comp, ← op_comp, ← op_comp, ← (H n).map_comp, ← (H n).map_comp]
    exact congrArg (fun u => D.map ((H n).map u).op) (windowPull_restrict k a j.le).symm

private theorem windowDualMap_comp {F G : Plus Sh} (a : (T k ε).obj F ⟶ G)
    (b : (T k ε).obj G ⟶ F)
    (h : (TComp k ε.coe_nonneg ε.coe_nonneg).inv.app F ≫ (T k ε).map a ≫ b =
      (aug k (add_nonneg ε.coe_nonneg ε.coe_nonneg)).app F) (n : ℤ) (I : OpenInterval) :
    (windowDualMap k b n).app I ≫ (windowDualMap k a n).app (thicken ε I) =
      (intervalSectionDual k F n).map
        (homOfLE ((le_thicken ε I).trans (le_thicken ε (thicken ε I)))) := by
  let D := moduleDual k
  change D.map ((H n).map (windowPull k b I)).op ≫
      D.map ((H n).map (windowPull k a (thicken ε I))).op = _
  rw [← D.map_comp, ← op_comp, ← (H n).map_comp]
  exact congrArg (fun u => D.map ((H n).map u).op) (windowPull_comp k a b h I)

private def intervalDualInterleaving {F G : Plus Sh} (w : Witness k ε.coe_nonneg F G) (n : ℤ) :
    Interleaving ε (intervalSectionDual k F n) (intervalSectionDual k G n) :=
  Interleaving.ofApp (windowDualMap k w.inv n) (windowDualMap k w.hom n)
    (windowDualMap_comp k w.hom w.inv w.hom_inv n)
    (windowDualMap_comp k w.inv w.hom w.inv_hom n)


omit [∀ a b : ℝ, HasDerivedCategory ((Z a b).Sheaf (ModuleCat.{0} k))]
  [HasDerivedCategory (pt.Sheaf (ModuleCat.{0} k))]
  [∀ u v : ℝ, HasDerivedCategory ((TopCat.of (Set.Icc u v)).Sheaf (ModuleCat.{0} k))] in
private theorem windowCohomologyBoundary_corners {U V S N A B S' N' : Opens realLine}
    (hU : (U : Set ℝ).OrdConnected) (hV : (V : Set ℝ).OrdConnected)
    (hs : S = U ⊓ V) (hn : N = U ⊔ V) (hs' : S' = A ⊓ B) (hn' : N' = A ⊔ B)
    (hS : (S : Set ℝ).OrdConnected) (hN : (N : Set ℝ).OrdConnected)
    (hu : bandOpen ε U = A) (hv : bandOpen ε V = B)
    (h₁ : bandOpen ε S = S') (h₂ : bandOpen ε N = N') (F : Plus Sh) (i : ℤ) :
    (bandWindowCohomologyIso k ε.coe_nonneg S hS h₁ i).inv.app F ≫
        openCohomologyRestr k hs.ge ((T k ε).obj F) i ≫
        openMVδ k U V ((T k ε).obj F) i ≫ openCohomologyRestr k hn.le ((T k ε).obj F) (i + 1) =
      openCohomologyRestr k hs'.ge F i ≫ openMVδ k A B F i ≫
        openCohomologyRestr k hn'.le F (i + 1) ≫
        (bandWindowCohomologyIso k ε.coe_nonneg N hN h₂ (i + 1)).inv.app F := by
  subst hs
  subst hn
  subst hu
  subst hv
  subst hs'
  subst hn'
  have he (W : Opens realLine) (n : ℤ) (L : Plus Sh) :
      openCohomologyRestr k (le_refl W) L n = 𝟙 _ := by
    change (H n).map ((ρ (le_refl W)).app L) = _
    rw [derivedSectionsRestr_id]
    exact (H n).map_id _
  simp only [he, Category.comp_id, Category.id_comp]
  erw [Category.id_comp]
  exact bandWindowCohomologyIso_inv_openMVδ k (ε := ε) hU hV hN F i

private theorem intervalCohomologyBoundary (Q : IntervalMVSquare) (F : Plus Sh) (i : ℤ) :
    (bandWindowCohomologyIso k ε.coe_nonneg Q.sw.toOpens Q.sw.ordConnected
        (bandOpen_toOpens ε Q.sw) i).inv.app F ≫ intervalSectionsMVδ k Q ((T k ε).obj F) i =
      intervalSectionsMVδ k (Q.thicken ε) F i ≫
        (bandWindowCohomologyIso k ε.coe_nonneg Q.ne.toOpens Q.ne.ordConnected
          (bandOpen_toOpens ε Q.ne) (i + 1)).inv.app F := by
  have sw (P : IntervalMVSquare) : P.sw.toOpens = P.left.toOpens ⊓ P.right.toOpens :=
    Opens.ext P.inter_eq.symm
  have ne (P : IntervalMVSquare) : P.ne.toOpens = P.left.toOpens ⊔ P.right.toOpens :=
    Opens.ext P.union_eq.symm
  simpa only [intervalSectionsMVδ, Category.assoc] using
    windowCohomologyBoundary_corners k Q.left.ordConnected Q.right.ordConnected
      (sw Q) (ne Q) (sw (Q.thicken ε)) (ne (Q.thicken ε)) Q.sw.ordConnected Q.ne.ordConnected
      (bandOpen_toOpens ε Q.left) (bandOpen_toOpens ε Q.right)
      (bandOpen_toOpens ε Q.sw) (bandOpen_toOpens ε Q.ne) F i

omit [∀ a : ℝ, HasDerivedCategory ((D a).Sheaf (ModuleCat.{0} k))]
  [∀ a b : ℝ, HasDerivedCategory ((Z a b).Sheaf (ModuleCat.{0} k))]
  [HasDerivedCategory (pt.Sheaf (ModuleCat.{0} k))]
  [∀ u v : ℝ, HasDerivedCategory ((TopCat.of (Set.Icc u v)).Sheaf (ModuleCat.{0} k))] in
private theorem intervalSectionsMVδ_map {F G : Plus Sh} (Q : IntervalMVSquare) (a : F ⟶ G)
    (i : ℤ) :
    (Coh Q.sw.toOpens i).map a ≫ intervalSectionsMVδ k Q G i =
      intervalSectionsMVδ k Q F i ≫ (Coh Q.ne.toOpens (i + 1)).map a := by
  have hr {A B : Opens realLine} (j : B ≤ A) (n : ℤ) :
      (Coh A n).map a ≫ openCohomologyRestr k j G n =
        openCohomologyRestr k j F n ≫ (Coh B n).map a :=
    (Functor.whiskerRight (ρ j) (H n)).naturality a
  let sw : Q.left.toOpens ⊓ Q.right.toOpens ≤ Q.sw.toOpens := (Opens.ext Q.inter_eq).le
  let ne : Q.ne.toOpens ≤ Q.left.toOpens ⊔ Q.right.toOpens := (Opens.ext Q.union_eq).ge
  have hs := CommSq.mk (hr sw i).symm
  have hm := CommSq.mk (openMVδ_naturality k Q.left.toOpens Q.right.toOpens a i).symm
  have hn := CommSq.mk (hr ne (i + 1)).symm
  exact (hs.horiz_comp (hm.horiz_comp hn)).w.symm

private theorem windowCohomologyPull_boundary {F G : Plus Sh} (a : (T k ε).obj F ⟶ G)
    (Q : IntervalMVSquare) (i : ℤ) :
    windowCohomologyPull k a i Q.sw ≫ intervalSectionsMVδ k Q G i =
      intervalSectionsMVδ k (Q.thicken ε) F i ≫ windowCohomologyPull k a (i + 1) Q.ne := by
  have hd (I : OpenInterval) (n : ℤ) :
      windowCohomologyPull k a n I =
        (bandWindowCohomologyIso k ε.coe_nonneg I.toOpens I.ordConnected
          (bandOpen_toOpens ε I) n).inv.app F ≫ (Coh I.toOpens n).map a :=
    (H n).map_comp _ _
  rw [hd, hd, Category.assoc, intervalSectionsMVδ_map, ← Category.assoc,
    intervalCohomologyBoundary, Category.assoc]

private theorem windowDualMap_boundary {F G : Plus Sh} (a : (T k ε).obj F ⟶ G)
    (Q : IntervalMVSquare) (i : ℤ) :
    (moduleDual k).map (intervalSectionsMVδ k Q G i).op ≫ (windowDualMap k a i).app Q.sw =
      (windowDualMap k a (i + 1)).app Q.ne ≫
        (moduleDual k).map (intervalSectionsMVδ k (Q.thicken ε) F i).op := by
  let D := moduleDual k
  change D.map (intervalSectionsMVδ k Q G i).op ≫ D.map (windowCohomologyPull k a i Q.sw).op =
    D.map (windowCohomologyPull k a (i + 1) Q.ne).op ≫
      D.map (intervalSectionsMVδ k (Q.thicken ε) F i).op
  rw [← D.map_comp, ← D.map_comp, ← op_comp, ← op_comp, windowCohomologyPull_boundary]


section Heights

variable {X Y : TopCat.{0}} [R1Space X] [R1Space Y]
  [HasDerivedCategory (X.Sheaf (ModuleCat.{0} k))]
  [HasDerivedCategory (Y.Sheaf (ModuleCat.{0} k))]
  (hpX : ∀ U : Opens X, ParacompactSpace U)
  (hpY : ∀ U : Opens Y, ParacompactSpace U)
  (hBX : Opens.IsBasis {U : Opens X | ContractibleSpace U})
  (hBY : Opens.IsBasis {U : Opens Y | ContractibleSpace U})
  (f : X ⟶ realLine) (g : Y ⟶ realLine)
  (hf : ∀ n I, Module.IsReflexive k ((intervalSingularHomology k n f.hom).obj I))
  (hg : ∀ n I, Module.IsReflexive k ((intervalSingularHomology k n g.hom).obj I))

set_option quotPrecheck false in
local notation "P" f => (pushforwardPlus k f).obj (constantCoefficients k _)
local notation "E" n => intervalHomologySectionDualIso k hpX hBX f n (hf n)
local notation "E'" n => intervalHomologySectionDualIso k hpY hBY g n (hg n)

private theorem windowHomologyMap_boundary (a : (T k ε).obj (P g) ⟶ P f)
    (Q : IntervalMVSquare) (n : ℕ) :
    intervalMVδ f.hom Q k n ≫ (E n).hom.app Q.sw ≫ (windowDualMap k a n).app Q.sw ≫
        (E' n).inv.app (Q.thicken ε).sw =
      ((E (n + 1)).hom.app Q.ne ≫ (windowDualMap k a (n + 1 : ℕ)).app Q.ne ≫
        (E' (n + 1)).inv.app (Q.thicken ε).ne) ≫ intervalMVδ g.hom (Q.thicken ε) k n := by
  let D := moduleDual k
  have hF : CommSq (intervalMVδ f.hom Q k n) ((E (n + 1)).app Q.ne).hom
      ((E n).app Q.sw).hom (D.map (intervalSectionsMVδ k Q (P f) n).op) :=
    ⟨intervalHomologyEvaluation_boundary k hpX hBX f Q n⟩
  have hG : CommSq (intervalMVδ g.hom (Q.thicken ε) k n)
      ((E' (n + 1)).app (Q.thicken ε).ne).hom ((E' n).app (Q.thicken ε).sw).hom
      (D.map (intervalSectionsMVδ k (Q.thicken ε) (P g) n).op) :=
    ⟨intervalHomologyEvaluation_boundary k hpY hBY g (Q.thicken ε) n⟩
  have h := CommSq.mk (windowDualMap_boundary k a Q n)
  have h' := (hF.vert_comp h).vert_comp hG.vert_inv
  simpa only [Category.assoc] using! h'.w

/-- A band convolution witness between the constant-coefficient direct images gives a
Mayer–Vietoris interleaving at the same radius if every interval homology group is reflexive. -/
def Witness.intervalMVInterleaving (w : Witness k ε.coe_nonneg (P f) (P g)) :
    IntervalMVInterleaving k ε f.hom g.hom where
  degree n :=
    (((intervalDualInterleaving k w n).symm.isoRight (E n).symm).symm).isoRight (E' n).symm
  comm_φ Q n := by
    simpa only [Interleaving.isoRight_φ, Interleaving.isoRight_ψ, Interleaving.symm,
      Iso.symm_hom, Iso.symm_inv, intervalDualInterleaving, Interleaving.ofApp,
      IntervalMVSquare.thicken_sw, IntervalMVSquare.thicken_ne,
      NatTrans.comp_app, smoothing_map_app, Category.assoc] using!
        windowHomologyMap_boundary k hpX hpY hBX hBY f g hf hg w.inv Q n
  comm_ψ Q n := by
    simpa only [Interleaving.isoRight_φ, Interleaving.isoRight_ψ, Interleaving.symm,
      Iso.symm_hom, Iso.symm_inv, intervalDualInterleaving, Interleaving.ofApp,
      IntervalMVSquare.thicken_sw, IntervalMVSquare.thicken_ne,
      NatTrans.comp_app, smoothing_map_app, Category.assoc] using!
        windowHomologyMap_boundary k hpY hpX hBY hBX g f hg hf w.hom Q n

include hpX hpY hBX hBY hf hg in
/-- The interval Mayer–Vietoris distance is at most the band distance of the derived
constant-coefficient direct images for heights with reflexive interval homology. -/
theorem intervalMVDistance_le_distance :
    intervalMVDistance k f.hom g.hom ≤ distance (P f) (P g) := by
  apply le_distance_iff.mpr
  intro ε ⟨w⟩
  exact (Witness.intervalMVInterleaving k hpX hpY hBX hBY f g hf hg w).distance_le

end Heights

open TDA.Topology TDA.Simplicial in
/-- The interval Mayer–Vietoris distance between two finite PL heights is at most the
band distance between their bounded constant-coefficient derived direct images. -/
theorem intervalMVDistance_le_distanceB_realizationHeight {V W : Type} [Fintype V] [Fintype W]
    (K : PreAbstractSimplicialComplex V) (L : PreAbstractSimplicialComplex W)
    [HasDerivedCategory ((TopCat.of (Realization K)).Sheaf (ModuleCat.{0} k))]
    [HasDerivedCategory ((TopCat.of (Realization L)).Sheaf (ModuleCat.{0} k))]
    (h : V → ℝ) (j : W → ℝ) :
    intervalMVDistance k (realizationHeight K h).hom (realizationHeight L j).hom ≤
      distanceB (boundedDirectImageRealizationHeight k K h)
        (boundedDirectImageRealizationHeight k L j) := by
  have hK (n : ℕ) (I : OpenInterval) :
      Module.IsReflexive k ((intervalSingularHomology k n (realizationHeight K h).hom).obj I) := by
    let := finite_intervalSingularHomology_realizationHeight k K h I n
    infer_instance
  have hL (n : ℕ) (I : OpenInterval) :
      Module.IsReflexive k ((intervalSingularHomology k n (realizationHeight L j).hom).obj I) := by
    let := finite_intervalSingularHomology_realizationHeight k L j I n
    infer_instance
  rw [distanceB, distance_congr (boundedDirectImageRealizationHeightIso k K h)
    (boundedDirectImageRealizationHeightIso k L j)]
  exact intervalMVDistance_le_distance k
    (fun U => paracompactSpace_subtype_of_pseudoMetrizable (Y := Realization K) U)
    (fun U => paracompactSpace_subtype_of_pseudoMetrizable (Y := Realization L) U)
    (Realization.isBasis_contractibleOpens K) (Realization.isBasis_contractibleOpens L)
    (realizationHeight K h) (realizationHeight L j) hK hL

end TDA.Sheaf.BandConvolution
