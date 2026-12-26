import TDA.Sheaf.BandWindowMayerVietoris
import TDA.Sheaf.BandWindowSectionsComp
import TDA.Sheaf.IntervalWindowCohomology

/-!
# Band convolution on interval windows

The derived sections of a band convolution on an interval window identify with
sections on the thickened window. The induced action of a map from a convolution
respects restriction, composition and augmentation.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open CategoryTheory DerivedCategory TopologicalSpace Opposite
open TDA.Reeb OpenInterval
open scoped NNReal

namespace TDA.Sheaf.BandConvolution

variable (k : Type) [Field k]

set_option quotPrecheck false in
local notation "Mod" => ModuleCat.{0} k
local notation "Sh" => TopologicalSheaf Mod realLine
local notation "Γ" => derivedSections (X := realLine) k
local notation "ρ" => derivedSectionsRestr (X := realLine) k

variable [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) realLine)]
  [HasDerivedCategory (ModuleCat.{0} k)]
  [∀ a : ℝ, HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (D a))]
  [∀ a b : ℝ, HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (Z a b))]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) pt)]
  [∀ u v : ℝ, HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (TopCat.of (Set.Icc u v)))]

variable {ε : ℝ≥0}

private abbrev namedWindowIso (ε : ℝ≥0) (W : Opens realLine) (hW : (W : Set ℝ).OrdConnected)
    {A : Opens realLine} (hA : bandOpen ε W = A) : T k ε ⋙ Γ W ≅ Γ A :=
  bandWindowSectionsIso k ε.coe_nonneg W hW ≪≫ eqToIso (congrArg Γ hA)

omit [∀ a b : ℝ, HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (Z a b))]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) pt)]
  [∀ u v : ℝ, HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (TopCat.of (Set.Icc u v)))] in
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

omit [∀ a b : ℝ, HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (Z a b))]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) pt)]
  [∀ u v : ℝ, HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (TopCat.of (Set.Icc u v)))] in
private theorem namedWindowIso_aug (ε : ℝ≥0) (W : Opens realLine)
    (hW : (W : Set ℝ).OrdConnected) {A : Opens realLine} (hA : bandOpen ε W = A) (j : W ≤ A) :
    (namedWindowIso k ε W hW hA).inv ≫ Functor.whiskerRight (aug k ε.coe_nonneg) (Γ W) =
      ρ j := by
  subst A
  simpa only [namedWindowIso, eqToIso_refl, Iso.trans_refl] using
    bandWindowSectionsIso_aug k ε.coe_nonneg W hW

/-- Band convolution on an interval window has the derived sections of the thickened window. -/
abbrev intervalBandWindowSectionsIso (ε : ℝ≥0) (I : OpenInterval) :
    T k ε ⋙ Γ I.toOpens ≅ Γ (thicken ε I).toOpens :=
  namedWindowIso k ε I.toOpens I.ordConnected (bandOpen_toOpens ε I)

/-- The window action of a morphism from a band convolution. -/
def windowPull {F G : Plus Sh} (a : (T k ε).obj F ⟶ G) (I : OpenInterval) :
    (Γ (thicken ε I).toOpens).obj F ⟶ (Γ I.toOpens).obj G :=
  (intervalBandWindowSectionsIso k ε I).inv.app F ≫ (Γ I.toOpens).map a

omit [∀ a b : ℝ, HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (Z a b))]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) pt)]
  [∀ u v : ℝ, HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (TopCat.of (Set.Icc u v)))] in
/-- The window action of a morphism from band convolution is natural in window inclusions. -/
theorem windowPull_restrict {F G : Plus Sh} (a : (T k ε).obj F ⟶ G)
    {I J : OpenInterval} (j : J ≤ I) :
    (ρ (toOpens_monotone (thicken_mono (ε := ε) j))).app F ≫ windowPull k a J =
      windowPull k a I ≫ (ρ (toOpens_monotone j)).app G := by
  have h := NatTrans.congr_app
    (namedWindowIso_inv_restrict k ε I.ordConnected J.ordConnected
      (bandOpen_toOpens ε I) (bandOpen_toOpens ε J)
      (toOpens_monotone j) (toOpens_monotone (thicken_mono j))) F
  change _ ≫ (intervalBandWindowSectionsIso k ε J).inv.app F =
    (intervalBandWindowSectionsIso k ε I).inv.app F ≫
      (ρ (toOpens_monotone j)).app ((T k ε).obj F) at h
  simp only [windowPull, reassoc_of% h, Category.assoc]
  exact congrArg (_ ≫ ·) ((ρ (toOpens_monotone j)).naturality a).symm

/-- Two successive window actions agree with the composite through the inverse band
comparison, after restriction along the equality of twice-thickened windows. -/
theorem windowPull_comp_map {F G L : Plus Sh} (a : (T k ε).obj F ⟶ G)
    (b : (T k ε).obj G ⟶ L) (I : OpenInterval) :
    windowPull k a (thicken ε I) ≫ windowPull k b I =
      (ρ (toOpens_monotone (thicken_thicken' ε ε I).ge)).app F ≫
        windowPull k (ε := ε + ε)
          ((TComp k ε.coe_nonneg ε.coe_nonneg).inv.app F ≫ (T k ε).map a ≫ b) I := by
  let W := I.toOpens
  let A := (thicken ε I).toOpens
  let u := (intervalBandWindowSectionsIso k ε I).app ((T k ε).obj F)
  let v := (intervalBandWindowSectionsIso k ε (thicken ε I)).app F
  let z := (intervalBandWindowSectionsIso k (ε + ε) I).app F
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
  have ha : (Γ A).map a ≫ (intervalBandWindowSectionsIso k ε I).inv.app G =
      u.inv ≫ (Γ W).map ((T k ε).map a) := (intervalBandWindowSectionsIso k ε I).inv.naturality a
  calc
    _ = v.inv ≫ ((Γ A).map a ≫ (intervalBandWindowSectionsIso k ε I).inv.app G) ≫ (Γ W).map b := by
      simp only [windowPull, Category.assoc, v, A, W]
      rfl
    _ = (v.inv ≫ u.inv) ≫ (Γ W).map ((T k ε).map a ≫ b) := by
      rw [ha, Functor.map_comp, Category.assoc, Category.assoc]
    _ = _ := by
      rw [hi]
      simp only [windowPull, Category.assoc, t, Functor.mapIso_inv, Functor.map_comp]
      rfl

omit [∀ a b : ℝ, HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (Z a b))]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) pt)]
  [∀ u v : ℝ, HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (TopCat.of (Set.Icc u v)))] in
/-- The window action of a band augmentation is restriction from the thickened window. -/
theorem windowPull_aug (F : Plus Sh) (I : OpenInterval) :
    windowPull k ((aug k ε.coe_nonneg).app F) I =
      (ρ (toOpens_monotone (le_thicken ε I))).app F :=
  NatTrans.congr_app (namedWindowIso_aug k ε I.toOpens I.ordConnected
    (bandOpen_toOpens ε I) (toOpens_monotone (le_thicken ε I))) F

end TDA.Sheaf.BandConvolution
