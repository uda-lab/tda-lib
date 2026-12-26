import TDA.Sheaf.NormedBandProjection

/-!
# Radius compatibility of the band comparison

Restriction and the unit at radius zero commute with projection along a 1-Lipschitz map.
The augmentation then detects the comparison on the direct image of a point.
-/

noncomputable section

open CategoryTheory DerivedCategory

namespace TDA.Sheaf.NormedBand

variable (k : Type) [Ring k] {E : Type} [NormedAddCommGroup E]
  (ℓ : space E ⟶ space ℝ) (h : ∀ x y : E, dist (ℓ x) (ℓ y) ≤ dist x y)
  {r s : ℝ}

local notation "B" => projectBand ℓ h

/-- Projecting a pair commutes with including it in a larger closed band. -/
lemma projectBand_incl (hrs : r ≤ s) :
    incl E hrs ≫ B s = B r ≫ incl ℝ hrs := rfl

section Comparison

variable [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (space E))]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) realLine)]
  {W : TopCat.{0}} [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) W)]
  [∀ r : ℝ, HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (D E r))]
  [∀ r : ℝ, HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (D ℝ r))]

local notation "L" => pullbackPlus k
local notation "R" => pushforwardPlus k
local notation "V" => T k E
local notation "c" => projectionComparison k ℓ h
local notation "δ" => projectionCounit k ℓ

/-- Transport along any map to the band exchanges the comparison with the two counits. -/
lemma projectionComparison_transport (j : W ⟶ D E r)
    (F : Plus (TopologicalSheaf (ModuleCat k) (space E))) :
    (L ((j ≫ q E r) ≫ ℓ)).map ((c r).app F) ≫
      (δ (j ≫ q E r)).app ((V r).obj F) ≫
      (transportCounit k j (p E r) (q E r)).app F =
    (transportCounit k (j ≫ B r) (p ℝ r) (q ℝ r)).app ((R ℓ).obj F) ≫
      (δ (j ≫ p E r)).app F :=
  (bandMate_eq k ℓ j F ((c r).app F)).symm.trans
    (bandMate_comparison k ℓ h j F)

omit [∀ r : ℝ, HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (D ℝ r))] in
/-- The mate detects equality when the direct image of the restriction component is mono. -/
lemma bandMate_injective (j : W ⟶ D E r)
    (F : Plus (TopologicalSheaf (ModuleCat k) (space E)))
    {A : Plus (TopologicalSheaf (ModuleCat k) realLine)}
    [Mono ((R ℓ).map ((corrRestr k j (p E r) (q E r)).app F))]
    {d e : A ⟶ (R ℓ).obj ((V r).obj F)}
    (he : bandMate k ℓ j F d = bandMate k ℓ j F e) : d = e := by
  let X := (L (j ≫ p E r)).obj F
  apply (cancel_mono
    ((R ℓ).map ((corrRestr k j (p E r) (q E r)).app F) ≫
      (pushforwardPlusCompIso k (j ≫ q E r) ℓ).inv.app X)).mp
  apply ((derivedAdjunction k ((j ≫ q E r) ≫ ℓ)).homEquiv A X).symm.injective
  simp only [Adjunction.homEquiv_counit, derivedAdjunction_counit]
  exact he

omit [∀ r : ℝ, HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (D ℝ r))] in
private lemma bandMate_precomp (j : W ⟶ D E r)
    (F : Plus (TopologicalSheaf (ModuleCat k) (space E)))
    {A A' : Plus (TopologicalSheaf (ModuleCat k) realLine)}
    (a : A ⟶ A') (b : A' ⟶ (R ℓ).obj ((V r).obj F)) :
    bandMate k ℓ j F (a ≫ b) =
      (L ((j ≫ q E r) ≫ ℓ)).map a ≫ bandMate k ℓ j F b := by
  rw [bandMate_eq, bandMate_eq, Functor.map_comp_assoc]

omit [∀ r : ℝ, HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (D ℝ r))] in
private lemma bandMate_map (j : W ⟶ D E r)
    (F : Plus (TopologicalSheaf (ModuleCat k) (space E)))
    {G : Plus (TopologicalSheaf (ModuleCat k) (space E))}
    (f : G ⟶ (V r).obj F) :
    bandMate k ℓ j F ((R ℓ).map f) =
      (δ (j ≫ q E r)).app G ≫
        (L (j ≫ q E r)).map f ≫
        (transportCounit k j (p E r) (q E r)).app F :=
  (bandMate_eq k ℓ j F ((R ℓ).map f)).trans
    ((δ (j ≫ q E r)).naturality_assoc f
      ((transportCounit k j (p E r) (q E r)).app F))

/-- The two orders of projection and restriction from radius s to r agree. -/
theorem comparison_restr (hrs : r ≤ s) (F : Plus (TopologicalSheaf (ModuleCat k) (space E))) :
    (c s).app F ≫ (R ℓ).map ((restr k E hrs).app F) =
      (restr k ℝ hrs).app ((R ℓ).obj F) ≫ (c r).app F := by
  let i := 𝟙 (D E r)
  let M := (R ℓ).obj F
  have t : (L (i ≫ q E r)).map ((restr k E hrs).app F) ≫
      (transportCounit k i (p E r) (q E r)).app F =
      (transportCounit k (incl E hrs) (p E s) (q E s)).app F :=
    transportCounit_corrRestr k i (incl E hrs) (p E s) (q E s) F
  have u : (L ((i ≫ q E r) ≫ ℓ)).map ((restr k ℝ hrs).app M) ≫
      (transportCounit k (i ≫ B r) (p ℝ r) (q ℝ r)).app M =
      (transportCounit k (B r ≫ incl ℝ hrs) (p ℝ s) (q ℝ s)).app M :=
    transportCounit_corrRestr k (B r) (incl ℝ hrs) (p ℝ s) (q ℝ s) M
  apply bandMate_injective k ℓ i F
  rw [bandMate_precomp, bandMate_map, t,
    bandMate_precomp, bandMate_comparison]
  refine (projectionComparison_transport k ℓ h (incl E hrs) F).trans ?_
  exact (eq_whisker u.symm ((δ (i ≫ p E r)).app F)).trans
    (Category.assoc _ _ _)

omit [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) realLine)]
  [∀ r : ℝ, HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (D ℝ r))] in
private lemma diagonal_unit (u : W ⟶ space E) (F : Plus (TopologicalSheaf (ModuleCat k) (space E))) :
    (L u).map ((T0Iso k E).inv.app F) ≫
      (transportCounit k (u ≫ diagonalZero E) (p E 0) (q E 0)).app F =
    𝟙 ((L u).obj F) := by
  let j := u ≫ diagonalZero E
  refine (whisker_eq ((L u).map ((T0Iso k E).inv.app F))
    (transportCounit_app k j (p E 0) (q E 0) F)).trans ?_
  refine (pullbackPlus_map_corrUnitIso_inv_app_transport k j
    (p_zero_eq_q_zero E) F).trans ?_
  rfl

private lemma comparison_zero_inv
    (F : Plus (TopologicalSheaf (ModuleCat k) (space E))) :
    (T0Iso k ℝ).inv.app ((R ℓ).obj F) ≫ (c 0).app F =
      (R ℓ).map ((T0Iso k E).inv.app F) := by
  let d := diagonalZero E
  let M := (R ℓ).obj F
  have : IsIso (d ≫ q E 0) := by
    change IsIso (𝟙 (space E))
    infer_instance
  have : IsIso d := IsIso.of_isIso_comp_right d (q E 0)
  have t : (L (d ≫ q E 0)).map ((T0Iso k E).inv.app F) ≫
      (transportCounit k d (p E 0) (q E 0)).app F =
        𝟙 ((L (d ≫ q E 0)).obj F) :=
    diagonal_unit k (𝟙 (space E)) F
  have u : (L ((d ≫ q E 0) ≫ ℓ)).map ((T0Iso k ℝ).inv.app M) ≫
      (transportCounit k (d ≫ B 0) (p ℝ 0) (q ℝ 0)).app M =
        𝟙 ((L ℓ).obj M) :=
    diagonal_unit k ℓ M
  apply bandMate_injective k ℓ d F
  rw [bandMate_precomp, bandMate_map, t, bandMate_comparison]
  let ε := (δ (d ≫ p E 0)).app F
  refine (Category.assoc _ _ ε).symm.trans ?_
  exact (eq_whisker u ε).trans
    ((Category.id_comp ε).trans (Category.comp_id ε).symm)

/-- At radius zero the comparison identifies the two band units. -/
theorem comparison_zero (F : Plus (TopologicalSheaf (ModuleCat k) (space E))) :
    (c 0).app F ≫ (R ℓ).map ((T0Iso k E).hom.app F) =
      (T0Iso k ℝ).hom.app ((R ℓ).obj F) := by
  let a := (T0Iso k ℝ).app ((R ℓ).obj F)
  let b := (R ℓ).mapIso ((T0Iso k E).app F)
  exact b.symm.comp_inv_eq.mpr
    (a.inv_comp_eq.mp (comparison_zero_inv k ℓ h F))

/-- Projection commutes with augmentation at every nonnegative radius. -/
theorem comparison_aug (hr : 0 ≤ r) (F : Plus (TopologicalSheaf (ModuleCat k) (space E))) :
    (c r).app F ≫ (R ℓ).map ((aug k E hr).app F) =
      (aug k ℝ hr).app ((R ℓ).obj F) := by
  rw [aug, aug, NatTrans.comp_app, NatTrans.comp_app, Functor.map_comp,
    ← Category.assoc, comparison_restr, Category.assoc, comparison_zero]

example (F : Plus (TopologicalSheaf (ModuleCat k) (space E))) :
    (c 2).app F ≫ (R ℓ).map ((restr k E (show (1 : ℝ) ≤ 2 by norm_num)).app F) =
      (restr k ℝ (show (1 : ℝ) ≤ 2 by norm_num)).app ((R ℓ).obj F) ≫ (c 1).app F :=
  comparison_restr k ℓ h (by norm_num) F

example (F : Plus (TopologicalSheaf (ModuleCat k) (space E))) :
    (c 2).app F ≫ (R ℓ).map ((restr k E (show (0 : ℝ) ≤ 2 by norm_num)).app F) =
      (restr k ℝ (show (0 : ℝ) ≤ 2 by norm_num)).app ((R ℓ).obj F) ≫ (c 0).app F :=
  comparison_restr k ℓ h (by norm_num) F

end Comparison

section Point

open CategoryTheory.Limits

private lemma ne_zero_of_augmentation {C : Type*} [Category* C] [HasZeroMorphisms C]
    {S : C ⥤ C} (η : S ⟶ 𝟭 C) {X Y Z : C} (e : X ≅ Y)
    {f : S.obj X ⟶ Z} {g : Z ⟶ X} (comm : f ≫ g = η.app X)
    (hne : η.app Y ≠ 0) : f ≠ 0 := by
  intro hz
  apply hne
  apply (cancel_mono e.inv).mp
  have n := η.naturality e.inv
  rw [Functor.id_map] at n
  rw [← n, ← comm, hz, zero_comp, comp_zero, zero_comp]

private lemma app_ne_zero_of_heq {C : Type*} [Category* C] [HasZeroMorphisms C]
    {S U : C ⥤ C} (η : S ⟶ 𝟭 C) (θ : U ⟶ 𝟭 C) (h : S = U) (he : HEq η θ)
    (Y : C) (hne : θ.app Y ≠ 0) : η.app Y ≠ 0 := by
  subst U
  rw [eq_of_heq he]
  exact hne

variable (K : Type) [Field K]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} K) realLine)]
  [∀ A : Set (ℝ × ℝ), HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} K) (TopCat.of A))]

private lemma real_aug_skyscraper_ne_zero (hr : 0 ≤ r) (y : ℝ) :
    (aug K ℝ hr).app (BandConvolution.skyscraper K y) ≠ 0 :=
  app_ne_zero_of_heq (aug K ℝ hr) (BandConvolution.aug K hr) rfl (by rfl)
    (BandConvolution.skyscraper K y) (BandConvolution.aug_skyscraper_ne_zero K y hr)

variable [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} K) (space E))]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} K) pt)]
  [∀ a : ℝ, HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} K) (D E a))]

/-- The comparison is nonzero on the direct image of the constant sheaf on a point. -/
theorem projectionComparison_point_ne_zero (hr : 0 ≤ r) (x : E) :
    (projectionComparison K ℓ h r).app ((pushforwardPlus K (ptOf (X := space E) x)).obj
      (BandConvolution.constantCoefficients K pt)) ≠ 0 := by
  let F := (pushforwardPlus K (ptOf (X := space E) x)).obj
    (BandConvolution.constantCoefficients K pt)
  exact ne_zero_of_augmentation (aug K ℝ hr) (projectionPointIso ℓ K x)
    (comparison_aug K ℓ h hr F) (real_aug_skyscraper_ne_zero K hr (ℓ x))

/-- Over a field the comparison is nonzero for each nonnegative radius. -/
theorem projectionComparison_ne_zero (hr : 0 ≤ r) :
    projectionComparison K ℓ h r ≠ 0 := by
  intro hz
  apply projectionComparison_point_ne_zero (K := K) ℓ h hr (0 : E)
  rw [hz]
  rfl

end Point

end TDA.Sheaf.NormedBand
