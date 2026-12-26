import Mathlib.Analysis.InnerProductSpace.LinearMap
import TDA.Sheaf.NormedBandDirectImage
import TDA.Sheaf.CorrespondenceRestrictionSquare
import TDA.Sheaf.BandDirectImageApplications

/-!
# Projection of closed band correspondences

For a 1-Lipschitz map from a normed additive commutative group to the real line,
the real band functor after derived direct image maps to derived direct image after
the source band functor. Restriction to a test space over the source band and adjunction
express the comparison in terms of two counits.
-/

noncomputable section

open CategoryTheory DerivedCategory

namespace TDA.Sheaf.NormedBand

variable (k : Type) [Ring k] {E : Type} [NormedAddCommGroup E]
  (ℓ : space E ⟶ space ℝ) (h : ∀ x y : E, dist (ℓ x) (ℓ y) ≤ dist x y)

/-- Apply a 1-Lipschitz map to both coordinates of the closed band. -/
def projectBand (r : ℝ) : D E r ⟶ D ℝ r :=
  directImageGraph (p E r ≫ ℓ) (q E r ≫ ℓ) (fun z => (h z.1.1 z.1.2).trans z.2)

/-- Projection of the input coordinate. -/
lemma projectBand_p (r : ℝ) : projectBand ℓ h r ≫ p ℝ r = p E r ≫ ℓ := rfl

/-- Projection of the output coordinate. -/
lemma projectBand_q (r : ℝ) : projectBand ℓ h r ≫ q ℝ r = q E r ≫ ℓ := rfl

variable [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (space E))]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) realLine)]
  {W : TopCat.{0}} [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) W)]

local notation "L" => pullbackPlus k
local notation "R" => pushforwardPlus k
local notation "I" => pullbackPlusCompIso k
local notation "J" => pushforwardPlusCompIso k

/-- Pull the derived counit of ℓ back along u, identifying the composite inverse image. -/
def projectionCounit (u : W ⟶ space E) : (R ℓ) ⋙ L (u ≫ ℓ) ⟶ L u :=
  Functor.whiskerLeft (R ℓ) (I u ℓ).inv ≫ (Functor.associator _ _ _).inv ≫
    Functor.whiskerRight (derivedCounit k ℓ) (L u) ≫ (Functor.leftUnitor _).hom

/-- Component of the pulled-back counit. -/
lemma projectionCounit_app (u : W ⟶ space E) (F : Plus (TopologicalSheaf (ModuleCat k) (space E))) :
    (projectionCounit k ℓ u).app F =
      (I u ℓ).inv.app ((R ℓ).obj F) ≫ (L u).map ((derivedCounit k ℓ).app F) := by
  simp [projectionCounit]

private lemma projectionCounit_comp {X : TopCat.{0}}
    [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) X)]
    (j : W ⟶ X) (u : X ⟶ space E) (F : Plus (TopologicalSheaf (ModuleCat k) (space E))) :
    (I j (u ≫ ℓ)).hom.app ((R ℓ).obj F) ≫ (projectionCounit k ℓ (j ≫ u)).app F =
      (L j).map ((projectionCounit k ℓ u).app F) ≫ (I j u).hom.app F := by
  rw [projectionCounit_app, projectionCounit_app,
    ← cancel_epi ((L j).map ((I u ℓ).hom.app ((R ℓ).obj F))),
    reassoc_of% pullbackPlusCompIso_hom_assoc_app k j u ℓ ((R ℓ).obj F)]
  simp only [Iso.hom_inv_id_app_assoc, ← Functor.map_comp_assoc]
  exact ((I j u).hom.naturality ((derivedCounit k ℓ).app F)).symm

variable [∀ r : ℝ, HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (D E r))]
  [∀ r : ℝ, HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (D ℝ r))]

/-- Restrict the real band to the projected pairs and apply the counit on the input leg. -/
def projectionComparison (r : ℝ) : (R ℓ) ⋙ T k ℝ r ⟶ T k E r ⋙ (R ℓ) :=
  Functor.whiskerLeft (R ℓ) (corrRestr k (projectBand ℓ h r) (p ℝ r) (q ℝ r)) ≫
    (Functor.associator _ _ _).inv ≫
    Functor.whiskerRight (projectionCounit k ℓ (p E r)) (R (q E r ≫ ℓ)) ≫
    Functor.whiskerLeft (L (p E r)) (J (q E r) ℓ).hom ≫
    (Functor.associator _ _ _).inv

/-- Component formula with the direct image composition isomorphism on the output leg. -/
lemma projectionComparison_app (r : ℝ) (F : Plus (TopologicalSheaf (ModuleCat k) (space E))) :
    (projectionComparison k ℓ h r).app F =
      (corrRestr k (projectBand ℓ h r) (p ℝ r) (q ℝ r)).app ((R ℓ).obj F) ≫
      (R (q E r ≫ ℓ)).map ((projectionCounit k ℓ (p E r)).app F) ≫
      (J (q E r) ℓ).hom.app ((L (p E r)).obj F) := by
  change (corrRestr k (projectBand ℓ h r) (p ℝ r) (q ℝ r)).app ((R ℓ).obj F) ≫
    𝟙 _ ≫ (R (q E r ≫ ℓ)).map ((projectionCounit k ℓ (p E r)).app F) ≫
    (J (q E r) ℓ).hom.app ((L (p E r)).obj F) ≫ 𝟙 _ = _
  rw [Category.id_comp, Category.comp_id]

/-- Naturality in a bounded-below complex of sheaves on E. -/
lemma projectionComparison_naturality (r : ℝ) {F G : Plus (TopologicalSheaf (ModuleCat k) (space E))}
    (f : F ⟶ G) :
    (T k ℝ r).map ((R ℓ).map f) ≫ (projectionComparison k ℓ h r).app G =
      (projectionComparison k ℓ h r).app F ≫ (R ℓ).map ((T k E r).map f) :=
  (projectionComparison k ℓ h r).naturality f

variable {r : ℝ} (j : W ⟶ D E r) (F : Plus (TopologicalSheaf (ModuleCat k) (space E)))
  {A : Plus (TopologicalSheaf (ModuleCat k) realLine)}

/-- Restrict to j and transpose along the projected output leg. -/
def bandMate (d : A ⟶ (R ℓ).obj ((T k E r).obj F)) :
    (L ((j ≫ q E r) ≫ ℓ)).obj A ⟶ (L (j ≫ p E r)).obj F :=
  (L ((j ≫ q E r) ≫ ℓ)).map (d ≫ (R ℓ).map ((corrRestr k j (p E r) (q E r)).app F) ≫
    (J (j ≫ q E r) ℓ).inv.app ((L (j ≫ p E r)).obj F)) ≫
    (derivedCounit k ((j ≫ q E r) ≫ ℓ)).app ((L (j ≫ p E r)).obj F)

omit [∀ r : ℝ, HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (D ℝ r))] in
/-- The mate factors through the projection counit and the transported source band counit. -/
theorem bandMate_eq (d : A ⟶ (R ℓ).obj ((T k E r).obj F)) :
    bandMate k ℓ j F d =
      (L ((j ≫ q E r) ≫ ℓ)).map d ≫
      (projectionCounit k ℓ (j ≫ q E r)).app ((T k E r).obj F) ≫
      (transportCounit k j (p E r) (q E r)).app F := by
  have n := (projectionCounit k ℓ (j ≫ q E r)).naturality
    ((corrRestr k j (p E r) (q E r)).app F)
  simp only [Functor.comp_map, Functor.comp_obj] at n
  have t := (corrRestr_counit k j (p E r) (q E r) F).trans
    (transportCounit_app k j (p E r) (q E r) F).symm
  rw [bandMate, Functor.map_comp_assoc, Functor.map_comp_assoc,
    derivedCounit_comp_app k (j ≫ q E r) ℓ,
    ← Category.assoc ((I (j ≫ q E r) ℓ).inv.app _),
    ← projectionCounit_app, reassoc_of% n, t]
  rfl

private lemma projectionComparison_app_inv (r : ℝ)
    (F : Plus (TopologicalSheaf (ModuleCat k) (space E))) :
    (projectionComparison k ℓ h r).app F ≫
        (J (q E r) ℓ).inv.app ((L (p E r)).obj F) =
      (corrRestr k (projectBand ℓ h r) (p ℝ r) (q ℝ r)).app ((R ℓ).obj F) ≫
        (R (q E r ≫ ℓ)).map ((projectionCounit k ℓ (p E r)).app F) := by
  apply (Iso.comp_inv_eq ((J (q E r) ℓ).app ((L (p E r)).obj F))).2
  refine (projectionComparison_app k ℓ h r F).trans ?_
  exact (Category.assoc _ _ _).symm

/-- On any space over the band the comparison transposes to the transported real band
counit followed by the projection counit on the restricted input leg. -/
theorem bandMate_comparison :
    bandMate k ℓ j F ((projectionComparison k ℓ h r).app F) =
      (transportCounit k (j ≫ projectBand ℓ h r) (p ℝ r) (q ℝ r)).app ((R ℓ).obj F) ≫
      (projectionCounit k ℓ (j ≫ p E r)).app F := by
  have e := corrRestr_app_comp_map k j (p E r ≫ ℓ) (p E r) (q E r ≫ ℓ) ((R ℓ).obj F) F
    ((projectionCounit k ℓ (p E r)).app F) ((projectionCounit k ℓ (j ≫ p E r)).app F)
    (projectionCounit_comp k ℓ j (p E r) F)
  have c := NatTrans.congr_app
    (corrRestr_comp k j (projectBand ℓ h r) (p ℝ r) (q ℝ r)) ((R ℓ).obj F)
  rw [NatTrans.comp_app] at c
  rw [bandMate, BandConvolution.corrRestr_postcompose_app,
    ← Category.assoc ((projectionComparison k ℓ h r).app F),
    projectionComparison_app_inv]
  erw [Category.assoc (obj := Plus (TopologicalSheaf (ModuleCat k) realLine)),
    ← e,
    ← Category.assoc (obj := Plus (TopologicalSheaf (ModuleCat k) realLine)),
    c]
  exact BandConvolution.corrRestr_map_adjoint k (j ≫ projectBand ℓ h r) (p ℝ r) (q ℝ r)
    ((R ℓ).obj F) ((projectionCounit k ℓ (j ≫ p E r)).app F)

/-- The transpose on the entire source band, with the identity restriction removed. -/
theorem projectionComparison_adjoint (r : ℝ) (F : Plus (TopologicalSheaf (ModuleCat k) (space E))) :
    (L (q E r ≫ ℓ)).map ((projectionComparison k ℓ h r).app F ≫
        (J (q E r) ℓ).inv.app ((L (p E r)).obj F)) ≫
        (derivedCounit k (q E r ≫ ℓ)).app ((L (p E r)).obj F) =
      (transportCounit k (projectBand ℓ h r) (p ℝ r) (q ℝ r)).app ((R ℓ).obj F) ≫
        (projectionCounit k ℓ (p E r)).app F := by
  rw [projectionComparison_app_inv]
  exact BandConvolution.corrRestr_map_adjoint k (projectBand ℓ h r) (p ℝ r) (q ℝ r)
    ((R ℓ).obj F) ((projectionCounit k ℓ (p E r)).app F)

/-- The transpose on the entire band determines the comparison component uniquely. -/
theorem projectionComparison_unique (r : ℝ) (F : Plus (TopologicalSheaf (ModuleCat k) (space E)))
    (d : (T k ℝ r).obj ((R ℓ).obj F) ⟶ (R ℓ).obj ((T k E r).obj F))
    (hd : (L (q E r ≫ ℓ)).map (d ≫ (J (q E r) ℓ).inv.app ((L (p E r)).obj F)) ≫
        (derivedCounit k (q E r ≫ ℓ)).app ((L (p E r)).obj F) =
      (transportCounit k (projectBand ℓ h r) (p ℝ r) (q ℝ r)).app ((R ℓ).obj F) ≫
        (projectionCounit k ℓ (p E r)).app F) :
    d = (projectionComparison k ℓ h r).app F := by
  apply (cancel_mono ((J (q E r) ℓ).inv.app ((L (p E r)).obj F))).mp
  apply ((derivedAdjunction k (q E r ≫ ℓ)).homEquiv _ _).symm.injective
  simp only [Adjunction.homEquiv_counit, derivedAdjunction_counit]
  exact hd.trans (projectionComparison_adjoint k ℓ h r F).symm

/-- Comparison for a real continuous linear functional of operator norm at most one. -/
def projectionComparisonLinear [NormedSpace ℝ E] (f : E →L[ℝ] ℝ) (hf : ‖f‖ ≤ 1) (r : ℝ) :
    let l : space E ⟶ space ℝ := TopCat.ofHom ⟨f, f.continuous⟩
    R l ⋙ T k ℝ r ⟶ T k E r ⋙ R l :=
  projectionComparison k (E := E) (TopCat.ofHom ⟨f, f.continuous⟩)
    (fun x y => (f.dist_le_opNorm x y).trans (mul_le_of_le_one_left dist_nonneg hf)) r

/-- Comparison for the scalar projection along a unit vector in a real inner product space. -/
def projectionComparisonUnit [InnerProductSpace ℝ E] (u : E) (hu : ‖u‖ = 1) (r : ℝ) :
    let l : space E ⟶ space ℝ := TopCat.ofHom ⟨innerSL ℝ u, (innerSL ℝ u).continuous⟩
    R l ⋙ T k ℝ r ⟶ T k E r ⋙ R l :=
  projectionComparisonLinear k (innerSL ℝ u) (by rw [innerSL_apply_norm, hu]) r

section Point

variable (K : Type) [Field K]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} K) (space E))]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} K) realLine)]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} K) pt)]

/-- The iterated direct image of the constant sheaf on a point is the skyscraper at ℓ x. -/
def projectionPointIso (x : E) :
    (pushforwardPlus K ℓ).obj ((pushforwardPlus K (ptOf (X := space E) x)).obj
      (BandConvolution.constantCoefficients K pt)) ≅ BandConvolution.skyscraper K (ℓ x) :=
  (pushforwardPlusCompIso K (ptOf (X := space E) x) ℓ).symm.app _ ≪≫
    BandConvolution.directImageConstantPointIso K (ℓ x)

variable [∀ a : ℝ, HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} K) (D E a))]
  [∀ a : ℝ, HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} K) (D ℝ a))]

example (x : E) :
    let F := (pushforwardPlus K (ptOf (X := space E) x)).obj
      (BandConvolution.constantCoefficients K pt)
    let M := (pullbackPlus K (p E 1)).obj F
    (pullbackPlus K (q E 1 ≫ ℓ)).map ((projectionComparison K ℓ h 1).app F ≫
        (pushforwardPlusCompIso K (q E 1) ℓ).inv.app M) ≫
        (derivedCounit K (q E 1 ≫ ℓ)).app M =
      (transportCounit K (projectBand ℓ h 1) (p ℝ 1) (q ℝ 1)).app
        ((pushforwardPlus K ℓ).obj F) ≫ (projectionCounit K ℓ (p E 1)).app F :=
  projectionComparison_adjoint K ℓ h 1 _

end Point

end TDA.Sheaf.NormedBand
