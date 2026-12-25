import TDA.Sheaf.NormedBandProjectionTransposes

/-!
# Composition of closed-band projection comparisons

For a 1-Lipschitz map from a finite-dimensional real normed space to the real line,
the comparison at the sum of two nonnegative radii agrees with the successive
comparisons under the two band composition isomorphisms.
-/

noncomputable section

open CategoryTheory DerivedCategory

namespace TDA.Sheaf.NormedBand

variable (k : Type) [Ring k] {E : Type} [NormedAddCommGroup E]
  (ℓ : space E ⟶ space ℝ) (h : ∀ x y : E, dist (ℓ x) (ℓ y) ≤ dist x y)
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (space E))]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) realLine)]
  [∀ r : ℝ, HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (D E r))]
  [∀ r : ℝ, HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (D ℝ r))]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [∀ a b : ℝ, HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (Z E a b))]
  [∀ a b : ℝ, HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (Z ℝ a b))]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) pt)]
  [∀ l r : ℝ, HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (TopCat.of (Set.Icc l r)))]
  {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)

local notation "P" => pushforwardPlus k ℓ
local notation "V" => T k E
local notation "U" => T k ℝ
local notation "c" => projectionComparison k ℓ h

/-- Projection respects composition of the two band functors, with radius `b` outermost. -/
theorem comparison_comp :
    successive k ℓ h ha hb = total k ℓ h ha hb := by
  refine NatTrans.ext (funext fun F => ?_)
  have := isIso_TCompRestr k E ha hb
  have : Mono ((P).map ((corrRestr k (pr₁₃ E a b) (p E (a + b)) (q E (a + b))).app F)) :=
    inferInstanceAs (Mono ((P).map ((TCompRestr k E a b).app F)))
  exact bandMate_injective k ℓ (pr₁₃ E a b) F (comparison_transposes k ℓ h ha hb F)

/-- The composition square at a bounded-below complex of sheaves on `E`. -/
theorem comparison_comp_app (F : Plus (TopologicalSheaf (ModuleCat k) (space E))) :
    (U b).map ((c a).app F) ≫ (c b).app ((V a).obj F) ≫ (P).map ((TComp k E ha hb).hom.app F) =
      (TComp k ℝ ha hb).hom.app ((P).obj F) ≫ (c (a + b)).app F := by
  simpa only [successive, total, NatTrans.comp_app, Functor.whiskerRight_app,
    Functor.whiskerLeft_app, Functor.associator_inv_app, Functor.associator_hom_app,
    Category.id_comp] using NatTrans.congr_app (comparison_comp k ℓ h ha hb) F

/-- Splitting the total band before or after projection gives the same component. -/
theorem comparison_comp_inv_app (F : Plus (TopologicalSheaf (ModuleCat k) (space E))) :
    (TComp k ℝ ha hb).inv.app ((P).obj F) ≫ (U b).map ((c a).app F) ≫
      (c b).app ((V a).obj F) =
    (c (a + b)).app F ≫ (P).map ((TComp k E ha hb).inv.app F) := by
  let m := (P).mapIso ((TComp k E ha hb).app F)
  let n := (TComp k ℝ ha hb).app ((P).obj F)
  apply n.inv_comp_eq.mpr
  rw [← Category.assoc]
  apply m.eq_comp_inv.mpr
  rw [Category.assoc]
  exact comparison_comp_app k ℓ h ha hb F

example (F : Plus (TopologicalSheaf (ModuleCat k) (space E))) :
    (U 2).map ((c 1).app F) ≫ (c 2).app ((V 1).obj F) ≫
      (P).map ((TComp k E (a := 1) (b := 2) (by norm_num) (by norm_num)).hom.app F) =
    (TComp k ℝ (a := 1) (b := 2) (by norm_num) (by norm_num)).hom.app ((P).obj F) ≫
      (c (1 + 2)).app F :=
  comparison_comp_app k ℓ h (a := 1) (b := 2) (by norm_num) (by norm_num) F

example (F : Plus (TopologicalSheaf (ModuleCat k) (space E))) :
    (U 1).map ((c 2).app F) ≫ (c 1).app ((V 2).obj F) ≫
      (P).map ((TComp k E (a := 2) (b := 1) (by norm_num) (by norm_num)).hom.app F) =
    (TComp k ℝ (a := 2) (b := 1) (by norm_num) (by norm_num)).hom.app ((P).obj F) ≫
      (c (2 + 1)).app F :=
  comparison_comp_app k ℓ h (a := 2) (b := 1) (by norm_num) (by norm_num) F

end TDA.Sheaf.NormedBand
