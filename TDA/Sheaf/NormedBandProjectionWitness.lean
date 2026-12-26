import TDA.Sheaf.NormedBandProjectionComposition

/-!
# Projection of closed-band witnesses

Derived direct image along a 1-Lipschitz map to the real line transports a band witness
between bounded-below complexes of sheaves at its original radius.
-/

noncomputable section

open CategoryTheory DerivedCategory

namespace TDA.Sheaf.NormedBand

variable (k : Type) [Ring k] {E : Type} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (ℓ : space E ⟶ space ℝ) (h : ∀ x y : E, dist (ℓ x) (ℓ y) ≤ dist x y)
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (space E))]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) realLine)]
  [∀ a : ℝ, HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (D E a))]
  [∀ a : ℝ, HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (D ℝ a))]
  [∀ a b : ℝ, HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (Z E a b))]
  [∀ a b : ℝ, HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (Z ℝ a b))]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) pt)]
  [∀ a b : ℝ, HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (TopCat.of (Set.Icc a b)))]
  {r : ℝ} {hr : 0 ≤ r} {F G : Plus (TopologicalSheaf (ModuleCat.{0} k) (space E))}

local notation "P" => pushforwardPlus k ℓ
local notation "c" => projectionComparison k ℓ h

private theorem projectRoundTrip (w : Witness k E hr F G) :
    (TComp k ℝ hr hr).inv.app ((P).obj F) ≫
      (T k ℝ r).map ((c r).app F ≫ (P).map w.hom) ≫
      (c r).app G ≫ (P).map w.inv =
    (aug k ℝ (add_nonneg hr hr)).app ((P).obj F) := by
  let U := T k ℝ r
  let V := T k E r
  let split := (TComp k ℝ hr hr).inv.app ((P).obj F)
  have naturality : U.map ((P).map w.hom) ≫ (c r).app G =
      (c r).app (V.obj F) ≫ (P).map (V.map w.hom) :=
    projectionComparison_naturality k ℓ h r w.hom
  have composition : split ≫ U.map ((c r).app F) ≫ (c r).app (V.obj F) =
      (c (r + r)).app F ≫ (P).map ((TComp k E hr hr).inv.app F) :=
    comparison_comp_inv_app k ℓ h hr hr F
  change split ≫ U.map ((c r).app F ≫ (P).map w.hom) ≫
    (c r).app G ≫ (P).map w.inv = _
  rw [U.map_comp_assoc, (CommSq.mk naturality).w_assoc ((P).map w.inv),
    ← (P).map_comp (V.map w.hom) w.inv,
    ← Category.assoc (U.map ((c r).app F)) ((c r).app (V.obj F)),
    (CommSq.mk composition).w_assoc ((P).map (V.map w.hom ≫ w.inv)),
    ← (P).map_comp ((TComp k E hr hr).inv.app F) (V.map w.hom ≫ w.inv), w.hom_inv]
  exact comparison_aug k ℓ h (add_nonneg hr hr) F

/-- A 1-Lipschitz map to the real line transports a closed-band witness through
derived direct image at the same nonnegative radius. -/
def projectWitness (w : Witness k E hr F G) :
    Witness k ℝ hr ((P).obj F) ((P).obj G) where
  hom := (c r).app F ≫ (P).map w.hom
  inv := (c r).app G ≫ (P).map w.inv
  hom_inv := projectRoundTrip k ℓ h w
  inv_hom := projectRoundTrip k ℓ h w.symm

/-- Each projected arrow is the band comparison followed by the derived direct
image of the corresponding source arrow. -/
theorem projectWitness_maps (w : Witness k E hr F G) :
    (projectWitness k ℓ h w).hom = (c r).app F ≫ (P).map w.hom ∧
    (projectWitness k ℓ h w).inv = (c r).app G ≫ (P).map w.inv :=
  ⟨rfl, rfl⟩

end TDA.Sheaf.NormedBand
