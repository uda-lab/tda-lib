import TDA.Sheaf.NormedBandDirectImage

/-! The two ordinary direct-image stability equations and a sharp radius-one graph on the plane. -/

set_option autoImplicit false

noncomputable section

open CategoryTheory DerivedCategory TDA.Sheaf TDA.Sheaf.NormedBand

namespace TDA.Sheaf.NormedBandDirectImageExamples

attribute [local instance] HasDerivedCategory.standard

local notation "V" => Fin 2 → ℝ

variable (k : Type) [Ring k] {X : TopCat.{0}} {a : ℝ} (ha : 0 ≤ a)
  (f g : X ⟶ space V) (h : ∀ x, dist (f x) (g x) ≤ a)
  (F : Plus (TopologicalSheaf (ModuleCat.{0} k) X))

include h in
private theorem reverseBound (x : X) : dist (g x) (f x) ≤ a :=
  (dist_comm (g x) (f x)).le.trans (h x)

example :
    (TComp k V ha ha).inv.app ((pushforwardPlus k f).obj F) ≫
        (T k V a).map (directImageComparison k V f g h F) ≫
          directImageComparison k V g f (reverseBound f g h) F =
      (aug k V (add_nonneg ha ha)).app ((pushforwardPlus k f).obj F) :=
  (directImageWitness k V ha f g h F).hom_inv

example :
    (TComp k V ha ha).inv.app ((pushforwardPlus k g).obj F) ≫
        (T k V a).map (directImageComparison k V g f (reverseBound f g h) F) ≫
          directImageComparison k V f g h F =
      (aug k V (add_nonneg ha ha)).app ((pushforwardPlus k g).obj F) :=
  (directImageWitness k V ha f g h F).inv_hom

/-- In the plane, the augmentations at radii one and two compose to the augmentation at radius
three. -/
example (M : Plus (TopologicalSheaf (ModuleCat.{0} k) (space (Fin 2 → ℝ)))) :
    (TComp k (Fin 2 → ℝ) (NNReal.coe_nonneg 1) (NNReal.coe_nonneg 2)).inv.app M ≫
      (T k (Fin 2 → ℝ) 2).map
        ((aug k (Fin 2 → ℝ) (NNReal.coe_nonneg 1)).app M) ≫
      (aug k (Fin 2 → ℝ) (NNReal.coe_nonneg 2)).app M =
        (aug k (Fin 2 → ℝ)
          (add_nonneg (NNReal.coe_nonneg 1) (NNReal.coe_nonneg 2))).app M :=
  TComp_inv_app_aug k (Fin 2 → ℝ) (NNReal.coe_nonneg 1) (NNReal.coe_nonneg 2) M

/-- The points at the origin and at `(1, 0)` give a radius-one witness over any ring. -/
example (M : Plus (TopologicalSheaf (ModuleCat.{0} k) pt)) :
    Witness k V zero_le_one ((pushforwardPlus k (ptOf (X := space V) 0)).obj M)
      ((pushforwardPlus k (ptOf (X := space V) ![1, 0])).obj M) :=
  directImageWitness k V zero_le_one (ptOf 0) (ptOf ![1, 0]) (fun _ => by
    change dist (0 : V) ![1, 0] ≤ 1
    rw [dist_pi_le_iff zero_le_one]
    intro i
    fin_cases i <;> norm_num [Real.dist_eq]) M

end TDA.Sheaf.NormedBandDirectImageExamples
