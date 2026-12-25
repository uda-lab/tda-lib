import TDA.Sheaf.NormedBandWitness

/-! Radius restrictions, augmentation, and the two witness equations on the supremum-norm plane. -/

set_option autoImplicit false

noncomputable section

open CategoryTheory DerivedCategory TDA.Sheaf TDA.Sheaf.NormedBand

namespace TDA.Sheaf.NormedBandWitnessExamples

attribute [local instance] HasDerivedCategory.standard

local notation "V" => Fin 2 → ℝ

variable (k : Type) [Ring k]

example : aug k V (le_refl 0) = (T0Iso k V).hom :=
  aug_zero k V

example : restr k V (by norm_num : (1 : ℝ) ≤ 2) ≫ aug k V zero_le_one =
    aug k V zero_le_two :=
  restr_comp_aug k V (by norm_num) zero_le_one

variable {F G : Plus (TopologicalSheaf (ModuleCat.{0} k) (space V))}
  (w : Witness k V zero_le_one F G)

example : (TComp k V zero_le_one zero_le_one).inv.app F ≫ (T k V 1).map w.hom ≫ w.inv =
    (aug k V (add_nonneg zero_le_one zero_le_one)).app F :=
  w.hom_inv

example : (TComp k V zero_le_one zero_le_one).inv.app G ≫ (T k V 1).map w.inv ≫ w.hom =
    (aug k V (add_nonneg zero_le_one zero_le_one)).app G :=
  w.inv_hom

end TDA.Sheaf.NormedBandWitnessExamples
