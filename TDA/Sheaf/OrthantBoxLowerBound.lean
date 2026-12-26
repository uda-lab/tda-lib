import TDA.Sheaf.OrthantBoxRadius
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful

/-! # Lower bound for arbitrary witnesses between two plane births

A radius map between the convolved births is nonzero on the open generator. Its composite
with the diagonal isomorphism is nonzero, forcing both components of every witness to be
nonzero. The ordinary Hom criterion on the shifted births gives the two coordinate bounds.
-/

noncomputable section

open CategoryTheory Limits TopCat
open scoped NNReal
open TDA.Sheaf.NormedBand

namespace TDA.Sheaf.OrthantBirthFixture

section

private theorem comp_iso_nonzero {C : Type*} [Category* C] [HasZeroMorphisms C]
    {A B E : C} (f : A ⟶ B) (t : B ≅ E) (h : f ≠ 0) : f ≫ t.hom ≠ 0 := by
  intro z
  exact h ((cancel_mono t.hom).mp (z.trans zero_comp.symm))

variable (k : Type) [Ring k] (E : Type) [NormedAddCommGroup E]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (space E))]
  [∀ t : ℝ, HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (D E t))]

private theorem nonzero_aug_of_restr {r : ℝ} (hr : 0 ≤ r)
    (M : DerivedCategory.Plus (TopologicalSheaf (ModuleCat.{0} k) (space E)))
    (h : (restr k E hr).app M ≠ 0) : (aug k E hr).app M ≠ 0 :=
  comp_iso_nonzero ((restr k E hr).app M) ((T0Iso k E).app M) h

end

attribute [local instance] HasDerivedCategory.standard

variable (k : Type) [Field k]

set_option quotPrecheck false in
local notation "Mod" => ModuleCat.{0} k
local notation "single[" X "]" => DerivedCategory.Plus.singleFunctor (TopologicalSheaf Mod X) 0

private theorem nonzero_convolved_bound (r : ℝ≥0) {a b : Plane}
    (f : (T k Plane r).obj (derivedOpenBirth k a) ⟶ derivedOpenBirth k b) (hf : f ≠ 0) :
    b ≤ fun i => a i + r := by
  let e := boxBirthIso k r a
  let m := e.inv ≫ f
  let S := DerivedCategory.singleFunctor (TopologicalSheaf (ModuleCat.{0} k) (space Plane)) 0
  let g := S.preimage (DerivedCategory.Plus.ι.map m)
  apply (exists_nonzero_hom_iff k _ b).1
  refine ⟨g, fun h => hf ?_⟩
  have h₁ : DerivedCategory.Plus.ι.map m = 0 :=
    (S.map_preimage _).symm.trans ((congrArg S.map h).trans (S.map_zero _ _))
  have h₂ : m = 0 := DerivedCategory.Plus.ι.map_injective (h₁.trans
    (DerivedCategory.Plus.ι.map_zero _ _).symm)
  exact (cancel_epi e.inv).1 (h₂.trans comp_zero.symm)

private theorem last_ne_zero {C : Type*} [Category* C] [HasZeroMorphisms C]
    {A B E Y : C} (p : A ⟶ B) (q : B ⟶ E) (g : E ⟶ Y) (v : A ⟶ Y)
    (e : p ≫ q ≫ g = v) (h : v ≠ 0) : g ≠ 0 := by
  intro hg
  exact h (e.symm.trans (by rw [hg, comp_zero, comp_zero]))

private theorem nonzero_components (r : ℝ≥0) (a b : Plane)
    (w : Witness k Plane r.coe_nonneg (derivedOpenBirth k a) (derivedOpenBirth k b))
    (ha : (aug k Plane (add_nonneg r.coe_nonneg r.coe_nonneg)).app (derivedOpenBirth k a) ≠ 0)
    (hb : (aug k Plane (add_nonneg r.coe_nonneg r.coe_nonneg)).app (derivedOpenBirth k b) ≠ 0) :
    ‖a - b‖ ≤ (r : ℝ) := by
  have f : w.hom ≠ 0 := last_ne_zero _ _ w.hom _ w.inv_hom hb
  have g : w.inv ≠ 0 := last_ne_zero _ _ w.inv _ w.hom_inv ha
  have h₁ := nonzero_convolved_bound k r _ f
  have h₂ := nonzero_convolved_bound k r _ g
  apply (pi_norm_le_iff_of_nonneg r.coe_nonneg).2
  intro i
  rw [Pi.sub_apply, Real.norm_eq_abs, abs_le]
  constructor <;> linarith [h₁ i, h₂ i]

private theorem single_inclusion_ne_zero {a b : Plane} (h : b ≤ a) :
    (single[space Plane]).map (inclusionMap k h) ≠ 0 := by
  let S := DerivedCategory.singleFunctor (TopologicalSheaf (ModuleCat.{0} k) (space Plane)) 0
  intro z
  have n : S.map (inclusionMap k h) = 0 :=
    (congrArg DerivedCategory.Plus.ι.map z).trans (DerivedCategory.Plus.ι.map_zero _ _)
  exact inclusionMap_ne_zero k h (S.map_injective (n.trans (S.map_zero _ _).symm))

private theorem restr_nonzero {C : Type*} [Category* C] [HasZeroMorphisms C]
    {A B X Y : C} (u : X ⟶ A) (v : Y ≅ B) (f : A ⟶ B) (i : X ⟶ Y)
    (e : u ≫ f = i ≫ v.hom) (h : i ≠ 0) : f ≠ 0 := by
  intro z
  apply h
  apply (cancel_mono v.hom).mp
  rw [← e, z, comp_zero, zero_comp]

private theorem birth_radius_nonzero (a : Plane) {r s : ℝ≥0} (h : r ≤ s) :
    (restr k Plane (show (r : ℝ) ≤ s from h)).app (derivedOpenBirth k a) ≠ 0 := by
  let j : (fun i => a i + r) ≤ fun i => a i + s :=
    fun i => add_le_add_right (show (r : ℝ) ≤ s from h) (a i)
  let i := (single[space Plane]).map (inclusionMap k j)
  let m := (restr k Plane (show (r : ℝ) ≤ s from h)).app (derivedOpenBirth k a)
  exact restr_nonzero (boxBirthIso k s a).inv (boxBirthIso k r a).symm m i
    (boxBirthIso_inv_restr k a h) (single_inclusion_ne_zero k j)

private theorem aug_ne_zero (r : ℝ≥0) (a : Plane) :
    (aug k Plane r.coe_nonneg).app (derivedOpenBirth k a) ≠ 0 :=
  nonzero_aug_of_restr k Plane r.coe_nonneg (derivedOpenBirth k a)
    (birth_radius_nonzero k a (r := 0) (s := r) r.2)

/-- Any Euclidean band witness between two open plane births bounds their sup-norm distance. -/
theorem norm_sub_le_of_boxWitness (r : ℝ≥0) {a b : Plane}
    (w : Witness k Plane r.coe_nonneg (derivedOpenBirth k a) (derivedOpenBirth k b)) :
    ‖a - b‖ ≤ (r : ℝ) :=
  nonzero_components k r a b w (aug_ne_zero k (r + r) a) (aug_ne_zero k (r + r) b)

/-- A nonzero arrow from a convolved birth to another birth exists precisely when the shifted
source orthant is contained in the target orthant. -/
theorem exists_nonzero_boxHom_iff (r : ℝ≥0) (a b : Plane) :
    (∃ f : (T k Plane r).obj (derivedOpenBirth k a) ⟶ derivedOpenBirth k b, f ≠ 0) ↔
      b ≤ fun i => a i + r := by
  constructor
  · rintro ⟨f, hf⟩
    exact nonzero_convolved_bound k r f hf
  · intro h
    refine ⟨boxGenerator k r h, ?_⟩
    intro z
    have n := boxBirthIso_inv_generator k r h
    exact single_inclusion_ne_zero k h
      (n.symm.trans ((congrArg ((boxBirthIso k r a).inv ≫ ·) z).trans comp_zero))

/-- A band witness for the diagonal births at zero and one has radius at least one. -/
theorem one_le_of_zero_one_boxWitness (r : ℝ≥0)
    (w : Witness k Plane r.coe_nonneg (derivedOpenBirth k 0) (derivedOpenBirth k 1)) :
    1 ≤ (r : ℝ) := by
  simpa using norm_sub_le_of_boxWitness k r w

end TDA.Sheaf.OrthantBirthFixture
