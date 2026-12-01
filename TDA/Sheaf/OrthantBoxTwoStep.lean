import TDA.Sheaf.OrthantBoxRadius

/-! # Two successive lower corners on a plane birth

Restricting along the two corner sections gives the shifted birth isomorphism after the
band compositor. The generator maps from a convolved birth to two different target births
agree after inclusion into the plane scalar sheaf.
-/

noncomputable section

open CategoryTheory Limits TopCat Opposite
open scoped NNReal
open TDA.Sheaf.NormedBand

namespace TDA.Sheaf.OrthantBirthFixture

attribute [local instance] HasDerivedCategory.standard

variable (k : Type) [Field k]

set_option quotPrecheck false in
local notation "Mod" => ModuleCat.{0} k
local notation "single[" X "]" => DerivedCategory.Plus.singleFunctor (TopCat.Sheaf Mod X) 0

/-- Inclusions between birth opens commute with inclusion into the scalar sheaf. -/
theorem inclusionMap_intoScalar {a b : Plane} (h : b ≤ a) :
    inclusionMap k h ≫ intoScalar k b = intoScalar k a := by
  apply openBirth_hom_ext
  change (intoScalar k b).hom.app _ ((inclusionMap k h).hom.app _ _) = _
  rw [inclusionMap_generator, intoScalar_generator]
  have n := ConcreteCategory.congr_hom
    ((intoScalar k b).hom.naturality (homOfLE (strictOpen_antitone h)).op) (openGenerator k b)
  change (intoScalar k b).hom.app _ ((openBirth k b).presheaf.map _ _) =
    (locallyConstantScalarSheaf k (space Plane)).presheaf.map _ ((intoScalar k b).hom.app _ _) at n
  rw [n, intoScalar_generator]
  rfl

private theorem compare_into {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D)
    {V A B S : C} {X : D} (e : X ≅ F.obj V) (f : X ⟶ F.obj B) (g : X ⟶ F.obj A)
    (l : V ⟶ B) (m : V ⟶ A) (i : A ⟶ S) (j : B ⟶ S)
    (h : e.inv ≫ f = F.map l) (n : e.inv ≫ g = F.map m) (z : l ≫ j = m ≫ i) :
    f ≫ F.map j = g ≫ F.map i := by
  apply (cancel_epi e.inv).mp
  rw [← Category.assoc, h, ← Category.assoc, n, ← F.map_comp, ← F.map_comp, z]

private theorem factor_over_inclusion (r : ℝ≥0) {a b : Plane} (h : b ≤ fun i => a i + r)
    (g : (T k Plane r).obj (derivedOpenBirth k a) ⟶ derivedOpenBirth k a)
    (hg : (boxBirthIso k r a).inv ≫ g = (single[space Plane]).map (inclusionMap k
      (a := fun i => a i + r) (b := a) (fun _ => le_add_of_nonneg_right r.coe_nonneg))) :
    boxGenerator k r h ≫ (single[space Plane]).map (intoScalar k b) =
      g ≫ (single[space Plane]).map (intoScalar k a) := by
  let j : a ≤ fun i => a i + r := fun _ => le_add_of_nonneg_right r.coe_nonneg
  let F := single[space Plane]
  let V := openBirth k (fun i => a i + r)
  let A := openBirth k a
  let B := openBirth k b
  let S := locallyConstantScalarSheaf k (space Plane)
  let X := (T k Plane r).obj (derivedOpenBirth k a)
  exact compare_into F (V := V) (A := A) (B := B) (S := S) (X := X) (boxBirthIso k r a)
    (boxGenerator k r h) g (inclusionMap k h) (inclusionMap k j) (intoScalar k a)
    (intoScalar k b) (boxBirthIso_inv_generator k r h) hg
    ((inclusionMap_intoScalar k h).trans (inclusionMap_intoScalar k j).symm)

private abbrev graphBirth (r : ℝ≥0) (j : space Plane ⟶ D Plane r) (a : Plane) :=
  (pullbackPlus k (j ≫ p Plane r) ⋙ pushforwardPlus k (j ≫ q Plane r)).obj (derivedOpenBirth k a)

private theorem graph_iso_at_corner (r : ℝ≥0) (a : Plane) (j : space Plane ⟶ D Plane r)
    (hj : j = corner r) :
    IsIso ((corrRestr k j (p Plane r) (q Plane r)).app (derivedOpenBirth k a)) := by
  subst j
  exact isIso_cornerEvaluation k r a

private def graphBirthIso (r : ℝ≥0) (a : Plane) (j : space Plane ⟶ D Plane r)
    (hj : j = corner r) : graphBirth k r j a ≅ derivedOpenBirth k (fun i => a i + r) := by
  subst j
  have := isIso_cornerEvaluation k r a
  exact (asIso (cornerEvaluation k r a)).symm ≪≫ boxBirthIso k r a

private theorem iso_by_factor {C : Type*} [Category* C] {A B E : C} (x : A ≅ B)
    (v : B ⟶ E) (hv : IsIso v) (e : A ⟶ E) (he : e = x.hom ≫ v) : IsIso e := by
  subst e
  infer_instance

/-- Iterated corner evaluation identifies a two-band transform of an open birth with
the strict birth shifted by the sum of the radii. -/
def iteratedCornerBirthIso (r s : ℝ≥0) (a : Plane) :
    ((T k Plane r ⋙ T k Plane s).obj (derivedOpenBirth k a)) ≅
      derivedOpenBirth k (fun i => a i + (r + s : ℝ≥0)) := by
  let j := cornerChain r s ≫ pr₁₃ Plane r s
  let e := iteratedCornerEvaluation k r s a
  let x := (TComp k Plane r.coe_nonneg s.coe_nonneg).app (derivedOpenBirth k a)
  let v := (corrRestr k j (p Plane (r + s : ℝ≥0)) (q Plane (r + s : ℝ≥0))).app
    (derivedOpenBirth k a)
  have hv : IsIso v := graph_iso_at_corner k (r + s) a j (cornerChain_forgetMiddle r s)
  have eq : e = x.hom ≫ v := iteratedCornerEvaluation_eq k r s a
  have : IsIso e := iso_by_factor x v hv e eq
  exact asIso e ≪≫ graphBirthIso k (r + s) a j (cornerChain_forgetMiddle r s)

private theorem corner_restr_normalized (r : ℝ≥0) (a : Plane)
    (j : space Plane ⟶ D Plane r) (hj : j = corner r) :
    (corrRestr k j (p Plane r) (q Plane r)).app (derivedOpenBirth k a) ≫
      (graphBirthIso k r a j hj).hom = (boxBirthIso k r a).hom := by
  subst j
  have hv := isIso_cornerEvaluation k r a
  let e := asIso (cornerEvaluation k r a)
  change e.hom ≫ e.inv ≫ (boxBirthIso k r a).hom = _
  exact e.hom_inv_id_assoc _

private theorem paste_iterated {C : Type*} [Category* C] {A B D E : C}
    (c : A ⟶ D) (s : A ⟶ B) (v : B ⟶ D) (m : D ⟶ E) (n : B ⟶ E)
    (h : c = s ≫ v) (z : v ≫ m = n) : c ≫ m = s ≫ n := by
  rw [h, Category.assoc, z]

/-- The two corner sections give the single shifted birth isomorphism after the canonical
band compositor. -/
theorem iteratedCornerBirthIso_hom (r s : ℝ≥0) (a : Plane) :
    (iteratedCornerBirthIso k r s a).hom =
      (TComp k Plane r.coe_nonneg s.coe_nonneg).hom.app (derivedOpenBirth k a) ≫
        (boxBirthIso k (r + s) a).hom := by
  let j := cornerChain r s ≫ pr₁₃ Plane r s
  let c := iteratedCornerEvaluation k r s a
  let t := (TComp k Plane r.coe_nonneg s.coe_nonneg).hom.app (derivedOpenBirth k a)
  let v := (corrRestr k j (p Plane (r + s : ℝ≥0)) (q Plane (r + s : ℝ≥0))).app
    (derivedOpenBirth k a)
  let m := (graphBirthIso k (r + s) a j (cornerChain_forgetMiddle r s)).hom
  exact paste_iterated c t v m (boxBirthIso k (r + s) a).hom (iteratedCornerEvaluation_eq k r s a)
    (corner_restr_normalized k (r + s) a j (cornerChain_forgetMiddle r s))

/-- A generator into another birth agrees with the generator into the original birth
after both targets are included in the plane scalar sheaf. -/
theorem boxGenerator_intoScalar (r : ℝ≥0) {a b : Plane} (h : b ≤ fun i => a i + r) :
    boxGenerator k r h ≫ (single[space Plane]).map (intoScalar k b) =
      boxGenerator k r (a := a) (b := a) (fun _ => le_add_of_nonneg_right r.coe_nonneg) ≫
        (single[space Plane]).map (intoScalar k a) := by
  let j : a ≤ fun i => a i + r := fun _ => le_add_of_nonneg_right r.coe_nonneg
  exact factor_over_inclusion k r h (boxGenerator k r j) (boxBirthIso_inv_generator k r j)

end TDA.Sheaf.OrthantBirthFixture
