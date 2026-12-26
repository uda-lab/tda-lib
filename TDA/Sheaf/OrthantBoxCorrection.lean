import TDA.Sheaf.OrthantBoxTwoStep
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful

/-! # Transport of the correction on plane births

The zero-band and corner identifications define an automorphism of each derived birth.
Naturality of the augmentation determines how the band carries this automorphism. The
comparison can be tested after inclusion of the shifted birth because both objects lie
in degree zero.
-/

noncomputable section

open CategoryTheory TopCat
open scoped NNReal
open TDA.Sheaf.NormedBand

namespace TDA.Sheaf.OrthantBirthFixture

attribute [local instance] HasDerivedCategory.standard

variable (k : Type) [Field k]

set_option quotPrecheck false in
local notation "Mod" => ModuleCat.{0} k
local notation "S" => DerivedCategory.Plus.singleFunctor (TopologicalSheaf Mod (space Plane)) 0

private abbrev shifted (r : ℝ≥0) (x : Plane) : Plane := fun i => x i + r

private theorem shifted_zero (x : Plane) : shifted 0 x = x :=
  funext fun i => add_zero (x i)

private theorem map_inclusion_comp {x y z : Plane} (h : y ≤ x) (j : z ≤ y) :
    (S).map (inclusionMap k h) ≫ (S).map (inclusionMap k j) =
      (S).map (inclusionMap k (j.trans h)) := by
  rw [← Functor.map_comp, inclusionMap_comp]

private theorem map_inclusion_eq {x y : Plane} (e : x = y) :
    (S).map (inclusionMap k e.ge) = eqToHom (congrArg (derivedOpenBirth k) e) := by
  subst y
  have h : inclusionMap k (le_refl x) = 𝟙 _ :=
    (cancel_mono (intoScalar k x)).mp
      ((inclusionMap_intoScalar k _).trans (Category.id_comp _).symm)
  rw [h]
  exact (S).map_id _

private theorem isIso_equal_inclusion {x y : Plane} (e : x = y) :
    IsIso ((S).map (inclusionMap k e.ge)) := by
  rw [map_inclusion_eq k e]
  infer_instance

/-- The degree-zero map between comparable plane births induced by inclusion of open orthants. -/
def derivedBirthInclusion {x y : Plane} (h : y ≤ x) :
    derivedOpenBirth k x ⟶ derivedOpenBirth k y :=
  (S).map (inclusionMap k h)

private def zeroEndpoint (x : Plane) : derivedOpenBirth k x ⟶ derivedOpenBirth k (shifted 0 x) :=
  derivedBirthInclusion k (shifted_zero x).le

private def zeroCornerInv (x : Plane) :
    derivedOpenBirth k (shifted 0 x) ⟶ (T k Plane 0).obj (derivedOpenBirth k x) :=
  (boxBirthIso k 0 x).inv

-- Name the isomorphism so component equalities can be obtained by congruence.
private def planeUnit : T k Plane 0 ≅ 𝟭 _ := T0Iso k Plane

private theorem planeUnit_eq : planeUnit k = T0Iso k Plane := rfl

private def zeroBandHom (x : Plane) :
    (T k Plane 0).obj (derivedOpenBirth k x) ⟶ derivedOpenBirth k x :=
  (planeUnit k).hom.app (derivedOpenBirth k x)

private theorem zeroBandHom_eq (x : Plane) :
    zeroBandHom k x = (T0Iso k Plane).hom.app (derivedOpenBirth k x) :=
  congrArg (fun e : T k Plane 0 ≅ 𝟭 _ => e.hom.app (derivedOpenBirth k x)) (planeUnit_eq k)

private theorem aug_birth_split (r : ℝ≥0) (x : Plane) :
    (aug k Plane r.coe_nonneg).app (derivedOpenBirth k x) =
      (restr k Plane r.coe_nonneg).app (derivedOpenBirth k x) ≫ zeroBandHom k x :=
  congrArg ((restr k Plane r.coe_nonneg).app (derivedOpenBirth k x) ≫ ·)
    (zeroBandHom_eq k x).symm

/-- The inverse birth correction transports to the zero-shifted endpoint, returns along the
lower-corner isomorphism, and applies the diagonal isomorphism. -/
def thetaInv (x : Plane) : derivedOpenBirth k x ⟶ derivedOpenBirth k x :=
  zeroEndpoint k x ≫ zeroCornerInv k x ≫ zeroBandHom k x

private theorem close_diagonal {C : Type*} [Category* C] {A B V : C}
    (p : A ⟶ B) (q : B ⟶ V) (u u' : V ⟶ A) (hu : u = u') (i : B ⟶ A)
    (c : A ⟶ A) (hc : c = p ≫ q ≫ u) (hd : q ≫ u' = i) (hi : p ≫ i = 𝟙 A) :
    c = 𝟙 A := by
  rw [hc, hu, hd, hi]

/-- The correction at a plane birth is the identity. -/
theorem thetaInv_eq_id (x : Plane) : thetaInv k x = 𝟙 (derivedOpenBirth k x) := by
  have h : x ≤ shifted 0 x := (shifted_zero x).ge
  exact close_diagonal (A := derivedOpenBirth k x) (B := derivedOpenBirth k (shifted 0 x))
    (V := (T k Plane 0).obj (derivedOpenBirth k x))
    (zeroEndpoint k x) (zeroCornerInv k x) (zeroBandHom k x)
    ((T0Iso k Plane).hom.app (derivedOpenBirth k x)) (zeroBandHom_eq k x)
    (derivedBirthInclusion k h) (thetaInv k x) rfl (boxBirthIso_inv_zero k x)
    ((map_inclusion_comp k (shifted_zero x).le h).trans (map_inclusion_eq k (rfl : x = x)))

private theorem zeroEndpoint_isIso (x : Plane) : IsIso (zeroEndpoint k x) :=
  isIso_equal_inclusion k (shifted_zero x).symm

private theorem zeroCornerInv_isIso (x : Plane) : IsIso (zeroCornerInv k x) :=
  (boxBirthIso k 0 x).isIso_inv

private theorem unit_app_isIso {C : Type*} [Category* C] (F : C ⥤ C) (u : F ≅ 𝟭 C) (X : C)
    (v : F.obj X ⟶ X) (hv : v = u.hom.app X) : IsIso v := by
  subst v
  exact NatIso.hom_app_isIso u X

private theorem unit_naturality {C : Type*} [Category* C] (F : C ⥤ C) (u : F ⟶ 𝟭 C) (X Y : C)
    (m : X ⟶ Y) (v : F.obj X ⟶ X) (w : F.obj Y ⟶ Y) (hv : v = u.app X) (hw : w = u.app Y) :
    F.map m ≫ w = v ≫ m := by
  subst v w
  exact u.naturality m

private theorem zeroBandHom_isIso (x : Plane) : IsIso (zeroBandHom k x) := by
  exact unit_app_isIso (T k Plane 0) (planeUnit k) (derivedOpenBirth k x)
    (zeroBandHom k x) rfl

private theorem compThreeIsIso {C : Type*} [Category* C] {X A B : C}
    (p : X ⟶ A) (q : A ⟶ B) (u : B ⟶ X) (hp : IsIso p) (hq : IsIso q) (hu : IsIso u) :
    IsIso (p ≫ q ≫ u) := by infer_instance

/-- The three factors of the inverse birth correction are isomorphisms. -/
instance isIso_thetaInv (x : Plane) : IsIso (thetaInv k x) :=
  compThreeIsIso (X := derivedOpenBirth k x) (A := derivedOpenBirth k (shifted 0 x))
    (B := (T k Plane 0).obj (derivedOpenBirth k x)) (zeroEndpoint k x) (zeroCornerInv k x)
    (zeroBandHom k x) (zeroEndpoint_isIso k x) (zeroCornerInv_isIso k x) (zeroBandHom_isIso k x)

private theorem paste_correction_inclusion {C : Type*} [Category* C] {X Y A B U V : C}
    (u : A ⟶ X) (v : B ⟶ Y) (a : A ≅ U) (b : B ≅ V) (i : X ⟶ Y) (t : A ⟶ B)
    (j : U ⟶ V) (p : X ⟶ U) (q : Y ⟶ V) (n : t ≫ v = u ≫ i)
    (z : t ≫ b.hom = a.hom ≫ j) (e : p ≫ j = i ≫ q)
    (f : X ⟶ X) (g : Y ⟶ Y) (hf : f = p ≫ a.inv ≫ u) (hg : g = q ≫ b.inv ≫ v) :
    f ≫ i = i ≫ g := by
  subst f g
  have l : a.inv ≫ t = j ≫ b.inv := by
    apply (cancel_mono b.hom).mp
    simp only [Category.assoc, z, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
  simp only [Category.assoc, ← n, reassoc_of% l, reassoc_of% e]

private theorem correction_inclusion {x y : Plane} (h : y ≤ x) :
    thetaInv k x ≫ derivedBirthInclusion k h = derivedBirthInclusion k h ≫ thetaInv k y := by
  let j : shifted 0 y ≤ shifted 0 x := fun i => add_le_add (h i) le_rfl
  exact paste_correction_inclusion
    (X := derivedOpenBirth k x) (Y := derivedOpenBirth k y)
    (A := (T k Plane 0).obj (derivedOpenBirth k x)) (B := (T k Plane 0).obj (derivedOpenBirth k y))
    (U := derivedOpenBirth k (shifted 0 x)) (V := derivedOpenBirth k (shifted 0 y))
    (zeroBandHom k x) (zeroBandHom k y) (boxBirthIso k 0 x) (boxBirthIso k 0 y)
    (derivedBirthInclusion k h) ((T k Plane 0).map (derivedBirthInclusion k h))
    (derivedBirthInclusion k j) (zeroEndpoint k x) (zeroEndpoint k y)
    (unit_naturality (T k Plane 0) (planeUnit k).hom (derivedOpenBirth k x)
      (derivedOpenBirth k y) (derivedBirthInclusion k h) (zeroBandHom k x) (zeroBandHom k y)
      rfl rfl)
    (boxBirthIso_hom_inclusion k 0 h)
    ((map_inclusion_comp k (shifted_zero x).le j).trans
      (map_inclusion_comp k h (shifted_zero y).le).symm)
    (thetaInv k x) (thetaInv k y) rfl rfl

private theorem paste_augmentation {C : Type*} [Category* C] {X Y A B U : C}
    (a : X ≅ A) (b : Y ≅ B) (m : X ⟶ Y) (t : Y ⟶ U) (i : A ⟶ U) (p : U ⟶ B)
    (j : A ⟶ B) (h : a.inv ≫ m = j ≫ b.inv) (n : i ≫ p = j)
    (v : X ⟶ U) (c : U ⟶ U) (hv : v = m ≫ t) (hc : c = p ≫ b.inv ≫ t) :
    v = a.hom ≫ i ≫ c := by
  subst v c
  apply (cancel_epi a.inv).mp
  rw [Iso.inv_hom_id_assoc, ← Category.assoc, h, Category.assoc, reassoc_of% n]

/-- On a plane birth the augmentation factors through the inclusion of the shifted open
followed by the inverse birth correction. -/
theorem aug_boxBirth (r : ℝ≥0) (x : Plane) :
    @Eq ((T k Plane r).obj (derivedOpenBirth k x) ⟶ derivedOpenBirth k x)
      ((aug k Plane r.coe_nonneg).app (derivedOpenBirth k x))
      ((boxBirthIso k r x).hom ≫ derivedBirthInclusion k (x := fun i => x i + r) (y := x)
        (fun _ => le_add_of_nonneg_right r.coe_nonneg) ≫ thetaInv k x) := by
  let h : x ≤ shifted r x := fun _ => le_add_of_nonneg_right r.2
  exact paste_augmentation
    (X := (T k Plane r).obj (derivedOpenBirth k x)) (Y := (T k Plane 0).obj (derivedOpenBirth k x))
    (A := derivedOpenBirth k (fun i => x i + r)) (B := derivedOpenBirth k (shifted 0 x))
    (U := derivedOpenBirth k x) (boxBirthIso k r x) (boxBirthIso k 0 x)
    ((restr k Plane r.2).app (derivedOpenBirth k x)) (zeroBandHom k x)
    (derivedBirthInclusion k (fun _ => le_add_of_nonneg_right r.coe_nonneg)) (zeroEndpoint k x)
    _ (boxBirthIso_inv_restr k x (r := 0) (s := r) r.2)
    (map_inclusion_comp k h (shifted_zero x).le)
    ((aug k Plane r.coe_nonneg).app (derivedOpenBirth k x)) (thetaInv k x)
    (aug_birth_split k r x) rfl

private theorem cancel_full_map {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D)
    [F.Full] [F.Faithful] {X Y Z : C} (m : Y ⟶ Z) [Mono m] (f g : F.obj X ⟶ F.obj Y)
    (h : f ≫ F.map m = g ≫ F.map m) : f = g := by
  have n : F.preimage f ≫ m = F.preimage g ≫ m := F.map_injective (by
    simpa only [Functor.map_comp, Functor.map_preimage] using h)
  simpa only [Functor.map_preimage] using congrArg F.map ((cancel_mono m).mp n)

private theorem cancel_birth_inclusion {x y z : Plane} (h : z ≤ y)
    (f g : derivedOpenBirth k x ⟶ derivedOpenBirth k y)
    (e : f ≫ (S).map (inclusionMap k h) = g ≫ (S).map (inclusionMap k h)) : f = g := by
  let : Mono (inclusionMap k h) := mono_of_mono_fac (inclusionMap_intoScalar k h)
  apply DerivedCategory.Plus.ι.map_injective
  apply cancel_full_map (DerivedCategory.singleFunctor (TopologicalSheaf Mod (space Plane)) 0)
    (inclusionMap k h)
  exact ((DerivedCategory.Plus.ι.map_comp _ _).symm.trans
    (congrArg DerivedCategory.Plus.ι.map e)).trans (DerivedCategory.Plus.ι.map_comp _ _)

private theorem transport_of_augmentation {C : Type*} [Category* C] {X A B : C}
    (b : X ≅ A) (i : A ⟶ B) (c : B ⟶ B) [Mono c] (d : A ⟶ A) (t : X ⟶ X) (v : X ⟶ B)
    (n : t ≫ v = v ≫ c) (a : v = b.hom ≫ i ≫ c) (j : d ≫ i = i ≫ c)
    (inj : ∀ f g : A ⟶ A, f ≫ i = g ≫ i → f = g) :
    t ≫ b.hom = b.hom ≫ d := by
  apply (cancel_epi b.inv).mp
  apply inj
  apply (cancel_mono c).mp
  rw [a] at n
  simp only [Category.assoc, reassoc_of% j] at n ⊢
  exact congrArg (b.inv ≫ ·) n

private theorem correction_band (r : ℝ≥0) (x : Plane) :
    (T k Plane r).map (thetaInv k x) ≫ (boxBirthIso k r x).hom =
      (boxBirthIso k r x).hom ≫ thetaInv k (fun i => x i + r) := by
  let h : x ≤ shifted r x := fun _ => le_add_of_nonneg_right r.coe_nonneg
  exact transport_of_augmentation
    (X := (T k Plane r).obj (derivedOpenBirth k x)) (A := derivedOpenBirth k (fun i => x i + r))
    (B := derivedOpenBirth k x) (boxBirthIso k r x) (derivedBirthInclusion k h)
    (thetaInv k x) (thetaInv k (fun i => x i + r)) ((T k Plane r).map (thetaInv k x))
    ((aug k Plane r.coe_nonneg).app (derivedOpenBirth k x))
    (unit_naturality (T k Plane r) (aug k Plane r.coe_nonneg) (derivedOpenBirth k x)
      (derivedOpenBirth k x) (thetaInv k x) _ _ rfl rfl) (aug_boxBirth k r x)
    (correction_inclusion k h) (cancel_birth_inclusion k h)

private theorem transport_generator {C : Type*} [Category* C] {X A B : C}
    (b : X ≅ A) (f : X ⟶ B) (j : A ⟶ B) (t : X ⟶ X) (c : A ⟶ A) (d : B ⟶ B)
    (w : b.inv ≫ f = j) (u : t ≫ b.hom = b.hom ≫ c) (v : c ≫ j = j ≫ d) :
    t ≫ f = f ≫ d := by
  have e : f = b.hom ≫ j := by rw [← w, Iso.hom_inv_id_assoc]
  rw [e, reassoc_of% u, Category.assoc, v]

/-- Applying the band to the inverse birth correction intertwines it with the inverse
correction at the target of each box generator. -/
theorem boxGenerator_correction (r : ℝ≥0) {x y : Plane} (h : y ≤ fun i => x i + r) :
    (T k Plane r).map (thetaInv k x) ≫ boxGenerator k r h =
      boxGenerator k r h ≫ thetaInv k y := by
  exact transport_generator
    (X := (T k Plane r).obj (derivedOpenBirth k x)) (A := derivedOpenBirth k (fun i => x i + r))
    (B := derivedOpenBirth k y) (boxBirthIso k r x) (boxGenerator k r h) (derivedBirthInclusion k h)
    ((T k Plane r).map (thetaInv k x)) (thetaInv k (fun i => x i + r)) (thetaInv k y)
    (boxBirthIso_inv_generator k r h) (correction_band k r x) (correction_inclusion k h)

end TDA.Sheaf.OrthantBirthFixture
