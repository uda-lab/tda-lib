import TDA.Sheaf.OrthantBoxCorrection
import TDA.Sheaf.OrthantBoxLowerBound

/-! # Band witnesses for plane births

Two box generators, with the inverse birth correction on the return arrow, satisfy
the witness equations at every radius bounding the sup-norm distance of the births.
-/

noncomputable section

open CategoryTheory TopCat
open scoped NNReal
open TDA.Sheaf.NormedBand

namespace TDA.Sheaf.OrthantBirthFixture

attribute [local instance] HasDerivedCategory.standard

variable (k : Type) [Field k]

private abbrev translate (a : Plane) (r : ℝ≥0) : Plane := fun i => a i + r

private theorem join_inclusions {u v t a : Plane} (e : u = v)
    (h : t ≤ u) (j : a ≤ t) (l : a ≤ v) :
    derivedBirthInclusion k h ≫ derivedBirthInclusion k j =
      eqToHom (congrArg (derivedOpenBirth k) e) ≫ derivedBirthInclusion k l := by
  subst v
  rw [eqToHom_refl, Category.id_comp]
  unfold derivedBirthInclusion
  rw [← Functor.map_comp, inclusionMap_comp]

private theorem paste_return {C : Type*} [Category* C] (F : C ⥤ C)
    {X A Y B P M Z W : C} (b : X ≅ A) (e : F.obj Y ≅ B) (a : F.obj A ≅ P)
    (f : X ⟶ Y) (g : F.obj Y ⟶ W) (j : A ⟶ Y) (h : B ⟶ W) (k' : P ⟶ B)
    (l : P ⟶ M) (m : M ⟶ W) (t : W ⟶ W) (d : F.obj X ⟶ M)
    (ci : Z ⟶ F.obj X) (ch : F.obj X ⟶ Z) (s : Z ⟶ M) (v : Z ⟶ W)
    (hf : b.inv ≫ f = j) (hg : e.inv ≫ g = h) (sq : F.map j ≫ e.hom = a.hom ≫ k')
    (incl : k' ≫ h = l ≫ m) (seq : F.map b.hom ≫ a.hom ≫ l = d)
    (iter : d = ch ≫ s) (cancel : ci ≫ ch = 𝟙 Z) (augEq : v = s ≫ m ≫ t) :
    ci ≫ F.map f ≫ g ≫ t = v := by
  have fEq : f = b.hom ≫ j := by rw [← hf, Iso.hom_inv_id_assoc]
  have gEq : g = e.hom ≫ h := by rw [← hg, Iso.hom_inv_id_assoc]
  rw [fEq, gEq, F.map_comp, augEq]
  simp only [Category.assoc, reassoc_of% sq, reassoc_of% incl, reassoc_of% seq,
    reassoc_of% iter, reassoc_of% cancel]

private theorem generator_return (r : ℝ≥0) {x y : Plane}
    (h : y ≤ translate x r) (j : x ≤ translate y r) :
    (TComp k Plane r.2 r.2).inv.app (derivedOpenBirth k x) ≫
      (T k Plane r).map (boxGenerator k r h) ≫ boxGenerator k r j ≫ thetaInv k x =
        (aug k Plane (add_nonneg r.2 r.2)).app (derivedOpenBirth k x) := by
  let shifted : translate y r ≤ translate (translate x r) r := fun i => add_le_add (h i) le_rfl
  let doubled : x ≤ translate x (r + r) := fun _ => le_add_of_nonneg_right (r + r).2
  let endpoint : translate (translate x r) r = translate x (r + r) :=
    funext fun i => add_assoc (x i) (r : ℝ) (r : ℝ)
  exact paste_return (T k Plane r)
    (X := (T k Plane r).obj (derivedOpenBirth k x)) (Y := derivedOpenBirth k y)
    (A := derivedOpenBirth k (translate x r)) (B := derivedOpenBirth k (translate y r))
    (P := derivedOpenBirth k (translate (translate x r) r))
    (M := derivedOpenBirth k (translate x (r + r)))
    (Z := (T k Plane ((r + r : ℝ≥0) : ℝ)).obj (derivedOpenBirth k x)) (W := derivedOpenBirth k x)
    (boxBirthIso k r x) (boxBirthIso k r y) (boxBirthIso k r (translate x r))
    (boxGenerator k r h) (boxGenerator k r j) (derivedBirthInclusion k h)
    (derivedBirthInclusion k j) (derivedBirthInclusion k shifted)
    (eqToHom (congrArg (derivedOpenBirth k) endpoint)) (derivedBirthInclusion k doubled)
    (thetaInv k x) (iteratedCornerBirthIso k r r x).hom
    ((TComp k Plane r.2 r.2).inv.app (derivedOpenBirth k x))
    ((TComp k Plane r.2 r.2).hom.app (derivedOpenBirth k x)) (boxBirthIso k (r + r) x).hom
    ((aug k Plane (add_nonneg r.2 r.2)).app (derivedOpenBirth k x))
    (boxBirthIso_inv_generator k r h) (boxBirthIso_inv_generator k r j)
    (boxBirthIso_hom_inclusion k r h) (join_inclusions k endpoint shifted j doubled)
    (boxBirthIso_comp k r r x) (iteratedCornerBirthIso_hom k r r x)
    ((TComp k Plane r.2 r.2).inv_hom_id_app (derivedOpenBirth k x)) (aug_boxBirth k (r + r) x)

private theorem mapped_correction {C : Type*} [Category* C] (F : C ⥤ C)
    {X Y W Z : C} (g : X ⟶ Y) (c : Y ⟶ Y) (f : F.obj Y ⟶ W) (d : W ⟶ W)
    (i : Z ⟶ F.obj X) (v : Z ⟶ W) (move : F.map c ≫ f = f ≫ d)
    (ret : i ≫ F.map g ≫ f ≫ d = v) : i ≫ F.map (g ≫ c) ≫ f = v := by
  rw [F.map_comp, Category.assoc, move, ret]

private theorem generator_reverse (r : ℝ≥0) {x y : Plane}
    (h : y ≤ translate x r) (j : x ≤ translate y r) :
    (TComp k Plane r.2 r.2).inv.app (derivedOpenBirth k y) ≫
      (T k Plane r).map (boxGenerator k r j ≫ thetaInv k x) ≫ boxGenerator k r h =
        (aug k Plane (add_nonneg r.2 r.2)).app (derivedOpenBirth k y) :=
  mapped_correction (T k Plane r) (boxGenerator k r j) (thetaInv k x)
    (boxGenerator k r h) (thetaInv k y) ((TComp k Plane r.2 r.2).inv.app (derivedOpenBirth k y))
    ((aug k Plane (add_nonneg r.2 r.2)).app (derivedOpenBirth k y))
    (boxGenerator_correction k r h) (generator_return k r j h)

private theorem birth_bounds (r : ℝ≥0) {a b : Plane} (h : ‖a - b‖ ≤ (r : ℝ)) :
    b ≤ translate a r ∧ a ≤ translate b r := by
  have bounds (i : Fin 2) : -(r : ℝ) ≤ a i - b i ∧ a i - b i ≤ (r : ℝ) := by
    simpa only [Pi.sub_apply, Real.norm_eq_abs, abs_le] using
      (pi_norm_le_iff_of_nonneg r.coe_nonneg).mp h i
  exact ⟨fun i => by dsimp [translate]; linarith [(bounds i).1],
    fun i => by dsimp [translate]; linarith [(bounds i).2]⟩

/-- The box generator and the reverse generator followed by the inverse correction
are the two arrows of a band witness between the derived births. -/
theorem exists_boxWitness_corrected (r : ℝ≥0) {a b : Plane}
    (h : b ≤ fun i => a i + r) (j : a ≤ fun i => b i + r) :
    ∃ w : Witness k Plane r.2 (derivedOpenBirth k a) (derivedOpenBirth k b),
      w.hom = boxGenerator k r h ∧ w.inv = boxGenerator k r j ≫ thetaInv k a :=
  ⟨⟨boxGenerator k r h, boxGenerator k r j ≫ thetaInv k a,
    generator_return k r h j, generator_reverse k r h j⟩, rfl, rfl⟩

private theorem equations_of_pair {C : Type*} [Category* C] (F : C ⥤ C) {X Y A B : C}
    (f : F.obj X ⟶ Y) (g : F.obj Y ⟶ X) (pair : (F.obj X ⟶ Y) × (F.obj Y ⟶ X))
    (hp : pair = (f, g)) (i : A ⟶ F.obj (F.obj X)) (j : B ⟶ F.obj (F.obj Y))
    (u : A ⟶ X) (v : B ⟶ Y) (x : X ⟶ X) (y : Y ⟶ Y) (hx : x = 𝟙 X) (hy : y = 𝟙 Y)
    (h : i ≫ F.map f ≫ g ≫ x = u) (k' : j ≫ F.map g ≫ f ≫ y = v) :
    (i ≫ F.map pair.1 ≫ pair.2 = u) ∧ (j ≫ F.map pair.2 ≫ pair.1 = v) := by
  subst pair x y
  exact ⟨by simpa only [Category.comp_id] using h, by simpa only [Category.comp_id] using k'⟩

/-- Both composites of the plane box generator pair are the augmentation at twice the radius. -/
theorem boxGeneratorPair_witness_equations (r : ℝ≥0) {a b : Plane} (h : ‖a - b‖ ≤ (r : ℝ)) :
    let pair := boxGeneratorPair k r (a := a) (b := b) h
    ((TComp k Plane r.2 r.2).inv.app (derivedOpenBirth k a) ≫
        (T k Plane r).map pair.1 ≫ pair.2 =
      (aug k Plane (add_nonneg r.2 r.2)).app (derivedOpenBirth k a)) ∧
    ((TComp k Plane r.2 r.2).inv.app (derivedOpenBirth k b) ≫
        (T k Plane r).map pair.2 ≫ pair.1 =
      (aug k Plane (add_nonneg r.2 r.2)).app (derivedOpenBirth k b)) := by
  let hab := (birth_bounds r (a := a) (b := b) h).1
  let hba := (birth_bounds r (a := a) (b := b) h).2
  exact equations_of_pair (T k Plane r) (X := derivedOpenBirth k a) (Y := derivedOpenBirth k b)
    (A := (T k Plane ((r + r : ℝ≥0) : ℝ)).obj (derivedOpenBirth k a))
    (B := (T k Plane ((r + r : ℝ≥0) : ℝ)).obj (derivedOpenBirth k b))
    (boxGenerator k r hab) (boxGenerator k r hba) (boxGeneratorPair k r (a := a) (b := b) h) rfl
    ((TComp k Plane r.2 r.2).inv.app (derivedOpenBirth k a))
    ((TComp k Plane r.2 r.2).inv.app (derivedOpenBirth k b))
    ((aug k Plane (add_nonneg r.2 r.2)).app (derivedOpenBirth k a))
    ((aug k Plane (add_nonneg r.2 r.2)).app (derivedOpenBirth k b))
    (thetaInv k a) (thetaInv k b) (thetaInv_eq_id k a) (thetaInv_eq_id k b)
    (generator_return k r hab hba) (generator_return k r hba hab)

private theorem exists_boxGeneratorWitness (r : ℝ≥0) {a b : Plane}
    (h : ‖a - b‖ ≤ (r : ℝ)) :
    ∃ w : Witness k Plane r.coe_nonneg (derivedOpenBirth k a) (derivedOpenBirth k b),
      w.hom = (boxGeneratorPair k r h).1 ∧ w.inv = (boxGeneratorPair k r h).2 := by
  obtain ⟨hab, hba⟩ := birth_bounds r h
  obtain ⟨w, hf, hg⟩ := exists_boxWitness_corrected k r hab hba
  refine ⟨w, ?_, ?_⟩
  · change w.hom = boxGenerator k r hab
    exact hf
  · change w.inv = boxGenerator k r hba
    simpa only [thetaInv_eq_id, Category.comp_id] using hg

/-- The two canonical box generators give a band witness between the derived strict plane
births whenever the radius bounds their sup-norm distance. -/
def boxGeneratorWitness (r : ℝ≥0) {a b : Plane} (h : ‖a - b‖ ≤ (r : ℝ)) :
    Witness k Plane r.coe_nonneg (derivedOpenBirth k a) (derivedOpenBirth k b) :=
  Classical.choose (exists_boxGeneratorWitness k r h)

/-- The forward and return arrows of the witness are the two canonical box generators. -/
theorem boxGeneratorWitness_maps (r : ℝ≥0) {a b : Plane} (h : ‖a - b‖ ≤ (r : ℝ)) :
    (boxGeneratorWitness k r h).hom = (boxGeneratorPair k r h).1 ∧
      (boxGeneratorWitness k r h).inv = (boxGeneratorPair k r h).2 :=
  Classical.choose_spec (exists_boxGeneratorWitness k r h)

/-- A band witness between two derived strict plane births exists exactly when their
sup-norm distance is at most the radius. -/
theorem nonempty_boxWitness_iff (r : ℝ≥0) (a b : Plane) :
    Nonempty (Witness k Plane r.2 (derivedOpenBirth k a) (derivedOpenBirth k b)) ↔
      ‖a - b‖ ≤ (r : ℝ) := by
  constructor
  · exact fun ⟨w⟩ => norm_sub_le_of_boxWitness k r w
  · intro h
    obtain ⟨hab, hba⟩ := birth_bounds r h
    obtain ⟨w, _, _⟩ := exists_boxWitness_corrected k r hab hba
    exact ⟨w⟩

end TDA.Sheaf.OrthantBirthFixture
