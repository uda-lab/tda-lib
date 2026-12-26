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
local notation "single[" X "]" => DerivedCategory.Plus.singleFunctor (TopologicalSheaf Mod X) 0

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

/-! ## Composition of the two birth isomorphisms -/

private abbrev shift (r : ℝ≥0) (a : Plane) : Plane := fun i => a i + r
private abbrev Gr (r : ℝ≥0) :=
  pullbackPlus k (corner r ≫ p Plane r) ⋙ pushforwardPlus k (corner r ≫ q Plane r)

private def graphComponent (r : ℝ≥0) (a : Plane) :
    (Gr k r).obj (derivedOpenBirth k a) ⟶ derivedOpenBirth k (shift r a) := by
  let d := corner r ≫ q Plane r
  let l := corner r ≫ p Plane r
  let S := DerivedCategory.Plus.singleFunctor (TopologicalSheaf (ModuleCat.{0} k) (space Plane)) 0
  have : PreservesFiniteColimits (TopologicalSheaf.pushforward (ModuleCat.{0} k) d) :=
    preservesFiniteColimits_pushforward_of_isClosedEmbedding k (f := d) .id
  let e := rightDerivedFunctorPlusSingleIso (TopologicalSheaf.pullback (ModuleCat.{0} k) l) 0
    (openBirth k a)
  let f := (cornerPullbackIso k r a).hom
  exact (pushforwardPlus k d).map (e.hom ≫ S.map f) ≫
    (rightDerivedFunctorPlusSingleIso (TopologicalSheaf.pushforward (ModuleCat.{0} k) d) 0
      (openBirth k (shift r a))).hom

private theorem splitBirth (r : ℝ≥0) (a : Plane) :
    (boxBirthIso k r a).hom = cornerEvaluation k r a ≫ graphComponent k r a := rfl

private def reassocBirth {u v : Plane} (h : u = v) :
    derivedOpenBirth k u ≅ derivedOpenBirth k v :=
  congrIsoOfEq (derivedOpenBirth k) h

private theorem shift_assoc (r s : ℝ≥0) (a : Plane) :
    shift s (shift r a) = shift (r + s) a := funext fun i => add_assoc (a i) (r : ℝ) (s : ℝ)

private theorem sequential_corner_factor {C : Type*} [Category* C] (F G : C ⥤ C)
    (n : F ⟶ G) {A B D E U : C} (e : A ⟶ B) (b : B ⟶ D) (m : A ⟶ D)
    (g : G.obj D ⟶ E) (t : F.obj D ⟶ E) (z : E ⟶ U)
    (hm : m = e ≫ b) (ht : t = n.app D ≫ g) :
    F.map m ≫ t ≫ z = (F.map e ≫ n.app B) ≫ G.map b ≫ g ≫ z := by
  subst m t
  rw [F.map_comp, Category.assoc, Category.assoc, ← Category.assoc (F.map b),
    n.naturality, Category.assoc, Category.assoc]

private theorem sequential_factor (r s : ℝ≥0) (a : Plane) :
    (T k Plane s).map (boxBirthIso k r a).hom ≫ (boxBirthIso k s (shift r a)).hom ≫
        (reassocBirth k (shift_assoc r s a)).hom =
      ((T k Plane s).map (cornerEvaluation k r a) ≫
        (corrRestr k (corner s) (p Plane s) (q Plane s)).app
          ((Gr k r).obj (derivedOpenBirth k a))) ≫
      (Gr k s).map (graphComponent k r a) ≫ graphComponent k s (shift r a) ≫
        (reassocBirth k (shift_assoc r s a)).hom :=
  sequential_corner_factor (T k Plane s) (Gr k s) (corrRestr k (corner s) (p Plane s) (q Plane s))
    (cornerEvaluation k r a) (graphComponent k r a) (boxBirthIso k r a).hom
    (graphComponent k s (shift r a)) (boxBirthIso k s (shift r a)).hom
    (reassocBirth k (shift_assoc r s a)).hom (splitBirth k r a) (splitBirth k s (shift r a))

private def endpointGraph (r : ℝ≥0) (a : Plane) (j : space Plane ⟶ D Plane r)
    (hj : j = corner r) : graphBirth k r j a ⟶ derivedOpenBirth k (shift r a) := by
  subst j
  exact graphComponent k r a

private theorem endpointGraph_hom (r : ℝ≥0) (a : Plane) (j : space Plane ⟶ D Plane r)
    (hj : j = corner r) : (graphBirthIso k r a j hj).hom = endpointGraph k r a j hj := by
  subst j
  have hi := isIso_cornerEvaluation k r a
  let e := asIso (cornerEvaluation k r a)
  change e.inv ≫ (boxBirthIso k r a).hom = graphComponent k r a
  exact (congrArg (e.inv ≫ ·) (splitBirth k r a)).trans (e.inv_hom_id_assoc _)

private theorem iterated_factor (r s : ℝ≥0) (a : Plane) :
    (iteratedCornerBirthIso k r s a).hom = iteratedCornerEvaluation k r s a ≫
      endpointGraph k (r + s) a (cornerChain r s ≫ pr₁₃ Plane r s) (cornerChain_forgetMiddle r s) :=
  congrArg (iteratedCornerEvaluation k r s a ≫ ·)
    (endpointGraph_hom k (r + s) a _ (cornerChain_forgetMiddle r s))

private abbrev lowerMap (r : ℝ≥0) := corner r ≫ p Plane r

private def graphAlong (r : ℝ≥0) (a : Plane) (l d : space Plane ⟶ space Plane)
    (hl : l = lowerMap r) (hd : d = corner r ≫ q Plane r) :
    (pullbackPlus k l ⋙ pushforwardPlus k d).obj (derivedOpenBirth k a) ⟶
      derivedOpenBirth k (shift r a) := by
  subst l d
  exact graphComponent k r a

private theorem endpointGraph_along (r : ℝ≥0) (a : Plane) (j : space Plane ⟶ D Plane r)
    (hj : j = corner r) :
    endpointGraph k r a j hj = graphAlong k r a (j ≫ p Plane r) (j ≫ q Plane r)
      (congrArg (· ≫ p Plane r) hj) (congrArg (· ≫ q Plane r) hj) := by
  subst j
  rfl

private theorem lowerMap_comp (r s : ℝ≥0) : lowerMap s ≫ lowerMap r = lowerMap (r + s) := by
  exact congrArg (· ≫ p Plane (r + s)) (cornerChain_forgetMiddle r s)

private abbrev graphChain (r s : ℝ≥0) :=
  corrCompToChain k (lowerMap r) (corner r ≫ q Plane r)
    (lowerMap s) (corner s ≫ q Plane s) (lowerMap s) (𝟙 _) rfl

private theorem iterated_graph (r s : ℝ≥0) (a : Plane) :
    (iteratedCornerBirthIso k r s a).hom =
    iteratedCornerEvaluation k r s a ≫
      graphAlong k (r + s) a (lowerMap s ≫ lowerMap r) (𝟙 _)
        (lowerMap_comp r s) (corner_q (r + s)).symm :=
  (iterated_factor k r s a).trans (congrArg (iteratedCornerEvaluation k r s a ≫ ·)
    (endpointGraph_along k (r + s) a _ (cornerChain_forgetMiddle r s)))

open TopologicalSpace DerivedCategory
local notation "P[" f "]" => TopologicalSheaf.pullback Mod f
local notation "R[" f "]" => TopologicalSheaf.pushforward Mod f
local notation "A[" f "]" => TopologicalSheaf.pullbackPushforwardAdjunction Mod f
local notation "E" => space Plane

/-! ## The generator over a composite inverse image -/

private def birthPush {a b : Plane} (f : E ⟶ E)
    (h : (Opens.map f).obj (strictOpen a) ≤ strictOpen b) :
    openBirth k a ⟶ (R[f]).obj (openBirth k b) :=
  (birthImageIsoOpenBirth k a).inv ≫ (birthHomEquiv k a _).symm
    ((openBirth k b).presheaf.map (homOfLE h).op (openGenerator k b))

private theorem birthPush_gen {a b : Plane} (f : E ⟶ E)
    (h : (Opens.map f).obj (strictOpen a) ≤ strictOpen b) :
    (birthPush k f h).hom.app (op (strictOpen a)) (openGenerator k a) =
      (openBirth k b).presheaf.map (homOfLE h).op (openGenerator k b) := by
  have e : birthHomEquiv k a _ (birthImageIsoOpenBirth k a).hom = openGenerator k a :=
    (birthHomEquiv k a _).apply_symm_apply _
  rw [← e, ← birthHomEquiv_comp, birthPush, Iso.hom_inv_id_assoc]
  exact (birthHomEquiv k a _).apply_symm_apply _

private def birthPull {a b : Plane} (f : E ⟶ E)
    (h : (Opens.map f).obj (strictOpen a) ≤ strictOpen b) :
    (P[f]).obj (openBirth k a) ⟶ openBirth k b :=
  ((A[f]).homEquiv _ _).symm (birthPush k f h)

private theorem pushAlong_comp {a b c : Plane} (f g : E ⟶ E)
    (i : (Opens.map f).obj (strictOpen a) ≤ strictOpen b)
    (j : (Opens.map g).obj (strictOpen b) ≤ strictOpen c)
    (ij : (Opens.map (g ≫ f)).obj (strictOpen a) ≤ strictOpen c) :
    birthPush k f i ≫ (R[f]).map (birthPush k g j) = birthPush k (g ≫ f) ij := by
  apply openBirth_hom_ext
  change (birthPush k g j).hom.app _ ((birthPush k f i).hom.app _ (openGenerator k a)) = _
  erw [birthPush_gen k f i, birthPush_gen k (g ≫ f) ij]
  have e := ConcreteCategory.congr_hom ((birthPush k g j).hom.naturality (homOfLE i).op)
    (openGenerator k b)
  change (birthPush k g j).hom.app _ ((openBirth k b).presheaf.map _ _) =
    (openBirth k c).presheaf.map _ ((birthPush k g j).hom.app _ _) at e
  erw [e, birthPush_gen k g j]
  exact (ConcreteCategory.congr_hom ((openBirth k c).presheaf.map_comp
    (homOfLE j).op (homOfLE ((Opens.map g).monotone i)).op) _).symm

private theorem adjointCompose {C D F : Type*} [Category* C] [Category* D] [Category* F]
    {P : C ⥤ D} {Q : D ⥤ F} {L : C ⥤ F} {R : D ⥤ C} {U : F ⥤ D}
    (p : P ⊣ R) (q : Q ⊣ U) (l : L ⊣ U ⋙ R) {A : C} {B : D} {T : F}
    (x : P.obj A ⟶ B) (y : Q.obj B ⟶ T) (z : L.obj A ⟶ T)
    (h : p.homEquiv _ _ x ≫ R.map (q.homEquiv _ _ y) = l.homEquiv _ _ z) :
    Q.map x ≫ y = ((p.comp q).leftAdjointUniq l).hom.app A ≫ z := by
  apply ((p.comp q).homEquiv A T).injective
  calc
    _ = p.homEquiv _ _ x ≫ R.map (q.homEquiv _ _ y) := by
      rw [Adjunction.comp_homEquiv]
      change p.homEquiv _ _ (q.homEquiv _ _ (Q.map x ≫ y)) = _
      rw [q.homEquiv_naturality_left, p.homEquiv_naturality_right]
    _ = _ := h.trans (by
      rw [Adjunction.homEquiv_naturality_right, Adjunction.homEquiv_leftAdjointUniq_hom_app,
        Adjunction.homEquiv_unit])

private theorem birthPull_comp {a b c : Plane} (f g : E ⟶ E)
    (i : (Opens.map f).obj (strictOpen a) ≤ strictOpen b)
    (j : (Opens.map g).obj (strictOpen b) ≤ strictOpen c)
    (ij : (Opens.map (g ≫ f)).obj (strictOpen a) ≤ strictOpen c) :
    (P[g]).map (birthPull k f i) ≫ birthPull k g j =
      (pullbackCompIso k g f).hom.app (openBirth k a) ≫ birthPull k (g ≫ f) ij := by
  apply adjointCompose (A[f]) (A[g]) (A[g ≫ f])
  have adj (u : E ⟶ E) {a b : Plane} (h : (Opens.map u).obj (strictOpen a) ≤ strictOpen b) :
      (A[u]).homEquiv _ _ (birthPull k u h) = birthPush k u h :=
    ((A[u]).homEquiv _ _).apply_symm_apply _
  erw [adj f i, adj g j, adj (g ≫ f) ij]
  exact pushAlong_comp k f g i j ij

/-! ## Comparison on the two lower-corner graphs -/

private theorem compareGraphFactors {C D : Type*} [Category* C] [Category* D] (S : C ⥤ D)
    (G : C ⥤ C) (V : D ⥤ D)
    {A B T U W : C} {X Z : D}
    (p : S.obj A ⟶ X) (q : S.obj (G.obj A) ⟶ V.obj (S.obj A)) (hq : IsIso q) (hp : IsIso p)
    (q' : S.obj (G.obj B) ⟶ V.obj (S.obj B)) (z : S.obj T ⟶ Z)
    (x : X ⟶ S.obj B) (y : V.obj (S.obj B) ⟶ S.obj U) (t : Z ⟶ S.obj W)
    (κ : U ⟶ W) (f : A ⟶ B) (g : G.obj B ⟶ U) (h : T ⟶ W) (u : G.obj A ⟶ T)
    (v : V.obj X ⟶ Z)
    (hp₁ : p ≫ x = S.map f) (hp₂ : q' ≫ y = S.map g) (hp₃ : z ≫ t = S.map h)
    (hn : q ≫ V.map (S.map f) = S.map (G.map f) ≫ q')
    (hc : q ≫ V.map p ≫ v = S.map u ≫ z)
    (hu : G.map f ≫ g ≫ κ = u ≫ h) :
    V.map x ≫ y ≫ S.map κ = v ≫ t := by
  apply (cancel_epi (V.map p)).mp
  apply (cancel_epi q).mp
  calc
    _ = (q ≫ V.map (p ≫ x)) ≫ y ≫ S.map κ := by simp only [V.map_comp, Category.assoc]
    _ = S.map (G.map f ≫ g ≫ κ) := by
      rw [hp₁, hn, S.map_comp, S.map_comp, Category.assoc, ← Category.assoc q', hp₂]
    _ = _ := by rw [hu, S.map_comp, ← hp₃, ← Category.assoc, ← hc, Category.assoc, Category.assoc]

private def ordTransport {a b : Plane} (h : a = b) : openBirth k a ⟶ openBirth k b := by
  subst b
  exact 𝟙 _

private theorem single_transport {a b : Plane} (h : a = b) :
    (single[E]).map (ordTransport k h) = (reassocBirth k h).hom := by
  subst b
  exact (single[E]).map_id _

private theorem ord_comp {a b c d : Plane} (f g : E ⟶ E)
    (i : (Opens.map f).obj (strictOpen a) ≤ strictOpen b)
    (j : (Opens.map g).obj (strictOpen b) ≤ strictOpen c)
    (ij : (Opens.map (g ≫ f)).obj (strictOpen a) ≤ strictOpen d) (h : c = d) :
    (P[g]).map (birthPull k f i) ≫ birthPull k g j ≫ ordTransport k h =
      (pullbackCompIso k g f).hom.app (openBirth k a) ≫ birthPull k (g ≫ f) ij := by
  subst d
  change _ ≫ _ ≫ 𝟙 _ = _
  rw [Category.comp_id]
  exact birthPull_comp k f g i j ij

private theorem pair_corner (r : ℝ≥0) (a : Plane)
    (h : (Opens.map (lowerMap r)).obj (strictOpen a) ≤ strictOpen (shift r a)) :
    pairedSingleComparison (P[lowerMap r]) (R[𝟙 E]) (openBirth k a) ≫ graphComponent k r a =
      (single[E]).map (birthPull k (lowerMap r) h) := by
  have : PreservesFiniteColimits (R[𝟙 E]) :=
    preservesFiniteColimits_pushforward_of_isClosedEmbedding k (f := 𝟙 E) .id
  exact pairedSingleComparison_exact_map (P[lowerMap r]) (R[𝟙 E])
    (openBirth k a) (openBirth k (shift r a))
    (birthPull k (lowerMap r) h)

private theorem pair_along (r : ℝ≥0) (a : Plane) (f : E ⟶ E) (hf : f = lowerMap r)
    (h : (Opens.map f).obj (strictOpen a) ≤ strictOpen (shift r a)) :
    pairedSingleComparison (P[f]) (R[𝟙 E]) (openBirth k a) ≫
        graphAlong k r a f (𝟙 E) hf (corner_q r).symm =
      (single[E]).map (birthPull k f h) := by
  subst f
  exact pair_corner k r a h

private theorem graph_composite (r s : ℝ≥0) (a : Plane) :
    (Gr k s).map (graphComponent k r a) ≫ graphComponent k s (shift r a) ≫
        (reassocBirth k (shift_assoc r s a)).hom =
      (graphChain k r s).app (derivedOpenBirth k a) ≫
        graphAlong k (r + s) a (lowerMap s ≫ lowerMap r) (𝟙 _)
          (lowerMap_comp r s) (corner_q (r + s)).symm := by
  let F := lowerMap r
  let G := lowerMap s
  let I := R[𝟙 E]
  let A := openBirth k a
  let B := openBirth k (shift r a)
  let i := (map_corner_p_strictOpen r a).le
  let j := (map_corner_p_strictOpen s (shift r a)).le
  let w := shift_assoc r s a
  have ij : (Opens.map (G ≫ F)).obj (strictOpen a) ≤ strictOpen (shift (r + s) a) := by
    change (Opens.map (lowerMap s ≫ lowerMap r)).obj _ ≤ _
    rw [lowerMap_comp r s]
    exact (map_corner_p_strictOpen (r + s) a).le
  let u := birthPull k F i
  let v := birthPull k G j
  let z := birthPull k (G ≫ F) ij
  have : PreservesFiniteColimits I :=
    preservesFiniteColimits_pushforward_of_isClosedEmbedding k (f := 𝟙 E) .id
  let chain := (graphChain k r s).app (derivedOpenBirth k a)
  let along := graphAlong k (r + s) a (G ≫ F) (𝟙 _) (lowerMap_comp r s) (corner_q (r + s)).symm
  have n := (pairedSingleComparison_naturality (P[G]) I u).symm
  have hc := corrCompToChain_graph_singleComparison k F G A
  have h := compareGraphFactors (single[E]) (P[G]) (Gr k s)
    (pairedSingleComparison (P[F]) I A) (pairedSingleComparison (P[G]) I ((P[F]).obj A))
    (isIso_pairedSingleComparison (P[G]) I _) (isIso_pairedSingleComparison (P[F]) I A)
    (pairedSingleComparison (P[G]) I B) (pairedSingleComparison (P[G ≫ F]) I A)
    (graphComponent k r a) (graphComponent k s (shift r a)) along (ordTransport k w) u v z
    ((pullbackCompIso k G F).hom.app A) chain (pair_corner k r a i) (pair_corner k s (shift r a) j)
    (pair_along k (r + s) a _ (lowerMap_comp r s) ij) n hc (ord_comp k F G i j ij w)
  exact (congrArg
    (fun t => (Gr k s).map (graphComponent k r a) ≫ graphComponent k s (shift r a) ≫ t)
    (single_transport k w)).symm.trans h

private theorem pasteSequential {C : Type*} [Category* C] {A B D W : C}
    {u v : A ⟶ W} {p : A ⟶ B} {x : B ⟶ W} {m : B ⟶ D} {q : A ⟶ D} {y : D ⟶ W}
    (hu : u = p ≫ x) (hv : v = q ≫ y) (hx : x = m ≫ y) (hq : q = p ≫ m) : u = v := by
  rw [hu, hv, hx, hq, Category.assoc]

private theorem iterated_graphEval (r s : ℝ≥0) (a : Plane) :
    iteratedCornerEvaluation k r s a =
      ((T k Plane s).map (cornerEvaluation k r a) ≫
        (corrRestr k (corner s) (p Plane s) (q Plane s)).app
          ((Gr k r).obj (derivedOpenBirth k a))) ≫ (graphChain k r s).app (derivedOpenBirth k a) :=
  (congrArg (· ≫ (graphChain k r s).app (derivedOpenBirth k a))
    ((corrRestr k (corner s) (p Plane s) (q Plane s)).naturality (cornerEvaluation k r a))).symm

/-- Applying the second band to the first birth isomorphism and then identifying the
shifted birth gives the iterated corner isomorphism after coordinatewise reassociation. -/
theorem boxBirthIso_comp (r s : ℝ≥0) (a : Plane) :
    (T k Plane s).map (boxBirthIso k r a).hom ≫
      (boxBirthIso k s (fun i => a i + r)).hom ≫
        eqToHom (congrArg (derivedOpenBirth k) (show
          (fun i => (a i + (r : ℝ)) + (s : ℝ)) = (fun i => a i + (r + s : ℝ≥0)) from
          funext fun i => add_assoc (a i) (r : ℝ) (s : ℝ))) =
      (iteratedCornerBirthIso k r s a).hom := by
  simpa only [reassocBirth, congrIsoOfEq_hom] using
    pasteSequential (sequential_factor k r s a) (iterated_graph k r s a)
      (graph_composite k r s a) (iterated_graphEval k r s a)

end TDA.Sheaf.OrthantBirthFixture
