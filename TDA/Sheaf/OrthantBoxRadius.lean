import TDA.Sheaf.OrthantBoxRelative
import TDA.Sheaf.NormedBandZero
import TDA.Sheaf.GraphSingleComparison

/-! # Radius restriction on plane births

The generator on a shifted strict orthant pulls back to a section over the whole band.
Its degree-zero comparison with the derived transform inverts the lower-corner evaluation.
Restricting this section to a smaller band describes the radius maps.
-/

noncomputable section

open CategoryTheory Limits TopCat TopologicalSpace Opposite
open scoped NNReal
open TDA.Sheaf.NormedBand
open TDA.Sheaf.BandConvolution (corrSheaf corrSheaf_unitRes)

namespace TDA.Sheaf.OrthantBirthFixture
attribute [local instance] HasDerivedCategory.standard

variable (k : Type) [Field k]
set_option quotPrecheck false in
local notation "Mod" => ModuleCat.{0} k
local notation "Sh[" X "]" => TopologicalSheaf Mod X
local notation "single[" X "]" => DerivedCategory.Plus.singleFunctor Sh[X] 0
local notation "PB[" f "]" => TopologicalSheaf.pullback Mod f
local notation "PF[" f "]" => TopologicalSheaf.pushforward Mod f

private abbrev shiftBirth (r : ℝ≥0) (a : Plane) : Plane := fun i => a i + r

private theorem band_le_birth (r : ℝ≥0) (a : Plane) :
    (Opens.map (q Plane r)).obj (strictOpen (shiftBirth r a)) ≤
      (Opens.map (p Plane r)).obj (strictOpen a) := by
  intro z hz i
  have h := (dist_pi_le_iff r.coe_nonneg).mp z.property i
  rw [Real.dist_eq, abs_le] at h
  have e : a i + r < z.val.2 i := hz i
  change a i < z.val.1 i
  linarith [h.1]

private def classify (a : Plane) {F : Sh[space Plane]}
    (v : F.presheaf.obj (op (strictOpen a))) : openBirth k a ⟶ F :=
  (birthImageIsoOpenBirth k a).inv ≫ (birthHomEquiv k a F).symm v

private theorem classify_generator (a : Plane) {F : Sh[space Plane]}
    (v : F.presheaf.obj (op (strictOpen a))) :
    (classify k a v).hom.app _ (openGenerator k a) = v := by
  have h : birthHomEquiv k a _ (birthImageIsoOpenBirth k a).hom = openGenerator k a :=
    (birthHomEquiv k a _).apply_symm_apply _
  rw [← h, ← birthHomEquiv_comp, classify, Iso.hom_inv_id_assoc, Equiv.apply_symm_apply]

private def boxLiftOrd (r : ℝ≥0) (a : Plane) :
    openBirth k (shiftBirth r a) ⟶ (PB[p Plane r] ⋙ PF[q Plane r]).obj (openBirth k a) :=
  classify k _ ((pullbackUnitRes k (p Plane r) (openBirth k a) (band_le_birth r a))
    (openGenerator k a))

private theorem adj_res {X Y : TopCat.{0}} (l : X ⟶ Y) {G : Sh[Y]} {F : Sh[X]}
    (f : (PB[l]).obj G ⟶ F) {U : Opens X} {V : Opens Y}
    (i : U ≤ (Opens.map l).obj V) (v : G.presheaf.obj (op V)) :
    f.hom.app (op U) (pullbackUnitRes k l G i v) =
      F.presheaf.map (homOfLE i).op
        ((((TopologicalSheaf.pullbackPushforwardAdjunction Mod l).homEquiv _ _) f).hom.app
          (op V) v) := by
  rw [Adjunction.homEquiv_unit]
  exact ConcreteCategory.congr_hom (f.hom.naturality (homOfLE i).op)
    (((TopologicalSheaf.pullbackPushforwardAdjunction Mod l).unit.app G).hom.app (op V) v)

private theorem restrict_twice {X : TopCat.{0}} (F : Sh[X]) {U V W : Opens X}
    (i : U ≤ V) (j : V ≤ W) (v : F.presheaf.obj (op W)) :
    F.presheaf.map (homOfLE i).op (F.presheaf.map (homOfLE j).op v) =
      F.presheaf.map (homOfLE (i.trans j)).op v :=
  (ConcreteCategory.congr_hom (F.presheaf.map_comp (homOfLE j).op (homOfLE i).op) v).symm

private theorem corner_adjoint_generator (r : ℝ≥0) {a b : Plane} (h : b ≤ shiftBirth r a) :
    ((((TopologicalSheaf.pullbackPushforwardAdjunction Mod (corner r ≫ p Plane r)).homEquiv _ _)
      (cornerGenerator k r h)).hom.app (op (strictOpen a))) (openGenerator k a) =
      (openBirth k b).presheaf.map
        (homOfLE ((map_corner_p_strictOpen r a).le.trans (strictOpen_antitone h))).op
        (openGenerator k b) := by
  unfold cornerGenerator
  rw [Equiv.apply_symm_apply]
  exact classify_generator k a (F := (PF[corner r ≫ p Plane r]).obj (openBirth k b)) _

private theorem corner_generator_pull (r : ℝ≥0) {a b : Plane} (h : b ≤ shiftBirth r a)
    {U : Opens (space Plane)} (hU : U ≤ (Opens.map (corner r ≫ p Plane r)).obj (strictOpen a)) :
    ((cornerGenerator k r h).hom.app (op U))
      (pullbackUnitRes k (corner r ≫ p Plane r) (openBirth k a) hU (openGenerator k a)) =
      (openBirth k b).presheaf.map
        (homOfLE (hU.trans ((map_corner_p_strictOpen r a).le.trans (strictOpen_antitone h)))).op
        (openGenerator k b) := by
  exact (adj_res k _ (cornerGenerator k r h) hU _).trans
    ((congrArg (fun v => (openBirth k b).presheaf.map (homOfLE hU).op v)
      (corner_adjoint_generator k r h)).trans (restrict_twice k _ _ _ _))

private theorem boxLift_corner (r : ℝ≥0) {a b : Plane} (h : b ≤ shiftBirth r a) :
    boxLiftOrd k r a ≫ (corrSheaf k (corner r) (p Plane r) (q Plane r)).app (openBirth k a) ≫
      cornerGenerator k r h = inclusionMap k h := by
  let U := strictOpen (shiftBirth r a)
  let V := strictOpen a
  let F := openBirth k a
  let j := corner r
  let g := cornerGenerator k r h
  let u := openGenerator k a
  have h' : (Opens.map (j ≫ q Plane r)).obj U ≤ (Opens.map (j ≫ p Plane r)).obj V :=
    (map_corner_p_strictOpen r a).ge
  have ec := ConcreteCategory.congr_hom
    (corrSheaf_unitRes k j (p Plane r) (q Plane r) F U V (band_le_birth r a) h') u
  apply openBirth_hom_ext
  change g.hom.app (op U) (((corrSheaf k j (p Plane r) (q Plane r)).app F).hom.app (op U)
    ((boxLiftOrd k r a).hom.app (op U) (openGenerator k (shiftBirth r a)))) = _
  rw [show (boxLiftOrd k r a).hom.app (op U) (openGenerator k (shiftBirth r a)) =
    (pullbackUnitRes k (p Plane r) F (band_le_birth r a)) u from classify_generator k _ _]
  change ((corrSheaf k j (p Plane r) (q Plane r)).app F).hom.app (op U)
    ((pullbackUnitRes k (p Plane r) F (band_le_birth r a)) u) =
      (pullbackUnitRes k (j ≫ p Plane r) F h') u at ec
  rw [ec, inclusionMap_generator]
  exact corner_generator_pull k r h (U := U) h'

private theorem shift_le (a : Plane) {r s : ℝ≥0} (h : r ≤ s) : shiftBirth r a ≤ shiftBirth s a :=
  fun _ => add_le_add_right (show (r : ℝ) ≤ s from h) _

private theorem boxLift_restrict (a : Plane) {r s : ℝ≥0} (h : r ≤ s) :
    boxLiftOrd k s a ≫ (corrSheaf k (incl Plane (show (r : ℝ) ≤ s from h))
        (p Plane s) (q Plane s)).app (openBirth k a) =
      inclusionMap k (shift_le a h) ≫ boxLiftOrd k r a := by
  let U := strictOpen (shiftBirth s a)
  let V := strictOpen (shiftBirth r a)
  let F := openBirth k a
  let j := incl Plane (show (r : ℝ) ≤ s from h)
  let u := openGenerator k a
  have i : U ≤ V := strictOpen_antitone (shift_le a h)
  have hr := band_le_birth r a
  have hs := band_le_birth s a
  have h' : (Opens.map (q Plane r)).obj U ≤ (Opens.map (p Plane r)).obj (strictOpen a) :=
    ((Opens.map (q Plane r)).monotone i).trans hr
  have ec := ConcreteCategory.congr_hom (corrSheaf_unitRes k j (p Plane s) (q Plane s)
    F U (strictOpen a) hs h') u
  have er := ConcreteCategory.congr_hom (pullbackUnitRes_map k (p Plane r) F hr h'
    ((Opens.map (q Plane r)).monotone i) le_rfl) u
  have en := ConcreteCategory.congr_hom ((boxLiftOrd k r a).hom.naturality (homOfLE i).op)
    (openGenerator k (shiftBirth r a))
  apply openBirth_hom_ext
  change ((corrSheaf k j (p Plane s) (q Plane s)).app F).hom.app (op U)
    ((boxLiftOrd k s a).hom.app _ _) =
      (boxLiftOrd k r a).hom.app (op U) ((inclusionMap k (shift_le a h)).hom.app (op U) _)
  rw [inclusionMap_generator]
  change (boxLiftOrd k r a).hom.app (op U)
      ((openBirth k (shiftBirth r a)).presheaf.map (homOfLE i).op _) =
    ((PB[p Plane r]).obj F).presheaf.map _ ((boxLiftOrd k r a).hom.app _ _) at en
  rw [en]
  have eval (t : ℝ≥0) : (boxLiftOrd k t a).hom.app _ (openGenerator k (shiftBirth t a)) =
      pullbackUnitRes k (p Plane t) F (band_le_birth t a) u := classify_generator k _ _
  rw [eval s, eval r]
  change ((corrSheaf k j (p Plane s) (q Plane s)).app F).hom.app (op U) _ = _ at ec
  change ((PB[p Plane r]).obj F).presheaf.map _ ((pullbackUnitRes k (p Plane r) F hr) u) =
    (pullbackUnitRes k (p Plane r) F h') (F.presheaf.map (𝟙 _) u) at er
  rw [F.presheaf.map_id] at er
  exact ec.trans er.symm

/-! ## Comparison of ordinary and derived band sections -/

private def boxLiftDerived {X Y Z : TopCat.{0}} (p : X ⟶ Z) (q : X ⟶ Y) (F : Sh[Z]) :
    (single[Y]).obj ((PB[p] ⋙ PF[q]).obj F) ⟶ (pullbackPlus k p ⋙ pushforwardPlus k q).obj
      ((single[Z]).obj F) :=
  (singleFunctorIsoCompQPlus Sh[Y] 0).hom.app ((PB[p] ⋙ PF[q]).obj F) ≫
    DerivedCategory.Plus.Q.map ((singlePlusFunctorCompIso (PB[p] ⋙ PF[q]) 0).inv.app F) ≫
    BandConvolution.corrComparison k p q (singlePlus 0 F) ≫
    (pullbackPlus k p ⋙ pushforwardPlus k q).map ((singleFunctorIsoCompQPlus Sh[Z] 0).inv.app F)

private theorem boxLiftDerived_fac {X Y Z : TopCat.{0}} (p : X ⟶ Z) (q : X ⟶ Y) (F : Sh[Z]) :
    (singleRightDerivedFunctorPlusComparison (PF[q]) 0).app ((PB[p]).obj F) ≫
      (pushforwardPlus k q).map ((singleRightDerivedFunctorPlusComparison (PB[p]) 0).app F) =
        boxLiftDerived k p q F := by
  unfold boxLiftDerived BandConvolution.corrComparison
  rw [Category.assoc]
  exact BandConvolution.singleComparison_comp_fac (PB[p]) (PF[q]) F

private theorem boxLiftDerived_restr {X X' Y Z : TopCat.{0}} (j : X' ⟶ X) (p : X ⟶ Z)
    (q : X ⟶ Y) (F : Sh[Z]) : boxLiftDerived k p q F ≫ (corrRestr k j p q).app ((single[Z]).obj F) =
      (single[Y]).map ((corrSheaf k j p q).app F) ≫ boxLiftDerived k (j ≫ p) (j ≫ q) F := by
  exact singleRightDerivedComparison_naturality (corrSheaf k j p q) (corrRestr k j p q) F _ _
    (BandConvolution.corrComparison_restr k j p q (singlePlus 0 F))

private theorem graph_comparison {X Y Z : TopCat.{0}} (l : X ⟶ Z) (q : X ⟶ Y)
    [PreservesFiniteColimits (PF[q])] (F : Sh[Z]) (G : Sh[X]) (m : (PB[l]).obj F ⟶ G) :
    boxLiftDerived k l q F ≫ (pushforwardPlus k q).map
        ((rightDerivedFunctorPlusSingleIso (PB[l]) 0 F).hom ≫ (single[X]).map m) ≫
      (rightDerivedFunctorPlusSingleIso (PF[q]) 0 G).hom =
        (single[Y]).map ((PF[q]).map m) := by
  rw [← boxLiftDerived_fac]
  exact pairedSingleComparison_exact_map (PB[l]) (PF[q]) F G m

/-! ## The inverse on generators and radius restriction -/

private def boxLift (r : ℝ≥0) (a : Plane) :
    derivedOpenBirth k (shiftBirth r a) ⟶ (T k Plane r).obj (derivedOpenBirth k a) :=
  (single[space Plane]).map (boxLiftOrd k r a) ≫ boxLiftDerived k (p Plane r) (q Plane r) _

private theorem paste_corner {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D)
    {A B C' E : C} {P Q : D} (l : A ⟶ B) (i : B ⟶ C') (g : C' ⟶ E)
    (c : F.obj B ⟶ P) (e : P ⟶ Q) (c' : F.obj C' ⟶ Q) (t : Q ⟶ F.obj E)
    (h : c ≫ e = F.map i ≫ c') (j : c' ≫ t = F.map g) :
    (F.map l ≫ c) ≫ e ≫ t = F.map (l ≫ i ≫ g) := by
  rw [Category.assoc, ← Category.assoc c, h, Category.assoc, j, F.map_comp, F.map_comp]

private theorem boxLift_generator (r : ℝ≥0) {a b : Plane} (h : b ≤ shiftBirth r a) :
    boxLift k r a ≫ boxGenerator k r h = (single[space Plane]).map (inclusionMap k h) := by
  let j := corner r
  let p := NormedBand.p Plane r
  let q := NormedBand.q Plane r
  let B := openBirth k a
  let g := cornerGenerator k r h
  have : PreservesFiniteColimits (PF[j ≫ q]) :=
    preservesFiniteColimits_pushforward_of_isClosedEmbedding k (f := j ≫ q) .id
  have e := boxLiftDerived_restr k j p q B
  have v := graph_comparison k (j ≫ p) (j ≫ q) B (openBirth k b) g
  let t := (pushforwardPlus k (j ≫ q)).map
      ((rightDerivedFunctorPlusSingleIso (PB[j ≫ p]) 0 B).hom ≫ (single[space Plane]).map g) ≫
    (rightDerivedFunctorPlusSingleIso (PF[j ≫ q]) 0 (openBirth k b)).hom
  have v' : boxLiftDerived k (j ≫ p) (j ≫ q) B ≫ t = (single[space Plane]).map g := v
  have z := paste_corner (single[space Plane]) (boxLiftOrd k r a)
    ((corrSheaf k j p q).app B) g (boxLiftDerived k p q B)
    ((corrRestr k j p q).app (derivedOpenBirth k a)) (boxLiftDerived k (j ≫ p) (j ≫ q) B) t e v'
  exact z.trans (congrArg (single[space Plane]).map (boxLift_corner k r h))

private theorem inclusion_refl (a : Plane) : inclusionMap k (le_refl a) = 𝟙 _ := by
  apply openBirth_hom_ext
  rw [inclusionMap_generator]
  exact ConcreteCategory.congr_hom ((openBirth k a).presheaf.map_id _) _

private theorem boxLift_eq_inv (r : ℝ≥0) (a : Plane) : boxLift k r a = (boxBirthIso k r a).inv := by
  apply (cancel_mono (boxBirthIso k r a).hom).mp
  rw [Iso.inv_hom_id, boxBirthIso_hom, boxLift_generator, inclusion_refl]
  exact (single[space Plane]).map_id _

/-- In translated birth coordinates, a box generator is the degree-zero map of open extensions
induced by inclusion of strict orthants. -/
theorem boxBirthIso_inv_generator (r : ℝ≥0) {a b : Plane} (h : b ≤ fun i => a i + r) :
    (boxBirthIso k r a).inv ≫ boxGenerator k r h =
      (single[space Plane]).map (inclusionMap k h) :=
  (congrArg (· ≫ boxGenerator k r h) (boxLift_eq_inv k r a)).symm.trans (boxLift_generator k r h)

private theorem paste_restr {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D)
    {A B C' E : C} {P Q : D} (l : A ⟶ B) (i : B ⟶ C') (n : A ⟶ E) (m : E ⟶ C')
    (c : F.obj B ⟶ P) (e : P ⟶ Q) (c' : F.obj C' ⟶ Q)
    (h : c ≫ e = F.map i ≫ c') (j : l ≫ i = n ≫ m) :
    (F.map l ≫ c) ≫ e = F.map n ≫ F.map m ≫ c' := by
  rw [Category.assoc, h, ← F.map_comp_assoc, j, F.map_comp, Category.assoc]

private theorem boxLift_restr (a : Plane) {r s : ℝ≥0} (h : r ≤ s) :
    boxLift k s a ≫ (restr k Plane (show (r : ℝ) ≤ s from h)).app (derivedOpenBirth k a) =
      (single[space Plane]).map (inclusionMap k (shift_le a h)) ≫ boxLift k r a := by
  let j := incl Plane (show (r : ℝ) ≤ s from h)
  let p := NormedBand.p Plane s
  let q := NormedBand.q Plane s
  let B := openBirth k a
  exact paste_restr (single[space Plane]) (boxLiftOrd k s a) ((corrSheaf k j p q).app B)
    (inclusionMap k (shift_le a h)) (boxLiftOrd k r a) (boxLiftDerived k p q B)
    ((corrRestr k j p q).app (derivedOpenBirth k a)) (boxLiftDerived k (j ≫ p) (j ≫ q) B)
    (boxLiftDerived_restr k j p q B) (boxLift_restrict k a h)

/-- Restricting the box radius gives the inclusion between the two translated strict births. -/
theorem boxBirthIso_inv_restr (a : Plane) {r s : ℝ≥0} (h : r ≤ s) :
    (boxBirthIso k s a).inv ≫ (restr k Plane (show (r : ℝ) ≤ s from h)).app (derivedOpenBirth k a) =
      (single[space Plane]).map (inclusionMap k (a := fun i => a i + s)
        (b := fun i => a i + r) (fun i => add_le_add_right (show (r : ℝ) ≤ s from h) (a i))) ≫
          (boxBirthIso k r a).inv := by
  exact (congrArg (· ≫ _) (boxLift_eq_inv k s a)).symm.trans
    ((boxLift_restr k a h).trans (congrArg (_ ≫ ·) (boxLift_eq_inv k r a)))

private theorem boxLiftOrd_inclusion (r : ℝ≥0) {a b : Plane} (h : a ≤ b)
    (ht : shiftBirth r a ≤ shiftBirth r b) :
    boxLiftOrd k r b ≫ (PB[p Plane r] ⋙ PF[q Plane r]).map (inclusionMap k h) =
      inclusionMap k ht ≫ boxLiftOrd k r a := by
  let p := NormedBand.p Plane r
  let q := NormedBand.q Plane r
  let i := strictOpen_antitone ht
  let j := strictOpen_antitone h
  let V := strictOpen (shiftBirth r b)
  have eval (x : Plane) : (boxLiftOrd k r x).hom.app _ (openGenerator k (shiftBirth r x)) =
      pullbackUnitRes k p (openBirth k x) (band_le_birth r x) (openGenerator k x) :=
    classify_generator k _ _
  have nat := ConcreteCategory.congr_hom
    (pullbackUnitRes_naturality k p (inclusionMap k h) (band_le_birth r b)) (openGenerator k b)
  have res := ConcreteCategory.congr_hom
    (pullbackUnitRes_map k p (openBirth k a) (band_le_birth r a) (band_le_birth r b)
      ((Opens.map q).monotone i) j) (openGenerator k a)
  have n := ConcreteCategory.congr_hom ((boxLiftOrd k r a).hom.naturality (homOfLE i).op)
    (openGenerator k (shiftBirth r a))
  apply openBirth_hom_ext
  change ((PB[p]).map (inclusionMap k h)).hom.app _ ((boxLiftOrd k r b).hom.app _ _) =
    (boxLiftOrd k r a).hom.app (op V) ((inclusionMap k ht).hom.app _ _)
  rw [inclusionMap_generator, eval]
  change (boxLiftOrd k r a).hom.app (op V) ((openBirth k _).presheaf.map _ _) =
    ((PB[p]).obj (openBirth k a)).presheaf.map _ ((boxLiftOrd k r a).hom.app _ _) at n
  rw [n, eval]
  change (pullbackUnitRes k p (openBirth k a) _) ((inclusionMap k h).hom.app _ _) = _ at nat
  rw [inclusionMap_generator] at nat
  exact nat.symm.trans res.symm

private theorem boxLiftDerived_naturality {X Y Z : TopCat.{0}} (p : X ⟶ Z) (q : X ⟶ Y)
    {A B : Sh[Z]} (f : A ⟶ B) :
    (single[Y]).map ((PB[p] ⋙ PF[q]).map f) ≫ boxLiftDerived k p q B =
      boxLiftDerived k p q A ≫
        (pullbackPlus k p ⋙ pushforwardPlus k q).map ((single[Z]).map f) := by
  rw [← boxLiftDerived_fac, ← boxLiftDerived_fac]
  exact pairedSingleComparison_naturality (PB[p]) (PF[q]) f

private theorem boxLift_inclusion (r : ℝ≥0) {a b : Plane} (h : a ≤ b)
    (ht : shiftBirth r a ≤ shiftBirth r b) :
    boxLift k r b ≫ (T k Plane r).map ((single[space Plane]).map (inclusionMap k h)) =
      (single[space Plane]).map (inclusionMap k ht) ≫ boxLift k r a := by
  exact paste_restr (single[space Plane]) (boxLiftOrd k r b)
    ((PB[p Plane r] ⋙ PF[q Plane r]).map (inclusionMap k h)) (inclusionMap k ht)
    (boxLiftOrd k r a) (boxLiftDerived k (p Plane r) (q Plane r) _)
    ((T k Plane r).map ((single[space Plane]).map (inclusionMap k h)))
    (boxLiftDerived k (p Plane r) (q Plane r) _)
    (boxLiftDerived_naturality k _ _ (inclusionMap k h)).symm (boxLiftOrd_inclusion k r h ht)

private theorem square_of_inverse_lifts {C : Type*} [Category* C]
    {A B U V : C} (i : A ≅ U) (j : B ≅ V) (f : A ⟶ B) (g : U ⟶ V)
    {u : U ⟶ A} {v : V ⟶ B} (hu : u = i.inv) (hv : v = j.inv)
    (h : u ≫ f = g ≫ v) : f ≫ j.hom = i.hom ≫ g := by
  subst u v
  apply (cancel_epi i.inv).mp
  rw [Iso.inv_hom_id_assoc, ← Category.assoc, h, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- Under the two box birth isomorphisms, the band transform of an inclusion of strict
orthants is the inclusion of the two translated strict orthants. -/
theorem boxBirthIso_hom_inclusion (r : ℝ≥0) {a b : Plane} (h : a ≤ b) :
    (T k Plane r).map ((single[space Plane]).map (inclusionMap k h)) ≫ (boxBirthIso k r a).hom =
      (boxBirthIso k r b).hom ≫ (single[space Plane]).map (inclusionMap k
        (a := fun i => b i + r) (b := fun i => a i + r)
        (fun i => add_le_add (h i) (le_refl (r : ℝ)))) := by
  have ht : shiftBirth r a ≤ shiftBirth r b := fun i => add_le_add (h i) (le_refl (r : ℝ))
  exact square_of_inverse_lifts (boxBirthIso k r b) (boxBirthIso k r a)
    ((T k Plane r).map ((single[space Plane]).map (inclusionMap k h)))
    ((single[space Plane]).map (inclusionMap k ht)) (boxLift_eq_inv k r b) (boxLift_eq_inv k r a)
    (boxLift_inclusion k r h ht)

/-! ## Evaluation on the zero band -/

private theorem identity_term {C : Type*} [Category* C] [Abelian C] (F : C) :
    (singlePlusFunctorCompIso (𝟭 C) 0).inv.app F = 𝟙 _ := by
  apply (CochainComplex.Plus.ι C).map_injective
  rw [singlePlusFunctorCompIso_inv_app_ι_map, CategoryTheory.Functor.map_id]
  exact HomologicalComplex.singleMapHomologicalComplex_id_inv_app (ComplexShape.up ℤ) 0 F

private theorem iso_two_ids {C : Type*} [Category* C] {X Y : C} (e : X ≅ Y) :
    e.hom ≫ 𝟙 Y ≫ 𝟙 Y ≫ e.inv = 𝟙 X := by simp

private theorem id_single_comparison {C : Type*} [Category* C] [Abelian C]
    [HasDerivedCategory C] (F : C) :
    (singleFunctorIsoCompQPlus C 0).hom.app F ≫
      DerivedCategory.Plus.Q.map ((singlePlusFunctorCompIso (𝟭 C) 0).inv.app F) ≫
      𝟙 _ ≫ (𝟭 (DerivedCategory.Plus C)).map ((singleFunctorIsoCompQPlus C 0).inv.app F) =
      𝟙 _ := by
  rw [identity_term]
  let e := (singleFunctorIsoCompQPlus C 0).app F
  change e.hom ≫ DerivedCategory.Plus.Q.map (𝟙 (singlePlus 0 F)) ≫ 𝟙 _ ≫ e.inv = 𝟙 _
  have z := (DerivedCategory.Plus.Q (C := C)).map_id (singlePlus 0 F)
  exact (congrArg (fun t => e.hom ≫ t ≫ 𝟙 _ ≫ e.inv) z).trans
    (iso_two_ids e)

private theorem unit_single {X Y : TopCat.{0}} (q : X ⟶ Y) (F : Sh[Y]) :
    (derivedUnit k q).app ((single[Y]).obj F) =
      (single[Y]).map ((TopologicalSheaf.pullbackPushforwardAdjunction Mod q).unit.app F) ≫
        boxLiftDerived k q q F := by
  let u := (TopologicalSheaf.pullbackPushforwardAdjunction Mod q).unit
  let K := singlePlus 0 F
  let C := BandConvolution.corrComparison k q q K
  have h : 𝟙 _ ≫ (derivedUnit k q).app (DerivedCategory.Plus.Q.obj K) =
      DerivedCategory.Plus.Q.map (u.mapCochainComplexPlus.app K) ≫ C :=
    (Category.id_comp _).trans (derivedUnit_app_Q k q K)
  have p := singleRightDerivedComparison_naturality u (derivedUnit k q) F
    (𝟙 (DerivedCategory.Plus.Q.obj K)) C h
  have hi := id_single_comparison F
  exact ((congrArg (· ≫ (derivedUnit k q).app ((single[Y]).obj F)) hi).trans
    (Category.id_comp _)).symm.trans p

section
variable (K : Type) [Ring K] {X Y : TopCat.{0}}
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} K) X)]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} K) Y)]

private def alignedUnit {p q : X ⟶ Y} (e : p = q) :
    𝟭 _ ⟶ pullbackPlus K p ⋙ pushforwardPlus K q :=
  derivedUnit K q ≫
    (Functor.isoWhiskerRight (pullbackPlusCongrIso K e) (pushforwardPlus K q)).inv

private theorem alignedUnit_refl (q : X ⟶ Y) :
    alignedUnit K (rfl : q = q) = derivedUnit K q := by
  simp [alignedUnit]

end

private theorem normalize_iso {C D₀ : Type*} [Category* C] [Category* D₀] {F G : C ⥤ D₀}
    (u : F ≅ G) (n : G ⟶ F) (hn : u.inv = n) (M : C) {A : D₀}
    (i : A ⟶ G.obj M) (l : A ⟶ F.obj M) (h : l = i ≫ n.app M) :
    l ≫ u.hom.app M = i := by
  subst n
  rw [h, Category.assoc, u.inv_hom_id_app, Category.comp_id]

section
variable (K : Type) [Ring K] (E : Type) [NormedAddCommGroup E]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} K) (space E))]

private theorem normalize_radius {A : DerivedCategory.Plus (TopologicalSheaf (ModuleCat.{0} K) (space E))}
    (s : ℝ) (hs : s = 0) [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} K) (D E s))]
    (M : DerivedCategory.Plus (TopologicalSheaf (ModuleCat.{0} K) (space E)))
    (i : A ⟶ M) (l : A ⟶ (pullbackPlus K (p E s) ⋙ pushforwardPlus K (q E s)).obj M)
    (h : l = i ≫ (alignedUnit K (p_eq_q_of_eq_zero E s hs)).app M) :
    l ≫ (T0IsoOfEq K E s hs).hom.app M = i :=
  normalize_iso (T0IsoOfEq K E s hs) (alignedUnit K (p_eq_q_of_eq_zero E s hs))
    rfl M i l h

end

section

-- The unit and its component use the same derived-category instance at the coerced radius.
private theorem fixtureSheafify (X : TopCat.{0}) :
    HasSheafify (Opens.grothendieckTopology X) Mod := inferInstance

attribute [local instance 2200] fixtureSheafify

@[instance_reducible] private noncomputable def fixtureDerived (X : TopCat.{0}) :
    HasDerivedCategory (TopologicalSheaf Mod X) := HasDerivedCategory.standard _

attribute [local instance 2200] fixtureDerived

private theorem diagonal_lift_ord {X : TopCat.{0}} (q : X ⟶ space Plane) {a d : Plane}
    (h : a ≤ d) (i : (Opens.map q).obj (strictOpen d) ≤ (Opens.map q).obj (strictOpen a)) :
    classify k d (F := (PB[q] ⋙ PF[q]).obj (openBirth k a))
      (pullbackUnitRes k q (openBirth k a) i (openGenerator k a)) =
      inclusionMap k h ≫ (TopologicalSheaf.pullbackPushforwardAdjunction Mod q).unit.app
        (openBirth k a) := by
  let u := (TopologicalSheaf.pullbackPushforwardAdjunction Mod q).unit.app (openBirth k a)
  apply openBirth_hom_ext
  refine (classify_generator k d (F := (PB[q] ⋙ PF[q]).obj (openBirth k a)) _).trans ?_
  change pullbackUnitRes k q _ i _ = u.hom.app _ ((inclusionMap k h).hom.app _ _)
  have n := ConcreteCategory.congr_hom (u.hom.naturality (homOfLE (strictOpen_antitone h)).op)
    (openGenerator k a)
  exact n.symm.trans (congrArg (fun v => u.hom.app (op (strictOpen d)) v)
    (inclusionMap_generator k h).symm)

private def liftAlong {X : TopCat.{0}} (p q : X ⟶ space Plane) {a d : Plane}
    (i : (Opens.map q).obj (strictOpen d) ≤ (Opens.map p).obj (strictOpen a)) :
    derivedOpenBirth k d ⟶
      (pullbackPlus k p ⋙ pushforwardPlus k q).obj (derivedOpenBirth k a) :=
  (single[space Plane]).map (classify k d (F := (PB[p] ⋙ PF[q]).obj (openBirth k a))
    (pullbackUnitRes k p (openBirth k a) i (openGenerator k a))) ≫ boxLiftDerived k p q _

private def unitAlong {X Y : TopCat.{0}} {p q : X ⟶ Y} (e : p = q)
    (M : DerivedCategory.Plus Sh[Y]) :
    M ⟶ (pullbackPlus k p ⋙ pushforwardPlus k q).obj M :=
  (alignedUnit k e).app M

private theorem unitAlong_refl {X Y : TopCat.{0}} (q : X ⟶ Y) (M : DerivedCategory.Plus Sh[Y]) :
    unitAlong k (rfl : q = q) M = (derivedUnit k q).app M :=
  NatTrans.congr_app (alignedUnit_refl k q) M

private theorem paste_unit {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D)
    {A B E : C} {Q : D} (l : A ⟶ E) (i : A ⟶ B) (u : B ⟶ E) (c : F.obj E ⟶ Q)
    (v : F.obj B ⟶ Q) (h : l = i ≫ u) (j : v = F.map u ≫ c) :
    F.map l ≫ c = F.map i ≫ v := by
  rw [h, F.map_comp, Category.assoc, ← j]

private theorem liftAlong_unit_refl {X : TopCat.{0}} (q : X ⟶ space Plane) {a d : Plane}
    (h : a ≤ d) (i : (Opens.map q).obj (strictOpen d) ≤ (Opens.map q).obj (strictOpen a)) :
    liftAlong k q q i = (single[space Plane]).map (inclusionMap k h) ≫
      unitAlong k (rfl : q = q) (derivedOpenBirth k a) := by
  let B := openBirth k a
  let l := classify k d (F := (PB[q] ⋙ PF[q]).obj B)
    (pullbackUnitRes k q B i (openGenerator k a))
  let u := (TopologicalSheaf.pullbackPushforwardAdjunction Mod q).unit.app B
  exact paste_unit (single[space Plane]) l (inclusionMap k h) u (boxLiftDerived k q q B)
    (unitAlong k (rfl : q = q) (derivedOpenBirth k a)) (diagonal_lift_ord k q h i)
    ((unitAlong_refl k q _).trans (unit_single k q B))

private theorem fact_at_equal {I C : Type*} [Category* C] (H : I → Prop) (S : I → C)
    {A B : C} (f : ∀ p, H p → (A ⟶ S p)) (q : I) (g : ∀ p, p = q → (B ⟶ S p))
    (m : A ⟶ B) (z : ∀ hq, f q hq = m ≫ g q rfl) (p : I) (e : p = q) (hp : H p) :
    f p hp = m ≫ g p e := by
  subst p
  exact z hp

private theorem liftAlong_unit {X : TopCat.{0}} (p q : X ⟶ space Plane) (e : p = q) {a d : Plane}
    (h : a ≤ d) (i : (Opens.map q).obj (strictOpen d) ≤ (Opens.map p).obj (strictOpen a)) :
    liftAlong k p q i = (single[space Plane]).map (inclusionMap k h) ≫
      unitAlong k e (derivedOpenBirth k a) := by
  let H (p : X ⟶ space Plane) :=
    (Opens.map q).obj (strictOpen d) ≤ (Opens.map p).obj (strictOpen a)
  let S (p : X ⟶ space Plane) :=
    (pullbackPlus k p ⋙ pushforwardPlus k q).obj (derivedOpenBirth k a)
  let f (p : X ⟶ space Plane) (hp : H p) : derivedOpenBirth k d ⟶ S p := liftAlong k p q hp
  let g (p : X ⟶ space Plane) (eq : p = q) : derivedOpenBirth k a ⟶ S p :=
    unitAlong k eq (derivedOpenBirth k a)
  exact fact_at_equal H S f q g ((single[space Plane]).map (inclusionMap k h))
    (liftAlong_unit_refl k q h) p e i

private theorem base_le_shift (a : Plane) (r : ℝ≥0) : a ≤ shiftBirth r a :=
  fun _ => le_add_of_nonneg_right r.coe_nonneg

private theorem boxLift_unit (r : ℝ≥0) (a : Plane) (e : p Plane r = q Plane r) :
    boxLift k r a = (single[space Plane]).map (inclusionMap k (base_le_shift a r)) ≫
      unitAlong k e (derivedOpenBirth k a) :=
  liftAlong_unit k (p Plane r) (q Plane r) e (a := a) (d := shiftBirth r a)
    (base_le_shift a r) (band_le_birth r a)

private theorem boxLift_zero (a : Plane) :
    boxLift k 0 a ≫ (@T0IsoOfEq k _ Plane _ (fixtureDerived k (space Plane))
        ((0 : ℝ≥0) : ℝ) NNReal.coe_zero (fixtureDerived k (D Plane ((0 : ℝ≥0) : ℝ)))).hom.app
      (derivedOpenBirth k a) =
      (single[space Plane]).map (inclusionMap k (base_le_shift a 0)) :=
  @normalize_radius k _ Plane _ (fixtureDerived k (space Plane)) _ ((0 : ℝ≥0) : ℝ)
    NNReal.coe_zero (fixtureDerived k (D Plane ((0 : ℝ≥0) : ℝ)))
    (derivedOpenBirth k a)
    ((single[space Plane]).map (inclusionMap k (base_le_shift a 0))) (boxLift k 0 a)
    (boxLift_unit k 0 a (p_eq_q_of_eq_zero Plane ((0 : ℝ≥0) : ℝ) NNReal.coe_zero))

private def planePointUnit : T k Plane ((0 : ℝ≥0) : ℝ) ≅ 𝟭 _ :=
  @T0IsoOfEq k _ Plane _ (fixtureDerived k (space Plane)) ((0 : ℝ≥0) : ℝ)
    NNReal.coe_zero (fixtureDerived k (D Plane ((0 : ℝ≥0) : ℝ)))

end

private theorem planePointUnit_eq : planePointUnit k = T0Iso k Plane :=
  T0IsoOfEq_zero k Plane

private theorem replace_unit {C : Type*} [Category* C] {F : C ⥤ C}
    {M A : C} (u v : F ≅ 𝟭 C) (hu : u = v) (l l' : A ⟶ F.obj M) (hl : l = l')
    (i : A ⟶ M) (h : l ≫ u.hom.app M = i) : l' ≫ v.hom.app M = i := by
  subst l' v
  exact h

/-- The inverse corner evaluation at zero followed by the diagonal sends the shifted generator
to the inclusion of the strict orthant. -/
theorem boxBirthIso_inv_zero (a : Plane) :
    (boxBirthIso k 0 a).inv ≫ (T0Iso k Plane).hom.app (derivedOpenBirth k a) =
      (single[space Plane]).map (inclusionMap k (a := fun i => a i + (0 : ℝ))
        (fun i => le_of_eq (add_zero (a i)).symm)) :=
  replace_unit (F := T k Plane ((0 : ℝ≥0) : ℝ))
    (A := derivedOpenBirth k (shiftBirth 0 a)) (M := derivedOpenBirth k a)
    (planePointUnit k) (T0Iso k Plane) (planePointUnit_eq k) (boxLift k 0 a)
    (boxBirthIso k 0 a).inv (boxLift_eq_inv k 0 a)
    ((single[space Plane]).map (inclusionMap k (base_le_shift a 0))) (boxLift_zero k a)

end TDA.Sheaf.OrthantBirthFixture
