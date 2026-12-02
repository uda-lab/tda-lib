import TDA.Sheaf.OrthantBoxRelative
import TDA.Sheaf.NormedBandWitness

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
local notation "Sh[" X "]" => TopCat.Sheaf Mod X
local notation "single[" X "]" => DerivedCategory.Plus.singleFunctor Sh[X] 0
local notation "PB[" f "]" => TopCat.Sheaf.pullback Mod f
local notation "PF[" f "]" => TopCat.Sheaf.pushforward Mod f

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
        ((((TopCat.Sheaf.pullbackPushforwardAdjunction Mod l).homEquiv _ _) f).hom.app
          (op V) v) := by
  rw [Adjunction.homEquiv_unit]
  exact ConcreteCategory.congr_hom (f.hom.naturality (homOfLE i).op)
    (((TopCat.Sheaf.pullbackPushforwardAdjunction Mod l).unit.app G).hom.app (op V) v)

private theorem restrict_twice {X : TopCat.{0}} (F : Sh[X]) {U V W : Opens X}
    (i : U ≤ V) (j : V ≤ W) (v : F.presheaf.obj (op W)) :
    F.presheaf.map (homOfLE i).op (F.presheaf.map (homOfLE j).op v) =
      F.presheaf.map (homOfLE (i.trans j)).op v :=
  (ConcreteCategory.congr_hom (F.presheaf.map_comp (homOfLE j).op (homOfLE i).op) v).symm

private theorem corner_adjoint_generator (r : ℝ≥0) {a b : Plane} (h : b ≤ shiftBirth r a) :
    ((((TopCat.Sheaf.pullbackPushforwardAdjunction Mod (corner r ≫ p Plane r)).homEquiv _ _)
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

section
open DerivedCategory
variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  [HasDerivedCategory C] [HasDerivedCategory D] [EnoughInjectives C] [EnoughInjectives D]
omit [EnoughInjectives C] in
private theorem component_Q (A : C) :
    (singleFunctorIsoCompQPlus C 0).app A = singleFunctorIsoQ 0 A := by
  apply Iso.ext
  apply Plus.ι.map_injective
  simp [singleFunctorIsoCompQPlus, singleFunctorIsoQ]
  simp only [Functor.FullyFaithful.ofFullyFaithful]
  exact congrArg (fun m => (Plus.ι.preimage (X := (Plus.singleFunctor C 0).obj A)
    (Y := Plus.Q.obj (singlePlus 0 A)) ((Plus.singleFunctorιIso C 0).hom.app A ≫ m)).hom)
    (Category.comp_id ((DerivedCategory.singleFunctorIsoCompQ C 0).hom.app A))

omit [HasDerivedCategory C] [HasDerivedCategory D] [EnoughInjectives C] [EnoughInjectives D] in
private theorem component_term (F : C ⥤ D) [F.Additive] (A : C) :
    (singlePlusFunctorCompIso F 0).inv.app A =
      ((CochainComplex.Plus.fullyFaithfulι D).preimageIso
        (X := F.mapCochainComplexPlus.obj (singlePlus 0 A)) (Y := singlePlus 0 (F.obj A))
        ((HomologicalComplex.singleMapHomologicalComplex F (ComplexShape.up ℤ) 0).app A)).inv := by
  apply (CochainComplex.Plus.ι D).map_injective
  rw [singlePlusFunctorCompIso_inv_app_ι_map]
  rfl

omit [EnoughInjectives D] in
private theorem comparison_inv_single (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F]
    [PreservesFiniteColimits F] (A : C) :
    (singleRightDerivedFunctorPlusComparison F 0).app A =
      (rightDerivedFunctorPlusSingleIso F 0 A).inv := by
  rw [singleRightDerivedFunctorPlusComparison_app]
  change ((singleFunctorIsoCompQPlus D 0).app (F.obj A)).hom ≫
      Plus.Q.map ((singlePlusFunctorCompIso F 0).inv.app A) ≫
      F.rightDerivedFunctorPlusUnit.app (singlePlus 0 A) ≫
      F.rightDerivedFunctorPlus.map (((singleFunctorIsoCompQPlus C 0).app A).inv) = _
  rw [component_Q, component_Q, component_term]
  simp [rightDerivedFunctorPlusSingleIso, Category.assoc]

end

private theorem graph_comparison {X Y Z : TopCat.{0}} (l : X ⟶ Z) (q : X ⟶ Y)
    [PreservesFiniteColimits (PF[q])] (F : Sh[Z]) (G : Sh[X]) (m : (PB[l]).obj F ⟶ G) :
    boxLiftDerived k l q F ≫ (pushforwardPlus k q).map
        ((rightDerivedFunctorPlusSingleIso (PB[l]) 0 F).hom ≫ (single[X]).map m) ≫
      (rightDerivedFunctorPlusSingleIso (PF[q]) 0 G).hom =
        (single[Y]).map ((PF[q]).map m) := by
  let R := pushforwardPlus k q
  let e := rightDerivedFunctorPlusSingleIso (PB[l]) 0 F
  let a := (singleRightDerivedFunctorPlusComparison (PF[q]) 0).app ((PB[l]).obj F)
  let c := rightDerivedFunctorPlusSingleIso (PF[q]) 0 G
  let s := (single[Y]).map ((PF[q]).map m)
  have hn : s ≫ c.inv = a ≫ R.map ((single[X]).map m) := by
    rw [← comparison_inv_single]
    exact (singleRightDerivedFunctorPlusComparison (PF[q]) 0).naturality m
  have e₁ : boxLiftDerived k l q F = a ≫ R.map e.inv :=
    (boxLiftDerived_fac k l q F).symm.trans
      (congrArg (fun t => a ≫ R.map t) (comparison_inv_single (PB[l]) F))
  rw [e₁, Category.assoc, ← R.map_comp_assoc, e.inv_hom_id_assoc, ← reassoc_of% hn,
    c.inv_hom_id, Category.comp_id]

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

private theorem paste_mapped_square {C D : Type*} [Category* C] [Category* D] (R : C ⥤ D)
    {P Q P' Q' : C} {X Y : D} {u : P ⟶ Q} {v : P' ⟶ Q'} {f : P ⟶ P'} {g : Q ⟶ Q'}
    {e : X ⟶ R.obj P} {e' : Y ⟶ R.obj P'} {n : X ⟶ Y}
    {l : X ⟶ R.obj Q} {m : Y ⟶ R.obj Q'}
    (hl : e ≫ R.map u = l) (hm : e' ≫ R.map v = m)
    (hn : n ≫ e' = e ≫ R.map f) (hf : f ≫ v = u ≫ g) : n ≫ m = l ≫ R.map g := by
  subst l m
  rw [← Category.assoc, hn, Category.assoc, ← R.map_comp, hf, R.map_comp, Category.assoc]

private theorem boxLiftDerived_naturality {X Y Z : TopCat.{0}} (p : X ⟶ Z) (q : X ⟶ Y)
    {A B : Sh[Z]} (f : A ⟶ B) :
    (single[Y]).map ((PB[p] ⋙ PF[q]).map f) ≫ boxLiftDerived k p q B =
      boxLiftDerived k p q A ≫
        (pullbackPlus k p ⋙ pushforwardPlus k q).map ((single[Z]).map f) := by
  let c := singleRightDerivedFunctorPlusComparison (PB[p]) 0
  let d := singleRightDerivedFunctorPlusComparison (PF[q]) 0
  let R := pushforwardPlus k q
  have e : (single[Y]).map ((PB[p] ⋙ PF[q]).map f) ≫ d.app ((PB[p]).obj B) =
      d.app ((PB[p]).obj A) ≫ R.map ((single[X]).map ((PB[p]).map f)) := d.naturality _
  have g : (single[X]).map ((PB[p]).map f) ≫ c.app B =
      c.app A ≫ (pullbackPlus k p).map ((single[Z]).map f) := c.naturality f
  exact paste_mapped_square R (boxLiftDerived_fac k p q A) (boxLiftDerived_fac k p q B) e g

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

end TDA.Sheaf.OrthantBirthFixture
