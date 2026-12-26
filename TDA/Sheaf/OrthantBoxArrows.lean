import TDA.Sheaf.OrthantBoxBand

/-! # Generator arrows from the plane box band to a strict birth -/

noncomputable section

open CategoryTheory Limits Opposite TopCat TopologicalSpace
open scoped NNReal
open TDA.Sheaf.NormedBand

namespace TDA.Sheaf.OrthantBirthFixture

attribute [local instance] HasDerivedCategory.standard

variable (k : Type) [Field k]

set_option quotPrecheck false in
local notation "Mod" => ModuleCat.{0} k

/-- The strict birth open pulls back along the source of the lower-corner section to its
positive diagonal translate. -/
theorem map_corner_p_strictOpen (r : ℝ≥0) (a : Plane) :
    (Opens.map (corner r ≫ p Plane r)).obj (strictOpen a) = strictOpen (fun i => a i + r) := by
  ext y
  exact lower_mem_strictOpen r a y

/-- The map from the lower-corner pullback to a target birth is adjoint to the section one
over the inverse image of the source birth open. -/
def cornerGenerator (r : ℝ≥0) {a b : Plane} (h : b ≤ fun i => a i + r) :
    (TopologicalSheaf.pullback Mod (corner r ≫ p Plane r)).obj (openBirth k a) ⟶ openBirth k b :=
  ((TopologicalSheaf.pullbackPushforwardAdjunction Mod (corner r ≫ p Plane r)).homEquiv _ _).symm
    ((birthImageIsoOpenBirth k a).inv ≫ (birthHomEquiv k a _).symm
      ((openBirth k b).presheaf.map
        (homOfLE ((map_corner_p_strictOpen r a).le.trans (strictOpen_antitone h))).op
        (openGenerator k b)))

private def fromCornerEquiv (r : ℝ≥0) (a : Plane) (F : TopologicalSheaf Mod (space Plane)) :
    ((TopologicalSheaf.pullback Mod (corner r ≫ p Plane r)).obj (openBirth k a) ⟶ F) ≃
      F.presheaf.obj (op ((Opens.map (corner r ≫ p Plane r)).obj (strictOpen a))) :=
  ((TopologicalSheaf.pullbackPushforwardAdjunction Mod (corner r ≫ p Plane r)).homEquiv _ _).trans
    (((birthImageIsoOpenBirth k a).symm.homCongr (Iso.refl _)).trans (birthHomEquiv k a _))

private theorem fromCornerEquiv_comp (r : ℝ≥0) (a : Plane) {F G : TopologicalSheaf Mod (space Plane)}
    (f : (TopologicalSheaf.pullback Mod (corner r ≫ p Plane r)).obj (openBirth k a) ⟶ F)
    (g : F ⟶ G) :
    fromCornerEquiv k r a G (f ≫ g) =
      g.hom.app _ (fromCornerEquiv k r a F f) := by
  let A := TopologicalSheaf.pullbackPushforwardAdjunction Mod (corner r ≫ p Plane r)
  change birthHomEquiv k a _ (((birthImageIsoOpenBirth k a).hom ≫
    A.homEquiv _ _ (f ≫ g)) ≫ 𝟙 _) =
      ((TopologicalSheaf.pushforward Mod (corner r ≫ p Plane r)).map g).hom.app _ (birthHomEquiv k a _
      (((birthImageIsoOpenBirth k a).hom ≫ A.homEquiv _ _ f) ≫ 𝟙 _))
  rw [Category.comp_id, Category.comp_id, Adjunction.homEquiv_naturality_right, ← Category.assoc]
  exact birthHomEquiv_comp k a _ ((TopologicalSheaf.pushforward Mod (corner r ≫ p Plane r)).map g)

private theorem fromCornerEquiv_generator (r : ℝ≥0) {a b : Plane} (h : b ≤ fun i => a i + r) :
    fromCornerEquiv k r a _ (cornerGenerator k r h) =
      (openBirth k b).presheaf.map
        (homOfLE ((map_corner_p_strictOpen r a).le.trans (strictOpen_antitone h))).op
        (openGenerator k b) := by
  let A := TopologicalSheaf.pullbackPushforwardAdjunction Mod (corner r ≫ p Plane r)
  change birthHomEquiv k a _ (((birthImageIsoOpenBirth k a).hom ≫
    (A.homEquiv _ _) ((A.homEquiv _ _).symm _)) ≫ 𝟙 _) = _
  rw [Equiv.apply_symm_apply, Category.comp_id, Iso.hom_inv_id_assoc]
  exact (birthHomEquiv k a _).apply_symm_apply _

/-- On the translated birth itself the adjoint constant-generator map identifies the
ordinary inverse image along the lower-corner translation with the shifted open extension. -/
def cornerPullbackIso (r : ℝ≥0) (a : Plane) :
    (TopologicalSheaf.pullback Mod (corner r ≫ p Plane r)).obj (openBirth k a) ≅
      openBirth k (fun i => a i + r) := by
  let b : Plane := fun i => a i + r
  let f := cornerGenerator k r (a := a) (b := b) le_rfl
  have : IsIso f := by
    apply isIso_of_coyoneda_map_bijective
    intro G
    apply ((fromCornerEquiv k r a G).bijective.of_comp_iff' _).mp
    let e := (birthImageIsoOpenBirth k b).symm.homCongr (Iso.refl G)
    let t := G.presheaf.mapIso (eqToIso (congrArg op (map_corner_p_strictOpen r a).symm))
    let d := (e.trans (birthHomEquiv k b G)).trans t.toLinearEquiv.toEquiv
    convert d.bijective using 1
    funext g
    change fromCornerEquiv k r a G (f ≫ g) = t.hom (birthHomEquiv k b G (e g))
    rw [fromCornerEquiv_comp, show fromCornerEquiv k r a _ f = _ from
      fromCornerEquiv_generator k r (a := a) (b := b) le_rfl]
    have he : birthHomEquiv k b G (e g) = g.hom.app _ (openGenerator k b) := by
      change birthHomEquiv k b G (((birthImageIsoOpenBirth k b).hom ≫ g) ≫ 𝟙 _) = _
      rw [Category.comp_id, birthHomEquiv_comp]
      exact congrArg (g.hom.app (op (strictOpen b))) ((birthHomEquiv k b _).apply_symm_apply _)
    rw [he]
    let i := (homOfLE ((map_corner_p_strictOpen r a).le.trans (strictOpen_antitone
      (show b ≤ b from le_rfl)))).op
    have ht : t.hom = G.presheaf.map i := by
      exact congrArg G.presheaf.map (Subsingleton.elim _ _)
    rw [ht]
    exact ConcreteCategory.congr_hom (g.hom.naturality i) (openGenerator k b)
  exact asIso f

/-- The actual box arrow first evaluates at the lower corner and then applies the
constant-generator map into the target birth. -/
def boxGenerator (r : ℝ≥0) {a b : Plane} (h : b ≤ fun i => a i + r) :
    (T k Plane r).obj (derivedOpenBirth k a) ⟶ derivedOpenBirth k b := by
  let l := corner r ≫ p Plane r
  let idp := corner r ≫ q Plane r
  let single := DerivedCategory.Plus.singleFunctor (TopologicalSheaf Mod (space Plane)) 0
  letI := pullback_additive k l
  letI := pullback_preservesFiniteLimits k l
  letI := (TopologicalSheaf.pullbackPushforwardAdjunction Mod l).leftAdjoint_preservesColimits
  letI := pushforward_additive k idp
  letI := (TopologicalSheaf.pullbackPushforwardAdjunction Mod idp).rightAdjoint_preservesLimits
  let g := (rightDerivedFunctorPlusSingleIso (TopologicalSheaf.pullback Mod l) 0
    (openBirth k a)).hom ≫ single.map (cornerGenerator k r h)
  have : PreservesFiniteColimits (TopologicalSheaf.pushforward Mod idp) :=
    preservesFiniteColimits_pushforward_of_isClosedEmbedding k (f := idp) .id
  exact cornerEvaluation k r a ≫ (pushforwardPlus k idp).map g ≫
    (rightDerivedFunctorPlusSingleIso (TopologicalSheaf.pushforward Mod idp) 0 (openBirth k b)).hom

/-- At the sup-norm bound the two component arrows exist in the bounded-below derived
category of Euclidean sheaves. -/
def boxGeneratorPair (r : ℝ≥0) {a b : Plane} (h : ‖a - b‖ ≤ (r : ℝ)) :
    ((T k Plane r).obj (derivedOpenBirth k a) ⟶ derivedOpenBirth k b) ×
      ((T k Plane r).obj (derivedOpenBirth k b) ⟶ derivedOpenBirth k a) := by
  have hb (i : Fin 2) : -(r : ℝ) ≤ a i - b i ∧ a i - b i ≤ (r : ℝ) := by
    simpa only [Pi.sub_apply, Real.norm_eq_abs, abs_le] using
      (pi_norm_le_iff_of_nonneg r.coe_nonneg).mp h i
  exact ⟨boxGenerator k r (fun i => by linarith [(hb i).1]),
    boxGenerator k r (fun i => by linarith [(hb i).2])⟩

end TDA.Sheaf.OrthantBirthFixture
