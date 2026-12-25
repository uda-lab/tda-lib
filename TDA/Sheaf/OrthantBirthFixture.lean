import TDA.Persistence.HookMatching
import TDA.Sheaf.OrthantLocalization
import TDA.Sheaf.LocallyClosedConstant
import Mathlib.Topology.Sheaves.Skyscraper

/-! # Principal births and their Euclidean sheaves on the coordinate plane -/

noncomputable section

open CategoryTheory Limits Opposite TopCat TopCat.Presheaf TopologicalSpace Topology Set
open TDA.Persistence TDA.Persistence.HookMatching TDA.Sheaf.OrthantSheaf
open scoped NNReal TDA.Persistence

namespace TDA.Sheaf.OrthantBirthFixture

variable (k : Type) [Field k]

/-- Two plane up-sets admit a coordinate witness exactly at the sup-norm bound on their births. -/
theorem coordinateWitness_iff (a b : Fin 2 → ℝ) (r : ℝ≥0) :
    Nonempty (CoordinateInterleaving r (HookInfinity.module (R := k) a)
      (HookInfinity.module (R := k) b)) ↔ ‖a - b‖ ≤ (r : ℝ) := by
  rw [pi_norm_le_iff_of_nonneg r.coe_nonneg]
  constructor
  · rintro ⟨w⟩
    have one := principalHookCoefficient_composite r w.φ w.ψ
    rw [w.φ_ψ, principalHookCoefficient_transition] at one
    have hf : w.φ ≠ 0 := (principalHookCoefficient_ne_zero_iff _ _).mp fun h => by
      simp [h] at one
    have hg : w.ψ ≠ 0 := (principalHookCoefficient_ne_zero_iff _ _).mp fun h => by
      simp [h] at one
    intro i
    rw [Pi.sub_apply, Real.norm_eq_abs, abs_le]
    constructor <;> linarith [nonzero_principalHook_map_birth_bound r w.φ hf i,
      nonzero_principalHook_map_birth_bound r w.ψ hg i]
  · intro h
    have bounds (i : Fin 2) : -(r : ℝ) ≤ a i - b i ∧ a i - b i ≤ (r : ℝ) := by
      simpa only [Pi.sub_apply, Real.norm_eq_abs, abs_le] using h i
    exact ⟨principalHookInterleavingOfBirthClose r
      (fun i => by linarith [(bounds i).1]) (fun i => by linarith [(bounds i).2])⟩

/-- The two diagonal births have threshold one, including the endpoint. -/
theorem zero_one_coordinateWitness_iff (r : ℝ≥0) :
    Nonempty (CoordinateInterleaving r (HookInfinity.module (R := k) (0 : Fin 2 → ℝ))
      (HookInfinity.module (R := k) 1)) ↔ (1 : ℝ) ≤ r := by
  rw [coordinateWitness_iff, zero_sub, norm_neg]
  simp

/-- The coordinate plane with its Euclidean topology. -/
abbrev Plane := Fin 2 → ℝ

/-- Identity on points from the Euclidean plane to the upper-orthant topology. -/
def toOrthantSpace : TopCat.of Plane ⟶ orthantSpace 2 :=
  TopCat.ofHom ⟨WithOrthant.toOrthant, by
    rw [continuous_def]
    intro V hV
    exact ((isOpen_ofOrthant_preimage_iff (WithOrthant.toOrthant ⁻¹' V)).mp hV).2⟩

/-- The strict Euclidean orthant at the birth. -/
def strictOpen (a : Plane) : Opens (TopCat.of Plane) := (Opens.map toOrthantSpace).obj (orthant a)

/-- Points on any coordinate face are excluded from the strict orthant. -/
theorem mem_strictOpen (a x : Plane) : x ∈ strictOpen a ↔ ∀ i, a i < x i := Iff.rfl

/-- The closed support of the strict orthant extends to the coordinate faces. -/
theorem closure_strictOpen (a : Plane) : closure (strictOpen a : Set Plane) = Ici a := by
  have e : (strictOpen a : Set Plane) = univ.pi (fun i => Ioi (a i)) := by
    ext x
    exact ⟨fun h i _ => h i, fun h i => h i trivial⟩
  rw [e, closure_pi_set]
  ext x
  simp [closure_Ioi, Pi.le_def]

set_option quotPrecheck false in
local notation "Mod" => ModuleCat.{0} k

/-- The actual inverse image of the orthant sheaf of a principal up-set module. -/
def birthImage (a : Plane) : TopologicalSheaf Mod (TopCat.of Plane) :=
  (TopologicalSheaf.pullback Mod toOrthantSpace).obj
    (((orthantBasis 2).Q Mod).obj (HookInfinity.module (R := k) a))

/-- The birth generator represents sections over the strict Euclidean orthant. -/
def birthHomEquiv (a : Plane) (F : TopologicalSheaf Mod (TopCat.of Plane)) :
    (birthImage k a ⟶ F) ≃ F.presheaf.obj (op (strictOpen a)) :=
  ((TopologicalSheaf.pullbackPushforwardAdjunction Mod toOrthantSpace).homEquiv _ _).trans
    ((((orthantBasis 2).adjunction Mod).homEquiv _ _).trans (HookInfinity.homEquivFiber a _))

/-- Postcomposition acts by the map of sections over the birth orthant. -/
theorem birthHomEquiv_comp (a : Plane) {F G : TopologicalSheaf Mod (TopCat.of Plane)}
    (f : birthImage k a ⟶ F) (g : F ⟶ G) :
    birthHomEquiv k a G (f ≫ g) = g.hom.app (op (strictOpen a)) (birthHomEquiv k a F f) := by
  rfl

/-- The strict orthant carries the constant scalar sheaf, extended by zero over the plane. -/
def openBirth (a : Plane) : TopologicalSheaf Mod (TopCat.of Plane) :=
  extensionByZero k (strictOpen a).isOpenEmbedding
    (locallyConstantScalarSheaf k (TopCat.of (strictOpen a)))

/-- The stalk of the open extension at an interior point is the scalar module. -/
def openBirthStalkIso (a x : Plane) (hx : x ∈ strictOpen a) :
    (openBirth k a).presheaf.stalk x ≅ ModuleCat.of k k :=
  stalkExtensionByZeroIso k (strictOpen a).isOpenEmbedding _ ⟨x, hx⟩ ≪≫
    locallyConstantScalarStalkIso k _

/-- The stalk vanishes when any coordinate is at or below its birth. -/
theorem isZero_openBirth_stalk (a x : Plane) (hx : x ∉ strictOpen a) :
    IsZero ((openBirth k a).presheaf.stalk x) :=
  isZero_stalk_extensionByZero k (strictOpen a).isOpenEmbedding _
    (by rintro ⟨y, rfl⟩; exact hx y.property)

/-- The stalks are nonzero exactly on the strict orthant. -/
theorem nonzero_stalk_locus (a : Plane) :
    {x : Plane | ¬ IsZero ((openBirth k a).presheaf.stalk x)} = strictOpen a := by
  ext x
  constructor
  · intro h
    by_contra hx
    exact h (isZero_openBirth_stalk k a x hx)
  · intro hx hz
    exact zero_ne_one ((ModuleCat.subsingleton_of_isZero
      (hz.of_iso (openBirthStalkIso k a x hx).symm)).elim (0 : k) 1)

/-- The closed support of the extension by zero is the closed orthant. -/
theorem closedSupport_openBirth (a : Plane) :
    closure {x : Plane | ¬ IsZero ((openBirth k a).presheaf.stalk x)} = Ici a := by
  rw [nonzero_stalk_locus, closure_strictOpen]

/-- The constant generator over the entire strict orthant. -/
def openGenerator (a : Plane) : (openBirth k a).presheaf.obj (op (strictOpen a)) :=
  ⟨LocallyConstant.const _ 1, fun x hx ho => (ho ⟨⟨x, hx⟩, rfl⟩).elim⟩

/-- Evaluation at an interior point takes the germ of the constant generator to one. -/
theorem openBirthStalkIso_generator (a x : Plane) (hx : x ∈ strictOpen a) :
    (openBirthStalkIso k a x hx).hom
      ((openBirth k a).presheaf.germ (strictOpen a) x hx (openGenerator k a)) = 1 := by
  let j := (strictOpen a).inclusion'
  let F := locallyConstantScalarSheaf k (TopCat.of (strictOpen a))
  let y : strictOpen a := ⟨x, hx⟩
  let inc := extensionByZeroInclusion k (strictOpen a).isOpenEmbedding F
  have h₁ := stalkFunctor_map_germ_apply (strictOpen a) x hx inc.hom (openGenerator k a)
  have h₂ := ConcreteCategory.congr_hom (stalkPushforward_germ Mod j F.presheaf
    (strictOpen a) y hx) ((inc.hom.app (op (strictOpen a))) (openGenerator k a))
  have h₃ := ConcreteCategory.congr_hom (germ_locallyConstantScalarStalkIso k
    ((Opens.map j).obj (strictOpen a)) y hx)
    ((inc.hom.app (op (strictOpen a))) (openGenerator k a))
  change (locallyConstantScalarStalkIso (X := TopCat.of (strictOpen a)) k y).hom
    (F.presheaf.stalkPushforward Mod j y
    (((stalkFunctor Mod x).map inc.hom) (_))) = 1
  erw [h₁]
  exact (congrArg (locallyConstantScalarStalkIso (X := TopCat.of (strictOpen a)) k y).hom
    h₂).trans h₃

/-- The map classifying the section one over the birth open. -/
def birthComparison (a : Plane) : birthImage k a ⟶ openBirth k a :=
  (birthHomEquiv k a _).symm (openGenerator k a)

open scoped Classical
open StalkSkyscraperPresheafAdjunctionAuxs

private def skyHomEquiv (F : TopologicalSheaf Mod (TopCat.of Plane)) (x : Plane) (N : Mod) :
    (F.presheaf.stalk x ⟶ N) ≃
      (F ⟶ TopologicalSheaf.ofMathlib ((skyscraperSheafFunctor (X := TopCat.of Plane) x).obj N)) where
  toFun f := ObjectProperty.homMk
    (toSkyscraperPresheaf (X := TopCat.of Plane) (𝓕 := F.presheaf) x f)
  invFun g := fromStalk (X := TopCat.of Plane) (𝓕 := F.presheaf) (c := N) x g.hom
  left_inv f := fromStalk_to_skyscraper (X := TopCat.of Plane) (𝓕 := F.presheaf) x f
  right_inv g := CategoryTheory.Sheaf.hom_ext
    (to_skyscraper_fromStalk (X := TopCat.of Plane) (𝓕 := F.presheaf)
    (c := N) x g.hom)

set_option backward.isDefEq.respectTransparency false in
private theorem skyHomEquiv_natural {F G : TopologicalSheaf Mod (TopCat.of Plane)} (f : F ⟶ G)
    (x : Plane) {N : Mod} (g : G.presheaf.stalk x ⟶ N) :
    skyHomEquiv k F x N (((stalkFunctor Mod x).map f.hom) ≫ g) = f ≫ skyHomEquiv k G x N g := by
  apply CategoryTheory.Sheaf.hom_ext
  ext U : 2
  change (toSkyscraperPresheaf (X := TopCat.of Plane) (𝓕 := F.presheaf) x _).app U =
    f.hom.app U ≫ (toSkyscraperPresheaf (X := TopCat.of Plane) (𝓕 := G.presheaf) x g).app U
  by_cases h : x ∈ U.unop
  · simp only [toSkyscraperPresheaf_app, dite_eq_left h, Category.assoc,
      stalkFunctor_map_germ_assoc]
  · apply ((ite_eq_right h).symm.ndrec terminalIsTerminal).hom_ext

private theorem generatorEval_bijective (a x : Plane) (hx : x ∈ strictOpen a) (N : Mod) :
    Function.Bijective fun f : (openBirth k a).presheaf.stalk x ⟶ N =>
      f ((openBirth k a).presheaf.germ (strictOpen a) x hx (openGenerator k a)) := by
  let e := openBirthStalkIso k a x hx
  let g := (openBirth k a).presheaf.germ (strictOpen a) x hx (openGenerator k a)
  have he : e.inv 1 = g := by
    rw [← openBirthStalkIso_generator k a x hx]
    exact e.toLinearEquiv.symm_apply_apply g
  let d := (e.homCongr (Iso.refl N)).trans
    (ModuleCat.homEquiv.trans (LinearMap.ringLmapEquivSelf k k N).toEquiv)
  convert d.bijective using 1
  funext f
  change f g = f (e.inv 1)
  rw [he]

set_option backward.isDefEq.respectTransparency false in
private theorem skyGenerator_bijective (a x : Plane) (N : Mod) :
    Function.Bijective fun f : (openBirth k a).presheaf.stalk x ⟶ N =>
      ((skyHomEquiv k (openBirth k a) x N f).hom.app (op (strictOpen a)))
        (openGenerator k a) := by
  by_cases h : x ∈ strictOpen a
  · let e : (skyscraperPresheaf (X := TopCat.of Plane) x N).obj (op (strictOpen a)) ≅ N :=
      eqToIso (ite_eq_left h)
    apply (e.toLinearEquiv.bijective.of_comp_iff' _).mp
    convert generatorEval_bijective k a x h N using 1
    funext f
    change e.hom ((toSkyscraperPresheaf (X := TopCat.of Plane)
      (𝓕 := (openBirth k a).presheaf) x f).app
      (op (strictOpen a)) (openGenerator k a)) = _
    simp only [toSkyscraperPresheaf_app, unop_op, dite_eq_left h]
    change e.hom (e.inv _) = _
    exact e.toLinearEquiv.apply_symm_apply _
  · have hz : IsZero ((skyscraperPresheaf (X := TopCat.of Plane) x N).obj
        (op (strictOpen a))) := by
      change IsZero (if x ∈ strictOpen a then N else ⊤_ Mod)
      rw [ite_eq_right h]
      exact terminalIsTerminal.isZero
    exact ⟨fun _ _ _ => (isZero_openBirth_stalk k a x h).eq_of_src _ _,
      fun _ => ⟨0, (ModuleCat.subsingleton_of_isZero hz).elim _ _⟩⟩

/-- The inverse image of the principal birth is the strict open extension by zero.
The comparison takes the birth generator to the constant section one. -/
def birthImageIsoOpenBirth (a : Plane) : birthImage k a ≅ openBirth k a := by
  let f := birthComparison k a
  have hf : ∀ x, IsIso ((stalkFunctor Mod x).map f.hom) := by
    intro x
    apply isIso_of_coyoneda_map_bijective
    intro N
    let e := (skyHomEquiv k (birthImage k a) x N).trans (birthHomEquiv k a _)
    apply (e.bijective.of_comp_iff' _).mp
    change Function.Bijective (fun g : (openBirth k a).presheaf.stalk x ⟶ N =>
      birthHomEquiv k a _ (skyHomEquiv k _ x N (_ ≫ g)))
    convert skyGenerator_bijective k a x N using 1
    funext g
    rw [skyHomEquiv_natural, birthHomEquiv_comp]
    simp [f, birthComparison]
  exact @asIso _ _ _ _ f (TopCat.Presheaf.isIso_of_stalkFunctor_map_iso f)

/-- A later principal birth lies in an earlier strict orthant. -/
theorem strictOpen_antitone : Antitone strictOpen :=
  fun _ _ h _ hx i => lt_of_le_of_lt (h i) (hx i)

/-- The morphism of open extensions induced by inclusion sends the birth generator
to the restriction of the constant generator of the larger open. -/
def inclusionMap {a b : Plane} (h : b ≤ a) : openBirth k a ⟶ openBirth k b :=
  (birthImageIsoOpenBirth k a).inv ≫ (birthHomEquiv k a _).symm
    ((openBirth k b).presheaf.map (homOfLE (strictOpen_antitone h)).op (openGenerator k b))

/-- The component on the smaller birth open takes one to one. -/
theorem inclusionMap_generator {a b : Plane} (h : b ≤ a) :
    (inclusionMap k h).hom.app (op (strictOpen a)) (openGenerator k a) =
      (openBirth k b).presheaf.map (homOfLE (strictOpen_antitone h)).op (openGenerator k b) := by
  have h₁ : birthHomEquiv k a _ (birthImageIsoOpenBirth k a).hom = openGenerator k a :=
    (birthHomEquiv k a _).apply_symm_apply _
  rw [← h₁, ← birthHomEquiv_comp, inclusionMap, Iso.hom_inv_id_assoc, Equiv.apply_symm_apply]

/-- A morphism from the open birth is determined by the image of its generator. -/
theorem openBirth_hom_ext (a : Plane) {F : TopologicalSheaf Mod (TopCat.of Plane)}
    {f g : openBirth k a ⟶ F}
    (h : f.hom.app (op (strictOpen a)) (openGenerator k a) =
      g.hom.app (op (strictOpen a)) (openGenerator k a)) : f = g := by
  apply (cancel_epi (birthImageIsoOpenBirth k a).hom).mp
  apply (birthHomEquiv k a _).injective
  have e : birthHomEquiv k a _ (birthImageIsoOpenBirth k a).hom = openGenerator k a :=
    (birthHomEquiv k a _).apply_symm_apply _
  rw [birthHomEquiv_comp, birthHomEquiv_comp, e]
  exact h

/-- Successive inclusions of birth opens preserve the same generator. -/
theorem inclusionMap_comp {a b c : Plane} (h : b ≤ a) (j : c ≤ b) :
    inclusionMap k h ≫ inclusionMap k j = inclusionMap k (j.trans h) := by
  apply openBirth_hom_ext
  change (inclusionMap k j).hom.app _ ((inclusionMap k h).hom.app _ _) = _
  rw [inclusionMap_generator, inclusionMap_generator]
  have e := ConcreteCategory.congr_hom
    ((inclusionMap k j).hom.naturality (homOfLE (strictOpen_antitone h)).op) (openGenerator k b)
  change (inclusionMap k j).hom.app _ ((openBirth k b).presheaf.map _ (openGenerator k b)) =
    (openBirth k c).presheaf.map _ ((inclusionMap k j).hom.app _ _) at e
  rw [e, inclusionMap_generator]
  exact (ConcreteCategory.congr_hom ((openBirth k c).presheaf.map_comp
    (homOfLE (strictOpen_antitone j)).op (homOfLE (strictOpen_antitone h)).op)
    (openGenerator k c)).symm

/-- The generator-preserving inclusion of the open extension in the scalar sheaf. -/
def intoScalar (a : Plane) :
    openBirth k a ⟶ locallyConstantScalarSheaf k (TopCat.of Plane) :=
  (birthImageIsoOpenBirth k a).inv ≫ (birthHomEquiv k a _).symm (LocallyConstant.const _ 1)

/-- The inclusion sends the section one to the constant function one. -/
theorem intoScalar_generator (a : Plane) :
    (intoScalar k a).hom.app (op (strictOpen a)) (openGenerator k a) =
      LocallyConstant.const _ 1 := by
  have h : birthHomEquiv k a _ (birthImageIsoOpenBirth k a).hom = openGenerator k a :=
    (birthHomEquiv k a _).apply_symm_apply _
  rw [← h, ← birthHomEquiv_comp, intoScalar, Iso.hom_inv_id_assoc]
  exact (birthHomEquiv k a _).apply_symm_apply _

set_option backward.isDefEq.respectTransparency false in
/-- Inside the birth orthant, taking germs of the scalar inclusion identifies both stalks. -/
theorem isIso_stalk_intoScalar (a x : Plane) (hx : x ∈ strictOpen a) :
    IsIso ((stalkFunctor Mod x).map (intoScalar k a).hom) := by
  let e := locallyConstantScalarStalkIso (X := TopCat.of Plane) k x
  have h : (stalkFunctor Mod x).map (intoScalar k a).hom ≫ e.hom =
      (openBirthStalkIso k a x hx).hom := by
    apply (generatorEval_bijective k a x hx _).injective
    change e.hom (((stalkFunctor Mod x).map (intoScalar k a).hom)
      ((openBirth k a).presheaf.germ _ x hx (openGenerator k a))) =
        (openBirthStalkIso k a x hx).hom
          ((openBirth k a).presheaf.germ _ x hx (openGenerator k a))
    rw [openBirthStalkIso_generator, stalkFunctor_map_germ_apply, intoScalar_generator]
    exact ConcreteCategory.congr_hom
      (germ_locallyConstantScalarStalkIso (X := TopCat.of Plane) k (strictOpen a) x hx) _
  have : IsIso e.hom := e.isIso_hom
  exact IsIso.of_isIso_fac_right h

/-- Extension by zero embeds in the plane scalar sheaf. -/
instance intoScalar_mono (a : Plane) : Mono (intoScalar k a) := by
  apply (TopCat.Presheaf.mono_iff_stalk_mono _).2
  intro x
  by_cases hx : x ∈ strictOpen a
  · have := isIso_stalk_intoScalar k a x hx
    infer_instance
  · exact ⟨fun f g _ => (isZero_openBirth_stalk k a x hx).eq_of_tgt f g⟩

private theorem preconnected_strictOpen (a : Plane) : PreconnectedSpace (strictOpen a) := by
  apply isPreconnected_iff_preconnectedSpace.mp
  have e : (strictOpen a : Set Plane) = univ.pi (fun i => Ioi (a i)) := by
    ext x
    exact ⟨fun h i _ => h i, fun h i => h i trivial⟩
  rw [e]
  exact (convex_pi fun i _ => convex_Ioi (𝕜 := ℝ) (a i)).isPreconnected

/-- Every inclusion of strict birth opens is nonzero on extension by zero. -/
theorem inclusionMap_ne_zero {a b : Plane} (h : b ≤ a) : inclusionMap k h ≠ 0 := by
  intro z
  have he := inclusionMap_generator k h
  rw [z] at he
  let x : Plane := fun i => a i + 1
  have hx : x ∈ strictOpen a := fun i => lt_add_one (a i)
  let v : (Opens.map (strictOpen b).inclusion').obj (strictOpen a) :=
    ⟨⟨x, strictOpen_antitone h hx⟩, hx⟩
  let eval (t : (openBirth k b).presheaf.obj (op (strictOpen a))) : k :=
    (show LocallyConstant _ k from t.val) v
  exact zero_ne_one (congrArg eval he)

/-- A nonzero sheaf morphism between two open births exists exactly when the source open
is contained in the target open. -/
theorem exists_nonzero_hom_iff (a b : Plane) :
    (∃ f : openBirth k a ⟶ openBirth k b, f ≠ 0) ↔ b ≤ a := by
  constructor
  · rintro ⟨f, hf⟩
    have hsub : strictOpen a ≤ strictOpen b := by
      intro x hx
      by_contra hxb
      let U := strictOpen a
      let G := locallyConstantScalarSheaf k (TopCat.of Plane)
      let v := f.hom.app (op U) (openGenerator k a)
      let s : LocallyConstant U k := (intoScalar k b).hom.app (op U) v
      have hv : (openBirth k b).presheaf.germ U x hx v = 0 :=
        (ModuleCat.subsingleton_of_isZero (isZero_openBirth_stalk k b x hxb)).elim _ _
      have hsx : s ⟨x, hx⟩ = 0 := by
        have e := ConcreteCategory.congr_hom (germ_locallyConstantScalarStalkIso k U x hx) s
        change (locallyConstantScalarStalkIso (X := TopCat.of Plane) k x).hom
          (G.presheaf.germ U x hx s) = s ⟨x, hx⟩ at e
        rw [← e]
        change (locallyConstantScalarStalkIso (X := TopCat.of Plane) k x).hom
          (G.presheaf.germ U x hx ((intoScalar k b).hom.app (op U) v)) = 0
        rw [← stalkFunctor_map_germ_apply, hv]
        let m := (stalkFunctor Mod x).map (intoScalar k b).hom
        let d := (locallyConstantScalarStalkIso (X := TopCat.of Plane) k x).hom
        exact (congrArg d m.hom.map_zero).trans d.hom.map_zero
      let : PreconnectedSpace U := preconnected_strictOpen a
      have hs : s = 0 := LocallyConstant.ext fun z =>
        (s.apply_eq_of_preconnectedSpace z ⟨x, hx⟩).trans hsx
      have hg : f ≫ intoScalar k b = 0 := openBirth_hom_ext k a hs
      exact hf ((cancel_mono (intoScalar k b)).mp (by simpa using hg))
    have h := closure_mono (show (strictOpen a : Set Plane) ⊆ strictOpen b from hsub)
    rw [closure_strictOpen, closure_strictOpen] at h
    exact h (mem_Ici.mpr (le_refl a))
  · exact fun h => ⟨inclusionMap k h, inclusionMap_ne_zero k h⟩

end TDA.Sheaf.OrthantBirthFixture
