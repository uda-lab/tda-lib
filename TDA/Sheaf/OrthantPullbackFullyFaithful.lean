import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
import TDA.Sheaf.ClosedBoxCornerImage
import TDA.Sheaf.StalkPullback
import Mathlib.Analysis.Convex.Topology

/-! # Full faithfulness of Euclidean inverse image from the orthant topology -/

noncomputable section

open CategoryTheory Limits Set TopCat DerivedCategory
open TDA.Persistence TDA.Sheaf.OrthantSheaf

namespace TDA.Sheaf

open CategoryTheory TopCat TopologicalSpace Opposite Set

variable {X Y : TopCat.{0}} (k : Type) [Ring k] (f : X ⟶ Y)
  (F : TopologicalSheaf (ModuleCat.{0} k) Y)

/-- Transport the germ of a section of an inverse image to a fixed stalk
that generalizes the images of all points in a parameter space. -/
def germAtGeneralization {S : Type} (g : S → X) (z : Y) (h : ∀ t, z ⤳ f (g t))
    {U : Opens X} (hg : ∀ t, g t ∈ U)
    (s : ((TopologicalSheaf.pullback _ f).obj F).presheaf.obj (op U)) (t : S) :
    F.presheaf.stalk z :=
  F.presheaf.stalkSpecializes (h t) ((stalkPullbackSheafIso k f F (g t)).inv
    (((TopologicalSheaf.pullback _ f).obj F).presheaf.germ U (g t) (hg t) s))

/-- Along a continuous family of points specializing from a fixed point,
the germ of a section, transported to that point, is locally constant. -/
theorem isLocallyConstant_germAtGeneralization {S : Type} [TopologicalSpace S]
    (g : S → X) (cg : Continuous g) (z : Y) (h : ∀ t, z ⤳ f (g t)) {U : Opens X}
    (hg : ∀ t, g t ∈ U) (s : ((TopologicalSheaf.pullback _ f).obj F).presheaf.obj (op U)) :
    IsLocallyConstant (germAtGeneralization k f F g z h hg s) := by
  rw [IsLocallyConstant.iff_exists_open]
  intro t
  obtain ⟨O, ho, σ, N, hn, hnu, hno, e⟩ := exists_pullback_section_representative k f F s (hg t)
  have hOz := (h t).mem_open O.isOpen ho
  have he (u : S) (hu : g u ∈ N) :
      germAtGeneralization k f F g z h hg s u = F.presheaf.germ O z hOz σ := by
    have eq := congrArg (((TopologicalSheaf.pullback _ f).obj F).presheaf.germ N (g u) hu) e
    erw [TopCat.Presheaf.germ_res_apply, TopCat.Presheaf.germ_res_apply] at eq
    have rep := (stalkPullbackSheafIso_unit k f F O (g u) (hno hu) σ).trans eq
    unfold germAtGeneralization
    rw [← rep, Iso.hom_inv_id_apply]
    exact ConcreteCategory.congr_hom (TopCat.Presheaf.germ_stalkSpecializes F.presheaf
      (hno hu) (h u)) σ
  exact ⟨g ⁻¹' (N : Set X), N.isOpen.preimage cg, hn, fun u hu => (he u hu).trans (he t hn).symm⟩

end TDA.Sheaf

namespace TDA.Sheaf.EuclideanOrthantImage

open CategoryTheory TopCat TopologicalSpace Opposite Set OrthantSheaf
open scoped Topology

variable (n : ℕ) (k : Type) [Ring k]

/-- A section of an inverse image on an upper open propagates zero germs upwards. -/
theorem germ_eq_zero_of_le (F : TopologicalSheaf (ModuleCat.{0} k) (orthantSpace n))
    (U : Opens (orthantSpace n))
    (s : ((TopologicalSheaf.pullback _ (toOrthant n)).obj F).presheaf.obj
      (op ((Opens.map (toOrthant n)).obj U)))
    {x z : Fin n → ℝ} (h : x ≤ z) (hx : toOrthant n x ∈ U)
    (hs : ((TopologicalSheaf.pullback _ (toOrthant n)).obj F).presheaf.germ
      ((Opens.map (toOrthant n)).obj U) x hx s = 0) :
    ((TopologicalSheaf.pullback _ (toOrthant n)).obj F).presheaf.germ
      ((Opens.map (toOrthant n)).obj U) z (isUpperSet_opens U h hx) s = 0 := by
  let g : Icc x z → TopCat.of (Fin n → ℝ) := Subtype.val
  have hpre : PreconnectedSpace (Icc x z) :=
    Subtype.preconnectedSpace ((convex_Icc (𝕜 := ℝ) x z).isPreconnected)
  have h' : ∀ t : Icc x z, toOrthant n z ⤳ toOrthant n (g t) :=
    fun t => ClosedBoxConvolution.specializes_toOrthant n t.2.2
  have hg : ∀ t, g t ∈ (Opens.map (toOrthant n)).obj U :=
    fun t => isUpperSet_opens U t.2.1 hx
  have lc := isLocallyConstant_germAtGeneralization k (toOrthant n) F g continuous_subtype_val
    (toOrthant n z) h' hg s
  have e := lc.apply_eq_of_preconnectedSpace (⟨x, le_rfl, h⟩ : Icc x z) (⟨z, h, le_rfl⟩ : Icc x z)
  let j := stalkPullbackSheafIso k (toOrthant n) F z
  apply j.toLinearEquiv.symm.injective
  change j.inv _ = j.inv 0
  unfold germAtGeneralization at e
  change _ = F.presheaf.stalkSpecializes (specializes_rfl (x := toOrthant n z)) (j.inv _) at e
  rw [TopCat.Presheaf.stalkSpecializes_refl, ModuleCat.id_apply] at e
  rw [← e]
  change F.presheaf.stalkSpecializes _ ((stalkPullbackSheafIso k (toOrthant n) F x).inv _) = _
  rw [hs]
  let G := (TopologicalSheaf.pullback (ModuleCat.{0} k) (toOrthant n)).obj F
  let ix : G.presheaf.stalk x ⟶ F.presheaf.stalk (toOrthant n x) :=
    (stalkPullbackSheafIso k (toOrthant n) F x).inv
  let iz : G.presheaf.stalk z ⟶ F.presheaf.stalk (toOrthant n z) := j.inv
  let specialize := F.presheaf.stalkSpecializes (h' ⟨x, le_rfl, h⟩)
  change specialize.hom (ix.hom 0) = iz.hom 0
  rw [ix.hom.map_zero, iz.hom.map_zero, specialize.hom.map_zero]

end TDA.Sheaf.EuclideanOrthantImage
namespace TDA.Sheaf.EuclideanOrthantImage

open CategoryTheory TopCat TopologicalSpace Opposite Set OrthantSheaf
open scoped Topology

variable (n : ℕ) (k : Type) [Ring k]

/-- Every Euclidean neighbourhood of a point contains a strictly lower corner. -/
theorem exists_lower_mem (U : Opens (TopCat.of (Fin n → ℝ))) {x : Fin n → ℝ} (hx : x ∈ U) :
    ∃ v ∈ U, ∀ i, v i < x i := by
  have hc : Continuous (fun t : ℝ => fun i => x i - t) := by fun_prop
  have h₀ : (fun i => x i - (0 : ℝ)) ∈ U := by simpa using hx
  have hev := hc.continuousAt.preimage_mem_nhds (U.isOpen.mem_nhds h₀)
  obtain ⟨t, ht, hm⟩ := (eventually_mem_nhdsWithin.and (nhdsWithin_le_nhds hev) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioi (0 : ℝ) ∧ (fun i => x i - t) ∈ U).exists
  exact ⟨_, hm, fun _ => sub_lt_self _ ht⟩

private theorem stalkPushforward_injective (F : TopologicalSheaf (ModuleCat.{0} k) (orthantSpace n))
    (x : Fin n → ℝ) :
    Function.Injective (((TopologicalSheaf.pullback _ (toOrthant n)).obj F).presheaf.stalkPushforward
      (ModuleCat.{0} k) (toOrthant n) x).hom := by
  let f := toOrthant n
  let G := (TopologicalSheaf.pullback _ f).obj F
  let P := (TopologicalSheaf.pushforward _ f).obj G
  rw [injective_iff_map_eq_zero]
  intro a ha
  obtain ⟨U, hx, s, rfl⟩ := P.presheaf.exists_germ_eq a
  let W := (Opens.map f).obj U
  change G.presheaf.stalkPushforward _ f x (P.presheaf.germ U (f x) hx s) = 0 at ha
  have e := ConcreteCategory.congr_hom (TopCat.Presheaf.stalkPushforward_germ _ f
    G.presheaf U x hx) s
  let sW : G.presheaf.obj (op W) := s
  have hzero : G.presheaf.germ W x hx sW = 0 := e.symm.trans ha
  obtain ⟨N, hxN, i, _, he⟩ := G.presheaf.germ_eq (U := W) (V := W) x hx hx sW 0 (by simpa using hzero)
  have hn (t : Fin n → ℝ) (ht : t ∈ N) : G.presheaf.germ W t (leOfHom i ht) sW = 0 := by
    exact (TopCat.Presheaf.germ_res_apply G.presheaf i t ht sW).symm.trans
      ((congrArg (G.presheaf.germ N t ht) he).trans (by simp))
  obtain ⟨v, hv, hvx⟩ := exists_lower_mem n N hxN
  have hvU : f v ∈ U := leOfHom i hv
  let j : orthant v ⟶ U := homOfLE (orthant_le hvU)
  have hrest : P.presheaf.map j.op s = 0 := by
    apply TopCat.Presheaf.section_ext G ((Opens.map f).obj (orthant v))
    intro z hz
    change G.presheaf.germ _ z hz (G.presheaf.map ((Opens.map f).map j).op sW) =
      G.presheaf.germ _ z hz 0
    have e' := TopCat.Presheaf.germ_res_apply G.presheaf ((Opens.map f).map j) z hz sW
    exact e'.trans ((germ_eq_zero_of_le n k F U sW (fun l => (hz l).le) hvU (hn v hv)).trans
      (map_zero _).symm)
  rw [← TopCat.Presheaf.germ_res_apply P.presheaf j (f x) hvx, hrest, map_zero]
  rfl

private theorem stalk_unit_comp (F : TopologicalSheaf (ModuleCat.{0} k) (orthantSpace n)) (x : Fin n → ℝ) :
    (TopCat.Presheaf.stalkFunctor _ (toOrthant n x)).map
        (((TopologicalSheaf.pullbackPushforwardAdjunction _ (toOrthant n)).unit.app F).hom) ≫
      ((TopologicalSheaf.pullback _ (toOrthant n)).obj F).presheaf.stalkPushforward _ (toOrthant n) x =
        (stalkPullbackSheafIso k (toOrthant n) F x).hom := by
  apply TopCat.Presheaf.stalk_hom_ext
  intro U hU
  erw [TopCat.Presheaf.stalkFunctor_map_germ_assoc, TopCat.Presheaf.stalkPushforward_germ,
    germ_stalkPullbackSheafIso_hom]
  rfl

private theorem isIso_of_factorization {C : Type*} [Category* C] [Balanced C] {A B D : C}
    (u : A ⟶ B) (v : B ⟶ D) [Mono v] (e : A ≅ D) (h : u ≫ v = e.hom) : IsIso u := by
  have : IsIso (u ≫ v) := h ▸ e.isIso_hom
  have : Epi v := epi_of_epi_fac h
  have : IsIso v := isIso_of_mono_of_epi v
  exact IsIso.of_isIso_comp_right u v

/-- Inverse image from the orthant topology to Euclidean space is fully faithful on sheaves. -/
def fullyFaithfulPullback :
    (TopologicalSheaf.pullback (ModuleCat.{0} k) (toOrthant n)).FullyFaithful := by
  let f := toOrthant n
  let A := TopologicalSheaf.pullbackPushforwardAdjunction (ModuleCat.{0} k) f
  have : IsIso A.unit := (NatTrans.isIso_iff_isIso_app _).2 fun F => by
    apply (TopCat.Presheaf.isIso_iff_stalkFunctor_map_iso _).2
    intro z
    let x := WithOrthant.ofOrthant z
    let u := (TopCat.Presheaf.stalkFunctor _ (f x)).map (A.unit.app F).hom
    let v := ((TopologicalSheaf.pullback _ f).obj F).presheaf.stalkPushforward _ f x
    have h : u ≫ v = (stalkPullbackSheafIso k f F x).hom := stalk_unit_comp n k F x
    have hv : Mono v := (ModuleCat.mono_iff_injective v).mpr (stalkPushforward_injective n k F x)
    exact @isIso_of_factorization _ _ _ _ _ _ u v hv (stalkPullbackSheafIso k f F x) h
  exact A.fullyFaithfulLOfIsIsoUnit

end TDA.Sheaf.EuclideanOrthantImage

namespace TDA.Sheaf.EuclideanOrthantImage

open CategoryTheory DerivedCategory TopCat
variable (n : ℕ) (k : Type) [Ring k]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (TopCat.of (Fin n → ℝ)))]

/-- Euclidean inverse image in degree zero recovers every morphism between orthant sheaves. -/
def fullyFaithfulInverseImage : (inverseImage n k).FullyFaithful := by
  let C := TopologicalSheaf (ModuleCat.{0} k) (TopCat.of (Fin n → ℝ))
  let h := Functor.FullyFaithful.ofFullyFaithful (DerivedCategory.singleFunctor C 0)
  have hs : (Plus.singleFunctor C 0).FullyFaithful :=
    Functor.FullyFaithful.ofCompFaithful ((h.ofIso (Plus.singleFunctorιIso C 0).symm))
  exact (fullyFaithfulPullback n k).comp hs

end TDA.Sheaf.EuclideanOrthantImage
