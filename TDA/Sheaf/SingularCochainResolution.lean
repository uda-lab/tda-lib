import TDA.Sheaf.SingularCochains
import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance
import Mathlib.Topology.Homotopy.Contractible
import Mathlib.Algebra.Homology.SingleHomology

/-!
# Exactness of the augmented singular cochain sheaves

A contractible open has only degree-zero singular homology. On a basis of such opens,
a cocycle germ has a primitive after restriction, including the constant representative in
degree zero. The unit of sheafification identifies the presheaf and sheaf stalk complexes.
-/

noncomputable section

open CategoryTheory Limits AlgebraicTopology HomologicalComplex Opposite TopologicalSpace Set
open scoped Simplicial

namespace TDA.Sheaf.SingularCochains

open TDA.Topology.DualCochains

section Local

variable (k : Type) [CommRing k] (X : TopCat.{0})

private abbrev sectionsAt (U : Opens X) : X.Presheaf (ModuleCat.{0} k) ⥤ ModuleCat.{0} k :=
  (CategoryTheory.evaluation _ _).obj (op U)

private instance (U : Opens X) : (sectionsAt k X U).PreservesZeroMorphisms where
  map_zero _ _ := rfl

private theorem augmentation_app_mono (U : Opens X) [Nonempty U] :
    Mono ((augmentation k X).app (op U)) := by
  rw [ModuleCat.mono_iff_injective]
  intro a b hab
  let σ := (TopCat.toSSetObj₀Equiv (X := (Opens.toTopCat X).obj U)).symm (Classical.arbitrary U)
  rw [← augmentation_apply_vertex k X U a σ, hab, augmentation_apply_vertex]

private theorem augmentation_app_exact (U : Opens X) [PathConnectedSpace U] :
    ((ShortComplex.mk _ _ (augmentation_d k X)).map
      (sectionsAt k X U)).Exact := by
  let Y := (Opens.toTopCat X).obj U
  let A := TopCat.toSSet.obj Y
  let R := ModuleCat.of k k
  have : PathConnectedSpace Y := ‹PathConnectedSpace U›
  rw [ShortComplex.moduleCat_exact_iff]
  intro φ hφ
  let q : (A.chainComplex R).X 0 ⟶ R := ModuleCat.ofHom φ
  have hq : (A.chainComplex R).d 1 0 ≫ q = 0 :=
    ModuleCat.hom_ext (LinearMap.ext (DFunLike.congr_fun hφ))
  obtain ⟨l, hl⟩ := CokernelCofork.IsColimit.desc'
    (A.isColimitCokernelCoforkChainComplexDOneZero R) q hq
  let c := Classical.arbitrary A.π₀
  let e : R ⟶ R := Sigma.ι (fun _ : A.π₀ => R) c ≫ l
  refine ⟨e 1, ?_⟩
  suffices he : ModuleCat.ofHom ((augmentation k X).app (op U) (e 1)) = q from
    congrArg ModuleCat.Hom.hom he
  apply SSet.chainComplex_hom_ext
  intro σ
  have hh : A.ιChainComplex σ ≫ q = e := by
    change SSet.π₀.fromChainComplexXZero A R ≫ l = q at hl
    rw [← hl, SSet.π₀.comp_fromChainComplexXZero_assoc]
    rw [Subsingleton.elim (SSet.π₀.mk σ) c]
  change _ = A.ιChainComplex σ ≫ q
  rw [hh]
  apply ModuleCat.hom_ext
  apply LinearMap.ext_ring
  exact augmentation_apply_vertex k X U (e 1) σ

private theorem positive_homology_isZero (Y : TopCat.{0}) [ContractibleSpace Y] (n : ℕ) :
    IsZero (((singularHomologyFunctor (ModuleCat.{0} k) (n + 1)).obj
      (ModuleCat.of k k)).obj Y) := by
  obtain ⟨y, ⟨h⟩⟩ := id_nullhomotopic Y
  let H := (singularHomologyFunctor (ModuleCat.{0} k) (n + 1)).obj (ModuleCat.of k k)
  have e : H.map (𝟙 Y) = H.map (toPt Y ≫ ptOf y) :=
    TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor
      (f := 𝟙 Y) (g := toPt Y ≫ ptOf y) h (ModuleCat.of k k) (n + 1)
  have hp : IsZero (H.obj pt) :=
    isZero_singularHomologyFunctor_of_totallyDisconnectedSpace _ _ _ _ (Nat.succ_ne_zero _)
  apply (IsZero.iff_id_eq_zero _).2
  rw [← H.map_id, e, H.map_comp, hp.eq_zero_of_tgt (H.map (toPt Y)), zero_comp]

end Local

variable (k : Type) [Field k] (X : TopCat.{0})

/-- The augmented complex of ordinary cochains on a contractible open is exact. -/
theorem acyclic_on_contractible_open (U : Opens X) [ContractibleSpace U] :
    ((augmentedPresheaf k X).asFunctor.obj (op U)).Acyclic := by
  intro n
  let P := ((sectionsAt k X U).mapHomologicalComplex _).obj (augmentedPresheaf k X)
  change P.ExactAt n
  cases n with
  | zero =>
    rw [exactAt_iff' P 0 0 1 (by simp) (by simp),
      ShortComplex.exact_iff_mono _ (show _ = _ from rfl)]
    exact augmentation_app_mono k X U
  | succ n =>
    cases n with
    | zero =>
      rw [exactAt_iff' P 0 1 2 (by simp) (by simp)]
      exact augmentation_app_exact k X U
    | succ n =>
      let Y := (Opens.toTopCat X).obj U
      have : ContractibleSpace Y := ‹ContractibleSpace U›
      let C := (TopCat.toSSet.obj Y).chainComplex (ModuleCat.of k k)
      have hz := positive_homology_isZero k Y n
      have hd : IsZero ((dualCochain C).homology (n + 1)) :=
        ((moduleDual k).map_isZero hz.op).of_iso (evaluationIso C (n + 1))
      rw [exactAt_iff' P (n + 1) (n + 2) (n + 3) (by simp) (by simp)]
      exact ((dualCochain C).exactAt_iff' n (n + 1) (n + 2) (by simp) (by simp)).1
        (((dualCochain C).exactAt_iff_isZero_homology _).2 hd)

private theorem stalk_exact_of_basis (k : Type) [Ring k] (X : TopCat.{0})
    (S : ShortComplex (X.Presheaf (ModuleCat.{0} k)))
    {B : Set (Opens X)} (hB : Opens.IsBasis B)
    (h : ∀ U ∈ B, ∀ s : S.X₂.obj (op U), S.g.app (op U) s = 0 →
      ∃ t : S.X₁.obj (op U), S.f.app (op U) t = s) (x : X) :
    (S.map (TopCat.Presheaf.stalkFunctor _ x)).Exact := by
  rw [ShortComplex.moduleCat_exact_iff]
  intro z hz
  obtain ⟨U, hx, s, rfl⟩ := S.X₂.exists_germ_eq z
  have hzero : S.X₃.germ U x hx (S.g.app (op U) s) = S.X₃.germ U x hx 0 :=
    (TopCat.Presheaf.stalkFunctor_map_germ_apply U x hx S.g s).symm.trans
      (hz.trans (map_zero _).symm)
  obtain ⟨V, hv, hVB, i, j, eq⟩ := TopCat.Presheaf.germ_eq_of_isBasis hB _ x hx hx hzero
  have hg : S.g.app (op V) (S.X₂.map (homOfLE i).op s) = 0 := by
    rw [S.g.naturality_apply]
    exact eq.trans (map_zero _)
  obtain ⟨t, ht⟩ := h V hVB _ hg
  refine ⟨S.X₁.germ V x hv t, ?_⟩
  change (TopCat.Presheaf.stalkFunctor _ x).map S.f _ = _
  rw [TopCat.Presheaf.stalkFunctor_map_germ_apply]
  change S.f.app (op V) t = S.X₂.map (homOfLE i).op s at ht
  rw [ht, S.X₂.germ_res_apply]

/-- On a basis of contractible opens, the augmented presheaf complex is exact on every stalk. -/
theorem acyclic_augmentedStalk (h : Opens.IsBasis (fun U : Opens X => ContractibleSpace U))
    (x : X) :
    (((TopCat.Presheaf.stalkFunctor _ x).mapHomologicalComplex (ComplexShape.up ℕ)).obj
      (augmentedPresheaf k X)).Acyclic :=
  fun n => stalk_exact_of_basis k X ((augmentedPresheaf k X).sc n) h (fun U hU =>
    (ShortComplex.moduleCat_exact_iff _).1 (@acyclic_on_contractible_open k _ X U hU n)) x

private def stalkSheafificationIso (k : Type) [Ring k] (X : TopCat.{0}) (x : X) :
    TopCat.Presheaf.stalkFunctor (ModuleCat.{0} k) x ≅
      presheafToSheaf (Opens.grothendieckTopology X) _ ⋙
        TopCat.Sheaf.forget _ X ⋙ TopCat.Presheaf.stalkFunctor _ x :=
  NatIso.ofComponents (fun F => @asIso _ _ _ _ _
    (TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso x _ F)) fun f => by
      let G := TopCat.Presheaf.stalkFunctor (ModuleCat.{0} k) x
      exact (G.map_comp _ _).symm.trans
        ((congrArg G.map (toSheafify_naturality _ f)).trans (G.map_comp _ _))

/-- Degreewise sheafification gives an exact augmented complex of sheaves. -/
theorem acyclic_augmentedSheaf (h : Opens.IsBasis (fun U : Opens X => ContractibleSpace U)) :
    (((presheafToSheaf (Opens.grothendieckTopology X) (ModuleCat.{0} k)).mapHomologicalComplex
      (ComplexShape.up ℕ)).obj (augmentedPresheaf k X)).Acyclic := by
  intro n
  apply (TopCat.Sheaf.exact_iff_stalkFunctor_map_exact _).2
  intro x
  let e := stalkSheafificationIso k X x
  let S := (augmentedPresheaf k X).sc n
  apply ShortComplex.exact_of_iso _ (acyclic_augmentedStalk k X h x n)
  exact ShortComplex.isoMk (e.app S.X₁) (e.app S.X₂) (e.app S.X₃)
    (e.hom.naturality S.f).symm (e.hom.naturality S.g).symm

/-- The augmented singular cochain sheaves resolve the constant sheaf on a space with a
basis of contractible opens. -/
theorem quasiIso_augmentedMap (h : Opens.IsBasis (fun U : Opens X => ContractibleSpace U)) :
    QuasiIso (augmentedMap k X) := by
  let A := ((presheafToSheaf (Opens.grothendieckTopology X) (ModuleCat.{0} k)).mapHomologicalComplex
    (ComplexShape.up ℕ)).obj (augmentedPresheaf k X)
  have ha : A.Acyclic := acyclic_augmentedSheaf k X h
  constructor
  intro n
  cases n with
  | zero =>
    rw [CochainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros _ rfl rfl
      ((sheafComplex k X).shape 0 0 (by decide))]
    change (ShortComplex.mk ((augmentedMap k X).f 0) _ _).Exact ∧ Mono ((augmentedMap k X).f 0)
    simp only [augmentedMap, CochainComplex.fromSingle₀Equiv_symm_apply_f_zero]
    refine ⟨(A.exactAt_iff' 0 1 2 (by simp) (by simp)).1 (ha 1), ?_⟩
    apply ((A.sc' 0 0 1).exact_iff_mono (Functor.map_zero _ _ _)).1
    exact (A.exactAt_iff' 0 0 1 (by simp) (by simp)).1 (ha 0)
  | succ n =>
    rw [quasiIsoAt_iff_exactAt _ _ (CochainComplex.exactAt_succ_single_obj ..)]
    rw [exactAt_iff' _ n (n + 1) (n + 2) (by simp) (by simp)]
    exact (A.exactAt_iff' (n + 1) (n + 2) (n + 3) (by simp) (by simp)).1 (ha (n + 2))

end TDA.Sheaf.SingularCochains
