import TDA.Sheaf.DerivedProperSupport
import TDA.Sheaf.PLDirectImageBounded
import TDA.Sheaf.BandIntervalDegreeOne
import TDA.Sheaf.ConstantSheaf

/-!
# Compactly supported cohomology of the real line

For a constant sheaf with coefficient sheaf `N` on the point, ordinary degree-zero cohomology
is `N`. For the direct image with proper support, degree zero vanishes and degree one is `N`.
The boundary map for the cover of the line by the two closed rays gives the degree-one
isomorphism. On each ray, a global lift of a compactly supported quotient section can be
corrected by a constant section to vanish on the open tail.
-/

set_option autoImplicit false

noncomputable section

open CategoryTheory Limits DerivedCategory TopologicalSpace Topology Opposite Set
open CategoryTheory.Pretriangulated

namespace TDA.Sheaf

variable (k : Type) [Ring k]

set_option quotPrecheck false in
local notation "Sh[" X "]" => TopologicalSheaf (ModuleCat.{0} k) X

/-- A global section over a point has proper support exactly when its germs vanish off a
compact subset of the source. -/
theorem mem_properSupportSections_toPt_iff {X : TopCat.{0}} (F : Sh[X])
    (s : F.presheaf.obj (op ⊤)) : s ∈ properSupportSections k (toPt X) F ⊤ ↔
      ∃ K : Set X, IsCompact K ∧ ∀ x ∉ K, F.presheaf.germ ⊤ x trivial s = 0 := by
  let A := sectionGermSupport k F ⊤ s
  let π : A → (⊤ : Opens pt) := fun _ => ⟨PUnit.unit, trivial⟩
  change IsProperMap π ↔ _
  constructor
  · intro h
    have hA : IsCompact A := isCompact_iff_isCompact_univ.mpr (by
      simpa only [preimage_univ] using h.isCompact_preimage (K := univ) isCompact_univ)
    refine ⟨Subtype.val '' A, hA.image continuous_subtype_val, fun x hx => ?_⟩
    by_contra h'
    exact hx ⟨⟨x, trivial⟩, h', rfl⟩
  · rintro ⟨K, hK, h⟩
    have hB : IsCompact ((Subtype.val : (⊤ : Opens X) → X) ⁻¹' K) :=
      isClosed_univ.isClosedEmbedding_subtypeVal.isCompact_preimage hK
    have hA : IsCompact A := hB.of_isClosed_subset (isClosed_sectionGermSupport k F ⊤ s)
      (fun x hx => by
        by_contra h'
        exact hx (h x.val h'))
    have := isCompact_iff_compactSpace.mp hA
    exact isProperMap_const _

namespace RealLineProperSupport

open BandConvolution

private theorem restrict_eq_zero_of_germs {X : TopCat.{0}} {F : Sh[X]}
    {s : F.presheaf.obj (op ⊤)} {U : Opens X}
    (h : ∀ x ∈ U, F.presheaf.germ ⊤ x trivial s = 0) :
    F.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op s = 0 := by
  apply TopCat.Presheaf.section_ext F
  intro x hx
  rw [F.presheaf.germ_res_apply, map_zero, h x hx]

private theorem germ_zero_of_restrict {X : TopCat.{0}} {F : Sh[X]}
    {s : F.presheaf.obj (op ⊤)} {U : Opens X}
    (h : F.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op s = 0) (x : X) (hx : x ∈ U) :
    F.presheaf.germ ⊤ x trivial s = 0 := by
  rw [← F.presheaf.germ_res_apply (homOfLE (show U ≤ ⊤ from le_top)) x hx s, h, map_zero]

private theorem isZero_onPoint_of_top {F : Sh[pt]} (h : ∀ s : F.presheaf.obj (op ⊤), s = 0) :
    IsZero F := by
  refine (TopCat.Sheaf.isZero_iff_stalkFunctor_obj_isZero F.toMathlib).2 ?_
  intro x
  have hs (t : F.presheaf.stalk x) : t = 0 := by
    obtain ⟨s, rfl⟩ := (germ_top_bijective F x).surjective t
    rw [h s, map_zero]
  have : Subsingleton (F.presheaf.stalk x) := ⟨fun a b => (hs a).trans (hs b).symm⟩
  exact ModuleCat.isZero_of_subsingleton (F.presheaf.stalk x)

/-- If every compact set misses a nonempty connected open, a compactly supported constant
section on a connected source vanishes. -/
private theorem isZero_shriek_const {X : TopCat.{0}} (hX : IsPreconnected (univ : Set X))
    (tailOpen : ∀ K : Set X, IsCompact K → ∃ U : Opens X,
      (U : Set X).Nonempty ∧ IsPreconnected (U : Set X) ∧ ∀ x ∈ U, x ∉ K)
    (N : Sh[pt]) : IsZero ((pushforwardWithProperSupport k (toPt X)).obj (constSh k X N)) := by
  apply isZero_onPoint_of_top
  intro s
  apply Subtype.ext
  obtain ⟨K, hK, h⟩ := (mem_properSupportSections_toPt_iff k (constSh k X N) s.val).mp s.property
  obtain ⟨U, hU, hc, hd⟩ := tailOpen K hK
  let ρ := (constSh k X N).presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op
  have hρ : IsIso ρ := isIso_restrict_constSh k N le_top hU hc hX
  apply ((ConcreteCategory.isIso_iff_bijective ρ).mp hρ).injective
  exact (restrict_eq_zero_of_germs k (fun x hx => h x (hd x hx))).trans ρ.hom.map_zero.symm

private def HasConnectedTails (X : TopCat.{0}) : Prop :=
  ∀ K : Set X, IsCompact K → ∃ U : Opens X, (U : Set X).Nonempty ∧
    IsPreconnected (U : Set X) ∧ IsCompact (U : Set X)ᶜ ∧ ∀ x ∈ U, x ∉ K

private theorem hasConnectedTails_of_range_Ici {X : TopCat.{0}} (v : X → ℝ)
    (hv : IsClosedEmbedding v) (hr : range v = Ici 0) : HasConnectedTails X := by
  intro K hK
  obtain ⟨b, hb⟩ := (hK.image hv.continuous).bddAbove
  let m := max b 0
  let U : Opens X := ⟨v ⁻¹' Ioi m, isOpen_Ioi.preimage hv.continuous⟩
  have hm : 0 ≤ m := le_max_right _ _
  have he : v '' (U : Set X) = Ioi m := by
    ext t
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact hx
    · intro ht
      have htr : t ∈ range v := hr.symm ▸ hm.trans (le_of_lt ht)
      obtain ⟨x, rfl⟩ := htr
      exact ⟨x, ht, rfl⟩
  have hc : (U : Set X)ᶜ = v ⁻¹' Icc 0 m := by
    ext x
    have hx : v x ∈ Ici 0 := hr ▸ mem_range_self x
    change ¬m < v x ↔ 0 ≤ v x ∧ v x ≤ m
    simp [not_lt, show 0 ≤ v x from hx]
  refine ⟨U, (image_nonempty.mp (he.symm ▸ nonempty_Ioi)),
    hv.isInducing.isPreconnected_image.mp (he.symm ▸ isPreconnected_Ioi),
    hc.symm ▸ hv.isCompact_preimage isCompact_Icc, ?_⟩
  intro x hx hxK
  exact (not_lt_of_ge ((hb (mem_image_of_mem v hxK)).trans (le_max_left b 0))) hx

private theorem naturality_apply {X : TopCat.{0}} {F G : Sh[X]}
    (φ : F ⟶ G) {U V : Opens X} (h : V ≤ U) (x : F.presheaf.obj (op U)) :
    φ.hom.app (op V) (F.presheaf.map (homOfLE h).op x) =
      G.presheaf.map (homOfLE h).op (φ.hom.app (op U) x) :=
  sheafHom_naturality_apply (TopologicalSheaf.homToMathlib φ) h x

private theorem surjective_shriek_of_connectedTails {S : Set ℝ} (hS : S.OrdConnected)
    (tail : HasConnectedTails (TopCat.of S)) (N : Sh[pt])
    {I Q : Sh[TopCat.of S]} (ι : TopologicalSheaf.ofMathlib (constSh k (TopCat.of S) N) ⟶ I)
    (q : I ⟶ Q)
    (w : ι ≫ q = 0) (h : (ShortComplex.mk ι q w).ShortExact) :
    Function.Surjective (((pushforwardWithProperSupport k (toPt (TopCat.of S))).map q).hom.app
      (op ⊤)) := by
  let X := TopCat.of S
  let C : Sh[X] := TopologicalSheaf.ofMathlib (constSh k X N)
  have hιmono : Mono (ShortComplex.mk ι q w).f := h.mono_f
  have hqepi : Epi q := h.epi_g
  intro s
  change properSupportSections k (toPt X) Q ⊤ at s
  obtain ⟨K, hK, hz⟩ := (mem_properSupportSections_toPt_iff k Q s.val).mp s.property
  obtain ⟨U, hU, hc, hcomp, hUK⟩ := tail K hK
  have hzero : Q.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op s.val = 0 :=
    restrict_eq_zero_of_germs k (fun x hx => hz x (hUK x hx))
  let d : Q ⟶ Q := 0
  have wd : q ≫ d = 0 := comp_zero
  let sc := ShortComplex.mk q d wd
  have he : sc.Exact := (sc.exact_iff_epi rfl).2 hqepi
  let ι' := TopologicalSheaf.homToMathlib ι
  let q' := TopologicalSheaf.homToMathlib q
  let d' := TopologicalSheaf.homToMathlib d
  obtain ⟨t₀, ht'⟩ := sections_exact_ordConnected k hS 0 ι' q' d' w wd h.exact he
    (fun V _ => germSurjective_constSh X N V) s.val rfl
  let t : I.presheaf.obj (op ⊤) := t₀
  have ht : q.hom.app (op ⊤) t = s.val := ht'
  -- On the tail, the lift comes from the kernel, whose constant value extends globally.
  let res (A : Sh[X]) := A.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op
  have hu : q.hom.app (op U) (res I t) = 0 := by
    exact ((naturality_apply k q le_top t).trans (congrArg (res Q) ht)).trans hzero
  obtain ⟨c, hι⟩ := sections_exact_of_left_exact h.exact (res I t) hu
  have hiso : IsIso (res C) := isIso_restrict_constSh k N le_top hU hc
    (by let _ := Subtype.preconnectedSpace hS.isPreconnected; exact isPreconnected_univ)
  obtain ⟨a, ha⟩ := ((ConcreteCategory.isIso_iff_bijective (res C)).mp hiso).surjective c
  let t' := t - ι.hom.app (op ⊤) a
  have hres : res I t' = 0 := by
    change (res I) (t - ι.hom.app (op ⊤) a) = 0
    rw [map_sub, ← naturality_apply k ι le_top a, ha, hι, sub_self]
  have ht' : t' ∈ properSupportSections k (toPt X) I ⊤ :=
    (mem_properSupportSections_toPt_iff k I t').mpr
      ⟨(U : Set X)ᶜ, hcomp, fun x hx => germ_zero_of_restrict k hres x (not_not.mp hx)⟩
  refine ⟨⟨t', ht'⟩, Subtype.ext ?_⟩
  change q.hom.app (op ⊤) (t - ι.hom.app (op ⊤) a) = s.val
  have hw := congrArg (fun f : C ⟶ Q => f.hom.app (op ⊤) a) w
  change q.hom.app (op ⊤) (ι.hom.app (op ⊤) a) = 0 at hw
  rw [map_sub, hw, sub_zero, ht]

private theorem epi_onPoint_of_surjective {A B : Sh[pt]} (q : A ⟶ B)
    (hq : Function.Surjective (q.hom.app (op ⊤))) : Epi q := by
  let S := ShortComplex.mk q (0 : B ⟶ B) (by simp)
  exact (S.exact_iff_epi rfl).1 (exact_of_sections_top S fun s _ => hq s)

/-- If a cokernel presentation with injective middle term stays surjective after applying
a left exact functor, its first right derived functor vanishes on the kernel. -/
private theorem isZero_H1_of_epi {C D : Type*} [Category C] [Category D] [Abelian C] [Abelian D]
    [HasDerivedCategory C] [HasDerivedCategory D] [EnoughInjectives C]
    (P : C ⥤ D) [P.Additive] [PreservesFiniteLimits P]
    {S : ShortComplex C} (hS : S.ShortExact) [Injective S.X₂] (hp : Epi (P.map S.g)) :
    IsZero ((Plus.homologyFunctor _ 1).obj
      (P.rightDerivedFunctorPlus.obj ((Plus.singleFunctor _ 0).obj S.X₁))) := by
  let T := P.rightDerivedFunctorPlus.mapTriangle.obj (singleTrianglePlus hS)
  have hT := P.rightDerivedFunctorPlus.map_distinguished _ (singleTrianglePlus_distinguished hS)
  let H := Plus.homologyFunctor D 0
  have hE : Epi (H.map T.mor₂) := by
    let e := homologyZeroRightDerivedSingleIso P
    have hh : Epi (e.inv.app S.X₃) := inferInstance
    have he := epi_comp' hp hh
    exact @epi_of_epi_fac _ _ _ _ _ _ _ _ he (e.inv.naturality S.g).symm
  have hδ := (H.homologySequence_exact₃ T hT 0 1 (by decide)).epi_f_iff.mp hE
  have hex := H.homologySequence_exact₁ T hT 0 1 (by decide)
  have (n : ℤ) : Injective ((singlePlus 0 S.X₂).obj.X n) := by
    by_cases hn : n = 0
    · subst n
      exact Injective.of_iso (HomologicalComplex.singleObjXSelf _ 0 S.X₂).symm inferInstance
    · exact (HomologicalComplex.isZero_single_obj_X _ _ _ _ hn).injective
  have := isIso_rightDerivedFunctorPlusUnit_app_of_injective P (singlePlus 0 S.X₂)
  have hu : IsIso ((singleRightDerivedFunctorPlusComparison P 0).app S.X₂) := by
    rw [singleRightDerivedFunctorPlusComparison_app]
    infer_instance
  have hz := (Plus.isZero_homology_of_isLE ((Plus.singleFunctor _ 0).obj (P.obj S.X₂))
    0 1 one_pos).of_iso ((Plus.homologyFunctor D 1).mapIso
      (asIso ((singleRightDerivedFunctorPlusComparison P 0).app S.X₂)).symm)
  exact hex.isZero_X₂ hδ (hz.eq_of_tgt _ _)

private theorem isZero_H1_shriek_of_connectedTails {S : Set ℝ} (hS : S.OrdConnected)
    (tail : HasConnectedTails (TopCat.of S)) (N : Sh[pt])
    [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (TopCat.of S))]
    [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) pt)] :
    IsZero ((Plus.homologyFunctor _ 1).obj ((pushforwardWithProperSupportPlus k
      (toPt (TopCat.of S))).obj ((Plus.singleFunctor _ 0).obj (constSh k (TopCat.of S) N)))) := by
  let F := TopologicalSheaf.ofMathlib (constSh k (TopCat.of S) N)
  let ι := Injective.ι F
  let sc := ShortComplex.cokernelSequence ι
  have hsc : sc.ShortExact := ShortComplex.ShortExact.mk' (ShortComplex.cokernelSequence_exact ι)
    (inferInstanceAs (Mono (Injective.ι F))) (inferInstanceAs (Epi (cokernel.π ι)))
  have : Injective sc.X₂ := inferInstanceAs (Injective (Injective.under F))
  apply isZero_H1_of_epi (pushforwardWithProperSupport k (toPt (TopCat.of S))) hsc
  exact epi_onPoint_of_surjective k _ (surjective_shriek_of_connectedTails k hS tail N
    ι (cokernel.π ι) (cokernel.condition ι) hsc)

private theorem rightRayTails : HasConnectedTails (TopCat.of (Ici (0 : ℝ))) :=
  hasConnectedTails_of_range_Ici Subtype.val isClosed_Ici.isClosedEmbedding_subtypeVal
    Subtype.range_coe

private theorem leftRayTails : HasConnectedTails (TopCat.of (Iic (0 : ℝ))) := by
  let v : Iic (0 : ℝ) → ℝ := fun x => -x.val
  apply hasConnectedTails_of_range_Ici v
    ((Homeomorph.neg ℝ).isClosedEmbedding.comp isClosed_Iic.isClosedEmbedding_subtypeVal)
  ext t
  constructor
  · rintro ⟨x, rfl⟩
    change 0 ≤ -x.val
    exact neg_nonneg.mpr (show x.val ≤ 0 from x.property)
  · intro ht
    exact ⟨⟨-t, show -t ≤ (0 : ℝ) from neg_nonpos.mpr (show 0 ≤ t from ht)⟩, neg_neg t⟩

private def ordinaryH0Iso {X : TopCat.{0}} [ConnectedSpace X]
    [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) X)]
    [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) pt)]
    (N : Sh[pt]) : (Plus.homologyFunctor _ 0).obj
      ((pushforwardPlus k (toPt X)).obj ((Plus.singleFunctor _ 0).obj (constSh k X N))) ≅ N := by
  let η := (TopologicalSheaf.pullbackPushforwardAdjunction (ModuleCat k) (toPt X)).unit.app N
  have hu := isIso_constSh_unitRes k N (V := (⊤ : Opens X)) univ_nonempty isPreconnected_univ
  have ha : IsIso (η.hom.app (op ⊤)) := by
    have eq : pullbackUnitRes k (toPt X) N (B := ⊤) (W := ⊤) le_top = η.hom.app (op ⊤) := by
      change η.hom.app (op ⊤) ≫ (constSh k X N).presheaf.map (𝟙 (op ⊤)) = _
      exact (congrArg (η.hom.app (op ⊤) ≫ ·) ((constSh k X N).presheaf.map_id (op ⊤))).trans
        (Category.comp_id _)
    exact eq ▸ hu
  have hη : IsIso η := isIso_of_bijective_app_top (TopologicalSheaf.homToMathlib η)
    ((ConcreteCategory.isIso_iff_bijective _).mp ha)
  exact (homologyZeroRightDerivedSingleIso (TopologicalSheaf.pushforward (ModuleCat k)
    (toPt X))).app (constSh k X N) ≪≫ (@asIso _ _ _ _ η hη).symm

variable [HasDerivedCategory.{1} (TopologicalSheaf (ModuleCat.{0} k) realLine)]
  [HasDerivedCategory.{1} (TopologicalSheaf (ModuleCat.{0} k) pt)]

/-- Ordinary degree-zero cohomology of the constant sheaf on the real line. -/
def ordinaryH0RealLineIso (N : Sh[pt]) :
    (Plus.homologyFunctor _ 0).obj ((pushforwardPlus k (toPt realLine)).obj
      ((Plus.singleFunctor _ 0).obj (constSh k realLine N))) ≅ N :=
  ordinaryH0Iso k N

/-- Degree-zero compactly supported cohomology of the constant sheaf on the real line vanishes. -/
theorem isZero_compactSupportH0RealLine (N : Sh[pt]) :
    IsZero ((Plus.homologyFunctor _ 0).obj ((pushforwardWithProperSupportPlus k (toPt realLine)).obj
      ((Plus.singleFunctor _ 0).obj (constSh k realLine N)))) := by
  refine IsZero.of_iso ?_ ((homologyZeroRightDerivedSingleIso
    (pushforwardWithProperSupport k (toPt realLine))).app _)
  apply isZero_shriek_const k (X := realLine) isPreconnected_univ _ N
  intro K hK
  obtain ⟨b, hb⟩ := hK.bddAbove
  exact ⟨⟨Ioi b, isOpen_Ioi⟩, nonempty_Ioi, isPreconnected_Ioi,
    fun x hx hxK => (not_lt_of_ge (hb hxK)) hx⟩

private def closedPieceImageIso {S : Set ℝ} (hc : IsClosed S)
    [HasDerivedCategory.{1} (TopologicalSheaf (ModuleCat.{0} k) (TopCat.of S))] (N : Sh[pt]) :
    (pushforwardWithProperSupportPlus k (toPt realLine)).obj
        ((Plus.singleFunctor _ 0).obj (closedPieceConstant k S N)) ≅
      (pushforwardWithProperSupportPlus k (toPt (TopCat.of S))).obj
        ((Plus.singleFunctor _ 0).obj (constSh k (TopCat.of S) N)) := by
  let i := subspaceInclusion (X := realLine) S
  let R := TopologicalSheaf.pushforward (ModuleCat k) i
  let c := constSh k (TopCat.of S) N
  have : PreservesFiniteColimits R :=
    preservesFiniteColimits_pushforward_of_isClosedEmbedding k hc.isClosedEmbedding_subtypeVal
  let e := rightDerivedFunctorPlusSingleIso R 0 c
  let p := toPt realLine
  let comp := pushforwardWithProperSupportPlusCompClosedEmbeddingIso k i p
    hc.isClosedEmbedding_subtypeVal
  have w : i ≫ p = toPt (TopCat.of S) := TopCat.ext fun _ => Subsingleton.elim _ _
  exact (pushforwardWithProperSupportPlus k p).mapIso e.symm ≪≫
    (comp.app ((Plus.singleFunctor _ 0).obj c)).symm ≪≫
    congrIsoOfEq (fun f => (pushforwardWithProperSupportPlus k f).obj
      ((Plus.singleFunctor _ 0).obj c)) w

private theorem isZero_ray_piece {S : Set ℝ} (hc : IsClosed S) (hS : S.OrdConnected)
    (tail : HasConnectedTails (TopCat.of S)) [HasDerivedCategory.{1} (TopologicalSheaf (ModuleCat.{0} k) (TopCat.of S))] (N : Sh[pt]) (n : ℤ) (hn : n = 0 ∨ n = 1) :
    IsZero ((Plus.singleFunctor _ 0 ⋙ pushforwardWithProperSupportPlus k (toPt realLine) ⋙
      Plus.homologyFunctor _ n).obj (closedPieceConstant k S N)) := by
  refine IsZero.of_iso ?_ ((Plus.homologyFunctor _ n).mapIso (closedPieceImageIso k hc N))
  rcases hn with rfl | rfl
  · let _ := Subtype.preconnectedSpace hS.isPreconnected
    refine IsZero.of_iso ?_ ((homologyZeroRightDerivedSingleIso
      (pushforwardWithProperSupport k (toPt (TopCat.of S)))).app _)
    apply isZero_shriek_const k (X := TopCat.of S) isPreconnected_univ _ N
    intro K hK
    obtain ⟨U, hu, hp, -, hd⟩ := tail K hK
    exact ⟨U, hu, hp, hd⟩
  · exact isZero_H1_shriek_of_connectedTails k hS tail N

private def intersectionH0Iso (N : Sh[pt]) :
    (Plus.singleFunctor _ 0 ⋙ pushforwardWithProperSupportPlus k (toPt realLine) ⋙
      Plus.homologyFunctor _ 0).obj (closedPieceConstant k (Ici 0 ∩ Iic 0) N) ≅ N := by
  let S := Ici (0 : ℝ) ∩ Iic 0
  have he : S = {0} := Icc_self (0 : ℝ)
  haveI : CompactSpace S := isCompact_iff_compactSpace.mp (he ▸ isCompact_singleton)
  haveI : ConnectedSpace S := isConnected_iff_connectedSpace.mp (he ▸ isConnected_singleton)
  letI : HasDerivedCategory.{1} (TopologicalSheaf (ModuleCat.{0} k) (TopCat.of S)) := .standard _
  let e := closedPieceImageIso k (S := S) (isClosed_Ici.inter isClosed_Iic) N
  let p := toPt (TopCat.of S)
  let J := (Plus.singleFunctor Sh[TopCat.of S] 0).obj
    (TopologicalSheaf.ofMathlib (constSh k (TopCat.of S) N))
  let proper := pushforwardWithProperSupportPlusIsoPushforward k p p.hom.continuous.isProperMap
  exact (Plus.homologyFunctor _ 0).mapIso (e ≪≫ proper.app J) ≪≫
      ordinaryH0Iso k N

/-- For a constant sheaf on the real line, the boundary of the closed two-ray cover identifies
degree-one cohomology with proper support with the coefficient sheaf on the point. -/
def compactSupportH1RealLineIso (N : Sh[pt]) :
    (Plus.homologyFunctor _ 1).obj ((pushforwardWithProperSupportPlus k (toPt realLine)).obj
      ((Plus.singleFunctor _ 0).obj (constSh k realLine N))) ≅ N := by
  let A := Ici (0 : ℝ)
  let B := Iic (0 : ℝ)
  letI : HasDerivedCategory.{1} (TopologicalSheaf (ModuleCat.{0} k) (TopCat.of A)) := .standard _
  letI : HasDerivedCategory.{1} (TopologicalSheaf (ModuleCat.{0} k) (TopCat.of B)) := .standard _
  have cover : A ∪ B = univ := eq_univ_iff_forall.mpr fun x => le_total 0 x
  let c := closedCoverConstantSequence k (X := realLine) A B N
  have hc : c.ShortExact := closedCoverConstantSequence_shortExact k (X := realLine)
    (A := A) (B := B) isClosed_Ici isClosed_Iic cover N
  let R := pushforwardWithProperSupportPlus k (toPt realLine)
  let T := R.mapTriangle.obj (singleTrianglePlus hc)
  have hT := R.map_distinguished _ (singleTrianglePlus_distinguished hc)
  let H := Plus.homologyFunctor (TopologicalSheaf (ModuleCat k) pt) 0
  have hz (n : ℤ) (hn : n = 0 ∨ n = 1) : IsZero ((Plus.homologyFunctor _ n).obj T.obj₂) := by
    let J := Plus.singleFunctor _ 0 ⋙ R ⋙ Plus.homologyFunctor _ n
    have : PreservesFiniteProducts J := Functor.preservesFiniteProductsOfAdditive J
    have : PreservesBinaryBiproducts J := preservesBinaryBiproducts_of_preservesBinaryProducts J
    exact ((biprod_isZero_iff _ _).2
      ⟨isZero_ray_piece k isClosed_Ici ordConnected_Ici rightRayTails N n hn,
       isZero_ray_piece k isClosed_Iic ordConnected_Iic leftRayTails N n hn⟩).of_iso
        (J.mapBiprod (closedPieceConstant k A N) (closedPieceConstant k B N))
  let δ := H.homologySequenceδ T 0 1 (by decide)
  have : Mono δ := (H.homologySequence_exact₃ T hT 0 1 (by decide)).mono_g_iff.mpr
    ((hz 0 (Or.inl rfl)).eq_of_src _ _)
  have : Epi δ := (H.homologySequence_exact₁ T hT 0 1 (by decide)).epi_f_iff.mpr
    ((hz 1 (Or.inr rfl)).eq_of_tgt _ _)
  have := isIso_of_mono_of_epi δ
  exact (asIso δ).symm ≪≫ intersectionH0Iso k N

end RealLineProperSupport
end TDA.Sheaf
