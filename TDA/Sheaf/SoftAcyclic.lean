import TDA.Sheaf.CompactSections
import TDA.Sheaf.FlasqueAcyclic

/-!
# Soft sheaves on compact Hausdorff spaces

A sheaf is soft on compact subsets if every section of its inverse image to a compact subset
extends to a global section. Inverse images of flasque sheaves along maps that induce the
source topology through a regular space are soft on compact subsets. On a compact Hausdorff
space, soft sheaves form an acyclic class for global sections.
-/

noncomputable section

open CategoryTheory Limits Opposite Set Topology TopologicalSpace

namespace TDA.Sheaf

variable {k : Type} [Ring k] {K X A : TopCat.{0}}

/-- A sheaf is soft on compact subsets if its global sections surject onto the sections of
its inverse image to every compact subset. On a compact Hausdorff space these are exactly
the closed subsets. -/
def IsSoft (F : TopologicalSheaf (ModuleCat.{0} k) X) : Prop :=
  ∀ C : Set X, IsCompact C →
    Function.Surjective (pullbackUnitRes k (subspaceInclusion C) F (W := ⊤) (B := ⊤) le_rfl)

private theorem pullbackUnitRes_top (i : K ⟶ X) (F : TopologicalSheaf (ModuleCat.{0} k) X) :
    pullbackUnitRes k i F (W := ⊤) (B := ⊤) le_rfl =
      ((TopologicalSheaf.pullbackPushforwardAdjunction (ModuleCat.{0} k) i).unit.app F).hom.app
        (op ⊤) := by
  let P := (TopologicalSheaf.pullback (ModuleCat.{0} k) i).obj F
  let η : F.presheaf.obj (op ⊤) ⟶ P.presheaf.obj (op ⊤) :=
    ((TopologicalSheaf.pullbackPushforwardAdjunction (ModuleCat.{0} k) i).unit.app F).hom.app (op ⊤)
  let a : op (⊤ : Opens K) ⟶ op (⊤ : Opens K) := (homOfLE (le_refl (⊤ : Opens K))).op
  change η ≫ P.presheaf.map a = η
  have h := (presheaf_map_eq P.presheaf a (𝟙 _)).trans (P.presheaf.map_id _)
  exact (congrArg (η ≫ ·) h).trans (Category.comp_id η)

private theorem pullbackUnitRes_restrict (i : K ⟶ X) (F : TopologicalSheaf (ModuleCat.{0} k) X)
    {U V : Opens X} (hU : ⊤ ≤ (Opens.map i).obj U) (hV : ⊤ ≤ (Opens.map i).obj V)
    (h : V ≤ U) (s : F.presheaf.obj (op U)) :
    pullbackUnitRes k i F hV (F.presheaf.map (homOfLE h).op s) = pullbackUnitRes k i F hU s := by
  have eq := pullbackUnitRes_map k i F hU hV le_rfl h
  simpa using (congrArg (fun q => q s) eq).symm

private theorem pullbackUnitRes_naturality_apply (i : K ⟶ X)
    {F G : TopologicalSheaf (ModuleCat.{0} k) X} (φ : F ⟶ G) {U : Opens X}
    (hU : ⊤ ≤ (Opens.map i).obj U) (s : F.presheaf.obj (op U)) :
    pullbackUnitRes k i G hU (φ.hom.app (op U) s) =
      ((TopologicalSheaf.pullback (ModuleCat.{0} k) i).map φ).hom.app (op ⊤)
        (pullbackUnitRes k i F hU s) :=
  congrArg (fun q => q s) (pullbackUnitRes_naturality k i φ hU)

/-- Inverse image along a map inducing the source topology from a regular space sends a
flasque sheaf to a soft sheaf. -/
theorem isSoft_pullback_of_isFlasque [RegularSpace A] (i : K ⟶ X) (r : X ⟶ A)
    (hi : Topology.IsInducing (i ≫ r)) (F : TopologicalSheaf (ModuleCat.{0} k) X)
    [TopCat.Sheaf.IsFlasque F] :
    IsSoft ((TopologicalSheaf.pullback (ModuleCat.{0} k) i).obj F) := by
  intro C hC t
  let j := subspaceInclusion C
  let P := (TopologicalSheaf.pullback (ModuleCat.{0} k) i).obj F
  let e := (pullbackCompIso k j i).app F
  let := isCompact_iff_compactSpace.mp hC
  have hij : Topology.IsInducing ((j ≫ i) ≫ r) := hi.comp Topology.IsInducing.subtypeVal
  obtain ⟨U, hU, s, hs⟩ := exists_pullbackUnitRes_eq_of_compactSpace (j ≫ i) F r hij
    (e.hom.hom.app (op ⊤) t)
  obtain ⟨s', hs'⟩ := (ModuleCat.epi_iff_surjective
    (F.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op)).mp inferInstance s
  refine ⟨(pullbackUnitRes k i F (W := ⊤) (B := ⊤) le_rfl) s', ?_⟩
  change (pullbackUnitRes k j P (W := ⊤) (B := ⊤) le_rfl) _ = t
  let Γ := TopologicalSheaf.forget (ModuleCat.{0} k) (TopCat.of C) ⋙
    (evaluation (Opens (TopCat.of C))ᵒᵖ (ModuleCat.{0} k)).obj (op ⊤)
  apply (ConcreteCategory.bijective_of_isIso (Γ.map e.hom)).1
  change e.hom.hom.app (op ⊤) _ = _
  rw [pullbackUnitRes_top, pullbackUnitRes_top]
  have h := congrArg (fun φ => φ.hom.app (op ⊤) s') (unit_pullbackCompIso_hom_app k j i F)
  refine h.trans ?_
  rw [← pullbackUnitRes_top]
  have htop : (⊤ : Opens (TopCat.of C)) ≤ (Opens.map (j ≫ i)).obj ⊤ := le_rfl
  change pullbackUnitRes k (j ≫ i) F htop s' = e.hom.hom.app (op ⊤) t
  refine (pullbackUnitRes_restrict (j ≫ i) F htop hU le_top s').symm.trans ?_
  rw [hs']
  exact hs

/-- A flasque sheaf on a regular space is soft. -/
theorem isSoft_of_isFlasque [RegularSpace X] (F : TopologicalSheaf (ModuleCat.{0} k) X)
    [TopCat.Sheaf.IsFlasque F] : IsSoft F := by
  intro C hC t
  let := isCompact_iff_compactSpace.mp hC
  obtain ⟨U, hU, s, hs⟩ := exists_pullbackUnitRes_eq_of_compactSpace (subspaceInclusion C) F
    (𝟙 X) Topology.IsInducing.subtypeVal t
  obtain ⟨s', hs'⟩ := (ModuleCat.epi_iff_surjective
    (F.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op)).mp inferInstance s
  refine ⟨s', ?_⟩
  change pullbackUnitRes k (subspaceInclusion C) F (W := ⊤) (B := ⊤) le_rfl s' = t
  rw [← pullbackUnitRes_restrict (subspaceInclusion C) F le_rfl hU le_top, hs', hs]

private theorem naturality_apply {F G : TopologicalSheaf (ModuleCat.{0} k) X}
    (φ : F ⟶ G) {U V : Opens X} (h : V ≤ U) (x : F.presheaf.obj (op U)) :
    φ.hom.app (op V) (F.presheaf.map (homOfLE h).op x) =
      G.presheaf.map (homOfLE h).op (φ.hom.app (op U) x) :=
  sheafHom_naturality_apply (TopologicalSheaf.homToMathlib φ) h x

section Lifting

variable (S : ShortComplex (TopologicalSheaf (ModuleCat.{0} k) X)) {U : Opens X}
  (t : S.X₃.presheaf.obj (op U))

/-- The section admits a lift on an open neighbourhood of the given subset. -/
private def LiftNear (C : Set X) : Prop :=
  ∃ (W : Opens X) (_ : C ⊆ W) (hW : W ≤ U) (s : S.X₂.presheaf.obj (op W)),
    S.g.hom.app (op W) s = S.X₃.presheaf.map (homOfLE hW).op t

private theorem liftNear_union [NormalSpace X] (hS : S.ShortExact) (hsoft : IsSoft S.X₁)
    {B C : Set X} (hB : IsClosed B) (hC : IsClosed C) (hBC : IsCompact (B ∩ C))
    (h₁ : LiftNear S t B) (h₂ : LiftNear S t C) : LiftNear S t (B ∪ C) := by
  have := hS.mono_f
  obtain ⟨V₁, hBV, hV₁, s₁, hs₁⟩ := h₁
  obtain ⟨V₂, hCV, hV₂, s₂, hs₂⟩ := h₂
  -- The difference of the lifts comes from the kernel on their overlap.
  let D := V₁ ⊓ V₂
  let d := S.X₂.presheaf.map (homOfLE (inf_le_left : D ≤ V₁)).op s₁ -
    S.X₂.presheaf.map (homOfLE (inf_le_right : D ≤ V₂)).op s₂
  have hd : S.g.hom.app _ d = 0 := by
    simp only [d, map_sub, naturality_apply, hs₁, hs₂,
      presheaf_map_map_apply, sub_self]
  obtain ⟨a, ha⟩ := sections_exact_of_left_exact hS.exact d hd
  -- Extend the kernel section from the compact intersection.
  let j := subspaceInclusion (B ∩ C)
  have hj : ⊤ ≤ (Opens.map j).obj D := fun x _ => ⟨hBV x.2.1, hCV x.2.2⟩
  obtain ⟨b, hb⟩ := hsoft (B ∩ C) hBC ((pullbackUnitRes k j S.X₁ hj) a)
  let a' := a - S.X₁.presheaf.map (homOfLE (le_top : D ≤ ⊤)).op b
  have hb' : (pullbackUnitRes k j S.X₁ hj) a' = 0 := by
    change pullbackUnitRes k j S.X₁ (W := ⊤) (B := ⊤) le_rfl b =
      pullbackUnitRes k j S.X₁ hj a at hb
    rw [map_sub, pullbackUnitRes_restrict j S.X₁ le_rfl hj le_top, hb, sub_self]
  obtain ⟨W, hW, hWC, he⟩ := exists_le_eq_zero_of_pullback_eq_zero j S.X₁ a' hj hb'
  have hWBC : B ∩ C ⊆ W := fun x hx => hWC (show (⟨x, hx⟩ : TopCat.of (B ∩ C : Set X)) ∈
    (⊤ : Opens (TopCat.of (B ∩ C : Set X))) from trivial)
  -- Shrink the two neighbourhoods so that their overlap lies where the corrected lifts agree.
  have hWN : (W : Set X) ∈ 𝓝ˢ (B ∩ C) := W.isOpen.mem_nhdsSet.mpr hWBC
  rw [hB.nhdsSet_inter_eq hC, Filter.mem_inf_iff_superset] at hWN
  obtain ⟨T₁, hT₁, T₂, hT₂, hT⟩ := hWN
  obtain ⟨M₁, hM₁, hBM, hMT₁⟩ := mem_nhdsSet_iff_exists.mp hT₁
  obtain ⟨M₂, hM₂, hCM, hMT₂⟩ := mem_nhdsSet_iff_exists.mp hT₂
  let W₁ := V₁ ⊓ (⟨M₁, hM₁⟩ : Opens X)
  let W₂ := V₂ ⊓ (⟨M₂, hM₂⟩ : Opens X)
  have h₁' : W₁ ≤ V₁ := inf_le_left
  have h₂' : W₂ ≤ V₂ := inf_le_left
  have hWW : W₁ ⊓ W₂ ≤ W := fun _ hx => hT ⟨hMT₁ hx.1.2, hMT₂ hx.2.2⟩
  have cover : B ∪ C ⊆ ↑(W₁ ⊔ W₂) := by
    rintro z (hz | hz)
    · exact Opens.mem_sup.mpr (Or.inl ⟨hBV hz, hBM hz⟩)
    · exact Opens.mem_sup.mpr (Or.inr ⟨hCV hz, hCM hz⟩)
  let v₁ := S.X₂.presheaf.map (homOfLE h₁').op s₁
  let v₂ := S.X₂.presheaf.map (homOfLE h₂').op s₂ +
    S.f.hom.app (op W₂) (S.X₁.presheaf.map (homOfLE le_top).op b)
  have hab :
      S.X₁.presheaf.map (homOfLE (hWW.trans hW)).op a =
        S.X₁.presheaf.map (homOfLE le_top).op b := by
    have hz := congrArg (S.X₁.presheaf.map (homOfLE hWW).op) he
    rwa [presheaf_map_map_apply, map_zero, show
      S.X₁.presheaf.map (homOfLE (hWW.trans hW)).op a' =
        S.X₁.presheaf.map (homOfLE (hWW.trans hW)).op a -
          S.X₁.presheaf.map (homOfLE le_top).op b by
            rw [show a' = _ from rfl, map_sub, presheaf_map_map_apply], sub_eq_zero] at hz
  obtain ⟨s, hleft, hright⟩ := exists_glue₂ S.X₂ v₁ v₂ (by
    dsimp [v₁, v₂]
    rw [map_add, presheaf_map_map_apply, presheaf_map_map_apply,
      ← naturality_apply, presheaf_map_map_apply, ← hab, naturality_apply,
      ha, map_sub, presheaf_map_map_apply, presheaf_map_map_apply]
    abel)
  refine ⟨W₁ ⊔ W₂, cover, sup_le (h₁'.trans hV₁) (h₂'.trans hV₂), s, ?_⟩
  have h₁U : W₁ ≤ W₁ ⊔ W₂ := le_sup_left
  have h₂U : W₂ ≤ W₁ ⊔ W₂ := le_sup_right
  let u : W₁ ⊔ W₂ ≤ U := sup_le (h₁'.trans hV₁) (h₂'.trans hV₂)
  apply TopCat.Sheaf.eq_of_locally_eq₂ S.X₃.toMathlib (homOfLE h₁U) (homOfLE h₂U) le_rfl
  · change S.X₃.presheaf.map (homOfLE h₁U).op (S.g.hom.app _ s) =
      S.X₃.presheaf.map (homOfLE h₁U).op (S.X₃.presheaf.map (homOfLE u).op t)
    rw [← naturality_apply S.g, hleft]
    dsimp [v₁]
    rw [naturality_apply S.g, hs₁, presheaf_map_map_apply, presheaf_map_map_apply]
  · change S.X₃.presheaf.map (homOfLE h₂U).op (S.g.hom.app _ s) =
      S.X₃.presheaf.map (homOfLE h₂U).op (S.X₃.presheaf.map (homOfLE u).op t)
    rw [← naturality_apply S.g, hright]
    dsimp [v₂]
    have hg (c : S.X₁.presheaf.obj (op W₂)) : S.g.hom.app _ (S.f.hom.app _ c) = 0 :=
      shortComplex_g_f_apply (Sc := S) W₂ c
    rw [map_add, naturality_apply S.g, hs₂, hg, add_zero,
      presheaf_map_map_apply, presheaf_map_map_apply]

/-- On a compact Hausdorff space, a section of the quotient of a short exact sequence with
soft kernel lifts to the middle sheaf on a neighbourhood of any compact subset of its domain. -/
theorem exists_lift_near_compact_of_isSoft [CompactSpace X] [T2Space X] (hS : S.ShortExact)
    (hsoft : IsSoft S.X₁) {C : Set X} (hC : IsCompact C) (hCU : C ⊆ U) :
    ∃ (W : Opens X) (_ : C ⊆ W) (hW : W ≤ U) (s : S.X₂.presheaf.obj (op W)),
      S.g.hom.app (op W) s = S.X₃.presheaf.map (homOfLE hW).op t := by
  classical
  have hloc := (TopCat.Sheaf.isLocallySurjective_iff_epi S.g).2 hS.epi_g
  have localLift (x : C) :
      ∃ D : Set X, IsClosed D ∧ x.1 ∈ interior D ∧ LiftNear S t D := by
    obtain ⟨V, hVU, ⟨s, hs⟩, hxV⟩ :=
      (TopCat.Presheaf.isLocallySurjective_iff S.g.hom).1 hloc U t x.1 (hCU x.2)
    obtain ⟨D, hxD, hD, hDV⟩ := exists_mem_nhds_isClosed_subset (V.isOpen.mem_nhds hxV)
    exact ⟨D, hD, mem_interior_iff_mem_nhds.mpr hxD, V, hDV, hVU, s, hs⟩
  choose D hD hxD hL using localLift
  obtain ⟨indices, hcover⟩ := hC.elim_finite_subcover (fun x => interior (D x))
    (fun _ => isOpen_interior) (fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, hxD ⟨x, hx⟩⟩)
  let W (J : Finset C) : Set X := ⋃ x ∈ (J : Set C), D x
  have hclosed (J : Finset C) : IsClosed (W J) :=
    isClosed_biUnion_finset fun x _ => hD x
  have lift (J : Finset C) : LiftNear S t (W J) := by
    induction J using Finset.induction_on with
    | empty =>
      have hempty : W ∅ = ∅ := by simp [W]
      rw [hempty]
      refine ⟨⊥, empty_subset _, bot_le, 0, ?_⟩
      exact TopCat.Presheaf.section_ext S.X₃ _ _ _ fun _ hx => False.elim hx
    | insert a J _ ih =>
      have hW : W (insert a J) = D a ∪ W J := by
        simp only [W, Finset.coe_insert, Set.biUnion_insert]
      rw [hW]
      exact liftNear_union S t hS hsoft (hD a) (hclosed J)
        ((hD a).inter (hclosed J)).isCompact (hL a) ih
  obtain ⟨V, hWV, hVU, s, hs⟩ := lift indices
  refine ⟨V, ?_, hVU, s, hs⟩
  intro x hx
  apply hWV
  obtain ⟨a, ha⟩ := mem_iUnion.mp (hcover hx)
  obtain ⟨haI, hax⟩ := mem_iUnion.mp ha
  exact mem_iUnion.mpr ⟨a, mem_iUnion.mpr ⟨haI, interior_subset hax⟩⟩

end Lifting

/-- With a soft first term on a compact Hausdorff space, a short exact sequence is surjective
on global sections at the quotient. -/
theorem surjective_globalSections_of_isSoft [CompactSpace X] [T2Space X]
    {S : ShortComplex (TopologicalSheaf (ModuleCat.{0} k) X)} (hS : S.ShortExact) (hsoft : IsSoft S.X₁) :
    Function.Surjective (S.g.hom.app (op ⊤)) := by
  intro t
  obtain ⟨W, htop, hW, s, hs⟩ :=
    exists_lift_near_compact_of_isSoft S t hS hsoft isCompact_univ (le_refl (⊤ : Opens X))
  have hWtop : W = ⊤ := top_unique htop
  subst W
  refine ⟨s, ?_⟩
  rwa [presheaf_map_eq _ _ (𝟙 _), CategoryTheory.Functor.map_id, ConcreteCategory.id_apply] at hs

/-- The quotient in a short exact sequence of sheaves with soft first and middle terms
on a compact Hausdorff space is soft. -/
theorem isSoft_of_shortExact [CompactSpace X] [T2Space X]
    {S : ShortComplex (TopologicalSheaf (ModuleCat.{0} k) X)} (hS : S.ShortExact)
    (h₁ : IsSoft S.X₁) (h₂ : IsSoft S.X₂) : IsSoft S.X₃ := by
  intro C hC a
  let i := subspaceInclusion C
  let := isCompact_iff_compactSpace.mp hC
  obtain ⟨U, hU, t, ht⟩ :=
    exists_pullbackUnitRes_eq_of_compactSpace i S.X₃ (𝟙 X) Topology.IsInducing.subtypeVal a
  have hCU : C ⊆ U := fun x hx => hU (show (⟨x, hx⟩ : TopCat.of C) ∈
    (⊤ : Opens (TopCat.of C)) from trivial)
  obtain ⟨V, hCV, hV, s, hs⟩ := exists_lift_near_compact_of_isSoft S t hS h₁ hC hCU
  have hV' : ⊤ ≤ (Opens.map i).obj V := fun x _ => hCV x.2
  obtain ⟨b, hb⟩ := h₂ C hC ((pullbackUnitRes k i S.X₂ hV') s)
  refine ⟨S.g.hom.app (op ⊤) b, ?_⟩
  have htop : (⊤ : Opens (TopCat.of C)) ≤ (Opens.map i).obj ⊤ := le_rfl
  change pullbackUnitRes k i S.X₂ htop b = pullbackUnitRes k i S.X₂ hV' s at hb
  change pullbackUnitRes k i S.X₃ htop (S.g.hom.app (op ⊤) b) = a
  rw [pullbackUnitRes_naturality_apply i S.g htop b, hb,
    ← pullbackUnitRes_naturality_apply i S.g hV' s, hs,
    pullbackUnitRes_restrict i S.X₃ hU hV' hV]
  exact ht

private local instance pushforwardToPtAdditive :
    (TopologicalSheaf.pushforward (ModuleCat.{0} k) (toPt X)).Additive :=
  pushforward_additive k (toPt X)

/-- Soft sheaves form an acyclic class for the direct image to a point on a compact
Hausdorff space. -/
theorem acyclicClass_isSoft [CompactSpace X] [T2Space X] :
    AcyclicClass (TopologicalSheaf.pushforward (ModuleCat.{0} k) (toPt X)) IsSoft where
  zero F hF := @isSoft_of_isFlasque k _ X inferInstance F (isFlasque_of_isZero hF)
  quot S hS h₁ h₂ := isSoft_of_shortExact hS h₁ h₂
  retract {F A₁ A₂} p₁ i₁ p₂ i₂ h₁ h₂ h := by
    intro C hC t
    let j := subspaceInclusion C
    let P := TopologicalSheaf.pullback (ModuleCat.{0} k) j
    have htop : (⊤ : Opens (TopCat.of C)) ≤ (Opens.map j).obj ⊤ := le_rfl
    obtain ⟨a, ha⟩ := h₁ C hC ((P.map p₁).hom.app (op ⊤) t)
    obtain ⟨b, hb⟩ := h₂ C hC ((P.map p₂).hom.app (op ⊤) t)
    refine ⟨i₁.hom.app (op ⊤) a + i₂.hom.app (op ⊤) b, ?_⟩
    change pullbackUnitRes k j A₁ htop a = _ at ha
    change pullbackUnitRes k j A₂ htop b = _ at hb
    change pullbackUnitRes k j F htop _ = t
    rw [map_add, pullbackUnitRes_naturality_apply j i₁ htop,
      pullbackUnitRes_naturality_apply j i₂ htop, ha, hb]
    have : P.Additive := pullback_additive k j
    have hP := congrArg P.map h
    rw [P.map_add, P.map_comp, P.map_comp, P.map_id] at hP
    exact congrArg (fun φ : P.obj F ⟶ P.obj F => φ.hom.app (op ⊤) t) hP
  shortExact S hS hsoft := by
    let F := TopologicalSheaf.pushforward (ModuleCat.{0} k) (toPt X)
    have key : PreservesFiniteLimits F → ∀ S : ShortComplex (TopologicalSheaf (ModuleCat.{0} k) X),
        S.ShortExact → (S.map F).Exact ∧ Mono (F.map S.f) :=
      ((Functor.preservesFiniteLimits_tfae F).out 4 1).1
    have h := key (preservesFiniteLimits_pushforward (toPt X)) S hS
    refine ShortComplex.ShortExact.mk' h.1 h.2 ?_
    apply (TopCat.Sheaf.isLocallySurjective_iff_epi
      (TopologicalSheaf.homToMathlib (S.map F).g)).mp
    apply (TopCat.Presheaf.isLocallySurjective_iff _).mpr
    intro U s p hp
    obtain rfl := eq_top_of_mem_pt hp
    obtain ⟨t, ht⟩ := surjective_globalSections_of_isSoft hS hsoft s
    exact ⟨⊤, le_rfl, ⟨t, ht.trans (TopCat.Presheaf.restrict_self s).symm⟩, hp⟩
  injective I h := by
    letI : Injective I := h
    exact @isSoft_of_isFlasque k _ X inferInstance I
      (@isFlasque_of_injective k _ _ I.toMathlib (TopologicalSheaf.injectiveToMathlib I))

/-- Bounded-below complexes of soft sheaves on a compact Hausdorff space compute their
derived global sections. -/
theorem isIso_rightDerivedFunctorPlusUnit_app_toPt_of_isSoft [CompactSpace X] [T2Space X]
    [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) X)]
    [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) pt)]
    (K : CochainComplex.Plus (TopologicalSheaf (ModuleCat.{0} k) X)) (hK : ∀ n, IsSoft (K.obj.X n)) :
    IsIso ((TopologicalSheaf.pushforward (ModuleCat.{0} k) (toPt X)).rightDerivedFunctorPlusUnit.app
      K) :=
  have := preservesFiniteLimits_pushforward (k := k) (toPt X)
  isIso_rightDerivedFunctorPlusUnit_app_of_acyclicClass acyclicClass_isSoft K hK

/-- A soft sheaf on a compact Hausdorff space has zero cohomology in positive degrees. -/
theorem isZero_H_of_isSoft [CompactSpace X] [T2Space X]
    [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) X)]
    [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) pt)]
    (G : TopologicalSheaf (ModuleCat.{0} k) X) (hG : IsSoft G) {n : ℤ} (hn : 0 < n) :
    IsZero ((DerivedCategory.Plus.homologyFunctor _ n).obj
      ((pushforwardPlus k (toPt X)).obj ((DerivedCategory.Plus.singleFunctor _ 0).obj G))) := by
  let F := TopologicalSheaf.pushforward (ModuleCat.{0} k) (toPt X)
  have hterm (m : ℤ) : IsSoft ((singlePlus 0 G).obj.X m) := by
    change IsSoft (((CochainComplex.singleFunctor _ 0).obj G).X m)
    by_cases hm : m = 0
    · subst m
      rwa [HomologicalComplex.single_obj_X_self]
    · exact (acyclicClass_isSoft (k := k) (X := X)).zero _
        (HomologicalComplex.isZero_single_obj_X _ _ _ _ hm)
  have := isIso_rightDerivedFunctorPlusUnit_app_toPt_of_isSoft (singlePlus 0 G) hterm
  have h : IsIso ((singleRightDerivedFunctorPlusComparison F 0).app G) := by
    rw [singleRightDerivedFunctorPlusComparison_app]
    infer_instance
  exact (DerivedCategory.Plus.isZero_homology_of_isLE
    ((DerivedCategory.Plus.singleFunctor _ 0).obj (F.obj G)) 0 n hn).of_iso
    ((DerivedCategory.Plus.homologyFunctor _ n).mapIso
      (asIso ((singleRightDerivedFunctorPlusComparison F 0).app G)).symm)

end TDA.Sheaf
