import TDA.Sheaf.ClosedEmbedding
import TDA.Sheaf.StalkPullback

/-!
# The restriction sequence of a two-piece closed cover

For a closed cover by two subspaces, the adjunction units and the difference of
restrictions form a short exact sequence. At a point of the cover the sequence
splits, using the identification of stalks along an embedding.
-/

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace Topology
open CategoryTheory.Functor
open TopCat.Presheaf
open ZeroObject

namespace TDA.Sheaf

variable (k : Type) [Ring k] {X : TopCat.{0}}

set_option quotPrecheck false in
local notation "Sh" => TopologicalSheaf (ModuleCat.{0} k) X
set_option quotPrecheck false in
local notation "St[" x "]" =>
  TopologicalSheaf.forget (ModuleCat.{0} k) X ⋙ stalkFunctor (ModuleCat.{0} k) x

/-- Restrict a sheaf to a subspace and take its direct image on the ambient space. -/
abbrev subspaceRestriction (A : Set X) : Sh ⥤ Sh :=
  TopologicalSheaf.pullback (ModuleCat.{0} k) (subspaceInclusion A) ⋙
    TopologicalSheaf.pushforward (ModuleCat.{0} k) (subspaceInclusion A)

/-- The adjunction unit of restriction to a subspace. -/
abbrev subspaceRestrictionUnit (A : Set X) : 𝟭 Sh ⟶ subspaceRestriction k A :=
  (TopologicalSheaf.pullbackPushforwardAdjunction (ModuleCat.{0} k) (subspaceInclusion A)).unit

/-- Restriction from a subspace to a smaller subspace, as a morphism of sheaves on the
ambient space. -/
def subspaceRestrictionMap {A B : Set X} (h : B ⊆ A) :
    subspaceRestriction k A ⟶ subspaceRestriction k B :=
  let j : TopCat.of B ⟶ TopCat.of A := TopCat.ofHom (ContinuousMap.inclusion h)
  let i := subspaceInclusion A
  let l := subspaceInclusion B
  whiskerRight (whiskerLeft (TopologicalSheaf.pullback (ModuleCat.{0} k) i)
    (TopologicalSheaf.pullbackPushforwardAdjunction (ModuleCat.{0} k) j).unit)
      (TopologicalSheaf.pushforward (ModuleCat.{0} k) i) ≫
    whiskerRight (pullbackCompIso k j i).hom (TopologicalSheaf.pushforward (ModuleCat.{0} k) l)

@[reassoc (attr := simp)]
theorem subspaceRestrictionUnit_comp_map {A B : Set X} (h : B ⊆ A) (F : Sh) :
    (subspaceRestrictionUnit k A).app F ≫ (subspaceRestrictionMap k h).app F =
      (subspaceRestrictionUnit k B).app F :=
  unit_pullbackCompIso_hom_app k (TopCat.ofHom (ContinuousMap.inclusion h))
    (subspaceInclusion A) F

/-- At a point of a subspace, the restriction unit induces an isomorphism on stalks. -/
theorem isIso_stalk_subspaceRestrictionUnit (A : Set X) (F : Sh)
    {x : X} (hx : x ∈ A) : IsIso ((St[x]).map ((subspaceRestrictionUnit k A).app F)) := by
  let i := subspaceInclusion A
  let z : TopCat.of A := ⟨x, hx⟩
  let G := (TopologicalSheaf.pullback (ModuleCat.{0} k) i).obj F
  let e := (stalkPushforwardNatIso k (f := i) IsEmbedding.subtypeVal z).app G
  have h : (St[x]).map ((subspaceRestrictionUnit k A).app F) ≫ e.hom =
      (stalkPullbackSheafIso k i F z).hom := by
    apply stalk_hom_ext
    intro U hU
    change F.presheaf.germ U x hU ≫
        (stalkFunctor _ x).map ((subspaceRestrictionUnit k A).app F).hom ≫
          G.presheaf.stalkPushforward _ i z =
      F.presheaf.germ U x hU ≫ (stalkPullbackSheafIso k i F z).hom
    erw [stalkFunctor_map_germ_assoc]
    have hg := stalkPushforward_germ (ModuleCat.{0} k) i G.presheaf U z hU
    change ((subspaceRestrictionUnit k A).app F).hom.app (op U) ≫
        (((TopCat.Presheaf.pushforward (ModuleCat.{0} k) i).obj G.presheaf).germ U (i z) hU ≫
          G.presheaf.stalkPushforward _ i z) = _
    erw [hg]
    exact (germ_stalkPullbackSheafIso_hom k i F U z hU).symm
  have he : IsIso ((St[x]).map ((subspaceRestrictionUnit k A).app F) ≫ e.hom) :=
    h.symm ▸ (stalkPullbackSheafIso k i F z).isIso_hom
  exact @IsIso.of_isIso_comp_right _ _ _ _ _ _ e.hom e.isIso_hom he

/-- The direct image of the restriction to a closed subspace has zero stalks outside it. -/
theorem isZero_stalk_subspaceRestriction {A : Set X} (hA : IsClosed A) (F : Sh)
    {x : X} (hx : x ∉ A) : IsZero ((St[x]).obj ((subspaceRestriction k A).obj F)) := by
  have hi : Set.range (subspaceInclusion A) = A := Subtype.range_coe
  apply isZero_stalk_pushforward_of_notMem_range k (hi.symm ▸ hA)
  simpa only [hi] using hx

private abbrev restrictionComplex {C : Type*} [Category C] [Preadditive C] [HasBinaryBiproducts C]
    {W A B D : C} (a : W ⟶ A) (b : W ⟶ B) (c : A ⟶ D) (d : B ⟶ D) (h : a ≫ c = b ≫ d) :
    ShortComplex C :=
  .mk (biprod.lift a b) (biprod.desc c (-d)) (by simp [biprod.lift_desc, h])

private theorem restrictionComplex_shortExact_left {C : Type*} [Category C] [Preadditive C]
    [HasZeroObject C] [HasBinaryBiproducts C] {W A B D : C}
    (a : W ⟶ A) (b : W ⟶ B) (c : A ⟶ D) (d : B ⟶ D) (h : a ≫ c = b ≫ d)
    [IsIso a] [IsIso d] : (restrictionComplex a b c d h).ShortExact := by
  have h' : inv a ≫ b = c ≫ inv d := by
    rw [← cancel_mono d, Category.assoc, Category.assoc, IsIso.inv_hom_id,
      Category.comp_id, ← h]
    simp
  refine ShortComplex.Splitting.shortExact
    (S := restrictionComplex a b c d h)
    ⟨biprod.fst ≫ inv a, -inv d ≫ biprod.inr, ?_, ?_, ?_⟩
  · simp [restrictionComplex]
  · simp [restrictionComplex, Preadditive.neg_comp, Preadditive.comp_neg]
  · apply biprod.hom_ext' <;> apply biprod.hom_ext <;>
      simp [restrictionComplex, Preadditive.comp_add, Preadditive.add_comp,
        Preadditive.neg_comp, Preadditive.comp_neg, h']

private theorem restrictionComplex_shortExact_right {C : Type*} [Category C] [Preadditive C]
    [HasZeroObject C] [HasBinaryBiproducts C] {W A B D : C}
    (a : W ⟶ A) (b : W ⟶ B) (c : A ⟶ D) (d : B ⟶ D) (h : a ≫ c = b ≫ d)
    [IsIso b] [IsIso c] : (restrictionComplex a b c d h).ShortExact := by
  have h' : inv b ≫ a = d ≫ inv c := by
    rw [← cancel_mono c, Category.assoc, Category.assoc, IsIso.inv_hom_id,
      Category.comp_id, h]
    simp
  refine ShortComplex.Splitting.shortExact
    (S := restrictionComplex a b c d h)
    ⟨biprod.snd ≫ inv b, inv c ≫ biprod.inl, ?_, ?_, ?_⟩
  · simp [restrictionComplex]
  · simp [restrictionComplex]
  · apply biprod.hom_ext' <;> apply biprod.hom_ext <;>
      simp [restrictionComplex, Preadditive.comp_add, Preadditive.add_comp,
        Preadditive.neg_comp, h']

/-- The augmentation to the two restrictions and the difference of restrictions to the
intersection. -/
def closedCoverSequence (A B : Set X) (F : Sh) : ShortComplex Sh :=
  restrictionComplex ((subspaceRestrictionUnit k A).app F) ((subspaceRestrictionUnit k B).app F)
    ((subspaceRestrictionMap k Set.inter_subset_left).app F)
    ((subspaceRestrictionMap k Set.inter_subset_right).app F) (by simp)

private theorem shortExact_of_stalkwise (S : ShortComplex Sh)
    (h : ∀ x : X, (S.map (St[x])).ShortExact) : S.ShortExact where
  exact := (TopCat.Sheaf.exact_iff_stalkFunctor_map_exact S).2 fun x => (h x).exact
  mono_f := by
    let T := ShortComplex.mk (0 : 0 ⟶ S.X₁) S.f (by simp)
    apply (T.exact_iff_mono rfl).1
    refine (TopCat.Sheaf.exact_iff_stalkFunctor_map_exact T).2 ?_
    intro x
    have hT : (T.map (St[x])).f = 0 := (St[x]).map_zero _ _
    exact ((T.map (St[x])).exact_iff_mono hT).2 (h x).mono_f
  epi_g := by
    let T := ShortComplex.mk S.g (0 : S.X₃ ⟶ 0) (by simp)
    apply (T.exact_iff_epi rfl).1
    refine (TopCat.Sheaf.exact_iff_stalkFunctor_map_exact T).2 ?_
    intro x
    have hT : (T.map (St[x])).g = 0 := (St[x]).map_zero _ _
    exact ((T.map (St[x])).exact_iff_epi hT).2 (h x).epi_g

/-- The augmented restriction sequence of a two-piece closed cover is short exact. -/
theorem closedCoverSequence_shortExact {A B : Set X} (hA : IsClosed A) (hB : IsClosed B)
    (hAB : A ∪ B = Set.univ) (F : Sh) : (closedCoverSequence k A B F).ShortExact := by
  apply shortExact_of_stalkwise
  intro x
  let St := St[x]
  have : St.Additive := inferInstanceAs (St[x]).Additive
  have : PreservesFiniteLimits St := inferInstanceAs (PreservesFiniteLimits (St[x]))
  have : PreservesBinaryBiproducts St := preservesBinaryBiproducts_of_preservesBinaryProducts St
  let a := St.map ((subspaceRestrictionUnit k A).app F)
  let b := St.map ((subspaceRestrictionUnit k B).app F)
  let c := St.map ((subspaceRestrictionMap k (A := A) (B := A ∩ B) Set.inter_subset_left).app F)
  let d := St.map ((subspaceRestrictionMap k (A := B) (B := A ∩ B) Set.inter_subset_right).app F)
  have h : a ≫ c = b ≫ d := by simp [a, b, c, d, ← Functor.map_comp]
  let T := restrictionComplex a b c d h
  let e := St.mapBiprod ((subspaceRestriction k A).obj F) ((subspaceRestriction k B).obj F)
  have eS : (closedCoverSequence k A B F).map St ≅ T := by
    refine ShortComplex.isoMk (Iso.refl _) e (Iso.refl _) ?_ ?_
    · simp only [Iso.refl_hom]
      exact (biprod.map_lift_mapBiprod St _ _ _ _).symm
    · simp only [Iso.refl_hom]
      change e.hom ≫ biprod.desc c (-d) = St.map (biprod.desc _ _)
      rw [← St.map_neg]
      exact biprod.mapBiprod_hom_desc St _ _ _ _

  apply (ShortComplex.shortExact_iff_of_iso eS).2
  have hx : x ∈ A ∪ B := hAB.symm ▸ Set.mem_univ x
  rcases hx with hx | hx
  · have : IsIso a := isIso_stalk_subspaceRestrictionUnit k A F hx
    have : IsIso d := by
      by_cases hy : x ∈ B
      · have : IsIso b := isIso_stalk_subspaceRestrictionUnit k B F hy
        have : IsIso (b ≫ d) := by
          dsimp only [b, d]
          rw [← Functor.map_comp, subspaceRestrictionUnit_comp_map]
          exact isIso_stalk_subspaceRestrictionUnit k (A ∩ B) F ⟨hx, hy⟩
        exact IsIso.of_isIso_comp_left b d
      · exact isIso_of_source_target_iso_zero d
          (isZero_stalk_subspaceRestriction k hB F hy).isoZero
          (isZero_stalk_subspaceRestriction k (hA.inter hB) F (fun z => hy z.2)).isoZero
    exact restrictionComplex_shortExact_left a b c d h
  · have : IsIso b := isIso_stalk_subspaceRestrictionUnit k B F hx
    have : IsIso c := by
      by_cases hy : x ∈ A
      · have : IsIso a := isIso_stalk_subspaceRestrictionUnit k A F hy
        have : IsIso (a ≫ c) := by
          dsimp only [a, c]
          rw [← Functor.map_comp, subspaceRestrictionUnit_comp_map]
          exact isIso_stalk_subspaceRestrictionUnit k (A ∩ B) F ⟨hy, hx⟩
        exact IsIso.of_isIso_comp_left a c
      · exact isIso_of_source_target_iso_zero c
          (isZero_stalk_subspaceRestriction k hA F hy).isoZero
          (isZero_stalk_subspaceRestriction k (hA.inter hB) F (fun z => hy z.1)).isoZero
    exact restrictionComplex_shortExact_right a b c d h

end TDA.Sheaf
