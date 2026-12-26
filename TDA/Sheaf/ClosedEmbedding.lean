import TDA.Sheaf.DerivedPlus

/-!
# Direct image along a closed embedding

At a point in the image of a closed embedding the direct-image stalk is the original
stalk. At a point outside the image it is zero. Direct image therefore preserves exact
sequences of sheaves of modules.
-/

noncomputable section

open CategoryTheory Limits Opposite Topology TopologicalSpace
open TopCat.Presheaf

namespace TDA.Sheaf

variable (k : Type) [Ring k] {X Y : TopCat.{0}}

set_option quotPrecheck false in
local notation "St[" x "]" =>
  TopologicalSheaf.forget (ModuleCat.{0} k) _ ⋙ TopCat.Presheaf.stalkFunctor (ModuleCat.{0} k) x

/-- For an embedding, the direct-image stalk at an image point is the original stalk,
naturally in the sheaf. -/
def stalkPushforwardNatIso {f : X ⟶ Y} (hf : IsEmbedding f) (x : X) :
    TopologicalSheaf.pushforward (ModuleCat.{0} k) f ⋙ St[f x] ≅ St[x] := by
  let τ : TopologicalSheaf.pushforward (ModuleCat.{0} k) f ⋙ St[f x] ⟶ St[x] :=
    { app := fun F => F.presheaf.stalkPushforward (ModuleCat.{0} k) f x
      naturality := by
        intro F G u
        apply TopCat.Presheaf.stalk_hom_ext
        intro U hU
        let P := (TopCat.Presheaf.pushforward (ModuleCat.{0} k) f)
        change (P.obj F.presheaf).germ U (f x) hU ≫
            (stalkFunctor _ (f x)).map (P.map u.hom) ≫
              G.presheaf.stalkPushforward _ f x =
          (P.obj F.presheaf).germ U (f x) hU ≫
            F.presheaf.stalkPushforward _ f x ≫ (stalkFunctor _ x).map u.hom
        erw [stalkFunctor_map_germ_assoc, stalkPushforward_germ_assoc, stalkFunctor_map_germ,
          stalkPushforward_germ]
        rfl }
  have hτ : IsIso τ := (NatTrans.isIso_iff_isIso_app _).2 fun F =>
    stalkPushforward.stalkPushforward_iso_of_isInducing
      (ModuleCat.{0} k) hf.isInducing F.presheaf x
  exact asIso τ

/-- Off the closed image of a map, the direct-image stalk is zero. -/
theorem isZero_stalk_pushforward_of_notMem_range {f : X ⟶ Y} (hf : IsClosed (Set.range f))
    {y : Y} (hy : y ∉ Set.range f) (F : TopologicalSheaf (ModuleCat.{0} k) X) :
    IsZero ((St[y]).obj ((TopologicalSheaf.pushforward (ModuleCat.{0} k) f).obj F)) := by
  let P := ((TopologicalSheaf.pushforward (ModuleCat.{0} k) f).obj F).presheaf
  change IsZero (P.stalk y)
  have hs : ∀ a : P.stalk y, a = 0 := by
    intro a
    obtain ⟨U, hU, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq P a
    let W : Opens Y := U ⊓ ⟨(Set.range f)ᶜ, hf.isOpen_compl⟩
    have hW : y ∈ W := ⟨hU, hy⟩
    have i : W ⟶ U := homOfLE inf_le_left
    have hbot : (Opens.map f).obj W = ⊥ := by
      ext x
      exact ⟨fun hx => hx.2 ⟨x, rfl⟩, False.elim⟩
    have hzero : IsZero (P.obj (op W)) := (TopCat.Sheaf.isTerminalOfEqEmpty F hbot).isZero
    have hres : P.map i.op s = 0 := (ModuleCat.subsingleton_of_isZero hzero).elim _ _
    rw [← P.germ_res_apply i y hW s, hres, map_zero]
  let : Subsingleton (P.stalk y) := ⟨fun a b => (hs a).trans (hs b).symm⟩
  exact ModuleCat.isZero_of_subsingleton _

/-- Direct image along a closed embedding preserves finite colimits as well as finite limits. -/
theorem preservesFiniteColimits_pushforward_of_isClosedEmbedding {f : X ⟶ Y}
    (hf : IsClosedEmbedding f) :
    PreservesFiniteColimits (TopologicalSheaf.pushforward (ModuleCat.{0} k) f) := by
  let F := TopologicalSheaf.pushforward (ModuleCat.{0} k) f
  have he : ∀ S : ShortComplex (TopologicalSheaf (ModuleCat.{0} k) X), S.Exact → (S.map F).Exact := by
    intro S hS
    let T := S.map F
    refine (TopCat.Sheaf.exact_iff_stalkFunctor_map_exact T).2 ?_
    intro y
    change (T.map (TopologicalSheaf.forget (ModuleCat.{0} k) Y ⋙ stalkFunctor (ModuleCat.{0} k) y)).Exact
    by_cases hy : y ∈ Set.range f
    · obtain ⟨x, rfl⟩ := hy
      exact ShortComplex.exact_of_iso (S.mapNatIso (stalkPushforwardNatIso k hf.isEmbedding x)).symm
        ((TopCat.Sheaf.exact_iff_stalkFunctor_map_exact S).1 hS x)
    · exact ShortComplex.exact_of_isZero_X₂ _
        (isZero_stalk_pushforward_of_notMem_range k hf.isClosed_range hy S.X₂)
  have h : PreservesFiniteLimits F ∧ PreservesFiniteColimits F :=
    (Functor.exact_tfae F).out 2 4 |>.mp he
  exact h.2

/-- The inclusion of a subspace into its ambient topological space. -/
def subspaceInclusion (S : Set X) : TopCat.of S ⟶ X :=
  TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩

end TDA.Sheaf
