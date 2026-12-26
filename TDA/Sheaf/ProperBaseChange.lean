import TDA.Sheaf.SoftAcyclic
import Mathlib.Topology.Category.TopCat.Limits.Pullbacks
import Mathlib.Topology.Maps.Proper.Basic

/-!
# Proper base change

For a proper map from a regular Hausdorff space to a Hausdorff space, the derived
base-change mate of any pullback square is an isomorphism. The point comparison uses
the underived compact-fibre comparison on injective models. The restrictions of their
terms to compact Hausdorff fibres are soft and compute derived sections.
-/

noncomputable section

open CategoryTheory Limits Topology TopologicalSpace

namespace TDA.Sheaf

variable (k : Type) [Ring k]

section Point

variable {K X Y : TopCat.{0}}
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) X)]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) Y)]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) K)]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) pt)]
  {f : X ⟶ Y} {y : Y} {i : K ⟶ X}

private local instance pushforwardToPtAdditive :
    (TopologicalSheaf.pushforward (ModuleCat.{0} k) (toPt K)).Additive :=
  pushforward_additive k (toPt K)

/-- If both models compute the direct images, an invertible termwise mate gives an invertible
derived mate on the localisation of the model. -/
private theorem isIso_baseChange_app_Q_of_isIso (w : i ≫ f = toPt K ≫ ptOf y)
    (J : CochainComplex.Plus (TopologicalSheaf (ModuleCat.{0} k) X))
    [IsIso ((TopologicalSheaf.pushforward (ModuleCat.{0} k) f).rightDerivedFunctorPlusUnit.app J)]
    [IsIso ((TopologicalSheaf.pushforward (ModuleCat.{0} k) (toPt K)).rightDerivedFunctorPlusUnit.app
      ((TopologicalSheaf.pullback (ModuleCat.{0} k) i).mapCochainComplexPlus.obj J))]
    [IsIso ((baseChangeCochain k w).app J)] :
    IsIso ((baseChange k w).app (DerivedCategory.Plus.Q.obj J)) := by
  rw [← isIso_comp_left_iff ((pullbackPlus k (ptOf y)).map
    ((TopologicalSheaf.pushforward (ModuleCat.{0} k) f).rightDerivedFunctorPlusUnit.app J)),
    baseChange_app_Q]
  infer_instance

/-- Every bounded-below derived object is isomorphic to the localisation of a bounded-below
complex with injective terms. -/
private theorem isIso_baseChange_of_injectiveModels (w : i ≫ f = toPt K ≫ ptOf y)
    (h : ∀ (J : CochainComplex.Plus (TopologicalSheaf (ModuleCat.{0} k) X)),
      (∀ m : ℤ, Injective (J.obj.X m)) →
      IsIso ((baseChange k w).app (DerivedCategory.Plus.Q.obj J))) :
    IsIso (baseChange k w) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro F
  obtain ⟨n, hn⟩ := F.property
  have : F.IsGE n := (F.isGE_ι_obj_iff n).1 hn
  obtain ⟨L, _, ⟨e⟩⟩ := DerivedCategory.Plus.exists_injective_nonempty_iso F n
  rw [← NatTrans.isIso_app_iff_of_iso (baseChange k w) e]
  exact h _ (fun m => (L.obj.X m).property)

/-- On an injective complex, the point comparison is invertible when the restricted terms
are soft and the underived point comparison is invertible termwise. -/
private theorem isIso_baseChange_app_Q_of_injective_of_isSoft [CompactSpace K] [T2Space K]
    (w : i ≫ f = toPt K ≫ ptOf y)
    (J : CochainComplex.Plus (TopologicalSheaf (ModuleCat.{0} k) X))
    (hJ : ∀ m : ℤ, Injective (J.obj.X m))
    (hsoft : ∀ m : ℤ, IsSoft
      (((TopologicalSheaf.pullback (ModuleCat.{0} k) i).mapCochainComplexPlus.obj J).obj.X m))
    (hbc : ∀ F : TopologicalSheaf (ModuleCat.{0} k) X, IsIso ((baseChangeSheaf k w).app F)) :
    IsIso ((baseChange k w).app (DerivedCategory.Plus.Q.obj J)) := by
  have := isIso_rightDerivedFunctorPlusUnit_app_of_injective
    (TopologicalSheaf.pushforward (ModuleCat.{0} k) f) J
  have := isIso_rightDerivedFunctorPlusUnit_app_toPt_of_isSoft
    ((TopologicalSheaf.pullback (ModuleCat.{0} k) i).mapCochainComplexPlus.obj J) hsoft
  have := isIso_baseChangeCochain_app k w hbc J
  exact isIso_baseChange_app_Q_of_isIso k w J

end Point

/-- The derived point base-change mate is invertible for a closed map with a compact Hausdorff
fibre whose topology is induced by a map into a regular space. -/
theorem isIso_baseChange_of_compactFibre {K X Y A : TopCat.{0}}
    [CompactSpace K] [T2Space K] [RegularSpace A]
    [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) X)]
    [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) Y)]
    [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) K)]
    [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) pt)]
    {f : X ⟶ Y} (hf : IsClosedMap f) (y : Y) (i : K ⟶ X)
    (r : X ⟶ A) (hi : IsInducing (i ≫ r)) (hrange : Set.range i = f ⁻¹' {y})
    (w : i ≫ f = toPt K ≫ ptOf y) : IsIso (baseChange k w) := by
  apply isIso_baseChange_of_injectiveModels k w
  intro J hJ
  refine isIso_baseChange_app_Q_of_injective_of_isSoft k w J hJ ?_
    (isIso_baseChangeSheaf_app_of_compactFibre hf y i r hi hrange w)
  intro m
  exact @isSoft_pullback_of_isFlasque k _ K X A _ i r hi (J.obj.X m)
    (isFlasque_of_injective k (J.obj.X m).toMathlib)

section Pullback

variable {X Y X' Y' : TopCat.{0}} {f : X ⟶ Y} {g : Y' ⟶ Y}
  {f' : X' ⟶ Y'} {g' : X' ⟶ X}

private theorem isClosedMap_of_isPullback [T2Space Y] (hf : IsProperMap f)
    (h : IsPullback g' f' f g) : IsClosedMap f' := by
  let e := h.isoPullback ≪≫ TopCat.pullbackIsoProdSubtype f g
  have hclosed : IsClosed {p : X × Y' | f p.1 = g p.2} :=
    isClosed_eq (f.hom.continuous.comp continuous_fst) (g.hom.continuous.comp continuous_snd)
  have heq : (fun x : X' => (g' x, f' x)) = Subtype.val ∘ TopCat.homeoOfIso e := by
    funext x
    change (g' x, f' x) = ((TopCat.pullbackIsoProdSubtype f g).hom
      (h.isoPullback.hom x)).1
    rw [TopCat.pullbackIsoProdSubtype_hom_apply]
    exact Prod.ext (CategoryTheory.congr_fun h.isoPullback_hom_fst x).symm
      (CategoryTheory.congr_fun h.isoPullback_hom_snd x).symm
  have hj : IsClosedMap (fun x : X' => (g' x, f' x)) := by
    rw [heq]
    exact hclosed.isClosedEmbedding_subtypeVal.isClosedMap.comp (TopCat.homeoOfIso e).isClosedMap
  intro S hS
  -- Pull back the closed image under `f × id` along the graph of `g`.
  have hImage := (hf.universally_closed Y') _ (hj S hS)
  have hPre := hImage.preimage (g.hom.continuous.prodMk continuous_id)
  convert hPre using 1
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨(g' x, f' x), ⟨x, hx, rfl⟩,
      Prod.ext (CategoryTheory.congr_fun h.w x) rfl⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, hz⟩
    exact ⟨x, hx, congrArg Prod.snd hz⟩

private def fibreMap (h : IsPullback g' f' f g) (z : Y') :
    TopCat.of (f ⁻¹' {g z}) ⟶ X' :=
  h.lift (subspaceInclusion (f ⁻¹' {g z})) (toPt _ ≫ ptOf z) (by
    ext x
    exact x.2)

private theorem fibreMap_fst (h : IsPullback g' f' f g) (z : Y') :
    fibreMap h z ≫ g' = subspaceInclusion (f ⁻¹' {g z}) :=
  h.lift_fst _ _ _

private theorem fibreMap_snd (h : IsPullback g' f' f g) (z : Y') :
    fibreMap h z ≫ f' = toPt _ ≫ ptOf z :=
  h.lift_snd _ _ _

private theorem range_fibreMap (h : IsPullback g' f' f g) (z : Y') :
    Set.range (fibreMap h z) = f' ⁻¹' {z} := by
  ext x
  change (∃ a, fibreMap h z a = x) ↔ f' x = z
  constructor
  · rintro ⟨a, rfl⟩
    exact CategoryTheory.congr_fun (fibreMap_snd h z) a
  · intro hx
    have ha : g' x ∈ f ⁻¹' {g z} := by
      change f (g' x) = g z
      exact (CategoryTheory.congr_fun h.w x).trans (congrArg (fun y => g y) hx)
    let a : TopCat.of (f ⁻¹' {g z}) := ⟨g' x, ha⟩
    refine ⟨a, ?_⟩
    have he : ptOf a ≫ fibreMap h z = ptOf x :=
      h.hom_ext (by rw [Category.assoc, fibreMap_fst]; rfl)
        (by rw [Category.assoc, fibreMap_snd]; ext; exact hx.symm)
    exact CategoryTheory.congr_fun he PUnit.unit

variable [RegularSpace X] [T2Space X] [T2Space Y]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) X)]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) Y)]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) X')]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) Y')]

/-- For a proper map from a regular Hausdorff space to a Hausdorff space and a pullback square,
the canonical base-change morphism `Rf_* ⋙ g⁻¹ ⟶ g'⁻¹ ⋙ Rf'_*` is an isomorphism on
`D⁺`. In particular this applies to proper maps between locally compact Hausdorff spaces. -/
theorem isIso_baseChange_of_isProperMap (hf : IsProperMap f) (h : IsPullback g' f' f g) :
    IsIso (baseChange k h.w) := by
  let K (z : Y') := TopCat.of (f ⁻¹' {g z})
  let j (z : Y') : K z ⟶ X := subspaceInclusion (f ⁻¹' {g z})
  let : HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) pt) := HasDerivedCategory.standard _
  let (z : Y') : HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (K z)) :=
    HasDerivedCategory.standard _
  have (z : Y') : CompactSpace (K z) :=
    isCompact_iff_compactSpace.mp (hf.isCompact_preimage isCompact_singleton)
  have (z : Y') : T2Space (K z) := inferInstanceAs (T2Space (f ⁻¹' {g z} : Set X))
  refine isIso_baseChange_of_fibres k h.w K (fibreMap h) (fibreMap_snd h) ?_ ?_
  · intro z
    have hi : IsInducing (fibreMap h z ≫ g') := by
      rw [fibreMap_fst]
      exact IsInducing.subtypeVal
    exact isIso_baseChange_of_compactFibre k (isClosedMap_of_isPullback hf h) z
      (fibreMap h z) g' hi (range_fibreMap h z) (fibreMap_snd h z)
  · intro z wz
    have hR : Set.range (j z) = f ⁻¹' {g z} := Subtype.range_coe
    have w : j z ≫ f = toPt (K z) ≫ ptOf (g z) := by
      ext x
      exact x.2
    have hpt : ptOf z ≫ g = ptOf (g z) := rfl
    exact (isIso_baseChange_congr k w wz hpt.symm (fibreMap_fst h z).symm).mp
      (isIso_baseChange_of_compactFibre k hf.isClosedMap (g z) (j z) (𝟙 X)
        IsInducing.subtypeVal hR w)

end Pullback

end TDA.Sheaf
