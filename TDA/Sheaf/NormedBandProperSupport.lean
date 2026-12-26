import TDA.Sheaf.DerivedProperSupport
import TDA.Sheaf.NormedBandDirectImage

/-!
# Band stability for direct images with proper support

On a common closed support for the cohomology of a bounded-below complex, properness of one
map and a uniform displacement bound suffice to transport the ordinary direct-image witness
to the two direct images with proper support.
-/

set_option autoImplicit false

noncomputable section

open CategoryTheory Limits DerivedCategory Topology Metric

namespace TDA.Sheaf

/-- A continuous map at bounded distance from a proper map into a proper metric space is proper. -/
theorem isProperMap_of_dist_le {X V : Type*} [TopologicalSpace X] [MetricSpace V] [ProperSpace V]
    {f g : X → V} (hf : IsProperMap f) (hg : Continuous g) {r : ℝ}
    (h : ∀ x, dist (f x) (g x) ≤ r) : IsProperMap g := by
  rw [isProperMap_iff_isCompact_preimage]
  refine ⟨hg, fun K hK => (hf.isCompact_preimage (hK.cthickening (r := r))).of_isClosed_subset
    (hK.isClosed.preimage hg) fun x hx => ?_⟩
  exact mem_cthickening_of_dist_le (f x) (g x) r K hx (h x)

variable (k : Type) [Ring k] {S X Y : TopCat.{0}}
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) S)]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) X)]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) Y)]

/-- On a common closed support proper over the target, the proper-support image identifies with
the ordinary image of the restriction. Its first arrow is the derived inclusion of sections. -/
def properSupportImageIsoRestricted (i : S ⟶ X) (hi : IsClosedEmbedding i)
    (f : X ⟶ Y) (hf : IsProperMap (i ≫ f)) (F : Plus (TopologicalSheaf (ModuleCat.{0} k) X))
    (hF : ∀ (n : ℤ) (x : X), x ∉ Set.range i →
      IsZero (((Plus.homologyFunctor _ n).obj F).presheaf.stalk x)) :
    (pushforwardWithProperSupportPlus k f).obj F ≅
      (pushforwardPlus k (i ≫ f)).obj ((pullbackPlus k i).obj F) := by
  have := isIso_pushforwardWithProperSupportPlusToPushforward_of_closedSupport k i hi f hf F hF
  have := isIso_derivedUnit_of_closedSupport k i hi F hF
  exact asIso ((pushforwardWithProperSupportPlusToPushforward k f).app F) ≪≫
    (pushforwardPlus k f).mapIso (asIso ((derivedUnit k i).app F)) ≪≫
    ((pushforwardPlusCompIso k i f).app ((pullbackPlus k i).obj F)).symm

namespace NormedBand

private theorem transportRoundTrip {C : Type*} [Category* C] {U B : C ⥤ C}
    (c : B ⟶ U ⋙ U) (a : B ⟶ 𝟭 C) {F G F' G' : C} (e : F ≅ F') (d : G ≅ G')
    (u : U.obj F ⟶ G) (v : U.obj G ⟶ F) (h : c.app F ≫ U.map u ≫ v = a.app F) :
    c.app F' ≫ U.map (U.map e.inv ≫ u ≫ d.hom) ≫ U.map d.inv ≫ v ≫ e.hom =
      a.app F' := by
  have hc : c.app F' ≫ U.map (U.map e.inv) = B.map e.inv ≫ c.app F :=
    (c.naturality e.inv).symm
  simp only [Functor.map_comp, Category.assoc]
  rw [← U.map_comp_assoc d.hom d.inv, d.hom_inv_id, U.map_id, Category.id_comp,
    reassoc_of% hc, reassoc_of% h]
  exact (a.naturality_assoc e.inv e.hom).trans (by simp)

variable (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (space V))]
  [∀ a : ℝ, HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (D V a))]
  [∀ a b : ℝ, HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (Z V a b))]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) pt)]
  [∀ u v : ℝ, HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (TopCat.of (Set.Icc u v)))]

variable {k V} in
/-- Conjugate both band maps by isomorphisms of their endpoints at the same radius. -/
def Witness.congr {r : ℝ} {hr : 0 ≤ r} {F G F' G' : Plus (TopologicalSheaf (ModuleCat.{0} k) (space V))}
    (w : Witness k V hr F G) (e : F ≅ F') (d : G ≅ G') : Witness k V hr F' G' where
  hom := (T k V r).map e.inv ≫ w.hom ≫ d.hom
  inv := (T k V r).map d.inv ≫ w.inv ≫ e.hom
  hom_inv := transportRoundTrip _ _ e d _ _ w.hom_inv
  inv_hom := transportRoundTrip _ _ d e _ _ w.inv_hom

/-- Band stability of proper-support images for maps with bounded displacement on a common
closed cohomological support. The restriction of the first map to that support is proper. -/
def properSupportDirectImageWitness {r : ℝ} (hr : 0 ≤ r) (i : S ⟶ X) (hi : IsClosedEmbedding i)
    (f g : X ⟶ space V)
    (hf : IsProperMap (i ≫ f)) (hfg : ∀ s : S, ‖f (i s) - g (i s)‖ ≤ r)
    (F : Plus (TopologicalSheaf (ModuleCat.{0} k) X))
    (hF : ∀ (n : ℤ) (x : X), x ∉ Set.range i →
      IsZero (((Plus.homologyFunctor _ n).obj F).presheaf.stalk x)) :
    Witness k V hr ((pushforwardWithProperSupportPlus k f).obj F)
      ((pushforwardWithProperSupportPlus k g).obj F) := by
  have h (s : S) : dist ((i ≫ f) s) ((i ≫ g) s) ≤ r := by
    rw [dist_eq_norm]
    exact hfg s
  have hg := isProperMap_of_dist_le hf (i ≫ g).hom.continuous h
  exact (directImageWitness k V hr (i ≫ f) (i ≫ g) h ((pullbackPlus k i).obj F)).congr
    (properSupportImageIsoRestricted k i hi f hf F hF).symm
    (properSupportImageIsoRestricted k i hi g hg F hF).symm

end NormedBand
end TDA.Sheaf
