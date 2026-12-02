import TDA.Sheaf.NormedBandProperSupport

/-! The proper-support round trips and a radius-one example supported at the origin. -/

set_option autoImplicit false

noncomputable section

open CategoryTheory Limits DerivedCategory Topology TDA.Sheaf TDA.Sheaf.NormedBand

namespace TDA.Sheaf.NormedBandProperSupportExamples

attribute [local instance] HasDerivedCategory.standard

section Equations

variable (k : Type) [Ring k] {S X : TopCat.{0}} {r : ℝ} (hr : 0 ≤ r)
  (i : S ⟶ X) (hi : IsClosedEmbedding i) (f g : X ⟶ space ℝ)
  (hf : IsProperMap (i ≫ f)) (hfg : ∀ s : S, ‖f (i s) - g (i s)‖ ≤ r)
  (F : Plus (X.Sheaf (ModuleCat.{0} k)))
  (hF : ∀ (n : ℤ) (x : X), x ∉ Set.range i →
    IsZero (((Plus.homologyFunctor _ n).obj F).presheaf.stalk x))

local notation "w" => properSupportDirectImageWitness k ℝ hr i hi f g hf hfg F hF

example : (TComp k ℝ hr hr).inv.app ((pushforwardWithProperSupportPlus k f).obj F) ≫
      (T k ℝ r).map (w).hom ≫ (w).inv =
    (aug k ℝ (add_nonneg hr hr)).app ((pushforwardWithProperSupportPlus k f).obj F) :=
  (w).hom_inv

example : (TComp k ℝ hr hr).inv.app ((pushforwardWithProperSupportPlus k g).obj F) ≫
      (T k ℝ r).map (w).inv ≫ (w).hom =
    (aug k ℝ (add_nonneg hr hr)).app ((pushforwardWithProperSupportPlus k g).obj F) :=
  (w).inv_hom

end Equations

private abbrev origin : pt ⟶ space ℝ := ptOf (0 : ℝ)
private abbrev zeroMap : space ℝ ⟶ space ℝ := toPt _ ≫ origin
private abbrev shift : space ℝ ⟶ space ℝ := TopCat.ofHom ⟨fun x => x + 1, by fun_prop⟩

/-- The constant zero map and translation by one have unbounded displacement on the line.
At the origin their distance is one. -/
example (M : Plus (pt.Sheaf (ModuleCat.{0} ℚ))) :
    let F := (pushforwardPlus ℚ origin).obj M
    Witness ℚ ℝ zero_le_one ((pushforwardWithProperSupportPlus ℚ zeroMap).obj F)
      ((pushforwardWithProperSupportPlus ℚ shift).obj F) := by
  have hi : IsClosedEmbedding origin := .of_continuous_injective_isClosedMap
    origin.hom.continuous (fun _ _ _ => Subsingleton.elim _ _) isClosedMap_const
  apply properSupportDirectImageWitness ℚ ℝ zero_le_one origin hi zeroMap shift
    ((origin ≫ zeroMap).hom.continuous.isProperMap)
    (fun _ => by change ‖(0 : ℝ) - (0 + 1)‖ ≤ 1; norm_num)
  intro n x hx
  have := preservesFiniteColimits_pushforward_of_isClosedEmbedding ℚ hi
  obtain ⟨e⟩ := nonempty_homology_rightDerivedFunctorPlus_of_exact
    (TopCat.Sheaf.pushforward (ModuleCat.{0} ℚ) origin) M n
  exact (isZero_stalk_pushforward_of_notMem_range ℚ hi.isClosed_range hx _).of_iso
    ((TopCat.Sheaf.forget (ModuleCat.{0} ℚ) _ ⋙ TopCat.Presheaf.stalkFunctor _ x).mapIso e)

end TDA.Sheaf.NormedBandProperSupportExamples
