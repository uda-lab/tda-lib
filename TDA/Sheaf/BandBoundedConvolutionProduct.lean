import TDA.Sheaf.BandAdditionComparison
import TDA.Sheaf.BandBoundedConvolution
import TDA.Sheaf.BandCompositionLaws

/-! The addition-coordinate product restricted to bounded complexes. -/

set_option autoImplicit false

noncomputable section

open CategoryTheory

namespace TDA.Sheaf.BandConvolution

section RestrictProduct

variable {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]

local notation "DPlus" => DerivedCategory.Plus C

private theorem restrictProductSquare
    {F₁ F₂ F₃ G₁ G₂ G₃ : DPlus ⥤ DPlus}
    (hF₁ : PreservesBounded F₁) (hF₂ : PreservesBounded F₂) (hF₃ : PreservesBounded F₃)
    (hG₁ : PreservesBounded G₁) (hG₂ : PreservesBounded G₂) (hG₃ : PreservesBounded G₃)
    (e₁ : F₁ ≅ G₁) (e₂ : F₂ ≅ G₂) (e₃ : F₃ ≅ G₃)
    (μ : F₁ ⋙ F₂ ≅ F₃) (ν : G₁ ⋙ G₂ ≅ G₃)
    (h : μ.hom ≫ e₃.hom = (e₁.hom ◫ e₂.hom) ≫ ν.hom) :
    (restrictBoundedCompMapIso hF₁ hF₂ hF₃ μ).hom ≫
        (restrictBoundedIso (hΦ := hF₃) (hΨ := hG₃) e₃).hom =
      ((restrictBoundedIso (hΦ := hF₁) (hΨ := hG₁) e₁).hom ◫
       (restrictBoundedIso (hΦ := hF₂) (hΨ := hG₂) e₂).hom) ≫
        (restrictBoundedCompMapIso hG₁ hG₂ hG₃ ν).hom := by
  let i := boundedToPlus C
  refine NatTrans.ext (funext fun K => i.map_injective ?_)
  have hμ := NatTrans.congr_app (whiskerRight_restrictBoundedCompMap hF₁ hF₂ hF₃ μ.hom) K
  have hν := NatTrans.congr_app (whiskerRight_restrictBoundedCompMap hG₁ hG₂ hG₃ ν.hom) K
  have h₃ : i.map ((restrictBoundedIso (hΦ := hF₃) (hΨ := hG₃) e₃).hom.app K) =
      e₃.hom.app (i.obj K) := rfl
  have h₁₂ : i.map (((restrictBoundedIso (hΦ := hF₁) (hΨ := hG₁) e₁).hom ◫
        (restrictBoundedIso (hΦ := hF₂) (hΨ := hG₂) e₂).hom).app K) =
      (e₁.hom ◫ e₂.hom).app (i.obj K) := rfl
  let μb := restrictBoundedCompMapIso hF₁ hF₂ hF₃ μ
  let νb := restrictBoundedCompMapIso hG₁ hG₂ hG₃ ν
  let e₃b := restrictBoundedIso (hΦ := hF₃) (hΨ := hG₃) e₃
  let e₁₂b := (restrictBoundedIso (hΦ := hF₁) (hΨ := hG₁) e₁).hom ◫
    (restrictBoundedIso (hΦ := hF₂) (hΨ := hG₂) e₂).hom
  have hl : i.map (μb.hom.app K ≫ e₃b.hom.app K) =
      μ.hom.app (i.obj K) ≫ e₃.hom.app (i.obj K) :=
    (i.map_comp _ _).trans (congrArg₂ (· ≫ ·) hμ h₃)
  have hr : i.map (e₁₂b.app K ≫ νb.hom.app K) =
      (e₁.hom ◫ e₂.hom).app (i.obj K) ≫ ν.hom.app (i.obj K) :=
    (i.map_comp _ _).trans (congrArg₂ (· ≫ ·) h₁₂ hν)
  exact hl.trans ((NatTrans.congr_app h (i.obj K)).trans hr.symm)

end RestrictProduct

variable (k : Type) [Field k]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) realLine)]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (TopCat.of (ℝ × ℝ)))]
  [∀ a : ℝ, HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (additionCylinder a))]
  [∀ a : ℝ, HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (D a))]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) pt)]
  [∀ l r : ℝ, HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (TopCat.of (Set.Icc l r)))]

variable
  [∀ a b : ℝ, HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (AdditionChain.Space a b))]

/-- The addition-coordinate product restricted to bounded complexes. -/
abbrev convolutionCompBounded {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    convolutionBounded k a ⋙ convolutionBounded k b ≅ convolutionBounded k (a + b) :=
  restrictBoundedCompMapIso (preservesBounded_convolutionPlus k a)
    (preservesBounded_convolutionPlus k b) (preservesBounded_convolutionPlus k (a + b))
    (convolutionCompPlus k ha hb)

/-- Inclusion into bounded-below complexes sends the bounded product to the original product. -/
theorem whiskerRight_convolutionCompBounded_hom {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Functor.whiskerRight (convolutionCompBounded k ha hb).hom (boundedToPlus _) =
      Functor.whiskerLeft (boundedToPlus _) (convolutionCompPlus k ha hb).hom :=
  whiskerRight_restrictBoundedCompMap _ _ _ (convolutionCompPlus k ha hb).hom

variable [∀ a b : ℝ, HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (Z a b))]

/-- The bounded band-to-convolution comparison respects the addition-coordinate product. -/
theorem bandIsoConvolutionBounded_comp {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (TCompB k ha hb).hom ≫ (bandIsoConvolutionBounded k (a + b)).hom =
      ((bandIsoConvolutionBounded k a).hom ◫ (bandIsoConvolutionBounded k b).hom) ≫
        (convolutionCompBounded k ha hb).hom :=
  restrictProductSquare (preservesBounded_T k a) (preservesBounded_T k b)
    (preservesBounded_T k (a + b)) (preservesBounded_convolutionPlus k a)
    (preservesBounded_convolutionPlus k b) (preservesBounded_convolutionPlus k (a + b))
    (bandIsoConvolutionPlus k a) (bandIsoConvolutionPlus k b) (bandIsoConvolutionPlus k (a + b))
    (TComp k ha hb) (convolutionCompPlus k ha hb) (bandIsoConvolutionPlus_comp k ha hb)

end TDA.Sheaf.BandConvolution
