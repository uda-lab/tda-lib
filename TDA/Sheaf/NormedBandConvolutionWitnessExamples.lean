import TDA.Sheaf.NormedBandConvolutionWitness

/-! Ordinary and proper-support convolution witnesses on the plane. -/

noncomputable section

open CategoryTheory Limits DerivedCategory Topology
open TDA.Sheaf TDA.Sheaf.NormedBand

namespace TDA.Sheaf.NormedBandConvolutionWitnessExamples

section Equations

variable {C : Type*} [Category* C] {K K₂ : C ⥤ C}
  {μ : K ⋙ K ≅ K₂} {η : K₂ ⟶ 𝟭 C} {F G : C}

private def bothEquations (w : BandConvolution.ConvolutionWitnessData μ η F G) : Prop :=
  (μ.inv.app F ≫ K.map w.hom ≫ w.inv = η.app F) ∧
    (μ.inv.app G ≫ K.map w.inv ≫ w.hom = η.app G)

private theorem bothEquations_of_witness (w : BandConvolution.ConvolutionWitnessData μ η F G) :
    bothEquations w := ⟨w.hom_inv, w.inv_hom⟩

end Equations

local notation "V" => (Fin 2 → ℝ)

set_option quotPrecheck false in
local notation "Sh(" X ")" => TopologicalSheaf (ModuleCat.{0} ℚ) X

variable {S X : TopCat.{0}} [HasDerivedCategory Sh(S)] [HasDerivedCategory Sh(X)]
  [HasDerivedCategory Sh(space V)] [HasDerivedCategory Sh(TopCat.of (V × V))]
  [∀ a : ℝ, HasDerivedCategory Sh(additionCylinder V a)]
  [∀ a b : ℝ, HasDerivedCategory Sh(AdditionChain.Space V a b)]
  [∀ a : ℝ, HasDerivedCategory Sh(D V a)] [∀ a b : ℝ, HasDerivedCategory Sh(Z V a b)]
  [HasDerivedCategory Sh(pt)]
  [∀ l r : ℝ, HasDerivedCategory Sh(TopCat.of (Set.Icc l r))]
  (r : ℝ) (hr : 0 ≤ r) (f g : X ⟶ space V)
  (F : Plus (TopologicalSheaf (ModuleCat.{0} ℚ) X))

example (hfg : ∀ x, dist (f x) (g x) ≤ r) :
    ConvolutionWitness ℚ V hr ((pushforwardPlus ℚ f).obj F) ((pushforwardPlus ℚ g).obj F) :=
  convolutionDirectImageWitness ℚ V hr f g hfg F

variable (i : S ⟶ X) (hi : IsClosedEmbedding i) (hf : IsProperMap (i ≫ f))
  (hfg : ∀ s : S, ‖f (i s) - g (i s)‖ ≤ r)
  (hF : ∀ (n : ℤ) (x : X), x ∉ Set.range i →
    IsZero (((Plus.homologyFunctor _ n).obj F).presheaf.stalk x))

example :
    let w : ConvolutionWitness ℚ V hr ((pushforwardWithProperSupportPlus ℚ f).obj F)
        ((pushforwardWithProperSupportPlus ℚ g).obj F) :=
      convolutionProperSupportDirectImageWitness ℚ V hr i hi f g hf hfg F hF
    bothEquations w :=
  bothEquations_of_witness _

end TDA.Sheaf.NormedBandConvolutionWitnessExamples
