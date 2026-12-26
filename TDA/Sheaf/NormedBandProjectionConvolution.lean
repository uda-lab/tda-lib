import TDA.Sheaf.NormedBandProjectionWitness
import TDA.Sheaf.NormedBandConvolutionWitness

/-!
# Projection of closed-ball convolution witnesses

A 1-Lipschitz map to the real line transports closed-ball convolution witnesses through
derived direct image at their original radius. The transport projects the corresponding band
witness and then uses the interval convolution presentation.
-/

set_option autoImplicit false

noncomputable section

open CategoryTheory DerivedCategory

namespace TDA.Sheaf.NormedBand

private theorem witnessComposites {D : Type*} [Category* D] {C C₂ : D ⥤ D}
    {product : C ⋙ C ≅ C₂} {augmentation : C₂ ⟶ 𝟭 D} {F G : D}
    (w : BandConvolution.ConvolutionWitnessData product augmentation F G) :
    (product.inv.app F ≫ C.map w.hom ≫ w.inv = augmentation.app F) ∧
    (product.inv.app G ≫ C.map w.inv ≫ w.hom = augmentation.app G) :=
  ⟨w.hom_inv, w.inv_hom⟩

variable (k : Type) [Field k] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  (ℓ : space E ⟶ realLine) (h : ∀ x y : E, dist (ℓ x) (ℓ y) ≤ dist x y)

variable [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (space E))]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (TopCat.of (E × E)))]
  [∀ a : ℝ, HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (additionCylinder E a))]
  [∀ a b : ℝ, HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (AdditionChain.Space E a b))]
  [∀ a : ℝ, HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (D E a))]
  [∀ a b : ℝ, HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (Z E a b))]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) pt)]
  [∀ a b : ℝ, HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (TopCat.of (Set.Icc a b)))]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) realLine)]
  [∀ A : Set (ℝ × ℝ), HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (TopCat.of A))]
  [∀ A : Set (ℝ × ℝ × ℝ), HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (TopCat.of A))]
  {r : ℝ} {hr : 0 ≤ r} {F G : Plus (TopologicalSheaf (ModuleCat.{0} k) (space E))}

local notation "P" => pushforwardPlus k ℓ

/-- Present the projection of a closed-ball convolution witness as an interval band witness
at the same radius. -/
def projectIntervalBand (w : ConvolutionWitness k E hr F G) :
    BandConvolution.Witness k hr ((P).obj F) ((P).obj G) :=
  realBandWitnessEquiv k hr _ _
    (projectWitness k ℓ h ((convolutionWitnessEquiv k E hr F G).symm w))

variable [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (TopCat.of (ℝ × ℝ)))]
  [∀ A : Set ℝ, HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (closedCylinder (X := realLine) A
    realLine))]
  [∀ a b : ℝ, HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (AdditionChain.Space ℝ a b))]
  [∀ a b : ℝ, HasDerivedCategory
    (TopologicalSheaf (ModuleCat.{0} k) (BandConvolution.AdditionChain.Space a b))]

/-- Transport a closed-ball convolution witness along a 1-Lipschitz map to the real line,
as an interval convolution witness at the original radius. -/
def projectConvolutionWitness (w : ConvolutionWitness k E hr F G) :
    BandConvolution.ConvolutionWitness k hr ((P).obj F) ((P).obj G) :=
  BandConvolution.convolutionWitnessEquiv (projectIntervalBand k ℓ h w)

/-- The projected convolution arrows conjugate the projected band arrows by the
closed-ball and real-line comparison isomorphisms. -/
theorem projectConvolutionWitness_maps (w : ConvolutionWitness k E hr F G) :
    let X := (P).obj F
    let Y := (P).obj G
    let e := bandIsoConvolutionPlus k E r
    let d := bandIsoConvolutionPlus k ℝ r
    let j := eqToIso (convolutionPlus_real k r)
    let c := projectionComparison k ℓ h r
    let t := projectConvolutionWitness k ℓ h w
    (j.inv.app X ≫ d.inv.app X ≫ c.app F ≫ (P).map (e.hom.app F ≫ w.hom) = t.hom) ∧
    (j.inv.app Y ≫ d.inv.app Y ≫ c.app G ≫ (P).map (e.hom.app G ≫ w.inv) = t.inv) := by
  intro X Y e d j c t
  let v := projectWitness k ℓ h ((convolutionWitnessEquiv k E hr F G).symm w)
  have hm := realConvolutionWitnessEquiv_maps k hr X Y
    (convolutionWitnessEquiv k ℝ hr X Y v)
  rw [realConvolutionWitnessEquiv_apply] at hm
  exact hm

omit [∀ a b : ℝ, HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (AdditionChain.Space ℝ a b))] in
/-- Both composites of the projected witness are the interval convolution augmentations
at twice the radius. -/
theorem projectConvolutionWitness_composites (w : ConvolutionWitness k E hr F G) :
    let X := (P).obj F
    let Y := (P).obj G
    let t := projectConvolutionWitness k ℓ h w
    let C := BandConvolution.convolutionPlus k r
    let m := BandConvolution.convolutionCompPlus k hr hr
    let a := BandConvolution.convolutionAug k (add_nonneg hr hr)
    (m.inv.app X ≫ C.map t.hom ≫ t.inv = a.app X) ∧
    (m.inv.app Y ≫ C.map t.inv ≫ t.hom = a.app Y) := by
  intro X Y t C m a
  exact witnessComposites (C := C) (product := m) (augmentation := a) t

end TDA.Sheaf.NormedBand
