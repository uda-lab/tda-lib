import TDA.Sheaf.NormedBandConvolutionWitness

/-!
# Closed-ball convolution distance

The extended infimum of witness radii agrees with the band presentation. Transport of
witnesses at each radius bounds the distance on the real line by the source distance.
-/

set_option autoImplicit false

noncomputable section

open CategoryTheory DerivedCategory
open scoped NNReal ENNReal

namespace TDA.Sheaf.NormedBand

variable (k : Type) [Field k]

section NormedSpace

variable (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [HasDerivedCategory ((space E).Sheaf (ModuleCat.{0} k))]
  [HasDerivedCategory ((TopCat.of (E × E)).Sheaf (ModuleCat.{0} k))]
  [∀ a : ℝ, HasDerivedCategory ((additionCylinder E a).Sheaf (ModuleCat.{0} k))]
  [∀ a b : ℝ, HasDerivedCategory ((AdditionChain.Space E a b).Sheaf (ModuleCat.{0} k))]
  [∀ a : ℝ, HasDerivedCategory ((D E a).Sheaf (ModuleCat.{0} k))]
  [∀ a b : ℝ, HasDerivedCategory ((Z E a b).Sheaf (ModuleCat.{0} k))]
  [HasDerivedCategory (pt.Sheaf (ModuleCat.{0} k))]
  [∀ a b : ℝ, HasDerivedCategory ((TopCat.of (Set.Icc a b)).Sheaf (ModuleCat.{0} k))]

/-- The extended infimum of finite radii admitting a closed-ball convolution witness. -/
def convolutionDistance (F G : Plus ((space E).Sheaf (ModuleCat.{0} k))) : ℝ≥0∞ :=
  ⨅ (r : ℝ≥0) (_ : Nonempty (ConvolutionWitness k E r.coe_nonneg F G)), (r : ℝ≥0∞)

/-- The convolution distance is also the extended infimum of radii admitting a band witness. -/
theorem convolutionDistance_eq_band (F G : Plus ((space E).Sheaf (ModuleCat.{0} k))) :
    convolutionDistance k E F G =
      ⨅ (r : ℝ≥0) (_ : Nonempty (Witness k E r.coe_nonneg F G)), (r : ℝ≥0∞) := by
  have h (r : ℝ≥0) := (convolutionWitnessEquiv k E r.coe_nonneg F G).symm.nonempty_congr
  simp only [convolutionDistance, h]

/-- The distance is infinite exactly when no finite radius admits a convolution witness. -/
theorem convolutionDistance_eq_top_iff (F G : Plus ((space E).Sheaf (ModuleCat.{0} k))) :
    convolutionDistance k E F G = ⊤ ↔
      ∀ r : ℝ≥0, IsEmpty (ConvolutionWitness k E r.coe_nonneg F G) := by
  simp only [convolutionDistance, iInf_eq_top, ENNReal.coe_ne_top, imp_false, not_nonempty_iff]

/-- The convolution distance is invariant under isomorphisms of the two objects. -/
theorem convolutionDistance_congr {F G F' G' : Plus ((space E).Sheaf (ModuleCat.{0} k))}
    (e : F ≅ F') (d : G ≅ G') :
    convolutionDistance k E F G = convolutionDistance k E F' G' := by
  simp only [convolutionDistance_eq_band]
  apply le_antisymm
  · exact le_iInf₂ fun r ⟨w⟩ => iInf₂_le r ⟨w.congr e.symm d.symm⟩
  · exact le_iInf₂ fun r ⟨w⟩ => iInf₂_le r ⟨w.congr e d⟩

/-- The augmentation at radius zero gives zero convolution distance from an object to itself. -/
@[simp] theorem convolutionDistance_self (F : Plus ((space E).Sheaf (ModuleCat.{0} k))) :
    convolutionDistance k E F F = 0 := by
  let h : 0 ≤ (0 : ℝ) := le_rfl
  let η := (aug k E h).app F
  have w : Witness k E h F F :=
    ⟨η, η, TComp_inv_app_aug k E h h F, TComp_inv_app_aug k E h h F⟩
  apply nonpos_iff_eq_zero.mp
  rw [convolutionDistance_eq_band]
  calc
    _ ≤ ((0 : ℝ≥0) : ℝ≥0∞) := iInf₂_le (0 : ℝ≥0) ⟨w⟩
    _ = 0 := ENNReal.coe_zero

/-- A uniform displacement bound bounds the convolution distance between the derived
direct images of the same bounded-below object. -/
theorem convolutionDistance_le_of_directImage {X : TopCat.{0}}
    [HasDerivedCategory (X.Sheaf (ModuleCat.{0} k))] {r : ℝ≥0} (f g : X ⟶ space E)
    (hfg : ∀ x, dist (f x) (g x) ≤ (r : ℝ))
    (F : Plus (X.Sheaf (ModuleCat.{0} k))) :
    convolutionDistance k E ((pushforwardPlus k f).obj F) ((pushforwardPlus k g).obj F) ≤
      (r : ℝ≥0∞) := by
  unfold convolutionDistance
  exact iInf₂_le r ⟨convolutionDirectImageWitness k E r.coe_nonneg f g hfg F⟩

variable [HasDerivedCategory (realLine.Sheaf (ModuleCat.{0} k))]
  [∀ a : ℝ, HasDerivedCategory ((BandConvolution.D a).Sheaf (ModuleCat.{0} k))]
  [∀ a b : ℝ, HasDerivedCategory ((BandConvolution.Z a b).Sheaf (ModuleCat.{0} k))]

/-- Transport at each admissible source radius bounds the real-line band distance by the
closed-ball convolution distance, including when the source witness family is empty. -/
theorem distance_le_convolutionDistance_of_transport
    (F G : Plus ((space E).Sheaf (ModuleCat.{0} k)))
    (X Y : Plus (realLine.Sheaf (ModuleCat.{0} k)))
    (tr : ∀ r : ℝ≥0, Nonempty (ConvolutionWitness k E r.coe_nonneg F G) →
      Nonempty (BandConvolution.Witness k r.coe_nonneg X Y)) :
    BandConvolution.distance X Y ≤ convolutionDistance k E F G := by
  unfold convolutionDistance BandConvolution.distance
  exact le_iInf₂ fun r w => iInf₂_le r (tr r w)

end NormedSpace

variable [HasDerivedCategory (realLine.Sheaf (ModuleCat.{0} k))]
  [HasDerivedCategory ((TopCat.of (ℝ × ℝ)).Sheaf (ModuleCat.{0} k))]
  [∀ a : ℝ, HasDerivedCategory ((additionCylinder ℝ a).Sheaf (ModuleCat.{0} k))]
  [∀ a b : ℝ, HasDerivedCategory ((AdditionChain.Space ℝ a b).Sheaf (ModuleCat.{0} k))]
  [∀ A : Set (ℝ × ℝ), HasDerivedCategory ((TopCat.of A).Sheaf (ModuleCat.{0} k))]
  [∀ A : Set (ℝ × ℝ × ℝ), HasDerivedCategory ((TopCat.of A).Sheaf (ModuleCat.{0} k))]
  [HasDerivedCategory (pt.Sheaf (ModuleCat.{0} k))]
  [∀ a b : ℝ, HasDerivedCategory ((TopCat.of (Set.Icc a b)).Sheaf (ModuleCat.{0} k))]

/-- Closed-ball convolution distance on the real line agrees with the interval band distance. -/
theorem convolutionDistance_real (F G : Plus (realLine.Sheaf (ModuleCat.{0} k))) :
    convolutionDistance k ℝ F G = BandConvolution.distance F G := by
  have h (r : ℝ≥0) := (realBandWitnessEquiv k r.coe_nonneg F G).nonempty_congr
  simp only [convolutionDistance_eq_band, BandConvolution.distance, h]

end TDA.Sheaf.NormedBand
