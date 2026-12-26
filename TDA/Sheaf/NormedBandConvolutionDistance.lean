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
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (space E))]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (TopCat.of (E × E)))]
  [∀ a : ℝ, HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (additionCylinder E a))]
  [∀ a b : ℝ, HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (AdditionChain.Space E a b))]
  [∀ a : ℝ, HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (D E a))]
  [∀ a b : ℝ, HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (Z E a b))]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) pt)]
  [∀ a b : ℝ, HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (TopCat.of (Set.Icc a b)))]

/-- The extended infimum of finite radii admitting a closed-ball convolution witness. -/
def convolutionDistance (F G : Plus (TopologicalSheaf (ModuleCat.{0} k) (space E))) : ℝ≥0∞ :=
  ⨅ (r : ℝ≥0) (_ : Nonempty (ConvolutionWitness k E r.coe_nonneg F G)), (r : ℝ≥0∞)

/-- The convolution distance is also the extended infimum of radii admitting a band witness. -/
theorem convolutionDistance_eq_band (F G : Plus (TopologicalSheaf (ModuleCat.{0} k) (space E))) :
    convolutionDistance k E F G =
      ⨅ (r : ℝ≥0) (_ : Nonempty (Witness k E r.coe_nonneg F G)), (r : ℝ≥0∞) := by
  have h (r : ℝ≥0) := (convolutionWitnessEquiv k E r.coe_nonneg F G).symm.nonempty_congr
  simp only [convolutionDistance, h]

/-- The distance is infinite exactly when no finite radius admits a convolution witness. -/
theorem convolutionDistance_eq_top_iff (F G : Plus (TopologicalSheaf (ModuleCat.{0} k) (space E))) :
    convolutionDistance k E F G = ⊤ ↔
      ∀ r : ℝ≥0, IsEmpty (ConvolutionWitness k E r.coe_nonneg F G) := by
  simp only [convolutionDistance, iInf_eq_top, ENNReal.coe_ne_top, imp_false, not_nonempty_iff]

/-- The convolution distance is invariant under isomorphisms of the two objects. -/
theorem convolutionDistance_congr {F G F' G' : Plus (TopologicalSheaf (ModuleCat.{0} k) (space E))}
    (e : F ≅ F') (d : G ≅ G') :
    convolutionDistance k E F G = convolutionDistance k E F' G' := by
  simp only [convolutionDistance_eq_band]
  apply le_antisymm
  · exact le_iInf₂ fun r ⟨w⟩ => iInf₂_le r ⟨w.congr e.symm d.symm⟩
  · exact le_iInf₂ fun r ⟨w⟩ => iInf₂_le r ⟨w.congr e d⟩

/-- The augmentation at radius zero gives zero convolution distance from an object to itself. -/
@[simp] theorem convolutionDistance_self (F : Plus (TopologicalSheaf (ModuleCat.{0} k) (space E))) :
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
    [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) X)] {r : ℝ≥0} (f g : X ⟶ space E)
    (hfg : ∀ x, dist (f x) (g x) ≤ (r : ℝ))
    (F : Plus (TopologicalSheaf (ModuleCat.{0} k) X)) :
    convolutionDistance k E ((pushforwardPlus k f).obj F) ((pushforwardPlus k g).obj F) ≤
      (r : ℝ≥0∞) := by
  unfold convolutionDistance
  exact iInf₂_le r ⟨convolutionDirectImageWitness k E r.coe_nonneg f g hfg F⟩

variable [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) realLine)]
  [∀ a : ℝ, HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (BandConvolution.D a))]
  [∀ a b : ℝ, HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (BandConvolution.Z a b))]

/-- Transport at each admissible source radius bounds the real-line band distance by the
closed-ball convolution distance, including when the source witness family is empty. -/
theorem distance_le_convolutionDistance_of_transport
    (F G : Plus (TopologicalSheaf (ModuleCat.{0} k) (space E)))
    (X Y : Plus (TopologicalSheaf (ModuleCat.{0} k) realLine))
    (tr : ∀ r : ℝ≥0, Nonempty (ConvolutionWitness k E r.coe_nonneg F G) →
      Nonempty (BandConvolution.Witness k r.coe_nonneg X Y)) :
    BandConvolution.distance X Y ≤ convolutionDistance k E F G := by
  unfold convolutionDistance BandConvolution.distance
  exact le_iInf₂ fun r w => iInf₂_le r (tr r w)

end NormedSpace

variable [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) realLine)]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (TopCat.of (ℝ × ℝ)))]
  [∀ a : ℝ, HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (additionCylinder ℝ a))]
  [∀ a b : ℝ, HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (AdditionChain.Space ℝ a b))]
  [∀ A : Set (ℝ × ℝ), HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (TopCat.of A))]
  [∀ A : Set (ℝ × ℝ × ℝ), HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (TopCat.of A))]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) pt)]
  [∀ a b : ℝ, HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (TopCat.of (Set.Icc a b)))]

/-- Closed-ball convolution distance on the real line agrees with the interval band distance. -/
theorem convolutionDistance_real (F G : Plus (TopologicalSheaf (ModuleCat.{0} k) realLine)) :
    convolutionDistance k ℝ F G = BandConvolution.distance F G := by
  have h (r : ℝ≥0) := (realBandWitnessEquiv k r.coe_nonneg F G).nonempty_congr
  simp only [convolutionDistance_eq_band, BandConvolution.distance, h]

end TDA.Sheaf.NormedBand
