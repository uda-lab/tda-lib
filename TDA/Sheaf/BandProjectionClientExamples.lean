import TDA.Sheaf.NormedBandConvolutionWitness
import TDA.Sheaf.NormedBandProjection
import TDA.Sheaf.NormedBandProjectionConvolution
import TDA.Sheaf.NormedBandProjectionDistance
import TDA.Sheaf.NormedBandProjectionRestriction
import TDA.Sheaf.PLProjectedIsometry
import TDA.Sheaf.PLProjectedDirectionMax
import TDA.Sheaf.RationalPointProjection
import TDA.Sheaf.RationalPointProjectionSheaf

open CategoryTheory DerivedCategory

namespace TDA.Sheaf.BandProjectionClientExamples

section Witness

variable (k : Type) [Field k] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

def clientLinearProjection (f : E →L[ℝ] ℝ) :
    TDA.Sheaf.NormedBand.space E ⟶ TDA.Sheaf.realLine :=
  TopCat.ofHom ⟨f, f.continuous⟩

omit [FiniteDimensional ℝ E] in
theorem clientLinearProjection_nonexpanding (f : E →L[ℝ] ℝ) (hf : ‖f‖ ≤ 1) :
    ∀ x y : E, dist (f x) (f y) ≤ dist x y := fun x y =>
  (f.dist_le_opNorm x y).trans (mul_le_of_le_one_left dist_nonneg hf)

variable [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (TDA.Sheaf.NormedBand.space E))]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (TopCat.of (E × E)))]
  [∀ a : ℝ, HasDerivedCategory
    (TopologicalSheaf (ModuleCat.{0} k) (TDA.Sheaf.NormedBand.additionCylinder E a))]
  [∀ a b : ℝ, HasDerivedCategory
    (TopologicalSheaf (ModuleCat.{0} k) (TDA.Sheaf.NormedBand.AdditionChain.Space E a b))]
  [∀ a : ℝ, HasDerivedCategory
    (TopologicalSheaf (ModuleCat.{0} k) (TDA.Sheaf.NormedBand.D E a))]
  [∀ a b : ℝ, HasDerivedCategory
    (TopologicalSheaf (ModuleCat.{0} k) (TDA.Sheaf.NormedBand.Z E a b))]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) TDA.Sheaf.pt)]
  [∀ a b : ℝ, HasDerivedCategory
    (TopologicalSheaf (ModuleCat.{0} k) (TopCat.of (Set.Icc a b)))]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) TDA.Sheaf.realLine)]
  [∀ A : Set (ℝ × ℝ), HasDerivedCategory
    (TopologicalSheaf (ModuleCat.{0} k) (TopCat.of A))]
  [∀ A : Set (ℝ × ℝ × ℝ), HasDerivedCategory
    (TopologicalSheaf (ModuleCat.{0} k) (TopCat.of A))]

theorem projected_distance_bound_client (f : E →L[ℝ] ℝ) (hf : ‖f‖ ≤ 1) (F G :
    Plus (TopologicalSheaf (ModuleCat.{0} k) (TDA.Sheaf.NormedBand.space E))) :
    TDA.Sheaf.BandConvolution.distance
        ((TDA.Sheaf.pushforwardPlus k (clientLinearProjection f)).obj F)
        ((TDA.Sheaf.pushforwardPlus k (clientLinearProjection f)).obj G) ≤
      TDA.Sheaf.NormedBand.convolutionDistance k E F G := by
  exact TDA.Sheaf.NormedBand.distance_project_le k (clientLinearProjection f)
    (clientLinearProjection_nonexpanding f hf) F G

variable [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (TopCat.of (ℝ × ℝ)))]
  [∀ A : Set ℝ, HasDerivedCategory
    (TopologicalSheaf (ModuleCat.{0} k)
      (TDA.Sheaf.closedCylinder (X := TDA.Sheaf.realLine) A TDA.Sheaf.realLine))]
  [∀ a b : ℝ, HasDerivedCategory
    (TopologicalSheaf (ModuleCat.{0} k) (TDA.Sheaf.NormedBand.AdditionChain.Space ℝ a b))]
  [∀ a b : ℝ, HasDerivedCategory
    (TopologicalSheaf (ModuleCat.{0} k)
      (TDA.Sheaf.BandConvolution.AdditionChain.Space a b))]

variable {r : ℝ} {hr : 0 ≤ r}
  {F G : Plus (TopologicalSheaf (ModuleCat.{0} k) (TDA.Sheaf.NormedBand.space E))}

theorem projected_witness_maps_client (f : E →L[ℝ] ℝ) (hf : ‖f‖ ≤ 1)
    (w : TDA.Sheaf.NormedBand.ConvolutionWitness k E hr F G) :
    let ℓ := clientLinearProjection f
    let h := clientLinearProjection_nonexpanding f hf
    let P := TDA.Sheaf.pushforwardPlus k ℓ
    let X := P.obj F
    let Y := P.obj G
    let e := TDA.Sheaf.NormedBand.bandIsoConvolutionPlus k E r
    let d := TDA.Sheaf.NormedBand.bandIsoConvolutionPlus k ℝ r
    let j := eqToIso (TDA.Sheaf.NormedBand.convolutionPlus_real k r)
    let c := TDA.Sheaf.NormedBand.projectionComparison k ℓ h r
    let t := TDA.Sheaf.NormedBand.projectConvolutionWitness k ℓ h w
    (j.inv.app X ≫ d.inv.app X ≫ c.app F ≫ P.map (e.hom.app F ≫ w.hom) = t.hom) ∧
    (j.inv.app Y ≫ d.inv.app Y ≫ c.app G ≫ P.map (e.hom.app G ≫ w.inv) = t.inv) :=
  TDA.Sheaf.NormedBand.projectConvolutionWitness_maps k (clientLinearProjection f)
    (clientLinearProjection_nonexpanding f hf) w

end Witness

section Comparison

variable (k : Type) [Field k] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (linearMap : E →L[ℝ] ℝ)
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (TDA.Sheaf.NormedBand.space E))]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) TDA.Sheaf.realLine)]
  [∀ r : ℝ, HasDerivedCategory
    (TopologicalSheaf (ModuleCat.{0} k) (TDA.Sheaf.NormedBand.D E r))]
  [∀ r : ℝ, HasDerivedCategory
    (TopologicalSheaf (ModuleCat.{0} k) (TDA.Sheaf.NormedBand.D ℝ r))]

theorem projected_comparison_natural_client
    [FiniteDimensional ℝ E] (hlinear : ‖linearMap‖ ≤ 1) (r : ℝ)
    (F G : Plus (TopologicalSheaf (ModuleCat.{0} k) (TDA.Sheaf.NormedBand.space E)))
    (f : F ⟶ G) :
    (TDA.Sheaf.NormedBand.T k ℝ r).map
        ((TDA.Sheaf.pushforwardPlus k (clientLinearProjection linearMap)).map f) ≫
      (TDA.Sheaf.NormedBand.projectionComparison k (clientLinearProjection linearMap)
        (clientLinearProjection_nonexpanding linearMap hlinear) r).app G =
    (TDA.Sheaf.NormedBand.projectionComparison k (clientLinearProjection linearMap)
      (clientLinearProjection_nonexpanding linearMap hlinear) r).app F ≫
      (TDA.Sheaf.pushforwardPlus k (clientLinearProjection linearMap)).map
        ((TDA.Sheaf.NormedBand.T k E r).map f) :=
  TDA.Sheaf.NormedBand.projectionComparison_naturality k (clientLinearProjection linearMap)
    (clientLinearProjection_nonexpanding linearMap hlinear) r f

theorem projected_comparison_zero_client
    [FiniteDimensional ℝ E] (hlinear : ‖linearMap‖ ≤ 1)
    (F : Plus (TopologicalSheaf (ModuleCat.{0} k) (TDA.Sheaf.NormedBand.space E))) :
    (TDA.Sheaf.NormedBand.projectionComparison k (clientLinearProjection linearMap)
      (clientLinearProjection_nonexpanding linearMap hlinear) 0).app F ≫
      (TDA.Sheaf.pushforwardPlus k (clientLinearProjection linearMap)).map
        ((TDA.Sheaf.NormedBand.T0Iso k E).hom.app F) =
      (TDA.Sheaf.NormedBand.T0Iso k ℝ).hom.app
        ((TDA.Sheaf.pushforwardPlus k (clientLinearProjection linearMap)).obj F) :=
  TDA.Sheaf.NormedBand.comparison_zero k (clientLinearProjection linearMap)
    (clientLinearProjection_nonexpanding linearMap hlinear) F

end Comparison

section DirectionBounds

open TDA.Simplicial TDA.Topology

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

variable (k : Type) [Field k] [HasDerivedCategory.{1} (ModuleCat.{0} k)]
  [HasDerivedCategory.{1} (TopologicalSheaf (ModuleCat.{0} k) TDA.Sheaf.realLine)]
  [HasDerivedCategory.{1}
    (TopologicalSheaf (ModuleCat.{0} k) (TDA.Sheaf.NormedBand.space Plane))]
  [HasDerivedCategory.{1} (TopologicalSheaf (ModuleCat.{0} k) TDA.Sheaf.pt)]
  [∀ a b : ℝ, HasDerivedCategory.{1}
    (TopologicalSheaf (ModuleCat.{0} k) (TopCat.of (Set.Icc a b)))]
  {V : Type} [Fintype V] (K : PreAbstractSimplicialComplex V)
  [HasDerivedCategory.{1}
    (TopologicalSheaf (ModuleCat.{0} k) (TopCat.of (Realization K)))]
  (p : V → Plane)
  {W : Type} [Fintype W] (L : PreAbstractSimplicialComplex W)
  [HasDerivedCategory.{1}
    (TopologicalSheaf (ModuleCat.{0} k) (TopCat.of (Realization L)))]
  (q : W → Plane)
  [∀ A : Set (ℝ × ℝ), HasDerivedCategory.{1}
    (TopologicalSheaf (ModuleCat.{0} k) (TopCat.of A))]
  [∀ A : Set (ℝ × ℝ × ℝ), HasDerivedCategory.{1}
    (TopologicalSheaf (ModuleCat.{0} k) (TopCat.of A))]

theorem projected_band_matching_client (u : TDA.Sheaf.BandConvolution.UnitDir) :
    TDA.Sheaf.BandConvolution.distanceB
        (TDA.Sheaf.BandConvolution.projectedB k K p u)
        (TDA.Sheaf.BandConvolution.projectedB k L q u) =
      TDA.Sheaf.BandConvolution.projectedMatching k K p L q u :=
  TDA.Sheaf.BandConvolution.projectedIsometryB k K p L q u

variable [HasDerivedCategory.{1}
    (TopologicalSheaf (ModuleCat.{0} k) (TopCat.of (Plane × Plane)))]
  [∀ r : ℝ, HasDerivedCategory.{1}
    (TopologicalSheaf (ModuleCat.{0} k) (TDA.Sheaf.NormedBand.additionCylinder Plane r))]
  [∀ a b : ℝ, HasDerivedCategory.{1}
    (TopologicalSheaf (ModuleCat.{0} k)
      (TDA.Sheaf.NormedBand.AdditionChain.Space Plane a b))]
  [∀ r : ℝ, HasDerivedCategory.{1}
    (TopologicalSheaf (ModuleCat.{0} k) (TDA.Sheaf.NormedBand.D Plane r))]
  [∀ a b : ℝ, HasDerivedCategory.{1}
    (TopologicalSheaf (ModuleCat.{0} k) (TDA.Sheaf.NormedBand.Z Plane a b))]

theorem finite_direction_bound_client (U : Finset TDA.Sheaf.BandConvolution.UnitDir)
    (hU : U.Nonempty) :
    TDA.Sheaf.BandConvolution.directionMax k K p L q U hU ≤
      TDA.Sheaf.NormedBand.convolutionDistance k Plane
        (TDA.Sheaf.BandConvolution.planeImage k K p)
        (TDA.Sheaf.BandConvolution.planeImage k L q) :=
  TDA.Sheaf.BandConvolution.directionMax_le_convolutionDistance
    k K p L q U hU

end DirectionBounds

section RationalClouds

open TDA.Sheaf.RationalPointProjection
open TDA.Sheaf.BandConvolution
open scoped ENNReal InnerProductSpace

def clientDirection : Pt := ((3 : ℚ), (4 : ℚ))

def clientCloudA : PointCloud :=
  Multiset.ofList [((0 : ℚ), (0 : ℚ)), ((1 : ℚ), (0 : ℚ))]

def clientCloudB : PointCloud :=
  Multiset.ofList [((1 : ℚ), (1 : ℚ)), ((2 : ℚ), (1 : ℚ))]

def clientCloudC : PointCloud := Multiset.ofList [((0 : ℚ), (1 : ℚ))]

theorem clientDirection_ne_zero : clientDirection ≠ 0 := by
  norm_num [clientDirection]

theorem clientCloudA_card_eq_clientCloudB : clientCloudA.card = clientCloudB.card := by
  simp [clientCloudA, clientCloudB]

theorem clientCloudA_card_ne_clientCloudC : clientCloudA.card ≠ clientCloudC.card := by
  simp [clientCloudA, clientCloudC]

variable (k : Type) [Field k]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) TDA.Sheaf.realLine)]
  [∀ a : ℝ, HasDerivedCategory
    (TopologicalSheaf (ModuleCat.{0} k) (TDA.Sheaf.BandConvolution.D a))]
  [∀ a b : ℝ, HasDerivedCategory
    (TopologicalSheaf (ModuleCat.{0} k) (TDA.Sheaf.BandConvolution.Z a b))]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) TDA.Sheaf.pt)]
  [∀ a b : ℝ, HasDerivedCategory
    (TopologicalSheaf (ModuleCat.{0} k) (TopCat.of (Set.Icc a b)))]

theorem client_matching_is_normalized :
    matchingDistance (fun i => skyscraper k (unitHeight clientDirection clientCloudA i))
      (fun j => skyscraper k (unitHeight clientDirection clientCloudB j)) =
    ENNReal.ofReal
      ((maxGap (sortedHeight clientDirection clientCloudA)
          (sortedHeight clientDirection clientCloudB)
          (Fin.castOrderIso clientCloudA_card_eq_clientCloudB).toEquiv : ℝ) /
        Real.sqrt (directionSq clientDirection : ℝ)) :=
  matchingDistance_unitHeight k clientDirection clientCloudA clientCloudB
    clientDirection_ne_zero clientCloudA_card_eq_clientCloudB

theorem client_exact_squared_bridge (q : ℚ) :
    squaredDistance clientDirection clientCloudA clientCloudB = .finite q ↔
      (q : ℝ) =
        (matchingDistance
          (fun i => skyscraper k (unitHeight clientDirection clientCloudA i))
          (fun j => skyscraper k (unitHeight clientDirection clientCloudB j))).toReal ^ 2 :=
  squaredDistance_finite_iff k clientDirection clientCloudA clientCloudB
    clientDirection_ne_zero clientCloudA_card_eq_clientCloudB q

theorem client_equal_clouds_have_finite_rational_distance :
    squaredDistance clientDirection clientCloudA clientCloudB =
      .finite
        (maxGap (sortedHeight clientDirection clientCloudA)
          (sortedHeight clientDirection clientCloudB)
          (Fin.castOrderIso clientCloudA_card_eq_clientCloudB).toEquiv ^ 2 /
          directionSq clientDirection) :=
  squaredDistance_of_card_eq clientDirection_ne_zero clientCloudA_card_eq_clientCloudB

theorem client_unequal_clouds_have_infinite_matching :
    matchingDistance (fun i => skyscraper k (unitHeight clientDirection clientCloudA i))
      (fun j => skyscraper k (unitHeight clientDirection clientCloudC j)) = ⊤ :=
  matchingDistance_unitHeight_card_ne k clientDirection clientCloudA clientCloudC
    clientCloudA_card_ne_clientCloudC

theorem client_unequal_clouds_have_infinite_rational_distance :
    squaredDistance clientDirection clientCloudA clientCloudC = .infinite :=
  squaredDistance_of_card_ne clientDirection_ne_zero clientCloudA_card_ne_clientCloudC

theorem client_direction_normalizes_to_unit_norm :
    ‖unitDirection clientDirection‖ = 1 :=
  unitDirection_norm clientDirection_ne_zero

theorem client_zero_direction_is_rejected :
    squaredDistance 0 clientCloudA clientCloudC = .invalidDirection :=
  squaredDistance_zero clientCloudA clientCloudC

theorem client_unit_heights_are_inner_product_projections :
    (List.ofFn (unitHeight clientDirection clientCloudA) : Multiset ℝ) =
      clientCloudA.map (fun p =>
        ⟪unitDirection clientDirection, TDA.Filtration.RationalAlpha.castPoint p⟫_ℝ) :=
  multiset_ofFn_unitHeight clientDirection clientCloudA

#eval squaredDistance clientDirection clientCloudA clientCloudB
#eval squaredDistance clientDirection clientCloudA clientCloudC
#eval squaredDistance 0 clientCloudA clientCloudC

end RationalClouds

end TDA.Sheaf.BandProjectionClientExamples
