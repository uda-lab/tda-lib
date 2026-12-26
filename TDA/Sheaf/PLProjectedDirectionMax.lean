import TDA.Sheaf.PLProjectedIsometry
import TDA.Sheaf.NormedBandProjectionDistance

/-!
# Finite-direction lower bound for planar convolution distance

Projection of the planar derived images onto each Euclidean unit direction
bounds their planar convolution distance from below.
-/

noncomputable section

open CategoryTheory DerivedCategory TDA.Simplicial TDA.Topology
open scoped NNReal ENNReal

namespace TDA.Sheaf.BandConvolution

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- Scalar projection onto a Euclidean unit direction is 1-Lipschitz. -/
theorem axisMap_nonexpanding (u : UnitDir) (x y : Plane) :
    dist (axisMap u x) (axisMap u y) ≤ dist x y := by
  change dist (innerSL ℝ u.val x) (innerSL ℝ u.val y) ≤ dist x y
  rw [Real.dist_eq, dist_eq_norm]
  simpa only [innerSL_apply_apply] using
    PLProjection.abs_inner_sub_le_of_norm_eq_one u.val u.property x y

variable (k : Type) [Field k] [HasDerivedCategory.{1} (ModuleCat.{0} k)]
  [HasDerivedCategory.{1} (TopologicalSheaf (ModuleCat.{0} k) realLine)]
  [HasDerivedCategory.{1} (TopologicalSheaf (ModuleCat.{0} k) (NormedBand.space Plane))]
  [HasDerivedCategory.{1} (TopologicalSheaf (ModuleCat.{0} k) pt)]
  [∀ a b : ℝ, HasDerivedCategory.{1} (TopologicalSheaf (ModuleCat.{0} k) (TopCat.of (Set.Icc a b)))]
  {V : Type} [Fintype V] (K : PreAbstractSimplicialComplex V)
  [HasDerivedCategory.{1} (TopologicalSheaf (ModuleCat.{0} k) (TopCat.of (Realization K)))]
  (p : V → Plane)
  {W : Type} [Fintype W] (L : PreAbstractSimplicialComplex W)
  [HasDerivedCategory.{1} (TopologicalSheaf (ModuleCat.{0} k) (TopCat.of (Realization L)))]
  (q : W → Plane)
  [∀ A : Set (ℝ × ℝ), HasDerivedCategory.{1} (TopologicalSheaf (ModuleCat.{0} k) (TopCat.of A))]
  [∀ A : Set (ℝ × ℝ × ℝ), HasDerivedCategory.{1} (TopologicalSheaf (ModuleCat.{0} k) (TopCat.of A))]

/-- Maximum graded-barcode matching distance of the projected derived images over
a nonempty finite set of Euclidean unit directions. -/
def directionMax (U : Finset UnitDir) (hU : U.Nonempty) : ℝ≥0∞ :=
  U.sup' hU (projectedMatching k K p L q)

/-- Enlarging the finite set of directions can only increase the maximum. -/
theorem directionMax_mono {U T : Finset UnitDir}
    (hU : U.Nonempty) (hT : T.Nonempty) (h : U ⊆ T) :
    directionMax k K p L q U hU ≤ directionMax k K p L q T hT :=
  Finset.sup'_mono _ h hU

variable [HasDerivedCategory.{1} (TopologicalSheaf (ModuleCat.{0} k) (TopCat.of (Plane × Plane)))]
  [∀ r : ℝ, HasDerivedCategory.{1} (TopologicalSheaf (ModuleCat.{0} k) (NormedBand.additionCylinder Plane r))]
  [∀ a b : ℝ, HasDerivedCategory.{1}
    (TopologicalSheaf (ModuleCat.{0} k) (NormedBand.AdditionChain.Space Plane a b))]
  [∀ r : ℝ, HasDerivedCategory.{1} (TopologicalSheaf (ModuleCat.{0} k) (NormedBand.D Plane r))]
  [∀ a b : ℝ, HasDerivedCategory.{1} (TopologicalSheaf (ModuleCat.{0} k) (NormedBand.Z Plane a b))]

/-- The maximum projected matching distance is a lower bound for the extended
convolution distance of the two planar PL derived images. -/
theorem directionMax_le_convolutionDistance (U : Finset UnitDir) (hU : U.Nonempty) :
    directionMax k K p L q U hU ≤
      NormedBand.convolutionDistance k Plane (planeImage k K p) (planeImage k L q) := by
  refine Finset.sup'_le hU _ fun u _ => ?_
  rw [← projectedIsometry k K p L q u]
  exact NormedBand.distance_project_le k (axisMap u) (axisMap_nonexpanding u)
    (planeImage k K p) (planeImage k L q)

/-- On a common finite complex, the uniform displacement of the two planar PL maps
bounds the maximum projected matching distance. -/
theorem directionMax_le_displacement (p' : V → Plane) (U : Finset UnitDir)
    (hU : U.Nonempty) :
    directionMax k K p K p' U hU ≤
      ⨆ x : Realization K, edist (planeMap K p x) (planeMap K p' x) := by
  refine (directionMax_le_convolutionDistance k K p K p' U hU).trans ?_
  let d := ⨆ x : Realization K, edist (planeMap K p x) (planeMap K p' x)
  change _ ≤ d
  by_cases hd : d = ⊤
  · exact hd ▸ le_top
  let r : ℝ≥0 := ⟨d.toReal, ENNReal.toReal_nonneg⟩
  have hr : ∀ x : Realization K, dist (planeMap K p x) (planeMap K p' x) ≤ (r : ℝ) := by
    intro x
    change _ ≤ d.toReal
    have hx : edist (planeMap K p x) (planeMap K p' x) ≤ d :=
      le_iSup (fun y : Realization K => edist (planeMap K p y) (planeMap K p' y)) x
    simpa only [edist_dist, ENNReal.toReal_ofReal dist_nonneg] using ENNReal.toReal_mono hd hx
  calc
    _ ≤ (r : ℝ≥0∞) :=
      NormedBand.convolutionDistance_le_of_directImage k Plane (planeMap K p) (planeMap K p')
        hr (constantCoefficients k _)
    _ = ENNReal.ofReal (r : ℝ) := ENNReal.ofReal_coe_nnreal.symm
    _ = d := ENNReal.ofReal_toReal hd

end TDA.Sheaf.BandConvolution
