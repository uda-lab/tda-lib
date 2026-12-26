import TDA.Sheaf.PLProjectedImage

/-!
# Graded-barcode isometry for projected finite PL maps

Each projected image uses the sorted distinct heights and the cohomological degree
range of its own finite simplicial presentation.
-/

noncomputable section

open CategoryTheory DerivedCategory TDA.Simplicial TDA.Topology
open scoped ENNReal

namespace TDA.Sheaf.BandConvolution

open RealConstructible RealStratification

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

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

local instance (r : ℝ) :
    HasDerivedCategory.{1} (TopologicalSheaf (ModuleCat.{0} k) (D r)) :=
  inferInstanceAs (HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (TopCat.of (band r))))

local instance (a b : ℝ) :
    HasDerivedCategory.{1} (TopologicalSheaf (ModuleCat.{0} k) (Z a b)) :=
  inferInstanceAs (HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (TopCat.of (bandChain a b))))

/-- Least graded matching cost of the projected barcodes, with each occurrence
indexed in its own presentation's degree range and breakpoint grid. -/
def projectedMatching (u : UnitDir) : ℝ≥0∞ :=
  let hp := strictMono_sortedBreakpoints (vertexHeights (heights p u))
  let hq := strictMono_sortedBreakpoints (vertexHeights (heights q u))
  let B := gradedBarcode k hp (projectedB k K p u).obj (projectedConstructible k K p u)
  let C := gradedBarcode k hq (projectedB k L q u).obj (projectedConstructible k L q u)
  matchingDistance
    (fun i => (gradedBarcodeOccurrence (Finset.Icc 0 (lastDegree K)) B i).obj k hp)
    (fun j => (gradedBarcodeOccurrence (Finset.Icc 0 (lastDegree L)) C j).obj k hq)

/-- The band distance of the bounded projected images equals their graded matching cost. -/
theorem projectedIsometryB (u : UnitDir) :
    distanceB (projectedB k K p u) (projectedB k L q u) = projectedMatching k K p L q u := by
  have a := projectedAmplitude k K p u
  have b := projectedAmplitude k L q u
  have : (projectedB k K p u).obj.IsGE 0 := (Plus.isGE_ι_obj_iff _ _).2 a.1
  have : (projectedB k K p u).obj.IsLE (lastDegree K) := (Plus.isLE_ι_obj_iff _ _).2 a.2
  have : (projectedB k L q u).obj.IsGE 0 := (Plus.isGE_ι_obj_iff _ _).2 b.1
  have : (projectedB k L q u).obj.IsLE (lastDegree L) := (Plus.isLE_ι_obj_iff _ _).2 b.2
  exact distanceB_eq_gradedBarcodeMatchingDistance
    (strictMono_sortedBreakpoints (vertexHeights (heights p u)))
    (strictMono_sortedBreakpoints (vertexHeights (heights q u)))
    (projectedB k K p u) (projectedB k L q u) 0 (lastDegree K) 0 (lastDegree L)
    (projectedConstructible k K p u) (projectedConstructible k L q u)

/-- The band distance of the iterated projected images equals their graded matching cost. -/
theorem projectedIsometry (u : UnitDir) :
    distance (projectedPlus k K p u) (projectedPlus k L q u) =
      projectedMatching k K p L q u :=
  projectedIsometryB k K p L q u

end TDA.Sheaf.BandConvolution
