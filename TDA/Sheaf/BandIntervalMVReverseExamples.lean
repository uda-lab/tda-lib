import TDA.Sheaf.BandIntervalMVReverse
import TDA.Sheaf.TriangleBarcodeExamples

/-!
# Finite PL Mayer–Vietoris comparison fixture

The general comparison computes the interval Mayer–Vietoris distance between
the triangle boundary height with vertex values 0, 1, 2 and its translate by t.
-/

noncomputable section

open CategoryTheory DerivedCategory TDA.Reeb TDA.Simplicial
open TDA.Sheaf TDA.Topology
open TDA.Sheaf.BandConvolution TDA.Sheaf.TriangleBarcodeExamples
open scoped NNReal

attribute [local instance] HasDerivedCategory.standard

private abbrev triangle := TDA.Topology.RealizationExamples.triangleBoundary

example (t : ℝ) :
    intervalMVDistance ℚ (realizationHeight triangle (height 0)).hom
      (realizationHeight triangle (height t)).hom = ENNReal.ofReal |t| :=
  (intervalMVDistance_eq_distanceB_realizationHeight ℚ triangle triangle
    (height 0) (height t)).trans (distanceB_translate ℚ t)

namespace TDA.Sheaf.BandIntervalMVReverseExamples

private abbrev edge : PreAbstractSimplicialComplex (Fin 2) := ⊤

private def vertexHeight (t : ℝ) (v : Fin 2) : ℝ := (v.val : ℝ) + t

private abbrev edgeHeight (t : ℝ) := realizationHeight edge (vertexHeight t)

private abbrev directImage (t : ℝ) :=
  (pushforwardPlus ℚ (edgeHeight t)).obj (constantCoefficients ℚ _)

private theorem edge_displacement (v : Fin 2) :
    dist (vertexHeight 0 v) (vertexHeight 1 v) ≤ 1 := by
  simp only [vertexHeight, add_zero, Real.dist_eq, sub_add_cancel_left, abs_neg, abs_one, le_refl]

private def bandWitness :
    Witness ℚ (NNReal.coe_nonneg (1 : ℝ≥0)) (directImage 0) (directImage 1) :=
  directImageWitness ℚ (NNReal.coe_nonneg (1 : ℝ≥0)) (edgeHeight 0) (edgeHeight 1)
    (dist_realizationHeight_le_of_vertex_bound edge (vertexHeight 0) (vertexHeight 1)
      edge_displacement) (constantCoefficients ℚ _)

private def signedWitness : IntervalMVInterleaving ℚ 1 (edgeHeight 0).hom (edgeHeight 1).hom :=
  Witness.intervalMVInterleaving_realizationHeight ℚ edge edge
    (vertexHeight 0) (vertexHeight 1) bandWitness

private def cover : IntervalMVSquare :=
  IntervalMVSquare.ofEndpoints 0 (3 / 4) 1 2 (by norm_num) (by norm_num) (by norm_num)

/-- The forward boundary square for the edge heights `(0,1)` and `(1,2)`. -/
example : intervalMVδ (edgeHeight 0).hom cover ℚ 0 ≫ (signedWitness.degree 0).φ.app cover.sw =
    (signedWitness.degree 1).φ.app cover.ne ≫
      intervalMVδ (edgeHeight 1).hom (cover.thicken 1) ℚ 0 :=
  signedWitness.comm_φ cover 0

/-- The backward boundary square for the same shifted heights. -/
example : intervalMVδ (edgeHeight 1).hom cover ℚ 0 ≫ (signedWitness.degree 0).ψ.app cover.sw =
    (signedWitness.degree 1).ψ.app cover.ne ≫
      intervalMVδ (edgeHeight 0).hom (cover.thicken 1) ℚ 0 :=
  signedWitness.comm_ψ cover 0

private abbrev windowInterleaving (n : ℤ) :=
  windowCohomologyInterleaving_of_realizationHeight ℚ edge edge
    (vertexHeight 0) (vertexHeight 1) signedWitness.degree n

private def comparisonWindow : OpenInterval := OpenInterval.ioo (1 / 2) (3 / 2)

example (n : ℤ) :
    let F := ((windowCohomology ℚ n).obj (directImage 0)).rightOp
    let G := ((windowCohomology ℚ n).obj (directImage 1)).rightOp
    (F.obj comparisonWindow ⟶ G.obj (OpenInterval.thicken 1 comparisonWindow)) ×
      (G.obj comparisonWindow ⟶ F.obj (OpenInterval.thicken 1 comparisonWindow)) :=
  ⟨(windowInterleaving n).φ.app comparisonWindow,
    (windowInterleaving n).ψ.app comparisonWindow⟩

example (n : ℤ) := (windowInterleaving n).φ_ψ_app comparisonWindow
example (n : ℤ) := (windowInterleaving n).ψ_φ_app comparisonWindow

example : HasWindowCohomologyInterleaving 1 (directImage 0) (directImage 1) :=
  fun n => ⟨windowInterleaving n⟩

end TDA.Sheaf.BandIntervalMVReverseExamples
