import Init.Data.Cast
import Init.Data.Int.Basic
import Init.Data.Nat.Basic
import Init.Data.Rat.Basic
import Init.Data.Zero
import Init.Prelude
import Init.SimpLemmas
import Mathlib.Algebra.Category.Grp.Colimits
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Adjunctions
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.DivInvMonoid
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Monoid
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.Homology.DerivedCategory.Basic
import Mathlib.Algebra.Homology.DerivedCategory.TStructure
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.AlgebraicTopology.SimplicialComplex.Basic
import Mathlib.Basic.FunLike.Basic
import Mathlib.Basic.NNReal.Defs
import Mathlib.Basic.Opposite
import Mathlib.Basic.Real.Basic
import Mathlib.Basic.SetLike.Basic
import Mathlib.Basic.UnivLE
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.CategoryTheory.ConcreteCategory.Basic
import Mathlib.CategoryTheory.ConcreteCategory.Forget
import Mathlib.CategoryTheory.Filtered.Basic
import Mathlib.CategoryTheory.Functor.Basic
import Mathlib.CategoryTheory.Functor.Category
import Mathlib.CategoryTheory.Limits.Preserves.Filtered
import Mathlib.CategoryTheory.Limits.Shapes.Countable
import Mathlib.CategoryTheory.Limits.Shapes.Multiequalizer
import Mathlib.CategoryTheory.Limits.Shapes.ZeroObjects
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
import Mathlib.CategoryTheory.Opposites
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.CategoryTheory.Shift.Basic
import Mathlib.CategoryTheory.Sites.Grothendieck
import Mathlib.CategoryTheory.Sites.LeftExact
import Mathlib.CategoryTheory.Sites.Sheafification
import Mathlib.CategoryTheory.Sites.Spaces
import Mathlib.CategoryTheory.Triangulated.TStructure.Basic
import Mathlib.CategoryTheory.Types.Basic
import Mathlib.Combinatorics.Quiver.Basic
import Mathlib.Combinatorics.Quiver.ReflQuiver
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finsupp.Defs
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Set.CoeSort
import Mathlib.Data.Set.Defs
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Geometry.Convex.ConvexSpace.Topology
import Mathlib.Logic.Small.Basic
import Mathlib.Order.Defs.Lattice
import Mathlib.Order.Defs.PartialOrder
import Mathlib.Order.Directed
import Mathlib.Order.Interval.Set.Defs
import Mathlib.Order.Lattice
import Mathlib.Order.Notation
import Mathlib.Tactic.NormNum.Basic
import Mathlib.Tactic.NormNum.Ineq
import Mathlib.Tactic.NormNum.Inv
import Mathlib.Tactic.NormNum.Result
import Mathlib.Topology.Category.TopCat.Basic
import Mathlib.Topology.ContinuousMap.Defs
import Mathlib.Topology.Defs.Induced
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.Sets.Opens
import Mathlib.Topology.Sheaves.Abelian
import Mathlib.Topology.Sheaves.Sheaf
import Mathlib.Topology.UniformSpace.Defs
import TDA.Reeb.Interval
import TDA.Reeb.IntervalMayerVietoris
import TDA.Reeb.IntervalMayerVietorisDistance
import TDA.Reeb.Smoothing
import TDA.Sheaf.BandComposition
import TDA.Sheaf.BandConvolution
import TDA.Sheaf.BandDirectImageApplications
import TDA.Sheaf.BandDirectImageStability
import TDA.Sheaf.BandDistance
import TDA.Sheaf.BandIntervalMVDistance
import TDA.Sheaf.BandIntervalMVReverse
import TDA.Sheaf.DerivedPlus
import TDA.Sheaf.IntervalWindowCohomology
import TDA.Sheaf.PointSheaf
import TDA.Sheaf.RealLine
import TDA.Topology.Realization
import TDA.Topology.RealizationExamples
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
