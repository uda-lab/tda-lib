import Batteries.Logic
import Init.Classical
import Init.Core
import Init.Data.Cast
import Init.Data.Fin.Basic
import Init.Data.Fin.Lemmas
import Init.Data.Function
import Init.Data.Int.Basic
import Init.Data.Int.DivMod.Basic
import Init.Data.Int.DivMod.Bootstrap
import Init.Data.Int.DivMod.Lemmas
import Init.Data.Int.Lemmas
import Init.Data.Int.Order
import Init.Data.List.Basic
import Init.Data.List.FinRange
import Init.Data.List.Lemmas
import Init.Data.Nat.Basic
import Init.Data.Nat.Bitwise.Basic
import Init.Data.Nat.Lemmas
import Init.Data.NeZero
import Init.Data.Order.Lemmas
import Init.Data.Rat.Basic
import Init.Data.Zero
import Init.Omega.Coeffs
import Init.Omega.Constraint
import Init.Omega.Int
import Init.Omega.LinearCombo
import Init.Omega.Logic
import Init.Prelude
import Init.PropLemmas
import Init.SimpLemmas
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Category.Grp.Colimits
import Mathlib.Algebra.Category.ModuleCat.AB
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Adjunctions
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.EpiMono
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.DivInvMonoid
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Monoid
import Mathlib.Algebra.Group.Semigroup
import Mathlib.Algebra.GroupWithZero.Action.Defs
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.NeZero
import Mathlib.Algebra.Homology.DerivedCategory.Basic
import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
import Mathlib.Algebra.Homology.DerivedCategory.Plus
import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
import Mathlib.Algebra.Homology.DerivedCategory.TStructure
import Mathlib.Algebra.Homology.ShortComplex.Abelian
import Mathlib.Algebra.Homology.ShortComplex.Basic
import Mathlib.Algebra.Homology.ShortComplex.Exact
import Mathlib.Algebra.Homology.ShortComplex.Homology
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology
import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.Submodule.Defs
import Mathlib.Algebra.Module.Submodule.Lattice
import Mathlib.Algebra.Module.Submodule.LinearMap
import Mathlib.Algebra.NeZero
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Order.Group.Defs
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Algebra.Order.GroupWithZero.Defs
import Mathlib.Algebra.Order.Module.Defs
import Mathlib.Algebra.Order.Monoid.Defs
import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
import Mathlib.Algebra.Order.Monoid.Unbundled.Defs
import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Algebra.Order.ZeroLEOne
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Algebra.Ring.Nat
import Mathlib.Algebra.Ring.Rat
import Mathlib.AlgebraicTopology.SimplicialComplex.Basic
import Mathlib.AlgebraicTopology.SingularHomology.Basic
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Order.Lattice
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Basic.ENNReal.Basic
import Mathlib.Basic.FunLike.Basic
import Mathlib.Basic.NNReal.Basic
import Mathlib.Basic.NNReal.Defs
import Mathlib.Basic.Opposite
import Mathlib.Basic.Real.Basic
import Mathlib.Basic.SetLike.Basic
import Mathlib.Basic.UnivLE
import Mathlib.CategoryTheory.Abelian.Basic
import Mathlib.CategoryTheory.Abelian.FunctorCategory
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
import Mathlib.CategoryTheory.Adjunction.Basic
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Balanced
import Mathlib.CategoryTheory.Category.Basic
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.CategoryTheory.ConcreteCategory.Basic
import Mathlib.CategoryTheory.ConcreteCategory.EpiMono
import Mathlib.CategoryTheory.ConcreteCategory.Forget
import Mathlib.CategoryTheory.Countable
import Mathlib.CategoryTheory.Discrete.Basic
import Mathlib.CategoryTheory.EffectiveEpi.Basic
import Mathlib.CategoryTheory.EffectiveEpi.Comp
import Mathlib.CategoryTheory.EpiMono
import Mathlib.CategoryTheory.EssentiallySmall
import Mathlib.CategoryTheory.ExtremalEpi
import Mathlib.CategoryTheory.Filtered.Basic
import Mathlib.CategoryTheory.FinCategory.Basic
import Mathlib.CategoryTheory.Functor.Basic
import Mathlib.CategoryTheory.Functor.Category
import Mathlib.CategoryTheory.Functor.EpiMono
import Mathlib.CategoryTheory.InducedCategory
import Mathlib.CategoryTheory.Iso
import Mathlib.CategoryTheory.Limits.Constructions.EpiMono
import Mathlib.CategoryTheory.Limits.Creates
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
import Mathlib.CategoryTheory.Limits.FunctorCategory.BinaryBiproducts
import Mathlib.CategoryTheory.Limits.FunctorCategory.Finite
import Mathlib.CategoryTheory.Limits.HasLimits
import Mathlib.CategoryTheory.Limits.Preserves.Basic
import Mathlib.CategoryTheory.Limits.Preserves.Filtered
import Mathlib.CategoryTheory.Limits.Preserves.Finite
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Biproducts
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Zero
import Mathlib.CategoryTheory.Limits.Shapes.BinaryBiproducts
import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.BinaryProducts
import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.WalkingPair
import Mathlib.CategoryTheory.Limits.Shapes.Countable
import Mathlib.CategoryTheory.Limits.Shapes.Equalizers
import Mathlib.CategoryTheory.Limits.Shapes.FiniteLimits
import Mathlib.CategoryTheory.Limits.Shapes.IsTerminal
import Mathlib.CategoryTheory.Limits.Shapes.Multiequalizer
import Mathlib.CategoryTheory.Limits.Shapes.NormalMono.Basic
import Mathlib.CategoryTheory.Limits.Shapes.Products
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Cospan
import Mathlib.CategoryTheory.Limits.Shapes.RegularMono
import Mathlib.CategoryTheory.Limits.Shapes.StrongEpi
import Mathlib.CategoryTheory.Limits.Shapes.Terminal
import Mathlib.CategoryTheory.Limits.Shapes.WidePullbacks
import Mathlib.CategoryTheory.Limits.Shapes.ZeroMorphisms
import Mathlib.CategoryTheory.Limits.Shapes.ZeroObjects
import Mathlib.CategoryTheory.NatIso
import Mathlib.CategoryTheory.NatTrans
import Mathlib.CategoryTheory.ObjectProperty.ContainsZero
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
import Mathlib.CategoryTheory.ObjectProperty.Shift
import Mathlib.CategoryTheory.ObjectProperty.ShiftAdditive
import Mathlib.CategoryTheory.Opposites
import Mathlib.CategoryTheory.PathCategory.Basic
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.CategoryTheory.Preadditive.Basic
import Mathlib.CategoryTheory.Preadditive.Biproducts
import Mathlib.CategoryTheory.Preadditive.FunctorCategory
import Mathlib.CategoryTheory.Preadditive.Injective.Basic
import Mathlib.CategoryTheory.Products.Basic
import Mathlib.CategoryTheory.Shift.Basic
import Mathlib.CategoryTheory.Shift.ShiftSequence
import Mathlib.CategoryTheory.Sites.Abelian
import Mathlib.CategoryTheory.Sites.Grothendieck
import Mathlib.CategoryTheory.Sites.LeftExact
import Mathlib.CategoryTheory.Sites.LocallyBijective
import Mathlib.CategoryTheory.Sites.PreservesSheafification
import Mathlib.CategoryTheory.Sites.Sheaf
import Mathlib.CategoryTheory.Sites.Sheafification
import Mathlib.CategoryTheory.Sites.Spaces
import Mathlib.CategoryTheory.Sites.Whiskering
import Mathlib.CategoryTheory.Triangulated.Basic
import Mathlib.CategoryTheory.Triangulated.Functor
import Mathlib.CategoryTheory.Triangulated.HomologicalFunctor
import Mathlib.CategoryTheory.Triangulated.Pretriangulated
import Mathlib.CategoryTheory.Triangulated.Subcategory
import Mathlib.CategoryTheory.Triangulated.TStructure.Basic
import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLTGE
import Mathlib.CategoryTheory.Types.Basic
import Mathlib.CategoryTheory.Whiskering
import Mathlib.Combinatorics.Quiver.Basic
import Mathlib.Combinatorics.Quiver.ReflQuiver
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.Empty
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finsupp.Defs
import Mathlib.Data.Finsupp.Single
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.OfMap
import Mathlib.Data.Fintype.Sets
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Int.Interval
import Mathlib.Data.Int.Order.Basic
import Mathlib.Data.Multiset.Basic
import Mathlib.Data.Multiset.Defs
import Mathlib.Data.Multiset.ZeroCons
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Cast.Order.Basic
import Mathlib.Data.Nat.Cast.Order.Ring
import Mathlib.Data.Nat.Init
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.BooleanAlgebra
import Mathlib.Data.Set.CoeSort
import Mathlib.Data.Set.Defs
import Mathlib.Data.Set.Image
import Mathlib.Data.Set.Inclusion
import Mathlib.Data.Set.Insert
import Mathlib.Data.Set.Operations
import Mathlib.Data.Set.Subsingleton
import Mathlib.Data.ZMod.Defs
import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Geometry.Convex.ConvexSpace.Topology
import Mathlib.GroupTheory.GroupAction.Hom
import Mathlib.Logic.Function.Defs
import Mathlib.Logic.Small.Basic
import Mathlib.Order.Basic
import Mathlib.Order.BoundedOrder.Basic
import Mathlib.Order.BourbakiWitt
import Mathlib.Order.CompleteBooleanAlgebra
import Mathlib.Order.CompleteLattice.Basic
import Mathlib.Order.CompleteLattice.Defs
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Defs
import Mathlib.Order.ConditionallyCompletePartialOrder.Defs
import Mathlib.Order.Defs.Lattice
import Mathlib.Order.Defs.LinearOrder
import Mathlib.Order.Defs.PartialOrder
import Mathlib.Order.Directed
import Mathlib.Order.Filter.Defs
import Mathlib.Order.Fin.Basic
import Mathlib.Order.Heyting.Basic
import Mathlib.Order.Interval.Finset.Basic
import Mathlib.Order.Interval.Finset.Defs
import Mathlib.Order.Interval.Set.Basic
import Mathlib.Order.Interval.Set.Defs
import Mathlib.Order.Interval.Set.LinearOrder
import Mathlib.Order.Interval.Set.OrdConnected
import Mathlib.Order.Lattice
import Mathlib.Order.Monotone.Defs
import Mathlib.Order.Notation
import Mathlib.Order.RelClasses
import Mathlib.Order.SetNotation
import Mathlib.RingTheory.LocalRing.Basic
import Mathlib.RingTheory.LocalRing.Defs
import Mathlib.Tactic.CancelDenoms.Core
import Mathlib.Tactic.Linarith.Lemmas
import Mathlib.Tactic.LinearCombination.Lemmas
import Mathlib.Tactic.NormNum.Abs
import Mathlib.Tactic.NormNum.Basic
import Mathlib.Tactic.NormNum.Ineq
import Mathlib.Tactic.NormNum.Inv
import Mathlib.Tactic.NormNum.Result
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring.Basic
import Mathlib.Tactic.Ring.Common
import Mathlib.Topology.Algebra.Module.ModuleTopology
import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Basic
import Mathlib.Topology.Category.TopCat.Basic
import Mathlib.Topology.Category.TopCat.Opens
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.Constructions
import Mathlib.Topology.Continuous
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.ContinuousMap.Defs
import Mathlib.Topology.ContinuousOn
import Mathlib.Topology.Defs.Basic
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.Defs.Induced
import Mathlib.Topology.EMetricSpace.Defs
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.Maps.Basic
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.MetricSpace.Defs
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Metrizable.Basic
import Mathlib.Topology.Metrizable.Uniformity
import Mathlib.Topology.Neighborhoods
import Mathlib.Topology.Order
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Topology.Order.T5
import Mathlib.Topology.Separation.Basic
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.Separation.Regular
import Mathlib.Topology.Sets.Opens
import Mathlib.Topology.Sheaves.Abelian
import Mathlib.Topology.Sheaves.Functors
import Mathlib.Topology.Sheaves.Limits
import Mathlib.Topology.Sheaves.LocallySurjective
import Mathlib.Topology.Sheaves.Presheaf
import Mathlib.Topology.Sheaves.Sheaf
import Mathlib.Topology.Sheaves.SheafCondition.Sites
import Mathlib.Topology.UniformSpace.Defs
import TDA.Persistence.DiagramBottleneck
import TDA.Persistence.Interval
import TDA.Reeb.Interval
import TDA.Reeb.IntervalMayerVietoris
import TDA.Reeb.IntervalMayerVietorisDistance
import TDA.Reeb.IntervalSingularHomology
import TDA.Reeb.SingularHomologyZero
import TDA.Reeb.Smoothing
import TDA.Sheaf.AlternatingDiagram
import TDA.Sheaf.BandAmplitude
import TDA.Sheaf.BandComposition
import TDA.Sheaf.BandConvolution
import TDA.Sheaf.BandDirectImageApplications
import TDA.Sheaf.BandDirectImageStability
import TDA.Sheaf.BandDistance
import TDA.Sheaf.BandGradedBarcode
import TDA.Sheaf.BandGradedMatching
import TDA.Sheaf.BandIntervalCostTable
import TDA.Sheaf.BandIntervalDegreeOne
import TDA.Sheaf.BandIntervalMVDistance
import TDA.Sheaf.BandMatchingLowerBound
import TDA.Sheaf.BoundedBandDistance
import TDA.Sheaf.ClosedCover
import TDA.Sheaf.ClosedEmbedding
import TDA.Sheaf.ClosedPieceSections
import TDA.Sheaf.ConstantSheaf
import TDA.Sheaf.DerivedPlus
import TDA.Sheaf.OpenDerivedSections
import TDA.Sheaf.PLConstructible
import TDA.Sheaf.PLDirectImageBounded
import TDA.Sheaf.PLFaceDirectImage
import TDA.Sheaf.PLFaceWindows
import TDA.Sheaf.PointSheaf
import TDA.Sheaf.RealConstructible
import TDA.Sheaf.RealConstructibleAdjunction
import TDA.Sheaf.RealConstructibleDerived
import TDA.Sheaf.RealIntervalSets
import TDA.Sheaf.RealLine
import TDA.Sheaf.RealStratification
import TDA.Sheaf.RightDerivedHomology
import TDA.Sheaf.StalkPullback
import TDA.Topology.MultiNerve
import TDA.Topology.Nerve
import TDA.Topology.NerveExamples
import TDA.Topology.Realization
import TDA.Topology.SubdivisionRealization
import TDA.Reeb.IntervalMayerVietorisDistanceExamples
import TDA.Topology.RealizationExamples
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
import Mathlib.Analysis.Convex.PathConnected

/-!
# The barcode of the triangle boundary

The edge from the lowest to the highest vertex and the union of the other two edges
are closed arcs. The height restricts to a homeomorphism on each arc and identifies
their common endpoints. The closed-cover sequence reads the diagonal restrictions.
-/

noncomputable section

open CategoryTheory Convexity DerivedCategory Limits Opposite Pretriangulated Set
open TopologicalSpace Topology TDA.Persistence TDA.Simplicial TDA.Topology
open ZeroObject
open TDA.Sheaf.AlternatingDiagram TDA.Sheaf.BandConvolution TDA.Sheaf.RealConstructible
open TDA.Sheaf.RealStratification

namespace TDA.Sheaf.TriangleBarcodeExamples

attribute [local instance] HasDerivedCategory.standard

local notation "K" => RealizationExamples.triangleBoundary
local notation "X" => TopCat.of (Realization K)

/-- The vertex heights of the triangle boundary, translated by `t`. -/
def height (t : ℝ) (v : Fin 3) : ℝ := (v.val : ℝ) + t

/-- The vertex heights increase in label order. -/
theorem height_strictMono (t : ℝ) : StrictMono (height t) :=
  fun _ _ h => add_lt_add_left (Nat.cast_lt.mpr h) _

local notation "f[" t "]" => realizationHeight K (height t)
local notation "w" => (fun x : StdSimplex ℝ (Fin 3) => StdSimplex.weights x)

private lemma zero_coordinate {s : StdSimplex ℝ (Fin 3)} :
    s.weights.support ∈ K ↔ w s 0 = 0 ∨ w s 1 = 0 ∨ w s 2 = 0 := by
  constructor
  · intro h
    by_contra! hn
    have hfull : s.weights.support = Finset.univ := by
      ext i
      fin_cases i <;> simp [Finsupp.mem_support_iff, hn]
    rw [hfull, show (Finset.univ : Finset (Fin 3)) = {0, 1, 2} by decide] at h
    exact NerveExamples.pairwiseFamily_has_no_triangle h
  · have h := NerveExamples.pairwiseFamily_has_all_edges
    have sub (i j r : Fin 3) (hijr : ∀ a, a = i ∨ a = j ∨ a = r)
        (hr : w s r = 0) : s.weights.support ⊆ {i, j} := by
      intro a ha
      rcases hijr a with rfl | rfl | rfl
      · simp
      · simp
      · exact (Finsupp.mem_support_iff.mp ha hr).elim
    rintro (h₀ | h₁ | h₂)
    · exact (RealizationExamples.triangleBoundary.isRelLowerSet_faces h.2.2).2
        (sub 1 2 0 (by decide) h₀) s.support_weights_nonempty
    · exact (RealizationExamples.triangleBoundary.isRelLowerSet_faces h.2.1).2
        (sub 0 2 1 (by decide) h₁) s.support_weights_nonempty
    · exact (RealizationExamples.triangleBoundary.isRelLowerSet_faces h.1).2
        (sub 0 1 2 (by decide) h₂) s.support_weights_nonempty

private instance : CompactSpace (Realization K) := by
  apply isCompact_iff_compactSpace.mp
  exact (show IsClosed {s : StdSimplex ℝ (Fin 3) | s.weights.support ∈ K} from by
    simp only [zero_coordinate, ofPred_or]
    exact (isClosed_eq (StdSimplex.continuous_weights_apply ℝ 0) continuous_const).union
      ((isClosed_eq (StdSimplex.continuous_weights_apply ℝ 1) continuous_const).union
        (isClosed_eq (StdSimplex.continuous_weights_apply ℝ 2) continuous_const))).isCompact

private def longArc : Set X := closedFace K {0, 2}
private def shortArc : Set X := closedFace K {0, 1} ∪ closedFace K {1, 2}

private lemma mem_edge_iff (x : X) (i j r : Fin 3) (hr : r ∉ ({i, j} : Finset (Fin 3)))
    (hall : ∀ a, a = i ∨ a = j ∨ a = r) :
    x ∈ closedFace K {i, j} ↔ w x.val r = 0 := by
  constructor
  · intro h
    exact Finsupp.notMem_support_iff.mp (fun ha => hr (h ha))
  · intro h a ha
    rcases hall a with rfl | rfl | rfl
    · simp
    · simp
    · exact (Finsupp.mem_support_iff.mp ha h).elim

private lemma longArc_iff (x : X) : x ∈ longArc ↔ w x.val 1 = 0 :=
  mem_edge_iff x 0 2 1 (by decide) (by decide)

private lemma shortArc_iff (x : X) : x ∈ shortArc ↔ w x.val 2 = 0 ∨ w x.val 0 = 0 :=
  or_congr (mem_edge_iff x 0 1 2 (by decide) (by decide))
    (mem_edge_iff x 1 2 0 (by decide) (by decide))

private lemma isClosed_longArc : IsClosed longArc := isClosed_closedFace K _
private lemma isClosed_shortArc : IsClosed shortArc :=
  (isClosed_closedFace K _).union (isClosed_closedFace K _)

private lemma arcCover : longArc ∪ shortArc = univ := by
  apply eq_univ_of_forall
  intro x
  rw [mem_union, longArc_iff, shortArc_iff]
  have h := zero_coordinate.mp x.property
  tauto

private lemma weight_sum (x : X) : w x.val 0 + w x.val 1 + w x.val 2 = 1 := by
  simpa only [Fin.sum_univ_three] using x.val.total_of_fintype

private lemma height_apply (t : ℝ) (x : X) :
    f[t] x = w x.val 1 + 2 * w x.val 2 + t := by
  change (∑ v : Fin 3, w x.val v • height t v) = _
  simp [Fin.sum_univ_three, height, smul_eq_mul]
  linear_combination t * weight_sum x

private lemma eq_of_weights {x y : X} (h₀ : w x.val 0 = w y.val 0)
    (h₁ : w x.val 1 = w y.val 1) (h₂ : w x.val 2 = w y.val 2) : x = y := by
  apply Subtype.ext
  apply StdSimplex.ext
  ext i
  fin_cases i <;> assumption

private abbrev pieceHeight (t : ℝ) (A : Set X) := subspaceInclusion A ≫ f[t]
local notation "f[" t ";" A "]" => pieceHeight t A

private lemma isClosedEmbedding_arc (t : ℝ) :
    IsClosedEmbedding (f[t; longArc]) ∧ IsClosedEmbedding (f[t; shortArc]) := by
  have := isCompact_iff_compactSpace.mp isClosed_longArc.isCompact
  have := isCompact_iff_compactSpace.mp isClosed_shortArc.isCompact
  constructor
  · apply (f[t; longArc]).hom.continuous.isClosedEmbedding
    intro x y e
    change f[t] x.val = f[t] y.val at e
    rw [height_apply, height_apply] at e
    have hx := (longArc_iff x.val).mp x.property
    have hy := (longArc_iff y.val).mp y.property
    exact Subtype.ext (eq_of_weights (by linarith [weight_sum x.val, weight_sum y.val])
      (hx.trans hy.symm) (by linarith))
  · apply (f[t; shortArc]).hom.continuous.isClosedEmbedding
    intro x y e
    change f[t] x.val = f[t] y.val at e
    rw [height_apply, height_apply] at e
    rcases (shortArc_iff x.val).mp x.property with hx | hx <;>
      rcases (shortArc_iff y.val).mp y.property with hy | hy <;>
      exact Subtype.ext (eq_of_weights
        (by linarith [weight_sum x.val, weight_sum y.val, x.val.val.weights_nonneg 2,
          y.val.val.weights_nonneg 2, x.val.val.weights_nonneg 0, y.val.val.weights_nonneg 0])
        (by linarith [weight_sum x.val, weight_sum y.val, x.val.val.weights_nonneg 2,
          y.val.val.weights_nonneg 2, x.val.val.weights_nonneg 0, y.val.val.weights_nonneg 0])
        (by linarith [weight_sum x.val, weight_sum y.val, x.val.val.weights_nonneg 2,
          y.val.val.weights_nonneg 2, x.val.val.weights_nonneg 0, y.val.val.weights_nonneg 0]))

private lemma edgeRange (t : ℝ) {i j : Fin 3} (hij : i ≤ j) (hf : {i, j} ∈ K) :
    range (f[t; closedFace K {i, j}]) = Icc (height t i) (height t j) := by
  have hi := height_mem_range_closedFaceHeight hf (height t) (by simp : i ∈ ({i, j} : Finset _))
  have hj := height_mem_range_closedFaceHeight hf (height t) (by simp : j ∈ ({i, j} : Finset _))
  obtain ⟨a, ha, b, hb, h⟩ := range_closedFaceHeight_eq_Icc_vertexHeights hf (height t)
  change range (closedFaceHeight K {i, j} (height t)) = _
  rw [h] at hi
  rw [h] at hj ⊢
  refine subset_antisymm (Icc_subset_Icc ?_ ?_) (Icc_subset_Icc hi.1 hj.2)
  · rcases Finset.mem_insert.mp ha with rfl | ha
    · rfl
    · rw [Finset.mem_singleton.mp ha]
      exact (height_strictMono t).monotone hij
  · rcases Finset.mem_insert.mp hb with rfl | hb
    · exact (height_strictMono t).monotone hij
    · rw [Finset.mem_singleton.mp hb]

private lemma longArc_range (t : ℝ) : range (f[t; longArc]) = Icc t (t + 2) := by
  rw [longArc, edgeRange t (by decide) NerveExamples.pairwiseFamily_has_all_edges.2.1]
  simp [height, add_comm]

private lemma shortArc_range (t : ℝ) : range (f[t; shortArc]) = Icc t (t + 2) := by
  change (range fun x : shortArc => f[t] x.val) = _
  have hr (D : Set X) : (range fun x : D => f[t] x.val) = f[t] '' D := by
    ext r
    exact ⟨fun ⟨x, hx⟩ => ⟨x.val, x.property, hx⟩,
      fun ⟨x, hx, hr⟩ => ⟨⟨x, hx⟩, hr⟩⟩
  rw [hr, shortArc, image_union, ← hr, ← hr]
  change range (f[t; closedFace K {0, 1}]) ∪ range (f[t; closedFace K {1, 2}]) = _
  rw [edgeRange t (by decide) NerveExamples.pairwiseFamily_has_all_edges.1,
    edgeRange t (by decide) NerveExamples.pairwiseFamily_has_all_edges.2.2, Icc_union_Icc_eq_Icc]
  · simp [height, add_comm]
  · exact (height_strictMono t).monotone (by decide)
  · exact (height_strictMono t).monotone (by decide)

private lemma arcEnds_range (t : ℝ) : range (f[t; longArc ∩ shortArc]) = {t, t + 2} := by
  ext r
  simp only [mem_range, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨x, rfl⟩
    have hx := (longArc_iff x.val).mp x.property.1
    change f[t] x.val = t ∨ f[t] x.val = t + 2
    rw [height_apply]
    rcases (shortArc_iff x.val).mp x.property.2 with h | h
    · left; linarith
    · right; linarith [weight_sum x.val]
  · intro hr
    have h : r ∈ range (f[t; longArc]) := by
      rw [longArc_range]
      rcases hr with rfl | rfl <;> simp
    obtain ⟨x, hx⟩ := h
    have h₁ := (longArc_iff x.val).mp x.property
    have hshort : x.val ∈ shortArc := by
      change f[t] x.val = r at hx
      rw [height_apply, h₁, zero_add] at hx
      apply (shortArc_iff x.val).mpr
      rcases hr with rfl | rfl
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith [weight_sum x.val])
    exact ⟨⟨x.val, x.property, hshort⟩, hx⟩

/-- The closed support `[t, t + 2]` in the strata of `height t`. -/
def closedBar : FiniteInterval 7 := ⟨1, 6, by decide, by decide⟩

/-- The open support `(t, t + 2)` in the strata of `height t`. -/
def openBar : FiniteInterval 7 := ⟨2, 5, by decide, by decide⟩

/-- The closed bar is supported on the closed height range. -/
theorem intervalSet_closedBar (t : ℝ) : intervalSet (height t) closedBar = Icc t (t + 2) := by
  rw [intervalSet_eq_Icc (height_strictMono t) (i := 0) (j := 2) rfl rfl]
  simp [height, add_comm]

/-- The open bar is supported on the interior of the height range. -/
theorem intervalSet_openBar (t : ℝ) : intervalSet (height t) openBar = Ioo t (t + 2) := by
  rw [intervalSet_eq_Ioo (height_strictMono t) (i := 0) (j := 2) rfl rfl]
  simp [height, add_comm]

private lemma meets_arc (t : ℝ) (j : Fin 7) :
    ((star (height t) j : Set ℝ) ∩ Icc t (t + 2)).Nonempty ↔ closedBar.alive j := by
  constructor
  · rintro ⟨r, hr, hx⟩
    by_contra hn
    have h : j = 0 ∨ j = 6 := by
      simp only [closedBar, FiniteInterval.alive] at hn
      by_cases hj : j.val = 0
      · exact Or.inl (Fin.ext hj)
      · exact Or.inr (Fin.ext (by omega))
    rcases h with rfl | rfl
    · exact (not_lt_of_ge hx.1) (by simpa [height] using (mem_star.mp hr 0).2 (by decide))
    · exact (not_lt_of_ge hx.2)
        (by simpa [height, add_comm] using (mem_star.mp hr 2).1 (by decide))
  · intro h
    obtain ⟨r, hr⟩ := stratum_nonempty (height_strictMono t) j
    refine ⟨r, stratum_subset_star (p := height t) j hr, ?_⟩
    rw [← intervalSet_closedBar]
    exact (mem_intervalSet_iff_alive hr).mpr h

private lemma meets_ends (t : ℝ) (j : Fin 7) :
    ((star (height t) j : Set ℝ) ∩ ({t, t + 2} : Set ℝ)).Nonempty ↔ j = 1 ∨ j = 5 := by
  have l : t ∈ star (height t) j ↔ j = 1 := by
    have h := apply_mem_star_iff (height_strictMono t) 0 (v := j)
    rw [show height t 0 = t by simp [height]] at h
    exact h.trans (show j.val = (1 : Fin 7).val ↔ j = 1 from Fin.ext_iff.symm)
  have r : t + 2 ∈ star (height t) j ↔ j = 5 := by
    have h := apply_mem_star_iff (height_strictMono t) 2 (v := j)
    rw [show height t 2 = t + 2 by simp [height, add_comm]] at h
    exact h.trans (show j.val = (5 : Fin 7).val ↔ j = 5 from Fin.ext_iff.symm)
  constructor
  · rintro ⟨x, hx, hxE⟩
    rcases (mem_insert_iff.mp hxE) with rfl | hxE
    · exact Or.inl (l.mp hx)
    · rw [mem_singleton_iff.mp hxE] at hx
      exact Or.inr (r.mp hx)
  · rintro (hl | hr)
    · exact ⟨t, l.mpr hl, mem_insert _ _⟩
    · exact ⟨t + 2, r.mpr hr, mem_insert_of_mem _ (mem_singleton _)⟩

private lemma isClosedEmbedding_ends (t : ℝ) :
    IsClosedEmbedding (f[t; longArc ∩ shortArc]) := by
  refine ⟨(isClosedEmbedding_arc t).1.isEmbedding.comp
    (IsEmbedding.inclusion inter_subset_left), ?_⟩
  rw [arcEnds_range]
  rw [← singleton_union]
  exact isClosed_singleton.union isClosed_singleton

private lemma image_inverseWindow (t : ℝ) (A : Set X) (U : Opens realLine) :
    (f[t; A]) '' ((f[t; A]) ⁻¹' (U : Set ℝ)) = (U : Set ℝ) ∩ range (f[t; A]) := by
  rw [image_preimage_eq_range_inter, inter_comm]

private lemma preconnected_inverseWindow (t : ℝ) (A : Set X) (U : Opens realLine)
    (he : IsEmbedding (f[t; A])) (hc : IsPreconnected ((U : Set ℝ) ∩ range (f[t; A]))) :
    IsPreconnected ((f[t; A]) ⁻¹' (U : Set ℝ)) :=
  he.isInducing.isPreconnected_image.mp (image_inverseWindow t A U ▸ hc)

section Coefficients

variable (k : Type) [Field k]
attribute [local instance] Classical.propDecidable
local notation "N" => pointCoefficients k
local notation "F" => constSh k X N
local notation "push[" t "]" => TopCat.Sheaf.pushforward (ModuleCat k) (f[t])
set_option quotPrecheck false in
local notation "G[" t ";" A "]" => (push[t]).obj ((subspaceRestriction k A).obj F)
set_option quotPrecheck false in
local notation "V[" t ";" U "]" => (Opens.map (f[t])).obj U

open FiniteClosedResolution (coeffIso)

private abbrev pieceSections (t : ℝ) (A : Set X) (U : Opens realLine) :=
  (G[t; A]).presheaf.obj (op U)

private abbrev pieceUnit (t : ℝ) := FiniteClosedResolution.pieceUnit k (f[t])

private lemma pieceUnit_comp_res (t : ℝ) (A : Set X) {U W : Opens realLine} (h : U ≤ W) :
    pieceUnit k t A W ≫ (G[t; A]).presheaf.map (homOfLE h).op = pieceUnit k t A U :=
  FiniteClosedResolution.pieceUnit_comp_res k (f[t]) A h

private lemma pieceUnit_comp_piece (t : ℝ) {A B : Set X} (h : B ⊆ A) (U : Opens realLine) :
    pieceUnit k t A U ≫ ((push[t]).map ((subspaceRestrictionMap k h).app F)).hom.app (op U) =
      pieceUnit k t B U :=
  FiniteClosedResolution.pieceUnit_comp_piece k (f[t]) h U

set_option backward.isDefEq.respectTransparency false in
private lemma isIso_pieceUnit (t : ℝ) (A : Set X) (U : Opens realLine)
    (hne : ((f[t; A]) ⁻¹' (U : Set ℝ)).Nonempty)
    (hc : IsPreconnected ((f[t; A]) ⁻¹' (U : Set ℝ))) : IsIso (pieceUnit k t A U) := by
  let i := subspaceInclusion A
  let W := (Opens.map i).obj (V[t; U])
  let e := (pullbackCompIso k i (toPt X)).app N
  have h : pieceUnit k t A U ≫ e.hom.hom.app (op W) =
      (coeffIso k).hom ≫ pullbackUnitRes k (toPt (TopCat.of A)) N (B := ⊤) (W := W) le_top := by
    unfold pieceUnit FiniteClosedResolution.pieceUnit pullbackUnitRes
    simp only [Category.assoc]
    let u := (TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat k) i).unit.app F
    let v := (TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat k) (toPt X)).unit.app N
    let l : V[t; U] ⟶ (Opens.map (toPt X)).obj ⊤ := homOfLE le_top
    change (coeffIso k).hom ≫ v.hom.app (op ⊤) ≫ (F).presheaf.map l.op ≫
        u.hom.app (op (V[t; U])) ≫ e.hom.hom.app (op W) = _
    erw [u.hom.naturality_assoc l.op,
      e.hom.hom.naturality ((Opens.map i).map l).op]
    have hu := congrArg (fun φ => φ.hom.app (op (⊤ : Opens pt)))
      (unit_pullbackCompIso_hom_app k i (toPt X) N)
    change (v.hom.app (op ⊤) ≫ u.hom.app _ ≫ e.hom.hom.app _) = _ at hu
    let q := ((TopCat.Sheaf.pullback (ModuleCat k) (i ≫ toPt X)).obj N).presheaf.map
      ((Opens.map i).map l).op
    have hq := congrArg (fun d => (coeffIso k).hom ≫ d ≫ q) hu
    simp only [Category.assoc] at hq
    exact hq
  have := isIso_constSh_unitRes k N (V := W) hne hc
  have : IsIso (pieceUnit k t A U ≫ e.hom.hom.app (op W)) := h.symm ▸ inferInstance
  have : IsIso e.hom.hom := by
    let forget := TopCat.Sheaf.forget (ModuleCat k) (TopCat.of A)
    exact Functor.map_isIso forget e.hom
  exact IsIso.of_isIso_comp_right _ (e.hom.hom.app (op W))

private lemma isZero_pieceSections (t : ℝ) (A : Set X) (U : Opens realLine)
    (h : ¬ ((U : Set ℝ) ∩ range (f[t; A])).Nonempty) : IsZero (pieceSections k t A U) := by
  let i := subspaceInclusion A
  have he : (Opens.map i).obj (V[t; U]) = ⊥ := by
    ext x
    exact ⟨fun hx => h ⟨(f[t; A]) x, hx, mem_range_self x⟩, False.elim⟩
  exact (TopCat.Sheaf.isTerminalOfEqEmpty _ he).isZero

private lemma isIso_pieceUnit_of_range (t : ℝ) (A : Set X) (U : Opens realLine)
    (he : IsEmbedding (f[t; A])) (hne : ((U : Set ℝ) ∩ range (f[t; A])).Nonempty)
    (hc : IsPreconnected ((U : Set ℝ) ∩ range (f[t; A]))) : IsIso (pieceUnit k t A U) := by
  apply isIso_pieceUnit k t A U
    (Set.image_nonempty.mp (image_inverseWindow t A U ▸ hne))
    (preconnected_inverseWindow t A U he hc)

private abbrev arcDiagram (t : ℝ) (A : Set X) := (sections k (height t)).obj G[t; A]

set_option backward.isDefEq.respectTransparency false in
private def arcDiagramIso (t : ℝ) (A : Set X) (he : IsEmbedding (f[t; A]))
    (hr : range (f[t; A]) = Icc t (t + 2)) :
    interval (k := k) (orient 3) closedBar ≅ arcDiagram k t A := by
  let u (j : Fin 7) := pieceUnit k t A (star (height t) j)
  have himp (j : Fin 7) (hj : closedBar.alive j) : IsIso (u j) := by
    apply isIso_pieceUnit_of_range k t A _ he
    · rw [hr]; exact (meets_arc t j).mpr hj
    · rw [hr]
      exact ((isBasicOpen_star (height_strictMono t) j).2.1.inter ordConnected_Icc).isPreconnected
  have hz (j : Fin 7) (hj : ¬ closedBar.alive j) :
      IsZero (pieceSections k t A (star (height t) j)) :=
    isZero_pieceSections k t A _ (hr.symm ▸ mt (meets_arc t j).mp hj)
  refine intervalIso (arcDiagram k t A) closedBar (fun j => u j 1) ?_ ?_ ?_ ?_
  · intro j x
    by_cases hj : closedBar.alive j
    · have := himp j hj
      obtain ⟨c, rfl⟩ := ((ConcreteCategory.isIso_iff_bijective (u j)).mp inferInstance).2 x
      refine ⟨c, ?_⟩
      change (u j).hom c = c • (u j).hom (1 : k)
      rw [← map_smul, smul_eq_mul, mul_one]
    · exact ⟨0, (ModuleCat.subsingleton_of_isZero (hz j hj)).elim _ _⟩
  · intro j hj e
    have := himp j hj
    exact one_ne_zero (((ConcreteCategory.isIso_iff_bijective (u j)).mp inferInstance).1
      (e.trans (map_zero (u j).hom).symm))
  · intro j hj
    exact (ModuleCat.subsingleton_of_isZero (hz j hj)).elim _ _
  · intro i j h _ _
    rw [sections_map_gen]
    exact congrArg (fun m : ModuleCat.of k k ⟶ pieceSections k t A (star (height t) j) => m 1)
      (pieceUnit_comp_res k t A (star_le_star_of_arrow _ h))

private abbrev arcRestriction (t : ℝ) {A B : Set X} (h : B ⊆ A) :
    arcDiagram k t A ⟶ arcDiagram k t B :=
  (sections k (height t)).map ((push[t]).map ((subspaceRestrictionMap k h).app F))

private lemma endUnit_iso (t : ℝ) {j : Fin 7} (hj : j = 1 ∨ j = 5) :
    IsIso (pieceUnit k t (longArc ∩ shortArc) (star (height t) j)) := by
  apply isIso_pieceUnit_of_range k _ _ _ (isClosedEmbedding_ends t).isEmbedding
  · rw [arcEnds_range, meets_ends]
    exact hj
  · rw [arcEnds_range]
    apply Set.Subsingleton.isPreconnected
    have hs : ((star (height t) j : Set ℝ) ∩ ↑(breakpoints (height t))).Subsingleton :=
      (isBasicOpen_star (height_strictMono t) j).2.2
    refine hs.anti (inter_subset_inter_right _ ?_)
    intro x hx
    rcases mem_insert_iff.mp hx with hx | hx
    · rw [hx]
      simpa [height] using apply_mem_breakpoints (height t) 0
    · rw [mem_singleton_iff.mp hx]
      simpa [height, add_comm] using apply_mem_breakpoints (height t) 2

private lemma isZero_ends (t : ℝ) {j : Fin 7} (hl : j ≠ 1) (hr : j ≠ 5) :
    IsZero (pieceSections k t (longArc ∩ shortArc) (star (height t) j)) := by
  apply isZero_pieceSections
  rw [arcEnds_range, meets_ends]
  exact not_or.mpr ⟨hl, hr⟩

private abbrev closedDiagram := interval (k := k) (orient 3) closedBar
private abbrev openDiagram := interval (k := k) (orient 3) openBar

private lemma open_alive_imp_closed {j : Fin 7} (h : openBar.alive j) : closedBar.alive j := by
  simp only [closedBar, openBar, FiniteInterval.alive] at h ⊢
  omega

private lemma fiber_subset (j : Fin 7) : openBar.fiber (k := k) j ≤ closedBar.fiber j := by
  by_cases h : openBar.alive j
  · rw [FiniteInterval.fiber, FiniteInterval.fiber, ite_eq_left h,
      ite_eq_left (open_alive_imp_closed h)]
  · rw [FiniteInterval.fiber, ite_eq_right h]
    exact bot_le

private def openInclusion : openDiagram k ⟶ closedDiagram k :=
  homMk (fun j => ModuleCat.ofHom (Submodule.inclusion (fiber_subset k j))) (by
    intro i j h
    have hab := arrow_orient_iff.mp h
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change openBar.fiber (k := k) i at x
    by_cases hi : openBar.alive i
    · have hj : openBar.alive j := by
        simp only [openBar, FiniteInterval.alive] at hi ⊢
        omega
      apply Subtype.ext
      change (fiberMap openBar i j x : k) =
        (fiberMap closedBar i j (⟨x.val, _⟩ : closedBar.fiber i) : k)
      rw [fiberMap_val, fiberMap_val, ite_eq_left ⟨hi, hj⟩,
        ite_eq_left ⟨open_alive_imp_closed hi, open_alive_imp_closed hj⟩]
    · have hx : x = 0 := Subtype.ext (fiber_val_eq_zero hi x)
      rw [hx]
      exact (LinearMap.map_zero _).trans (LinearMap.map_zero _).symm)

private lemma openInclusion_mono : Mono (openInclusion k) := by
  have (j : Paths (Vertex (orient 3))) : Mono ((openInclusion k).app j) :=
    (ModuleCat.mono_iff_injective _).2 (Submodule.inclusion_injective (fiber_subset k j))
  exact NatTrans.mono_of_mono_app _

private lemma openInclusion_app_isIso {j : Fin 7} (hj : openBar.alive j) :
    IsIso ((openInclusion k).app (vtx (orient 3) j)) := by
  apply (ConcreteCategory.isIso_iff_bijective _).2
  refine ⟨Submodule.inclusion_injective (fiber_subset k j), fun x => ?_⟩
  change closedBar.fiber (k := k) j at x
  refine ⟨(⟨x.val, ?_⟩ : openBar.fiber (k := k) j), Subtype.ext rfl⟩
  rw [FiniteInterval.fiber, ite_eq_left hj]
  exact Submodule.mem_top

private abbrev arcLeft (t : ℝ) :=
  arcDiagramIso k t longArc (isClosedEmbedding_arc t).1.isEmbedding (longArc_range t)
private abbrev arcRight (t : ℝ) :=
  arcDiagramIso k t shortArc (isClosedEmbedding_arc t).2.isEmbedding (shortArc_range t)
private abbrev endsLeft (t : ℝ) :=
  arcRestriction k t (A := longArc) (B := longArc ∩ shortArc) inter_subset_left
private abbrev endsRight (t : ℝ) :=
  arcRestriction k t (A := shortArc) (B := longArc ∩ shortArc) inter_subset_right

private lemma arcDiagramIso_hom_app (t : ℝ) (A : Set X) (he : IsEmbedding (f[t; A]))
    (hr : range (f[t; A]) = Icc t (t + 2)) (j : Fin 7) (x : closedBar.fiber (k := k) j) :
    (arcDiagramIso k t A he hr).hom.app (vtx (orient 3) j) x =
      pieceUnit k t A (star (height t) j) (x : k) := by
  change (x : k) • pieceUnit k t A (star (height t) j) (1 : k) = _
  rw [← map_smul]
  simp

set_option backward.isDefEq.respectTransparency false in
private lemma arc_left_right (t : ℝ) :
    (arcLeft k t).hom ≫ endsLeft k t = (arcRight k t).hom ≫ endsRight k t := by
  apply NatTrans.ext
  funext j
  apply ModuleCat.hom_ext
  ext x : 1
  let v : Fin 7 := j
  change closedBar.fiber (k := k) v at x
  change ((arcLeft k t).hom ≫ endsLeft k t).app (vtx (orient 3) v) x =
    ((arcRight k t).hom ≫ endsRight k t).app (vtx (orient 3) v) x
  rw [NatTrans.comp_app, NatTrans.comp_app, ModuleCat.comp_apply, ModuleCat.comp_apply,
    arcDiagramIso_hom_app, arcDiagramIso_hom_app]
  exact (congrArg (fun m : ModuleCat.of k k ⟶ _ => m (x : k))
    (pieceUnit_comp_piece k t (A := longArc) (B := longArc ∩ shortArc)
      inter_subset_left (star (height t) v))).trans
    (congrArg (fun m : ModuleCat.of k k ⟶ _ => m (x : k))
      (pieceUnit_comp_piece k t (A := shortArc) (B := longArc ∩ shortArc)
        inter_subset_right (star (height t) v))).symm

private lemma mono_endsRight_app (t : ℝ) {j : Fin 7} (hj : ¬ openBar.alive j) :
    Mono ((endsRight k t).app (vtx (orient 3) j)) := by
  by_cases hend : j = 1 ∨ j = 5
  · have hU := endUnit_iso k t hend
    have hu : IsIso (pieceUnit k t shortArc (star (height t) j)) := by
      apply isIso_pieceUnit_of_range k _ _ _ (isClosedEmbedding_arc t).2.isEmbedding
      · rw [shortArc_range, meets_arc]
        rcases hend with rfl | rfl <;> decide
      · rw [shortArc_range]
        exact ((isBasicOpen_star (height_strictMono t) j).2.1.inter ordConnected_Icc).isPreconnected
    have eq := pieceUnit_comp_piece k t (A := shortArc) (B := longArc ∩ shortArc)
      inter_subset_right (star (height t) j)
    have : IsIso (pieceUnit k t shortArc (star (height t) j) ≫
        (endsRight k t).app (vtx (orient 3) j)) := eq ▸ hU
    have : IsIso ((endsRight k t).app (vtx (orient 3) j)) :=
      IsIso.of_isIso_comp_left (pieceUnit k t shortArc (star (height t) j))
      ((endsRight k t).app (vtx (orient 3) j))
    infer_instance
  · have hc : ¬ closedBar.alive j := by
      simp only [openBar, closedBar, FiniteInterval.alive, not_or] at hj hend ⊢
      have ha : j.val ≠ 1 := fun e => hend.1 (Fin.ext e)
      have hb : j.val ≠ 5 := fun e => hend.2 (Fin.ext e)
      omega
    exact (isZero_pieceSections k t shortArc _
      ((shortArc_range t).symm ▸ mt (meets_arc t j).mp hc)).mono _

private def openKernelSequence (t : ℝ) : ShortComplex (Diagram k (orient 3)) :=
  .mk (openInclusion k ≫ (arcRight k t).hom) (endsRight k t) (by
    apply NatTrans.ext
    funext j
    let i : Fin 7 := j
    by_cases hj : openBar.alive i
    · have hl : i ≠ 1 := fun e => (by decide : ¬ openBar.alive 1) (e ▸ hj)
      have hr : i ≠ 5 := fun e => (by decide : ¬ openBar.alive 5) (e ▸ hj)
      exact (isZero_ends k t hl hr).eq_of_tgt _ _
    · have hz : Subsingleton (openBar.fiber (k := k) i) :=
        ⟨fun x y => Subtype.ext ((fiber_val_eq_zero hj x).trans (fiber_val_eq_zero hj y).symm)⟩
      have hzero : IsZero ((openDiagram k).obj j) :=
        @ModuleCat.isZero_of_subsingleton k _ (ModuleCat.of k (openBar.fiber i)) hz
      exact hzero.eq_of_src _ _)

private lemma openKernelSequence_exact (t : ℝ) : (openKernelSequence k t).Exact := by
  let S := openKernelSequence k t
  rw [ShortComplex.exact_iff_isZero_homology]
  refine Functor.isZero _ fun j => IsZero.of_iso ?_ (S.mapHomologyIso ((evaluation _ _).obj j)).symm
  rw [← ShortComplex.exact_iff_isZero_homology]
  let E := S.map ((evaluation _ _).obj j)
  change E.Exact
  by_cases hj : openBar.alive j
  · have : IsIso ((openInclusion k).app j) := openInclusion_app_isIso k hj
    have : IsIso E.f := by
      change IsIso ((openInclusion k).app j ≫ (arcRight k t).hom.app j)
      infer_instance
    exact (E.exact_iff_epi (by rw [← cancel_epi E.f, E.zero, comp_zero])).2 inferInstance
  · have := mono_endsRight_app k t hj
    have : Mono E.g := this
    exact (E.exact_iff_mono (by rw [← cancel_mono E.g, E.zero, zero_comp])).2 inferInstance

private abbrev coverSequence := closedCoverSequence k longArc shortArc F

private lemma coverSequence_shortExact : (coverSequence k).ShortExact :=
  closedCoverSequence_shortExact k isClosed_longArc isClosed_shortArc arcCover F

private abbrev sectionFunctor (t : ℝ) := push[t] ⋙ sections k (height t)

private instance sectionFunctor_leftExact (t : ℝ) :
    PreservesFiniteLimits (sectionFunctor k t) := by
  let G := TopCat.Sheaf.forget (ModuleCat k) realLine
  let W := (Functor.whiskeringLeft _ _ (ModuleCat k)).obj (starFunctor (height t))
  have : PreservesFiniteLimits G := inferInstance
  have : PreservesFiniteLimits W := inferInstance
  have : PreservesFiniteLimits (G ⋙ W) := comp_preservesFiniteLimits G W
  exact comp_preservesFiniteLimits push[t] (G ⋙ W)

private def diagramCover (t : ℝ) : ShortComplex (Diagram k (orient 3)) :=
  let G := sectionFunctor k t
  let a := G.map ((subspaceRestrictionUnit k longArc).app F)
  let b := G.map ((subspaceRestrictionUnit k shortArc).app F)
  .mk (biprod.lift a b) (biprod.desc (endsLeft k t) (-endsRight k t)) (by
    rw [biprod.lift_desc, Preadditive.comp_neg, ← sub_eq_add_neg]
    apply sub_eq_zero.mpr
    change G.map _ ≫ G.map _ = G.map _ ≫ G.map _
    rw [← G.map_comp, ← G.map_comp]
    simp only [subspaceRestrictionUnit_comp_map])

set_option backward.isDefEq.respectTransparency false in
private def diagramCoverIso (t : ℝ) :
    (coverSequence k).map (sectionFunctor k t) ≅ diagramCover k t := by
  let G := sectionFunctor k t
  have : PreservesFiniteProducts G := Functor.preservesFiniteProductsOfAdditive G
  have : PreservesBinaryBiproducts G := preservesBinaryBiproducts_of_preservesBinaryProducts G
  let B := G.mapBiprod ((subspaceRestriction k longArc).obj F)
    ((subspaceRestriction k shortArc).obj F)
  refine ShortComplex.isoMk (Iso.refl _) B (Iso.refl _) ?_ ?_
  · rw [Iso.refl_hom, Category.id_comp]
    exact (biprod.map_lift_mapBiprod G _ _ _ _).symm
  · rw [Iso.refl_hom, Category.comp_id]
    change B.hom ≫ biprod.desc (G.map _) (-G.map _) = G.map (biprod.desc _ _)
    rw [← G.map_neg]
    exact biprod.mapBiprod_hom_desc G _ _ _ _

private lemma diagramCover_leftExact (t : ℝ) :
    (diagramCover k t).Exact ∧ Mono (diagramCover k t).f := by
  let S := coverSequence k
  let G := sectionFunctor k t
  have h := coverSequence_shortExact k
  have : Mono S.f := h.mono_f
  apply (ShortComplex.exact_and_mono_f_iff_of_iso (diagramCoverIso k t)).mp
  exact ⟨h.exact.map_of_mono_of_preservesKernel G inferInstance inferInstance, G.map_mono S.f⟩

set_option backward.isDefEq.respectTransparency false in
private def diagramSplit (t : ℝ) :
    arcDiagram k t longArc ⊞ openDiagram k ≅ (diagramCover k t).X₁ := by
  let S := diagramCover k t
  let T := openKernelSequence k t
  let a := S.f ≫ (biprod.fst : arcDiagram k t longArc ⊞ arcDiagram k t shortArc ⟶ _)
  let b := S.f ≫ (biprod.snd : arcDiagram k t longArc ⊞ arcDiagram k t shortArc ⟶ _)
  let d := (arcLeft k t).inv ≫ (arcRight k t).hom
  have hd : d ≫ T.g = endsLeft k t := by
    change ((arcLeft k t).inv ≫ (arcRight k t).hom) ≫ endsRight k t = _
    rw [Category.assoc, ← arc_left_right]
    simp
  have hab : a ≫ endsLeft k t = b ≫ T.g := by
    apply sub_eq_zero.mp
    have h := S.zero
    change S.f ≫ biprod.desc (endsLeft k t) (-T.g) = 0 at h
    have e : biprod.lift a b = S.f := by apply biprod.hom_ext <;> simp [a, b]
    rw [← e, biprod.lift_desc, Preadditive.comp_neg, ← sub_eq_add_neg] at h
    exact h
  let W := arcDiagram k t longArc ⊞ openDiagram k
  let fstW : W ⟶ arcDiagram k t longArc := biprod.fst
  let sndW : W ⟶ openDiagram k := biprod.snd
  let i : openDiagram k ⟶ arcDiagram k t shortArc := T.f
  let l : W ⟶ S.X₂ := biprod.lift fstW (fstW ≫ d + sndW ≫ i)
  have hl : l ≫ S.g = 0 := by
    change _ ≫ biprod.desc (endsLeft k t) (-T.g) = _
    simp only [l, biprod.lift_desc, Preadditive.comp_neg, Preadditive.add_comp,
      Category.assoc, hd, show i ≫ T.g = 0 from T.zero, comp_zero, add_zero]
    exact add_neg_cancel _
  have hq : (b - a ≫ d) ≫ T.g = 0 := by
    rw [Preadditive.sub_comp, Category.assoc a, hd, hab, sub_self]
  have : Mono S.f := (diagramCover_leftExact k t).2
  have : Mono T.f := by
    have := openInclusion_mono k
    change Mono (openInclusion k ≫ (arcRight k t).hom)
    infer_instance
  let e : S.Exact := (diagramCover_leftExact k t).1
  let g : T.Exact := openKernelSequence_exact k t
  let j := e.lift l hl
  let q : S.X₁ ⟶ openDiagram k := g.lift (b - a ≫ d) hq
  have hj₁ : j ≫ a = biprod.fst :=
    (e.lift_f_assoc l hl _).trans (biprod.lift_fst _ _)
  have hj₂ : j ≫ b = fstW ≫ d + sndW ≫ i :=
    (e.lift_f_assoc l hl _).trans (biprod.lift_snd _ _)
  have hq' : q ≫ T.f = b - a ≫ d := g.lift_f _ _
  refine ⟨j, biprod.lift a q, ?_, ?_⟩
  · apply biprod.hom_ext
    · simpa using hj₁
    · rw [Category.assoc, biprod.lift_snd, Category.id_comp, ← cancel_mono T.f,
        Category.assoc, hq', Preadditive.comp_sub, ← Category.assoc j a, hj₁, hj₂]
      exact add_sub_cancel_left _ _
  · have hj : j ≫ S.f = l := e.lift_f _ _
    rw [← cancel_mono S.f, Category.assoc, hj, Category.id_comp]
    apply biprod.hom_ext
    · change (biprod.lift a q ≫ l) ≫ biprod.fst = a
      rw [Category.assoc, show l ≫ biprod.fst = fstW from biprod.lift_fst _ _]
      exact biprod.lift_fst a q
    · change (biprod.lift a q ≫ l) ≫ biprod.snd = b
      have hls : l ≫ biprod.snd = fstW ≫ d + sndW ≫ i := biprod.lift_snd _ _
      rw [Category.assoc, hls, Preadditive.comp_add]
      erw [biprod.lift_fst_assoc a q d, biprod.lift_snd_assoc a q i, hq']
      exact add_sub_cancel _ _

private def ordinaryDiagramIso (t : ℝ) :
    barcodeDiagram (k := k) (orient 3) {closedBar, openBar} ≅
      (sections k (height t)).obj ((push[t]).obj F) :=
  (intervalSumIsoBarcodeDiagram (k := k) (o := orient 3) [closedBar, openBar]).symm ≪≫
    biprod.mapIso (arcLeft k t) ((biprod.isoProd _ _) ≪≫
      prod.mapIso (Iso.refl _) ((isZero_zero _).isTerminal.uniqueUpToIso terminalIsTerminal) ≪≫
      prod.rightUnitor _) ≪≫ diagramSplit k t

/-- The bounded direct image of the constant sheaf on the triangle boundary. -/
abbrev directImage (t : ℝ) := boundedDirectImageRealizationHeight k K (height t)

/-- The cohomology sheaves of the triangle direct image are constructible at the vertex heights. -/
theorem constructible (t : ℝ) :
    HasConstructibleCohomology k (height t) (directImage k t).obj :=
  hasConstructibleCohomology_realizationHeight k K _ _ (apply_mem_breakpoints _)

private def homologyZeroIso (t : ℝ) :
    (DerivedCategory.homologyFunctor _ 0).obj (directImage k t).obj ≅ (push[t]).obj F :=
  (Plus.homologyFunctor _ 0).mapIso (boundedDirectImageRealizationHeightIso k K (height t)) ≪≫
    (homologyZeroRightDerivedSingleIso (push[t])).app F

/-- The degree-zero cohomology of the triangle direct image has a closed and an open bar. -/
theorem gradedBarcode_zero (t : ℝ) :
    gradedBarcode k (height_strictMono t) (directImage k t).obj (constructible k t) 0 =
      {closedBar, openBar} :=
  gradedBarcode_eq_of_iso_barcodeDiagram k (height_strictMono t) (constructible k t)
    ((sections k (height t)).mapIso (homologyZeroIso k t) ≪≫ (ordinaryDiagramIso k t).symm)

private lemma epi_cover_difference (t : ℝ) : Epi ((push[t]).map (coverSequence k).g) := by
  let c := (subspaceRestrictionMap k (A := longArc) (B := longArc ∩ shortArc)
    inter_subset_left).app F
  let γ := (push[t]).map c
  have hγ : Epi γ := by
    apply (TopCat.Sheaf.isLocallySurjective_iff_epi γ).mp
    rw [TopCat.Presheaf.isLocallySurjective_iff]
    intro U s x hx
    let S : Finset ℝ := {t, t + 2}
    obtain ⟨W, hW, hxW, hWU⟩ := Opens.isBasis_iff_nbhd.1 (isBasis_basicOpen S) hx
    refine ⟨W, hWU, ?_, hxW⟩
    by_cases h : ((W : Set ℝ) ∩ range (f[t; longArc ∩ shortArc])).Nonempty
    · have hEnds : IsIso (pieceUnit k t (longArc ∩ shortArc) W) := by
        apply isIso_pieceUnit_of_range k _ _ _ (isClosedEmbedding_ends t).isEmbedding h
        rw [arcEnds_range]
        simpa only [S, Finset.coe_insert, Finset.coe_singleton] using hW.2.2.isPreconnected
      obtain ⟨a, ha⟩ := ((ConcreteCategory.isIso_iff_bijective _).mp hEnds).2
        ((G[t; longArc ∩ shortArc]).presheaf.map (homOfLE hWU).op s)
      refine ⟨pieceUnit k t longArc W a, ?_⟩
      exact (congrArg (fun m : ModuleCat.of k k ⟶ _ => m a)
        (pieceUnit_comp_piece k t (A := longArc) (B := longArc ∩ shortArc)
          inter_subset_left W)).trans ha
    · have hz := isZero_pieceSections k t (longArc ∩ shortArc) W h
      exact ⟨0, (ModuleCat.subsingleton_of_isZero hz).elim _ _⟩
  have he : (push[t]).map (biprod.inl : (subspaceRestriction k longArc).obj F ⟶ _) ≫
      (push[t]).map (coverSequence k).g = γ := by
    exact ((push[t]).map_comp _ _).symm.trans (congrArg (push[t]).map (biprod.inl_desc _ _))
  exact @epi_of_epi_fac _ _ _ _ _ _ _ γ hγ he

private lemma isLE_push_piece (t : ℝ) (A : Set X) (hA : IsClosed A)
    (hf : IsClosedEmbedding (f[t; A])) :
    ((pushforwardPlus k (f[t])).obj ((Plus.singleFunctor _ 0).obj
      ((subspaceRestriction k A).obj F))).IsLE 0 := by
  let i := subspaceInclusion A
  let Gi := TopCat.Sheaf.pushforward (ModuleCat k) i
  let Gf := TopCat.Sheaf.pushforward (ModuleCat k) (i ≫ f[t])
  let C := (TopCat.Sheaf.pullback (ModuleCat k) i).obj F
  have : PreservesFiniteColimits Gi :=
    preservesFiniteColimits_pushforward_of_isClosedEmbedding k hA.isClosedEmbedding_subtypeVal
  have : PreservesFiniteColimits Gf := preservesFiniteColimits_pushforward_of_isClosedEmbedding k hf
  let e := (pushforwardPlus k (f[t])).mapIso (rightDerivedFunctorPlusSingleIso Gi 0 C).symm ≪≫
    ((pushforwardPlusCompIso k i (f[t])).app ((Plus.singleFunctor _ 0).obj C)).symm ≪≫
    rightDerivedFunctorPlusSingleIso Gf 0 C
  exact Plus.TStructure.t.isLE_of_iso e.symm 0

private lemma isLE_directImage (t : ℝ) : (directImage k t).obj.IsLE 0 := by
  let S := coverSequence k
  let R := pushforwardPlus k (f[t])
  let T := R.mapTriangle.obj (singleTrianglePlus (coverSequence_shortExact k))
  have hT := R.map_distinguished _ (singleTrianglePlus_distinguished (coverSequence_shortExact k))
  let H (n : ℤ) := Plus.homologyFunctor (realLine.Sheaf (ModuleCat k)) n
  have ha := isLE_push_piece k t longArc isClosed_longArc (isClosedEmbedding_arc t).1
  have hb := isLE_push_piece k t shortArc isClosed_shortArc (isClosedEmbedding_arc t).2
  have hc := isLE_push_piece k t (longArc ∩ shortArc) (isClosed_longArc.inter isClosed_shortArc)
    (isClosedEmbedding_ends t)
  have : T.obj₃.IsLE 0 := hc
  have hz₂ (n : ℤ) (hn : 0 < n) : IsZero ((H n).obj T.obj₂) := by
    let J := Plus.singleFunctor (TopCat.Sheaf (ModuleCat k) X) 0 ⋙ R ⋙ H n
    have : PreservesFiniteProducts J := Functor.preservesFiniteProductsOfAdditive J
    have : PreservesBinaryBiproducts J := preservesBinaryBiproducts_of_preservesBinaryProducts J
    have h₁ : IsZero (J.obj ((subspaceRestriction k longArc).obj F)) :=
      Plus.isZero_homology_of_isLE _ 0 n hn
    have h₂ : IsZero (J.obj ((subspaceRestriction k shortArc).obj F)) :=
      Plus.isZero_homology_of_isLE _ 0 n hn
    exact ((biprod_isZero_iff _ _).2 ⟨h₁, h₂⟩).of_iso
      (J.mapBiprod ((subspaceRestriction k longArc).obj F) ((subspaceRestriction k shortArc).obj F))
  have hp (n : ℤ) (hn : 0 < n) : IsZero ((H n).obj T.obj₁) := by
    by_cases h : n = 1
    · subst n
      have : Epi ((H 0).map T.mor₂) := by
        let e := homologyZeroRightDerivedSingleIso (push[t])
        let u := (e.app S.X₃).inv
        have hu : Epi u := inferInstance
        have he := epi_comp' (epi_cover_difference k t) hu
        exact @epi_of_epi_fac _ _ _ _ _ _ _ _ he (e.inv.naturality S.g).symm
      have he := (H 0).homologySequence_exact₃ T hT 0 1 (by decide)
      have hδ := he.epi_f_iff.mp (show Epi ((H 0).map T.mor₂) from inferInstance)
      have he' := (H 0).homologySequence_exact₁ T hT 0 1 (by decide)
      exact he'.isZero_X₂ hδ ((hz₂ 1 one_pos).eq_of_tgt _ _)
    · have he := (H 0).homologySequence_exact₁ T hT (n - 1) n (by omega)
      exact he.isZero_of_both_isZero (Plus.isZero_homology_of_isLE _ 0 _ (by omega)) (hz₂ n hn)
  have ht : T.obj₁.IsLE 0 := by
    rw [← Plus.isLE_ι_obj_iff, DerivedCategory.isLE_iff]
    exact hp
  have : ((pushforwardPlus k (f[t])).obj (constantCoefficients k X)).IsLE 0 := ht
  exact (Plus.isLE_ι_obj_iff _ _).2 (Plus.TStructure.t.isLE_of_iso
    (boundedDirectImageRealizationHeightIso k K (height t)).symm 0)

private lemma isGE_directImage (t : ℝ) : (directImage k t).obj.IsGE 0 := by
  let e := boundedDirectImageRealizationHeightIso k K (height t)
  have := isGE_rightDerivedFunctorPlus_obj (push[t]) (constantCoefficients k X) 0
  exact (Plus.isGE_ι_obj_iff _ 0).2 (Plus.TStructure.t.isGE_of_iso e.symm 0)

/-- The translated triangle direct image has both interval summands in degree zero. -/
theorem gradedBarcode_eq (t : ℝ) (n : ℤ) :
    gradedBarcode k (height_strictMono t) (directImage k t).obj (constructible k t) n =
      if n = 0 then {closedBar, openBar} else 0 := by
  rcases lt_trichotomy n 0 with hn | rfl | hn
  · have := isGE_directImage k t
    rw [ite_eq_right hn.ne]
    exact gradedBarcode_eq_zero_of_lt k (height_strictMono t) (constructible k t) hn
  · exact (gradedBarcode_zero k t).trans (ite_eq_left rfl).symm
  · have := isLE_directImage k t
    rw [ite_eq_right hn.ne']
    exact gradedBarcode_eq_zero_of_gt k (height_strictMono t) (constructible k t) hn

end Coefficients

open scoped ENNReal

/-- Translating the triangle height by `t` gives band distance `|t|` on direct images. -/
theorem distanceB_translate (k : Type) [Field k] (t : ℝ) :
    distanceB (directImage k 0) (directImage k t) = ENNReal.ofReal |t| := by
  have hle : distanceB (directImage k 0) (directImage k t) ≤ ENNReal.ofReal |t| := by
    apply (distanceB_boundedDirectImageRealizationHeight_le k K (height 0) (height t)).trans
    apply iSup_le
    intro x
    rw [edist_dist, Real.dist_eq, height_apply, height_apply,
      show w x.val 1 + 2 * w x.val 2 + 0 - (w x.val 1 + 2 * w x.val 2 + t) = -t by ring,
      abs_neg]
  refine le_antisymm hle ?_
  have (s : ℝ) : (directImage k s).obj.IsLE 0 := isLE_directImage k s
  have (s : ℝ) : (directImage k s).obj.IsGE 0 := isGE_directImage k s
  rw [distanceB_eq_gradedBarcodeMatchingDistance (height_strictMono 0) (height_strictMono t)
    (directImage k 0) (directImage k t) 0 0 0 0 (constructible k 0) (constructible k t)] at hle ⊢
  let S := Finset.Icc (0 : ℤ) 0
  let B (s : ℝ) := gradedBarcode k (height_strictMono s) (directImage k s).obj (constructible k s)
  let J (s : ℝ) := gradedBarcodeOccurrence S (B s)
  let A (s : ℝ) := fun i => (J s i).obj k (height_strictMono s)
  change matchingDistance (A 0) (A t) ≤ _ at hle
  change _ ≤ matchingDistance (A 0) (A t)
  obtain ⟨M, hm⟩ := exists_matching_cost_eq (A 0) (A t)
  have hfinite := (hm.trans_le hle).trans_lt (ENNReal.ofReal_lt_top (r := |t|))
  let E (s : ℝ) := IntervalEndpoints.icc s (s + 2) (by linarith)
  let O (s : ℝ) := IntervalEndpoints.ioo s (s + 2) (by linarith)
  let z : S := ⟨0, by simp [S]⟩
  have mem : closedBar ∈ (B 0 z).toList := by
    apply Multiset.mem_toList.mpr
    change closedBar ∈ B 0 0
    rw [show B 0 0 = _ from gradedBarcode_zero k 0]
    simp
  obtain ⟨u, hu⟩ := List.mem_iff_get.mp mem
  let i : Σ d : S, Fin (B 0 d).toList.length := ⟨z, u⟩
  have hi : J 0 i = ⟨closedBar, 0⟩ := congrArg (fun L => GradedInterval.mk L 0) hu
  have hdel : distance (A 0 i) 0 = ⊤ := by
    change distance ((J 0 i).obj k (height_strictMono 0)) 0 = _
    rw [hi]
    exact IntervalEndpoints.distance_zero_eq k (height_strictMono 0) ⟨closedBar, 0⟩ (E 0)
      (intervalSet_closedBar 0)
  obtain ⟨j, hj⟩ := M.exists_partner_of_cost_lt_top i hdel hfinite
  have hjdeg : (j.1 : ℤ) = 0 := by simpa [S] using j.1.property
  have hjmem : (J t j).interval ∈ B t (j.1 : ℤ) :=
    Multiset.mem_toList.mp (List.get_mem _ j.2)
  rw [hjdeg, show B t 0 = _ from gradedBarcode_zero k t] at hjmem
  have hcost : M.cost (A 0) (A t) ≤ M.cost (A 0) (A t) := le_rfl
  have hpair := (M.cost_le_iff.mp hcost).1 i j hj
  change distance ((J 0 i).obj k (height_strictMono 0))
    ((J t j).obj k (height_strictMono t)) ≤ _ at hpair
  rw [hi] at hpair
  have hJ (L : FiniteInterval 7) (hL : (J t j).interval = L) : J t j = ⟨L, 0⟩ :=
    congrArg₂ GradedInterval.mk hL hjdeg
  rcases (by simpa using hjmem : (J t j).interval = closedBar ∨ (J t j).interval = openBar)
    with hb | hb
  · rw [hJ closedBar hb] at hpair
    rw [distance_interval_Icc_Icc k _ _ _ _ 0
      (intervalSet_closedBar 0) (intervalSet_closedBar t),
      show (0 : ℝ) - t = -t by ring, show (0 : ℝ) + 2 - (t + 2) = -t by ring,
      abs_neg, max_self, hm] at hpair
    exact hpair
  · rw [hJ openBar hb,
      distance_interval_of_different_endpoint_types k _ _ _ _ 0 (E 0) (O t)
        (intervalSet_closedBar 0) (intervalSet_openBar t) rfl] at hpair
    exact (hfinite.not_ge (by simpa [E, IntervalEndpoints.deletionCost] using hpair)).elim


open TDA.Reeb.Examples.IntervalMayerVietorisDistance in
/-- The Mayer–Vietoris, band, and graded barcode matching distances for a translation of
the triangle boundary height all equal the absolute translation.
The point and circle at constant height are compared by `intervalMVDistance_point_circle_const`
in `TDA.Reeb.IntervalMayerVietorisDistanceExamples`.
-/
theorem intervalMVDistance_translate (k : Type) [Field k] (t : ℝ) :
    let B (s : ℝ) := gradedBarcode k (height_strictMono s) (directImage k s).obj (constructible k s)
    let A (s : ℝ) := fun i =>
      (gradedBarcodeOccurrence (Finset.Icc (0 : ℤ) 0) (B s) i).obj k (height_strictMono s)
    TDA.Reeb.intervalMVDistance k f[0].hom f[t].hom =
        distanceB (directImage k 0) (directImage k t) ∧
      distanceB (directImage k 0) (directImage k t) = matchingDistance (A 0) (A t) ∧
      matchingDistance (A 0) (A t) = ENNReal.ofReal |t| := by
  let : Nonempty (Realization K) := by
    have h : (0 : ℝ) ∈ range (f[0; longArc]) := by rw [longArc_range]; norm_num
    obtain ⟨x, _⟩ := h
    exact ⟨x.val⟩
  have shift : f[t].hom = f[0].hom + ContinuousMap.const (Realization K) t := by
    ext x
    change f[t] x = f[0] x + t
    rw [height_apply, height_apply, add_zero]
  have hMV : TDA.Reeb.intervalMVDistance k f[0].hom f[t].hom = ENNReal.ofReal |t| := by
    rw [shift, intervalMVDistance_add_const]
  have (s : ℝ) : (directImage k s).obj.IsLE 0 := isLE_directImage k s
  have (s : ℝ) : (directImage k s).obj.IsGE 0 := isGE_directImage k s
  have hM := distanceB_eq_gradedBarcodeMatchingDistance (height_strictMono 0) (height_strictMono t)
    (directImage k 0) (directImage k t) 0 0 0 0 (constructible k 0) (constructible k t)
  have hb := intervalMVDistance_le_distanceB_realizationHeight k K K (height 0) (height t)
  exact ⟨le_antisymm hb (hMV.trans (distanceB_translate k t).symm).ge,
    hM, hM.symm.trans (distanceB_translate k t)⟩

/-- The rational triangle and its translate by `1/8` have graded matching distance
`1/8` when all faces are used. -/
example :
    let P (t : ℝ) := boundedDirectImageRealizationHeight ℚ K (height t)
    let hp (t : ℝ) := strictMono_sortedBreakpoints (vertexHeights (height t))
    let B (t : ℝ) := gradedBarcode ℚ (hp t) (P t).obj
      (hasConstructibleCohomology_boundedDirectImageRealizationHeight ℚ K (height t))
    let degrees := Finset.Icc (0 : ℤ) (((K).faces.toFinite.toFinset.card : ℤ) - 1)
    matchingDistance
      (fun i => (gradedBarcodeOccurrence degrees (B 0) i).obj ℚ (hp 0))
      (fun i => (gradedBarcodeOccurrence degrees (B (1 / 8)) i).obj ℚ (hp (1 / 8))) =
        ENNReal.ofReal (1 / 8) := by
  dsimp only
  rw [← distanceB_realizationHeight_eq_matchingDistance_allFaces ℚ K
    (height 0) (height (1 / 8))]
  simpa only [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 8)] using
    distanceB_translate ℚ (1 / 8)

section SignedBoundary

open TDA.Reeb TDA.Sheaf.SingularCochains
open scoped NNReal

private abbrev f := f[0]
private abbrev g := f[1 / 8]
private abbrev H (n : ℕ) := intervalSingularHomology ℚ n f.hom

private def inner : IntervalMVSquare :=
  .ofEndpoints (- (1 / 2)) (3 / 2) 1 3 (by norm_num) (by norm_num) (by norm_num)

private def outer : IntervalMVSquare :=
  .ofEndpoints (- (1 / 4)) (7 / 4) 1 3 (by norm_num) (by norm_num) (by norm_num)

private theorem inclusion : inner.Hom outer :=
  IntervalMVSquare.hom_ofEndpoints _ _ _ _ _ _ (by norm_num) (by norm_num) (by rfl) (by rfl)

private def middleVertex : Realization K :=
  SubdivisionRealization.vertexPoint K 1 ((mem_nerve_singleton_iff _ _).2
    ⟨1, by simp [NerveExamples.pairwiseFamily]⟩)

private def midpoint : Realization K :=
  (Realization.faceBarycenter NerveExamples.pairwiseFamily_has_all_edges.2.1).val

private theorem midpoint_mem_longArc : midpoint ∈ longArc := by
  change (Realization.faceBarycenter
    NerveExamples.pairwiseFamily_has_all_edges.2.1).val.val.weights.support ⊆ {0, 2}
  rw [Realization.faceBarycenter_support]

private theorem mid_weight (i : Fin 3) :
    midpoint.val.weights i = if i ∈ ({0, 2} : Finset (Fin 3)) then 1 / 2 else 0 := by
  classical
  by_cases hi : i ∈ ({0, 2} : Finset (Fin 3))
  · rw [ite_eq_left hi]
    exact (Realization.faceBarycenter_weights_of_mem
      NerveExamples.pairwiseFamily_has_all_edges.2.1 hi).trans (by norm_num)
  · rw [ite_eq_right hi]
    apply Finsupp.notMem_support_iff.mp
    change i ∉ (Realization.faceBarycenter
      NerveExamples.pairwiseFamily_has_all_edges.2.1).val.val.weights.support
    rwa [Realization.faceBarycenter_support]

private theorem midpoint_height : f midpoint = 1 := by
  rw [height_apply]
  change midpoint.val.weights 1 + 2 * midpoint.val.weights 2 + 0 = 1
  rw [mid_weight, mid_weight]
  norm_num

private abbrev preimage (I : OpenInterval) := (intervalPreimageTopCat f.hom).obj I

private def pointOnVertex (I : OpenInterval) (h : (1 : ℝ) ∈ I) : preimage I :=
  ⟨middleVertex, by
    have hv : f middleVertex = height 0 1 :=
      SubdivisionRealization.realize_vertexPoint K (height 0) 0 (1 : Fin 3) _
    change f middleVertex ∈ I
    rw [hv]
    simpa [height] using h⟩

private def pointOnEdge (I : OpenInterval) (h : (1 : ℝ) ∈ I) : preimage I :=
  ⟨midpoint, by change f midpoint ∈ I; rwa [midpoint_height]⟩

private theorem leftOverlap : (1 : ℝ) ∈ inner.sw := by
  change (1 : ℝ) ∈ (inner.sw : Set ℝ)
  norm_num [inner, IntervalMVSquare.ofEndpoints, coe_intervalAB]

private theorem outerOverlap : (1 : ℝ) ∈ outer.sw := by
  change (1 : ℝ) ∈ (outer.sw : Set ℝ)
  norm_num [outer, IntervalMVSquare.ofEndpoints, coe_intervalAB]

private theorem joinedOnArc (A : Set X) (he : IsEmbedding (f[0; A]))
    (hr : range (f[0; A]) = Icc 0 2) {a b : ℝ} (x y : A)
    (hx : f x.val ∈ Ioo a b) (hy : f y.val ∈ Ioo a b) :
    JoinedIn (f ⁻¹' Ioo a b) x.val y.val := by
  let U : Opens realLine := ⟨Ioo a b, isOpen_Ioo⟩
  have hc : IsPathConnected ((f[0; A]) ⁻¹' (U : Set ℝ)) := by
    apply he.isInducing.isPathConnected_iff.mpr
    rw [image_inverseWindow, hr]
    exact ((convex_Ioo a b).inter (convex_Icc 0 2)).isPathConnected
      ⟨f x.val, hx, hr ▸ mem_range_self x⟩
  exact ((hc.joinedIn x hx y hy).map continuous_subtype_val.continuousOn).mono
    (by rintro _ ⟨z, hz, rfl⟩; exact hz)

private theorem joinedThroughEndpoint {a b t : ℝ} (h : t ∈ Ioo a b)
    (ht : t ∈ ({0, 2} : Set ℝ)) (h₁ : (1 : ℝ) ∈ Ioo a b) :
    JoinedIn (f ⁻¹' Ioo a b) middleVertex midpoint := by
  have hr : t ∈ range (f[0; longArc ∩ shortArc]) := by
    rw [arcEnds_range]
    simpa using ht
  obtain ⟨z, hz⟩ := hr
  have hzI : f z.val ∈ Ioo a b := hz.symm ▸ h
  have hx : middleVertex ∈ shortArc := (shortArc_iff _).2 (Or.inl (by
    simp [middleVertex, SubdivisionRealization.vertexPoint, StdSimplex.weights_single]))
  have hmid : f middleVertex ∈ Ioo a b := (pointOnVertex (OpenInterval.ioo a b) h₁).property
  have left := joinedOnArc shortArc (isClosedEmbedding_arc 0).2.isEmbedding
    (by simpa using shortArc_range 0) ⟨middleVertex, hx⟩ ⟨z.val, z.property.2⟩ hmid hzI
  exact left.trans (joinedOnArc longArc (isClosedEmbedding_arc 0).1.isEmbedding
      (by simpa using longArc_range 0) ⟨z.val, z.property.1⟩ ⟨midpoint, midpoint_mem_longArc⟩
      hzI (midpoint_height.symm ▸ h₁))

private theorem leftPath :
    Joined ((intervalPreimageTopCat f.hom).map (homOfLE inner.sw_le_left)
        (pointOnVertex inner.sw leftOverlap))
      ((intervalPreimageTopCat f.hom).map (homOfLE inner.sw_le_left)
        (pointOnEdge inner.sw leftOverlap)) :=
  (joinedThroughEndpoint (a := -1) (b := 3 / 2) (t := 0)
    (by norm_num) (by simp) (by norm_num)).joined_subtype

private theorem rightPath :
    Joined ((intervalPreimageTopCat f.hom).map (homOfLE inner.sw_le_right)
        (pointOnVertex inner.sw leftOverlap))
      ((intervalPreimageTopCat f.hom).map (homOfLE inner.sw_le_right)
        (pointOnEdge inner.sw leftOverlap)) :=
  (joinedThroughEndpoint (a := -(-(1 / 2))) (b := 3) (t := 2)
    (by norm_num) (by simp) (by norm_num)).joined_subtype

private abbrev R := ModuleCat.of ℚ ℚ

private def overlapDifference : R ⟶ (H 0).obj inner.sw :=
  intervalClass ℚ f.hom inner.sw (pointOnVertex inner.sw leftOverlap) -
    intervalClass ℚ f.hom inner.sw (pointOnEdge inner.sw leftOverlap)

private theorem overlapDifference_map {I : OpenInterval} (h : inner.sw ≤ I)
    (path : Joined
      ((intervalPreimageTopCat f.hom).map (homOfLE h) (pointOnVertex inner.sw leftOverlap))
      ((intervalPreimageTopCat f.hom).map (homOfLE h) (pointOnEdge inner.sw leftOverlap))) :
    overlapDifference ≫ (H 0).map (homOfLE h) = 0 := by
  rw [overlapDifference, Preadditive.sub_comp, intervalClass_comp_map, intervalClass_comp_map]
  exact sub_eq_zero.mpr (singularHomology₀Class_eq_of_path _ R path.somePath)

private theorem liftDifference :
    ∃ z : (H 1).obj inner.ne, intervalMVδ f.hom inner ℚ 0 z = overlapDifference 1 := by
  apply (ShortComplex.moduleCat_exact_iff _).mp (intervalMV_exact_inter f.hom inner ℚ 0)
  have killed : overlapDifference ≫ intervalMVInterMap f.hom inner ℚ 0 = 0 := by
    let l := (H 0).map (homOfLE inner.sw_le_left)
    let r := (H 0).map (homOfLE inner.sw_le_right)
    change overlapDifference ≫ biprod.lift l (-r) = 0
    apply biprod.hom_ext
    · rw [Category.assoc, biprod.lift_fst, zero_comp]
      exact overlapDifference_map inner.sw_le_left leftPath
    · rw [Category.assoc, biprod.lift_snd, zero_comp, Preadditive.comp_neg]
      rw [show overlapDifference ≫ r = 0 from overlapDifference_map inner.sw_le_right rightPath,
        neg_zero]
  exact ConcreteCategory.congr_hom killed 1

private def edgeCoordinate (p : preimage outer.sw) : ℝ := p.val.val.weights 1

private theorem edgeCoordinate_separated (p : preimage outer.sw) :
    edgeCoordinate p = 0 ∨ (1 / 4 : ℝ) < edgeCoordinate p := by
  have hw := weight_sum p.val
  have hmem := p.property
  change f p.val ∈ (outer.sw : Set ℝ) at hmem
  simp only [outer, IntervalMVSquare.ofEndpoints, coe_intervalAB, neg_neg, Set.mem_Ioo] at hmem
  rw [height_apply] at hmem
  change p.val.val.weights 1 = 0 ∨ (1 / 4 : ℝ) < p.val.val.weights 1
  rcases zero_coordinate.mp p.val.property with h₀ | h₁ | h₂
  · exact Or.inr (by linarith [hmem.2])
  · exact Or.inl h₁
  · exact Or.inr (by linarith [hmem.1])

private def indicator (p : preimage outer.sw) : R ⟶ R :=
  if (1 / 8 : ℝ) < edgeCoordinate p then 𝟙 R else 0

private theorem indicator_locallyConstant : IsLocallyConstant indicator := by
  have hcont : Continuous edgeCoordinate :=
    (Convexity.StdSimplex.continuous_weights_apply ℝ (1 : Fin 3)).comp
      (continuous_subtype_val.comp continuous_subtype_val)
  rw [IsLocallyConstant.iff_eventually_eq]
  intro p
  rcases edgeCoordinate_separated p with hz | hp
  · have hh : edgeCoordinate p < (1 / 8 : ℝ) := by rw [hz]; norm_num
    filter_upwards [(isOpen_lt hcont continuous_const).mem_nhds hh] with q hq
    exact (ite_eq_right (not_lt_of_ge hq.le)).trans (ite_eq_right (not_lt_of_ge hh.le)).symm
  · have hh : (1 / 8 : ℝ) < edgeCoordinate p := by linarith
    filter_upwards [(isOpen_lt continuous_const hcont).mem_nhds hh] with q hq
    exact (ite_eq_left hq).trans (ite_eq_left hh).symm

private def outerFunctional : (H 0).obj outer.sw ⟶ R :=
  singularHomology₀Desc (preimage outer.sw) R indicator indicator_locallyConstant

private theorem functionalOnDifference :
    outerFunctional ((H 0).map (homOfLE inclusion.sw) (overlapDifference 1)) = 1 := by
  have hm :
      overlapDifference ≫ (H 0).map (homOfLE inclusion.sw) ≫ outerFunctional = 𝟙 R := by
    rw [overlapDifference, Preadditive.sub_comp, intervalClass_comp_map_assoc,
      intervalClass_comp_map_assoc]
    change singularHomology₀Class (preimage outer.sw) R (pointOnVertex outer.sw outerOverlap) ≫
      outerFunctional -
      singularHomology₀Class (preimage outer.sw) R (pointOnEdge outer.sw outerOverlap) ≫
      outerFunctional = _
    unfold outerFunctional
    rw [singularHomology₀Class_comp_singularHomology₀Desc,
      singularHomology₀Class_comp_singularHomology₀Desc]
    have hv : edgeCoordinate (pointOnVertex outer.sw outerOverlap) = 1 := by
      simp [edgeCoordinate, pointOnVertex, middleVertex, SubdivisionRealization.vertexPoint,
        StdSimplex.weights_single]
    have hm : edgeCoordinate (pointOnEdge outer.sw outerOverlap) = 0 := by
      change midpoint.val.weights 1 = 0
      exact (longArc_iff midpoint).mp midpoint_mem_longArc
    norm_num [indicator, hv, hm]
  exact ConcreteCategory.congr_hom hm 1


private def radius : ℝ≥0 := 1 / 8

private def graphWitness : Witness ℚ radius.coe_nonneg
    ((pushforwardPlus ℚ f).obj (constantCoefficients ℚ X))
    ((pushforwardPlus ℚ g).obj (constantCoefficients ℚ X)) :=
  directImageWitness ℚ radius.coe_nonneg f g
    (dist_realizationHeight_le_of_vertex_bound K (height 0) (height (1 / 8)) (fun v => by
      simp only [height, add_zero, Real.dist_eq, sub_add_cancel_left, abs_neg]
      norm_num [radius])) (constantCoefficients ℚ X)

private def signedWitness : IntervalMVInterleaving ℚ radius f.hom g.hom :=
  Witness.intervalMVInterleaving_realizationHeight ℚ K K (height 0) (height (1 / 8)) graphWitness

private theorem thickenedOverlap :
    OpenInterval.thicken radius (OpenInterval.thicken radius inner.sw) = outer.sw := by
  change OpenInterval.thicken radius (OpenInterval.thicken radius
    (intervalAB (- (1 / 2)) (3 / 2))) =
      intervalAB (- (1 / 4)) (7 / 4)
  rw [thicken_intervalAB (by norm_num),
    thicken_intervalAB (by norm_num [radius])]
  congr 1 <;> norm_num [radius]

private abbrev forwardCycle (z : (H 1).obj inner.ne) :=
  (signedWitness.degree 1).φ.app inner.ne z

private abbrev forwardBoundary (z : (H 1).obj inner.ne) :=
  (signedWitness.degree 0).φ.app inner.sw ((intervalMVδ f.hom inner ℚ 0).hom z)

private abbrev backwardCycle (z : (H 1).obj inner.ne) :=
  (signedWitness.degree 1).ψ.app (inner.thicken radius).ne (forwardCycle z)

/-- On the rational triangle, the radius-`1/8` graph witness transports the nonzero connecting
boundary of a degree-one class. Swapping the cover members negates the boundary on that class
and on its image. The backward boundary square also has nonzero output. -/
theorem transportedBoundaryAndSwap :
    ∃ z : (H 1).obj inner.ne, forwardBoundary z ≠ 0 ∧
      intervalMVδ f.hom inner.swap ℚ 0 z = -intervalMVδ f.hom inner ℚ 0 z ∧
      (signedWitness.degree 0).φ.app inner.sw ((intervalMVδ f.hom inner.swap ℚ 0).hom z) =
        -forwardBoundary z ∧
      intervalMVδ g.hom (inner.thicken radius) ℚ 0 (forwardCycle z) = forwardBoundary z ∧
      intervalMVδ g.hom (inner.thicken radius).swap ℚ 0 (forwardCycle z) = -forwardBoundary z ∧
      intervalMVδ f.hom ((inner.thicken radius).thicken radius) ℚ 0 (backwardCycle z) ≠ 0 := by
  obtain ⟨z, hz⟩ := liftDifference
  let j : OpenInterval.thicken radius (OpenInterval.thicken radius inner.sw) ⟶ outer.sw :=
    homOfLE thickenedOverlap.le
  have tri := (signedWitness.degree 0).φ_ψ_app_assoc inner.sw ((H 0).map j)
  have hj : (H 0).map (homOfLE ((OpenInterval.le_thicken radius inner.sw).trans
      (OpenInterval.le_thicken radius _))) ≫ (H 0).map j =
      (H 0).map (homOfLE inclusion.sw) := by
    rw [← Functor.map_comp]
    rfl
  rw [hj] at tri
  have hv := ConcreteCategory.congr_hom tri ((intervalMVδ f.hom inner ℚ 0).hom z)
  change (H 0).map j ((signedWitness.degree 0).ψ.app
    (OpenInterval.thicken radius inner.sw) (forwardBoundary z)) =
    (H 0).map (homOfLE inclusion.sw) ((intervalMVδ f.hom inner ℚ 0).hom z) at hv
  have hreturn : (signedWitness.degree 0).ψ.app
      (OpenInterval.thicken radius inner.sw) (forwardBoundary z) ≠ 0 := by
    intro hzero
    rw [hzero, map_zero, hz] at hv
    have hone := functionalOnDifference
    rw [← hv, map_zero] at hone
    exact zero_ne_one hone
  have hforward : intervalMVδ g.hom (inner.thicken radius) ℚ 0 (forwardCycle z) =
      forwardBoundary z :=
    (ConcreteCategory.congr_hom (signedWitness.comm_φ inner 0) z).symm
  have hswap := ConcreteCategory.congr_hom (intervalMVδ_swap f.hom inner ℚ 0) z
  refine ⟨z, ?_, hswap, ?_, hforward, ?_, ?_⟩
  · intro hzero
    apply hreturn
    rw [hzero, map_zero]
  · rw [intervalMVδ_swap]
    change (signedWitness.degree 0).φ.app inner.sw
      (-((intervalMVδ f.hom inner ℚ 0).hom z)) = _
    exact map_neg _ _
  · rw [intervalMVδ_swap]
    change -(intervalMVδ g.hom (inner.thicken radius) ℚ 0 (forwardCycle z)) = _
    exact congrArg Neg.neg hforward
  · have hback := ConcreteCategory.congr_hom
      (signedWitness.comm_ψ (inner.thicken radius) 0) (forwardCycle z)
    change (signedWitness.degree 0).ψ.app (OpenInterval.thicken radius inner.sw)
      (intervalMVδ g.hom (inner.thicken radius) ℚ 0 (forwardCycle z)) =
      intervalMVδ f.hom ((inner.thicken radius).thicken radius) ℚ 0 (backwardCycle z) at hback
    rw [← hback, hforward]
    exact hreturn

end SignedBoundary

end TDA.Sheaf.TriangleBarcodeExamples
