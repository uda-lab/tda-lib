import Init.Data.Int.Basic
import Init.Data.Nat.Basic
import Init.Data.Rat.Basic
import Init.Data.Zero
import Init.Prelude
import Mathlib.Algebra.Category.Grp.Colimits
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Adjunctions
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Homology.DerivedCategory.Basic
import Mathlib.Algebra.Homology.DerivedCategory.Plus
import Mathlib.Algebra.Homology.DerivedCategory.TStructure
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Order.Lattice
import Mathlib.Basic.Opposite
import Mathlib.Basic.Real.Basic
import Mathlib.Basic.UnivLE
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.CategoryTheory.ConcreteCategory.Forget
import Mathlib.CategoryTheory.Filtered.Basic
import Mathlib.CategoryTheory.Functor.Basic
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
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Set.Defs
import Mathlib.Logic.Small.Basic
import Mathlib.Order.Defs.PartialOrder
import Mathlib.Order.Directed
import Mathlib.Order.Interval.Set.Defs
import Mathlib.Tactic.NormNum.Basic
import Mathlib.Tactic.NormNum.Ineq
import Mathlib.Topology.Basic
import Mathlib.Topology.Category.TopCat.Basic
import Mathlib.Topology.Defs.Basic
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Topology.Sets.Opens
import Mathlib.Topology.Sheaves.Abelian
import Mathlib.Topology.Sheaves.Sheaf
import TDA.Sheaf.BandConvolutionComparison
import TDA.Sheaf.LocallyClosedConstant
import TDA.Sheaf.RealLine

/-! Radius restriction and the zero unit on the degree-zero rational scalar sheaf. -/

set_option autoImplicit false

noncomputable section

open CategoryTheory
open TDA.Sheaf TDA.Sheaf.BandConvolution

namespace TDA.Sheaf.BandConvolutionComparisonExamples

attribute [local instance] HasDerivedCategory.standard

private def scalarComplex : DerivedCategory.Plus (realLine.Sheaf (ModuleCat.{0} ℚ)) :=
  (DerivedCategory.Plus.singleFunctor _ 0).obj (locallyConstantScalarSheaf ℚ realLine)

example :
    (T ℚ 1).obj scalarComplex ≅ (convolutionPlus ℚ 1).obj scalarComplex :=
  (bandIsoConvolutionPlus ℚ 1).app scalarComplex

-- Specialize the unit square at the degree-zero scalar sheaf.
example :=
  NatTrans.congr_app (bandIsoConvolutionPlus_unit ℚ) scalarComplex

private theorem zero_le_one_radius : (0 : ℝ) ≤ 1 := by norm_num

example :
    (restr ℚ zero_le_one_radius).app scalarComplex ≫
      (bandIsoConvolutionPlus ℚ 0).hom.app scalarComplex =
    (bandIsoConvolutionPlus ℚ 1).hom.app scalarComplex ≫
      (convolutionRestr ℚ zero_le_one_radius).app scalarComplex :=
  NatTrans.congr_app (bandIsoConvolutionPlus_restr ℚ zero_le_one_radius) scalarComplex

private abbrev window : Set realLine := Set.Icc 1 3

private abbrev windowComplex : DerivedCategory.Plus (realLine.Sheaf (ModuleCat.{0} ℚ)) :=
  (DerivedCategory.Plus.singleFunctor _ 0).obj
    (locallyClosedConstant ℚ window isClosed_Icc.isLocallyClosed)

/-- The stalk at `2` of the radius-one convolution of the closed-window sheaf is
derived sections of its restriction to `[1,3]`. -/
example :
    (pullbackPlus ℚ (ptAt 2)).obj ((convolutionPlus ℚ 1).obj windowComplex) ≅
      (pushforwardPlus ℚ (toPt (TopCat.of window))).obj
        ((pullbackPlus ℚ (subspaceInclusion window)).obj windowComplex) := by
  let sectionsOn (I : Set realLine) :=
    (pushforwardPlus ℚ (toPt (TopCat.of I))).obj
      ((pullbackPlus ℚ (subspaceInclusion I)).obj windowComplex)
  have h : Set.Icc (2 - 1 : ℝ) (2 + 1) = window := by norm_num [window]
  exact (convolutionPlusStalkIso ℚ 1 2).app windowComplex ≪≫ eqToIso (congrArg sectionsOn h)

end TDA.Sheaf.BandConvolutionComparisonExamples
