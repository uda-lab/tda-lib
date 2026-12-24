import Init.Core
import Init.Data.Fin.Basic
import Init.Data.List.Basic
import Init.Data.List.FinRange
import Init.Data.Nat.Basic
import Init.Data.NeZero
import Init.Data.Order.Lemmas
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
import Mathlib.Algebra.Homology.DerivedCategory.Basic
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Order.Monoid.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.Normed.Ring.Lemmas
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.Basic.NNReal.Defs
import Mathlib.Basic.Opposite
import Mathlib.Basic.Real.Basic
import Mathlib.Basic.SetLike.Basic
import Mathlib.Basic.UnivLE
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.CategoryTheory.ConcreteCategory.Forget
import Mathlib.CategoryTheory.Filtered.Basic
import Mathlib.CategoryTheory.Functor.Basic
import Mathlib.CategoryTheory.Limits.Preserves.Filtered
import Mathlib.CategoryTheory.Limits.Shapes.Countable
import Mathlib.CategoryTheory.Limits.Shapes.Multiequalizer
import Mathlib.CategoryTheory.Opposites
import Mathlib.CategoryTheory.Sites.Grothendieck
import Mathlib.CategoryTheory.Sites.LeftExact
import Mathlib.CategoryTheory.Sites.Spaces
import Mathlib.CategoryTheory.Types.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Cast.Order.Basic
import Mathlib.Data.Nat.Init
import Mathlib.Data.Set.CoeSort
import Mathlib.Data.Set.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Logic.Small.Basic
import Mathlib.Order.Defs.PartialOrder
import Mathlib.Order.Directed
import Mathlib.Order.Interval.Set.Defs
import Mathlib.Order.RelClasses
import Mathlib.Topology.Category.TopCat.Basic
import Mathlib.Topology.Defs.Induced
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.Sets.Opens
import Mathlib.Topology.Sheaves.Abelian
import Mathlib.Topology.Sheaves.Sheaf
import Mathlib.Topology.UniformSpace.Defs
import TDA.Sheaf.NormedBand
import TDA.Sheaf.NormedBandUnit
import TDA.Sheaf.NormedBandWitness
import TDA.Sheaf.OrthantBirthFixture
import TDA.Sheaf.OrthantBoxBand
import TDA.Sheaf.OrthantBoxWitness
import TDA.Sheaf.PointSheaf

/-! # The diagonal births at the threshold and on a boundary face -/

noncomputable section

open CategoryTheory Limits TopCat
open TDA.Persistence TDA.Sheaf.OrthantBirthFixture TDA.Sheaf.NormedBand
open scoped NNReal

namespace TDA.Sheaf.OrthantBoxExamples

variable (k : Type) [Field k]

/-- The diagonal births admit coordinate witnesses at radius one. -/
example : Nonempty (CoordinateInterleaving 1 (HookInfinity.module (R := k) (0 : Plane))
    (HookInfinity.module (R := k) 1)) :=
  (zero_one_coordinateWitness_iff k 1).mpr le_rfl

/-- The same modules admit no coordinate witness at a smaller radius. -/
example {r : ℝ≥0} (h : r < 1) :
    ¬ Nonempty (CoordinateInterleaving r (HookInfinity.module (R := k) (0 : Plane))
      (HookInfinity.module (R := k) 1)) :=
  fun w => h.not_ge ((zero_one_coordinateWitness_iff k r).mp w)

/-- The origin birth vanishes along its vertical face, although the point is in the closure. -/
example : IsZero ((openBirth k 0).presheaf.stalk ![0, 1]) ∧
    ![0, 1] ∈ closure (strictOpen 0 : Set Plane) := by
  refine ⟨isZero_openBirth_stalk k _ _ (fun h => lt_irrefl (0 : ℝ) (h 0)), ?_⟩
  rw [closure_strictOpen]
  intro i
  fin_cases i <;> norm_num

attribute [local instance] HasDerivedCategory.standard

/-- At the endpoint the lower-corner construction supplies both Euclidean arrows. -/
example : ((T k Plane 1).obj (derivedOpenBirth k 0) ⟶ derivedOpenBirth k 1) ×
    ((T k Plane 1).obj (derivedOpenBirth k 1) ⟶ derivedOpenBirth k 0) :=
  boxGeneratorPair k 1 (by simp)

/-- The radius-one box over the upper birth meets the omitted set at its lower corner. -/
example : IsIso (derivedUnit k (toPt (TopCat.of (omitted 1 0 1)))) := by
  apply isIso_derivedUnit_omitted
  apply (omitted_nonempty_iff ..).mpr
  intro h
  have h₀ : (0 : ℝ) < 1 - 1 := h 0
  linarith

/-- Over `(1,2)` the radius-one box meets the omitted part along its left face. -/
example : IsZero ((pullbackPlus k (subspaceInclusion (X := space Plane)
      (Metric.closedBall (![1, 2] : Plane) 1)) ⋙
    pushforwardPlus k (toPt (TopCat.of (Metric.closedBall (![1, 2] : Plane) 1)))).obj
      (derivedOpenBirth k 0)) := by
  apply isZero_box_sections_of_omitted k 1
  apply (omitted_nonempty_iff ..).2
  intro h
  have h₀ : (0 : ℝ) < 1 - 1 := h 0
  linarith

/-- The radius-one transform of the origin birth is identified by lower-corner evaluation. -/
example : IsIso (cornerEvaluation k 1 (0 : Plane)) := isIso_cornerEvaluation k 1 0

/-- Convolution at radius one moves the birth at zero to the open birth at one. -/
example : (T k Plane 1).obj (derivedOpenBirth k 0) ≅ derivedOpenBirth k 1 := by
  have e : (fun i => (0 : Plane) i + ((1 : ℝ≥0) : ℝ)) = (1 : Plane) :=
    funext fun _ => zero_add 1
  exact e ▸ boxBirthIso k 1 (0 : Plane)

/-- Restriction from a larger radius to radius one is inclusion of the shifted opens. -/
example (a : Plane) (s : ℝ≥0) (h : 1 ≤ s) :
    (boxBirthIso k s a).inv ≫ (restr k Plane (show (1 : ℝ) ≤ s from h)).app
      (derivedOpenBirth k a) = (DerivedCategory.Plus.singleFunctor
        ((space Plane).Sheaf (ModuleCat.{0} k)) 0).map (inclusionMap k
          (a := fun i => a i + s) (b := fun i => a i + ((1 : ℝ≥0) : ℝ))
          (fun i => add_le_add_right (show ((1 : ℝ≥0) : ℝ) ≤ s from h) (a i))) ≫
            (boxBirthIso k 1 a).inv :=
  boxBirthIso_inv_restr k a (r := 1) (s := s) h

/-- The one-sided box arrow from the origin birth to the birth at one is nonzero at radius one. -/
example : ∃ f : (T k Plane 1).obj (derivedOpenBirth k 0) ⟶ derivedOpenBirth k 1, f ≠ 0 := by
  apply (exists_nonzero_boxHom_iff k 1 0 1).2
  intro i
  norm_num

/-- No witness between the two diagonal births exists at a radius below one. -/
example (r : ℝ≥0) (hr : (r : ℝ) < 1) :
    ¬ Nonempty (Witness k Plane r.coe_nonneg (derivedOpenBirth k 0) (derivedOpenBirth k 1)) :=
  fun ⟨w⟩ => hr.not_ge (one_le_of_zero_one_boxWitness k r w)

/-- Two radius-one transforms move the origin birth to the diagonal point `(2,2)`. -/
example : (T k Plane 1 ⋙ T k Plane 1).obj (derivedOpenBirth k 0) ≅
    derivedOpenBirth k 2 := by
  have e : (fun i => (0 : Plane) i + ((1 + 1 : ℝ≥0) : ℝ)) = (2 : Plane) := by
    funext i
    change (0 : ℝ) + (1 + 1) = 2
    norm_num
  exact e ▸ iteratedCornerBirthIso k 1 1 (0 : Plane)

/-- At radius one the arrows into the two diagonal births agree in the scalar sheaf. -/
example :
    boxGenerator k 1 (a := 0) (b := 1) (fun i => by norm_num) ≫
      (DerivedCategory.Plus.singleFunctor ((space Plane).Sheaf (ModuleCat.{0} k)) 0).map
        (intoScalar k (1 : Plane)) =
    boxGenerator k 1 (a := 0) (b := 0) (fun i => by norm_num) ≫
      (DerivedCategory.Plus.singleFunctor ((space Plane).Sheaf (ModuleCat.{0} k)) 0).map
        (intoScalar k (0 : Plane)) :=
  boxGenerator_intoScalar k 1 (a := 0) (b := 1) (fun i => by norm_num)

/-- At radius one, the inclusion from birth one to birth zero translates both endpoints by one. -/
example :
    let S := DerivedCategory.Plus.singleFunctor ((space Plane).Sheaf (ModuleCat.{0} k)) 0
    let h : (0 : Plane) ≤ 1 := fun _ => zero_le_one
    (T k Plane 1).map (S.map (inclusionMap k h)) ≫ (boxBirthIso k 1 0).hom =
      (boxBirthIso k 1 1).hom ≫ S.map (inclusionMap k
        (a := fun i => (1 : Plane) i + ((1 : ℝ≥0) : ℝ))
        (b := fun i => (0 : Plane) i + ((1 : ℝ≥0) : ℝ))
        (fun i => add_le_add (h i) le_rfl)) :=
  boxBirthIso_hom_inclusion k 1 (a := 0) (b := 1) (fun _ => zero_le_one)

/-- At the origin the two radius-one birth isomorphisms compose to iterated corner evaluation
with endpoint at the radius sum. -/
example :
    (T k Plane 1).map (boxBirthIso k 1 (0 : Plane)).hom ≫
      (boxBirthIso k 1 (fun i => (0 : Plane) i + (1 : ℝ))).hom ≫
        eqToHom (congrArg (derivedOpenBirth k)
          (funext fun i => add_assoc ((0 : Plane) i) (1 : ℝ) (1 : ℝ))) =
      (iteratedCornerBirthIso k 1 1 (0 : Plane)).hom :=
  boxBirthIso_comp k 1 1 0

/-- The radius-one generator from zero to one intertwines the two birth corrections. -/
example :
    let h : (1 : Plane) ≤ fun i => (0 : Plane) i + ((1 : ℝ≥0) : ℝ) := fun i => by norm_num
    (T k Plane 1).map (thetaInv k 0) ≫ boxGenerator k 1 h =
      boxGenerator k 1 h ≫ thetaInv k 1 :=
  boxGenerator_correction k 1 (x := 0) (y := 1) (fun i => by norm_num)

/-- At radius one the derived births at `(0, 0)` and `(1, 1)` admit a band witness. -/
example : Nonempty (Witness k Plane (show (0 : ℝ) ≤ 1 by norm_num)
    (derivedOpenBirth k 0) (derivedOpenBirth k 1)) :=
  (nonempty_boxWitness_iff k 1 0 1).2 (by simp)

/-- At the sup-norm threshold the two box generators give a witness from zero to one. -/
example : Witness k Plane (show (0 : ℝ) ≤ 1 by norm_num)
    (derivedOpenBirth k 0) (derivedOpenBirth k 1) :=
  boxGeneratorWitness k 1 (by simp)

private abbrev a : Plane := ![0, 2]
private abbrev b : Plane := ![1, 0]

private theorem endpoint_bound : ‖a - b‖ ≤ ((2 : ℝ≥0) : ℝ) := by
  apply (pi_norm_le_iff_of_nonneg (NNReal.coe_nonneg (2 : ℝ≥0))).mpr
  intro i
  fin_cases i <;> norm_num [a, b, Real.norm_eq_abs]

private def endpointWitness : Witness ℚ Plane (NNReal.coe_nonneg (2 : ℝ≥0))
    (derivedOpenBirth ℚ a) (derivedOpenBirth ℚ b) :=
  boxGeneratorWitness ℚ 2 endpoint_bound

/-- The witness for `(0,2)` and `(1,0)` uses both canonical arrows at radius two. -/
example : endpointWitness.hom = (boxGeneratorPair ℚ 2 endpoint_bound).1 ∧
    endpointWitness.inv = (boxGeneratorPair ℚ 2 endpoint_bound).2 :=
  boxGeneratorWitness_maps ℚ 2 endpoint_bound

example : ‖a - b‖ ≤ ((2 : ℝ≥0) : ℝ) :=
  (nonempty_boxWitness_iff ℚ 2 a b).mp ⟨endpointWitness⟩

end TDA.Sheaf.OrthantBoxExamples
