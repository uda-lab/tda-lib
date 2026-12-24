import Init.Classical
import Init.Core
import Init.Data.Fin.Basic
import Init.Data.Int.Basic
import Init.Data.Int.DivMod.Lemmas
import Init.Data.Int.Lemmas
import Init.Data.Int.Linear
import Init.Data.Int.Order
import Init.Data.List.Basic
import Init.Data.List.FinRange
import Init.Data.Nat.Basic
import Init.Data.Order.Lemmas
import Init.Data.RArray
import Init.Data.Rat.Basic
import Init.Data.Zero
import Init.Grind.Lemmas
import Init.Omega.Coeffs
import Init.Omega.Constraint
import Init.Omega.Int
import Init.Omega.LinearCombo
import Init.Omega.Logic
import Init.Prelude
import Init.PropLemmas
import Init.SimpLemmas
import Mathlib.Algebra.Category.Grp.Colimits
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Adjunctions
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.DivInvMonoid
import Mathlib.Algebra.Group.InjSurj
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Monoid
import Mathlib.Algebra.Group.Semigroup
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Homology.ComplexShape
import Mathlib.Algebra.Homology.DerivedCategory.Basic
import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
import Mathlib.Algebra.Homology.DerivedCategory.TStructure
import Mathlib.Algebra.Homology.HomologicalComplex
import Mathlib.Algebra.Homology.ShortComplex.Abelian
import Mathlib.Algebra.Homology.ShortComplex.Basic
import Mathlib.Algebra.Homology.ShortComplex.Exact
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Mathlib.Algebra.Homology.ShortComplex.Homology
import Mathlib.Algebra.Homology.ShortComplex.LeftHomology
import Mathlib.Algebra.Homology.ShortComplex.RightHomology
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.Submodule.Defs
import Mathlib.Algebra.Module.Submodule.Lattice
import Mathlib.Algebra.Module.Submodule.LinearMap
import Mathlib.Algebra.NeZero
import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
import Mathlib.Algebra.Order.Monoid.Unbundled.Defs
import Mathlib.Algebra.Order.ZeroLEOne
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Algebra.Ring.Rat
import Mathlib.Basic.FunLike.Basic
import Mathlib.Basic.FunLike.Equiv
import Mathlib.Basic.Opposite
import Mathlib.Basic.Real.Basic
import Mathlib.Basic.SetLike.Basic
import Mathlib.Basic.UnivLE
import Mathlib.CategoryTheory.Abelian.Basic
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Category.Basic
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.CategoryTheory.ConcreteCategory.Basic
import Mathlib.CategoryTheory.ConcreteCategory.Forget
import Mathlib.CategoryTheory.Filtered.Basic
import Mathlib.CategoryTheory.Functor.Basic
import Mathlib.CategoryTheory.Functor.Category
import Mathlib.CategoryTheory.Functor.FullyFaithful
import Mathlib.CategoryTheory.Iso
import Mathlib.CategoryTheory.Limits.Cones
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
import Mathlib.CategoryTheory.Limits.HasLimits
import Mathlib.CategoryTheory.Limits.IsLimit
import Mathlib.CategoryTheory.Limits.Preserves.Basic
import Mathlib.CategoryTheory.Limits.Preserves.Filtered
import Mathlib.CategoryTheory.Limits.Preserves.Finite
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Zero
import Mathlib.CategoryTheory.Limits.Shapes.BinaryBiproducts
import Mathlib.CategoryTheory.Limits.Shapes.Biproducts
import Mathlib.CategoryTheory.Limits.Shapes.Countable
import Mathlib.CategoryTheory.Limits.Shapes.Equalizers
import Mathlib.CategoryTheory.Limits.Shapes.FiniteLimits
import Mathlib.CategoryTheory.Limits.Shapes.Kernels
import Mathlib.CategoryTheory.Limits.Shapes.Multiequalizer
import Mathlib.CategoryTheory.Limits.Shapes.ZeroMorphisms
import Mathlib.CategoryTheory.Limits.Shapes.ZeroObjects
import Mathlib.CategoryTheory.NatIso
import Mathlib.CategoryTheory.NatTrans
import Mathlib.CategoryTheory.Opposites
import Mathlib.CategoryTheory.PathCategory.Basic
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.CategoryTheory.Preadditive.Basic
import Mathlib.CategoryTheory.Preadditive.FunctorCategory
import Mathlib.CategoryTheory.Products.Basic
import Mathlib.CategoryTheory.Sites.Grothendieck
import Mathlib.CategoryTheory.Sites.LeftExact
import Mathlib.CategoryTheory.Sites.Sheafification
import Mathlib.CategoryTheory.Sites.Spaces
import Mathlib.CategoryTheory.Triangulated.Pretriangulated
import Mathlib.CategoryTheory.Types.Basic
import Mathlib.Combinatorics.Quiver.Basic
import Mathlib.Combinatorics.Quiver.ReflQuiver
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Sets
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Int.Interval
import Mathlib.Data.Int.Order.Basic
import Mathlib.Data.Multiset.Defs
import Mathlib.Data.Multiset.ZeroCons
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Set.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Logic.Equiv.Defs
import Mathlib.Logic.Small.Basic
import Mathlib.Order.BoundedOrder.Basic
import Mathlib.Order.Defs.PartialOrder
import Mathlib.Order.Directed
import Mathlib.Order.Fin.Basic
import Mathlib.Order.Interval.Finset.Defs
import Mathlib.Order.Monotone.Defs
import Mathlib.Order.Notation
import Mathlib.Order.RelClasses
import Mathlib.Topology.Category.TopCat.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.Sets.Opens
import Mathlib.Topology.Sheaves.Abelian
import Mathlib.Topology.Sheaves.Presheaf
import Mathlib.Topology.Sheaves.Sheaf
import Mathlib.Topology.UniformSpace.Defs
import TDA.Persistence.Interval
import TDA.Sheaf.AlternatingDecomposition
import TDA.Sheaf.AlternatingDiagram
import TDA.Sheaf.BasicWindowCohomology
import TDA.Sheaf.HereditarySplitting
import TDA.Sheaf.RealConstructible
import TDA.Sheaf.RealConstructibleAdjunction
import TDA.Sheaf.RealConstructibleDerived
import TDA.Sheaf.RealLine
import TDA.Sheaf.RealStratification
import TDA.Sheaf.RealStratificationExamples
import TDA.Sheaf.ClientExamples
import TDA.Sheaf.RealConstructibleExamples

/-!
# Fixtures for graded barcodes on the real line

The one-breakpoint fixtures use `p₁ = 0`, strata `0 ← 1 → 2` with stars `(-∞, 0)`,
`ℝ` and `(0, ∞)`, coefficients `ℚ`, and any instance `HasDerivedCategory` for sheaves
of `ℚ`-modules on `ℝ`.

* `gradedBarcode_pointSheaf_one`: the field at the point `0` (`pointSheaf`, the interval
  `[1, 1]`) placed in degree `1` has the barcode `{[1, 1]}` in degree `1` and the empty barcode in
  every other degree.
* `twoDegree`: the sum of `Φ [0, 1]` (the field on `(-∞, 0]`, `segLeft`) in degree `0` and of the
  field at `0` in degree `1`, an object with cohomology in two degrees. Its graded barcode is
  `{[0, 1]}` in degree `0` (`gradedBarcode_twoDegree_zero`), `{[1, 1]}` in degree `1`
  (`gradedBarcode_twoDegree_one`) and empty elsewhere (`gradedBarcode_twoDegree_of_ne`).
* `nonSplitPresentation_derivedSplitting`: the two-term presentation `[2, 5) → [1, 4)` on the
  two breakpoints `0, 1` has nonzero differential, kernel barcode `{[4, 5)}` in degree `0`,
  cokernel barcode `{[1, 2)}` in degree `1`, and splits in the derived category into those
  shifted cohomology sheaves.
-/

namespace TDA.Sheaf.RealConstructibleDerivedExamples

open CategoryTheory Limits DerivedCategory TDA.Persistence TDA.Sheaf.AlternatingDiagram
  TDA.Sheaf.RealStratification TDA.Sheaf.RealConstructible TDA.Sheaf.RealStratificationExamples
  TDA.Sheaf.RealConstructibleExamples

section OneBreakpoint

variable [HasDerivedCategory (TopCat.Sheaf (ModuleCat.{0} ℚ) realLine)]

/-- **A constructible sheaf placed in degree `1`.** The field at `0` placed in degree `1` has
the barcode `{[1, 1]}` in degree `1` and the empty barcode in every other degree. -/
theorem gradedBarcode_pointSheaf_one (i : ℤ) :
    gradedBarcode ℚ p₁_strictMono ((singleFunctor _ 1).obj (pointSheaf ℚ))
        (hasConstructibleCohomology_singleFunctor ℚ p₁_strictMono
          (isConstructible_intervalSheaf ℚ pointSegment) 1) i =
      if i = 1 then {pointSegment} else 0 := by
  rw [gradedBarcode_singleFunctor ℚ p₁_strictMono
    (isConstructible_intervalSheaf ℚ pointSegment)]
  split_ifs
  · exact barcode_sections_extension_interval ℚ p₁_strictMono pointSegment
  · rfl

/-- The barcodes of `twoDegree`: `{[0, 1]}` in degree `0`, `{[1, 1]}` in the other degrees. -/
def twoDegreeBarcode (x : ℤ) : Multiset (FiniteInterval 3) :=
  if x = 0 then {segLeft} else {pointSegment}

/-- The field on `(-∞, 0]` in degree `0` plus the field at `0` in degree `1`:
`⨁_{x ∈ [0, 1]} (barcodeSheaf (twoDegreeBarcode x))[-x]`. -/
noncomputable def twoDegree : DerivedCategory (TopCat.Sheaf (ModuleCat.{0} ℚ) realLine) :=
  ⨁ fun x : Finset.Icc (0 : ℤ) 1 =>
    (singleFunctor _ x).obj (barcodeSheaf ℚ p₁_strictMono (twoDegreeBarcode x))

/-- `twoDegree` has constructible cohomology. -/
theorem hasConstructibleCohomology_twoDegree :
    HasConstructibleCohomology ℚ p₁ twoDegree :=
  hasConstructibleCohomology_biproduct ℚ p₁_strictMono _ _

/-- The graded barcode of `twoDegree` in degree `0` is `{[0, 1]}`. -/
theorem gradedBarcode_twoDegree_zero :
    gradedBarcode ℚ p₁_strictMono twoDegree hasConstructibleCohomology_twoDegree 0 =
      {segLeft} :=
  (gradedBarcode_biproduct ℚ p₁_strictMono _ twoDegreeBarcode 0).trans (by simp [twoDegreeBarcode])

/-- The graded barcode of `twoDegree` in degree `1` is `{[1, 1]}`. -/
theorem gradedBarcode_twoDegree_one :
    gradedBarcode ℚ p₁_strictMono twoDegree hasConstructibleCohomology_twoDegree 1 =
      {pointSegment} :=
  (gradedBarcode_biproduct ℚ p₁_strictMono _ twoDegreeBarcode 1).trans (by simp [twoDegreeBarcode])

/-- The graded barcode of `twoDegree` is empty outside the degrees `0` and `1`. -/
theorem gradedBarcode_twoDegree_of_ne {i : ℤ} (h₀ : i ≠ 0) (h₁ : i ≠ 1) :
    gradedBarcode ℚ p₁_strictMono twoDegree hasConstructibleCohomology_twoDegree i = 0 :=
  (gradedBarcode_biproduct ℚ p₁_strictMono _ twoDegreeBarcode i).trans
    (ite_eq_right_iff.2 fun h => by simp only [Finset.mem_Icc] at h; lia)

end OneBreakpoint

/-! ### A non-split two-term presentation -/

noncomputable section

open Opposite TopologicalSpace
open scoped ZeroObject

private abbrev Sh := TopCat.Sheaf (ModuleCat.{0} ℚ) realLine
private abbrev D := Diagram ℚ (orient 2)
private abbrev bar (J : FiniteInterval 5) : D := interval (orient 2) J
private abbrev vtx₂ (v : Fin 5) := vtx (orient 2) v

private abbrev grid := ClientExamples.q2
private theorem gridMono : StrictMono grid := ClientExamples.q2_strictMono

private def sourceBar : FiniteInterval 5 := ⟨2, 5, by decide, by decide⟩
private abbrev targetBar := ClientExamples.Jc
private def kernelBar : FiniteInterval 5 := ⟨4, 5, by decide, by decide⟩
private def cokernelBar : FiniteInterval 5 := ⟨1, 2, by decide, by decide⟩

private def component (A B : FiniteInterval 5) (j : Fin 5) :
    A.fiber (k := ℚ) j →ₗ[ℚ] B.fiber (k := ℚ) j :=
  if h : B.alive j then Submodule.inclusion (by simp [FiniteInterval.fiber, h]) else 0

private theorem component_val (A B : FiniteInterval 5) (j : Fin 5)
    (x : A.fiber (k := ℚ) j) :
    (component A B j x : ℚ) = if B.alive j then (x : ℚ) else 0 := by
  by_cases h : B.alive j
  · rw [component, dite_eq_left h, ite_eq_left h]
    rfl
  · rw [component, dite_eq_right h, ite_eq_right h]
    rfl

private def intervalHom (A B : FiniteInterval 5)
    (naturality : ∀ {i j : Fin 5}, Arrow (orient 2) i j →
      ∀ x : A.fiber (k := ℚ) i,
        component A B j (fiberMap A i j x) = fiberMap B i j (component A B i x)) :
    bar A ⟶ bar B :=
  homMk (fun j => ModuleCat.ofHom (component A B j)) (by
    intro i j h
    have ha : (bar A).map (gen h) = ModuleCat.ofHom (fiberMap A i j) :=
      ofArrows_map_gen _ _ h
    have hb : (bar B).map (gen h) = ModuleCat.ofHom (fiberMap B i j) :=
      ofArrows_map_gen _ _ h
    rw [ha, hb]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact naturality h x)

private def inclusion : bar kernelBar ⟶ bar sourceBar := intervalHom _ _ (by
  rintro i j ⟨e, rfl, rfl⟩ x
  apply Subtype.ext
  rw [component_val, fiberMap_val, fiberMap_val, component_val]
  fin_cases e <;> first
    | rfl
    | exact (fiber_val_eq_zero (by decide) x).symm)

private def differential : bar sourceBar ⟶ bar targetBar := intervalHom _ _ (by
  rintro i j ⟨e, rfl, rfl⟩ x
  apply Subtype.ext
  rw [component_val, fiberMap_val, fiberMap_val, component_val]
  fin_cases e <;> first
    | rfl
    | exact (fiber_val_eq_zero (by decide) x).symm)

private def projection : bar targetBar ⟶ bar cokernelBar := intervalHom _ _ (by
  rintro i j ⟨e, rfl, rfl⟩ x
  apply Subtype.ext
  rw [component_val, fiberMap_val, fiberMap_val, component_val]
  fin_cases e <;> rfl)

/-- The interval-map differential preserves scalars exactly on strata `2` and `3` and is zero
on the other strata. -/
private theorem differential_values (j : Fin 5)
    (x : sourceBar.fiber (k := ℚ) j) :
    (show targetBar.fiber (k := ℚ) j from
      (differential.app (vtx₂ j)) x).val =
      if j = 2 ∨ j = 3 then (x : ℚ) else 0 := by
  change (component sourceBar targetBar j x : ℚ) = _
  rw [component_val]
  fin_cases j
  all_goals try rfl
  exact fiber_val_eq_zero (show ¬ sourceBar.alive (1 : Fin 5) from by decide) x

private theorem differential_nonzero : differential ≠ 0 := by
  intro h
  let x : sourceBar.fiber (k := ℚ) (2 : Fin 5) := ⟨1, by
    simp [FiniteInterval.fiber, show sourceBar.alive (2 : Fin 5) from by decide]⟩
  have hx := differential_values 2 x
  rw [h] at hx
  change (0 : ℚ) = 1 at hx
  exact zero_ne_one hx

private abbrev componentHom (A B : FiniteInterval 5) (j : Fin 5) :
    (bar A).obj (vtx₂ j) ⟶ (bar B).obj (vtx₂ j) :=
  ModuleCat.ofHom (component A B j)

private theorem component_comp_zero (A B C : FiniteInterval 5) (j : Fin 5)
    (h : ¬ (A.alive j ∧ C.alive j)) :
    componentHom A B j ≫ componentHom B C j = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change ↥(A.fiber (k := ℚ) j) at x
  apply Subtype.ext
  change (component B C j (component A B j x) : ℚ) = 0
  by_cases hc : C.alive j
  · have hx := fiber_val_eq_zero (fun ha => h ⟨ha, hc⟩) x
    simp only [component_val, hc, hx, ite_self]
  · simp only [component_val, hc, ite_false]

private theorem component_comp_id (A B : FiniteInterval 5) (j : Fin 5)
    (h : A.alive j → B.alive j) :
    componentHom A B j ≫ componentHom B A j = 𝟙 _ := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change ↥(A.fiber (k := ℚ) j) at x
  apply Subtype.ext
  change (component B A j (component A B j x) : ℚ) = (x : ℚ)
  by_cases ha : A.alive j
  · simp only [component_val, ha, h ha, ite_true]
  · simp only [component_val, ha, ite_false, fiber_val_eq_zero ha x]

private theorem component_partition (A B C : FiniteInterval 5) (j : Fin 5)
    (h : A.alive j → (B.alive j ∧ ¬ C.alive j) ∨ (C.alive j ∧ ¬ B.alive j)) :
    componentHom A B j ≫ componentHom B A j +
      componentHom A C j ≫ componentHom C A j = 𝟙 _ := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change ↥(A.fiber (k := ℚ) j) at x
  apply Subtype.ext
  change (component B A j (component A B j x) : ℚ) +
    (component C A j (component A C j x) : ℚ) = (x : ℚ)
  by_cases ha : A.alive j
  · rcases h ha with ⟨hb, hc⟩ | ⟨hc, hb⟩ <;>
      simp only [component_val, ha, hb, hc, ite_true, ite_false, zero_add, add_zero]
  · simp only [component_val, ha, ite_false, fiber_val_eq_zero ha x, add_zero]

private theorem inclusion_differential : inclusion ≫ differential = 0 := by
  apply NatTrans.ext
  funext j
  change Fin 5 at j
  change componentHom kernelBar sourceBar j ≫ componentHom sourceBar targetBar j = 0
  apply component_comp_zero
  fin_cases j <;> decide

private theorem differential_projection : differential ≫ projection = 0 := by
  apply NatTrans.ext
  funext j
  change Fin 5 at j
  change componentHom sourceBar targetBar j ≫ componentHom targetBar cokernelBar j = 0
  apply component_comp_zero
  fin_cases j <;> decide

private def diagramKernel : IsLimit (KernelFork.ofι inclusion inclusion_differential) := by
  apply evaluationJointlyReflectsLimits
  intro j
  change Fin 5 at j
  refine (KernelFork.isLimitMapConeEquiv (KernelFork.ofι inclusion inclusion_differential)
    ((evaluation _ _).obj (vtx₂ j))).symm ?_
  let r := componentHom sourceBar kernelBar j
  let s := componentHom targetBar sourceBar j
  have hr : inclusion.app (vtx₂ j) ≫ r = 𝟙 _ := component_comp_id _ _ j (by
    fin_cases j <;> decide)
  have hs : r ≫ inclusion.app (vtx₂ j) + differential.app (vtx₂ j) ≫ s = 𝟙 _ :=
    component_partition sourceBar kernelBar targetBar j (by fin_cases j <;> decide)
  refine Fork.IsLimit.mk _ (fun t => t.ι ≫ r) ?_ ?_
  · intro t
    have ht : t.ι ≫ differential.app (vtx₂ j) = 0 := KernelFork.condition t
    change (t.ι ≫ r) ≫ inclusion.app (vtx₂ j) = t.ι
    calc
      _ = t.ι ≫ (r ≫ inclusion.app (vtx₂ j) + differential.app (vtx₂ j) ≫ s) := by
        rw [Preadditive.comp_add, ← Category.assoc, ← Category.assoc t.ι
          (differential.app (vtx₂ j)), ht, zero_comp, add_zero]
      _ = _ := by
        rw [hs]
        exact Category.comp_id _
  · intro t m hm
    change m ≫ inclusion.app (vtx₂ j) = t.ι at hm
    rw [← hm, Category.assoc, hr]
    exact (Category.comp_id _).symm

private def diagramCokernel :
    IsColimit (CokernelCofork.ofπ projection differential_projection) := by
  apply evaluationJointlyReflectsColimits
  intro j
  change Fin 5 at j
  refine (CokernelCofork.isColimitMapCoconeEquiv
    (CokernelCofork.ofπ projection differential_projection)
    ((evaluation _ _).obj (vtx₂ j))).symm ?_
  let s := componentHom targetBar sourceBar j
  let t := componentHom cokernelBar targetBar j
  have ht : t ≫ projection.app (vtx₂ j) = 𝟙 _ := component_comp_id _ _ j (by
    fin_cases j <;> decide)
  have hs : projection.app (vtx₂ j) ≫ t + s ≫ differential.app (vtx₂ j) = 𝟙 _ :=
    component_partition targetBar cokernelBar sourceBar j (by fin_cases j <;> decide)
  refine Cofork.IsColimit.mk _ (fun u => t ≫ u.π) ?_ ?_
  · intro u
    have hu : differential.app (vtx₂ j) ≫ u.π = 0 := CokernelCofork.condition u
    change projection.app (vtx₂ j) ≫ (t ≫ u.π) = u.π
    calc
      _ = (projection.app (vtx₂ j) ≫ t + s ≫ differential.app (vtx₂ j)) ≫ u.π := by
        rw [Preadditive.add_comp, Category.assoc, Category.assoc, hu, comp_zero, add_zero]
      _ = _ := by rw [hs, Category.id_comp]
  · intro u m hm
    change projection.app (vtx₂ j) ≫ m = u.π at hm
    rw [← hm, ← Category.assoc, ht]
    exact (Category.id_comp _).symm

private abbrev extend : D ⥤ Sh := extension ℚ gridMono
private abbrev intervalSheaf (J : FiniteInterval 5) := extend.obj (bar J)

private theorem intervalSheaf_not_isZero (J : FiniteInterval 5) (v : Fin 5)
    (hJ : J.alive v) : ¬ IsZero (intervalSheaf J) := by
  intro hz
  have hstar : IsZero ((intervalSheaf J).presheaf.obj (op (star grid v))) :=
    Functor.map_isZero (TopCat.Sheaf.forget (ModuleCat ℚ) realLine ⋙
      (evaluation (Opens realLine)ᵒᵖ (ModuleCat ℚ)).obj (op (star grid v))) hz
  have hfiber : IsZero ((bar J).obj (vtx₂ v)) :=
    IsZero.of_iso hstar (extensionStarIso ℚ gridMono (bar J) v).symm
  have hsub := ModuleCat.isZero_iff_subsingleton.mp hfiber
  let x : J.fiber (k := ℚ) v := ⟨1, by simp [FiniteInterval.fiber, hJ]⟩
  have hx : (x : ℚ) = (0 : ℚ) := congrArg Subtype.val (hsub.elim x 0)
  change (1 : ℚ) = 0 at hx
  exact one_ne_zero hx

private def differentialKernelFork : KernelFork (extend.map differential) :=
  (KernelFork.ofι inclusion inclusion_differential).map extend

private def differentialKernelFork_isLimit : IsLimit differentialKernelFork :=
  KernelFork.mapIsLimit _ diagramKernel extend

private def differentialCokernelCofork : CokernelCofork (extend.map differential) :=
  (CokernelCofork.ofπ projection differential_projection).map extend

private def differentialCokernelCofork_isColimit :
    IsColimit differentialCokernelCofork :=
  CokernelCofork.mapIsColimit _ diagramCokernel extend

private abbrev cochainTerm (i : ℤ) : Sh :=
  if i = 0 then intervalSheaf sourceBar else if i = 1 then intervalSheaf targetBar else 0

private def cochainMap (i j : ℤ) : cochainTerm i ⟶ cochainTerm j :=
  if hi : i = 0 then
    if hj : j = 1 then
      by subst i; subst j; exact extend.map differential
    else 0
  else 0

/-- The two-term presentation on `orient 2` with breakpoints `0` and `1` is the complex
`[2, 5) → [1, 4)` (strata indices), with identity on strata `2, 3` and zero elsewhere.
The derived splitting is tested on this presentation with a nonzero differential. -/
noncomputable def nonSplitPresentation :
    CochainComplex (TopCat.Sheaf (ModuleCat.{0} ℚ) realLine) ℤ where
  X := cochainTerm
  d := cochainMap
  shape i j h := by
    by_cases hi : i = 0
    · have hj : j ≠ 1 := fun hj => h (by subst i; subst j; decide)
      simp [cochainMap, hi, hj]
    · simp [cochainMap, hi]
  d_comp_d' i j k _ _ := by
    by_cases hj : j = 1
    · simp [cochainMap, hj]
    · simp [cochainMap, hj]

private abbrev cochains : CochainComplex Sh ℤ := nonSplitPresentation

theorem nonSplitPresentation_differential_nonzero : nonSplitPresentation.d 0 1 ≠ 0 := by
  intro h
  change extend.map differential = 0 at h
  apply differential_nonzero
  apply extend.map_injective
  rw [extend.map_zero, h]

section Derived

attribute [local instance] HasDerivedCategory.standard

private abbrev K : DerivedCategory Sh := Q.obj cochains

private abbrev scAtZero := cochains.sc' (-1) 0 1
private abbrev scAtOne := cochains.sc' 0 1 2

private def cohomologyZero : (homologyFunctor Sh 0).obj K ≅ intervalSheaf kernelBar := by
  refine (homologyFunctorFactors Sh 0).app cochains ≪≫
    cochains.homologyIsoSc' (-1) 0 1
      ((ComplexShape.up ℤ).prev_eq' (show (ComplexShape.up ℤ).Rel (-1) 0 from rfl))
      ((ComplexShape.up ℤ).next_eq' (show (ComplexShape.up ℤ).Rel 0 1 from rfl)) ≪≫ ?_
  let c : KernelFork scAtZero.g :=
    (KernelFork.ofι inclusion inclusion_differential).map extend
  have hc : IsLimit c := KernelFork.mapIsLimit _ diagramKernel extend
  have hf : scAtZero.f = 0 := rfl
  exact (ShortComplex.LeftHomologyData.ofIsLimitKernelFork _ hf c hc).homologyIso

private def cohomologyOne : (homologyFunctor Sh 1).obj K ≅ intervalSheaf cokernelBar := by
  refine (homologyFunctorFactors Sh 1).app cochains ≪≫
    cochains.homologyIsoSc' 0 1 2
      ((ComplexShape.up ℤ).prev_eq' (show (ComplexShape.up ℤ).Rel 0 1 from rfl))
      ((ComplexShape.up ℤ).next_eq' (show (ComplexShape.up ℤ).Rel 1 2 from rfl)) ≪≫ ?_
  let c : CokernelCofork scAtOne.f :=
    (CokernelCofork.ofπ projection differential_projection).map extend
  have hc : IsColimit c := CokernelCofork.mapIsColimit _ diagramCokernel extend
  have hg : scAtOne.g = 0 := rfl
  exact (ShortComplex.RightHomologyData.ofIsColimitCokernelCofork _ hg c hc).homologyIso

private theorem cohomologyOther (i : ℤ) (h0 : i ≠ 0) (h1 : i ≠ 1) :
    IsZero ((homologyFunctor Sh i).obj K) := by
  refine IsZero.of_iso ?_ ((homologyFunctorFactors Sh i).app cochains)
  change IsZero (cochains.homology i)
  rw [← HomologicalComplex.exactAt_iff_isZero_homology]
  apply ShortComplex.exact_of_isZero_X₂
  change IsZero (cochainTerm i)
  simpa only [cochainTerm, h0, h1, ite_false] using (isZero_zero Sh)

private theorem boundedConstructible : HasConstructibleCohomology ℚ grid K := by
  intro i
  by_cases h0 : i = 0
  · subst i
    exact isConstructible_of_iso cohomologyZero.symm
      (isConstructible_extension ℚ gridMono (M := bar kernelBar) (fun _ => inferInstance))
  by_cases h1 : i = 1
  · subst i
    exact isConstructible_of_iso cohomologyOne.symm
      (isConstructible_extension ℚ gridMono (M := bar cokernelBar) (fun _ => inferInstance))
  exact isConstructible_of_isZero ℚ gridMono (cohomologyOther i h0 h1)

private theorem gradedBarcode_of_cohomology {i : ℤ} {J : FiniteInterval 5}
    (e : (homologyFunctor Sh i).obj K ≅ intervalSheaf J) :
    gradedBarcode ℚ gridMono K boundedConstructible i = {J} := by
  let := finiteDimensional_sections ℚ gridMono (boundedConstructible i)
  change barcode ((sections ℚ grid).obj ((homologyFunctor Sh i).obj K)) = {J}
  exact (barcode_eq_of_iso' ((sections ℚ grid).mapIso e)).trans
    (barcode_sections_extension_interval ℚ gridMono J)

/-- The graded barcodes of the non-split presentation are `{[4, 5)}` in degree `0`,
`{[1, 2)}` in degree `1`, and empty in every other degree. The first two are its nonzero
kernel and cokernel. -/
theorem nonSplitPresentation_gradedBarcode :
    let B := gradedBarcode ℚ ClientExamples.q2_strictMono (Q.obj nonSplitPresentation)
      boundedConstructible
    B 0 = {⟨4, 5, by decide, by decide⟩} ∧ B 1 = {⟨1, 2, by decide, by decide⟩} ∧
    ∀ i : ℤ, i ≠ 0 → i ≠ 1 → B i = 0 :=
  ⟨gradedBarcode_of_cohomology cohomologyZero, gradedBarcode_of_cohomology cohomologyOne,
    fun i h0 h1 => gradedBarcode_eq_zero_of_isZero ℚ gridMono boundedConstructible
      (cohomologyOther i h0 h1)⟩

/-- The differential has a nonzero kernel, represented by `[4, 5)`. -/
theorem nonSplitPresentation_kernel_nonzero :
    ¬ IsZero (kernel (nonSplitPresentation.d 0 1)) := by
  intro hz
  have hbar : IsZero (intervalSheaf kernelBar) :=
    IsZero.of_iso hz (differentialKernelFork_isLimit.conePointUniqueUpToIso
      (limit.isLimit _))
  exact intervalSheaf_not_isZero kernelBar 4 (by decide) hbar

/-- The differential has a nonzero cokernel, represented by `[1, 2)`. -/
theorem nonSplitPresentation_cokernel_nonzero :
    ¬ IsZero (cokernel (nonSplitPresentation.d 0 1)) := by
  intro hz
  have hbar : IsZero (intervalSheaf cokernelBar) :=
    IsZero.of_iso hz (differentialCokernelCofork_isColimit.coconePointUniqueUpToIso
      (colimit.isColimit _))
  exact intervalSheaf_not_isZero cokernelBar 1 (by decide) hbar

private abbrev singleCohomology (i : ℤ) :=
  (singleFunctor Sh i).obj ((homologyFunctor Sh i).obj K)

private def twoCohomologySummands :
    (⨁ fun i : Finset.Icc (0 : ℤ) 1 => singleCohomology i) ≅
      singleCohomology 0 ⊞ singleCohomology 1 := by
  have hIcc : Finset.Icc (0 : ℤ) 1 = insert 1 {0} := by
    ext i
    simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
    omega
  rw [hIcc]
  refine (biproductInsertIso singleCohomology (S := {0}) (j := 1) (by decide)).symm ≪≫ ?_
  exact biprod.mapIso (biproductIsoOfIsZero
    (fun i : ({0} : Finset ℤ) => singleCohomology i) ⟨0, by simp⟩ (by
    intro i hi
    exact (hi (Subtype.ext (Finset.mem_singleton.mp i.property))).elim)) (Iso.refl _)

/-- In the derived category, the presentation is isomorphic to `[4, 5)` in degree `0` plus
`[1, 2)` in degree `1`. -/
theorem nonSplitPresentation_derivedSplitting :
    let Φ := extension ℚ ClientExamples.q2_strictMono
    Nonempty (Q.obj nonSplitPresentation ≅
      ((singleFunctor _ 0).obj (Φ.obj (interval (orient 2) ⟨4, 5, by decide, by decide⟩)) ⊞
       (singleFunctor _ 1).obj
         (Φ.obj (interval (orient 2) ⟨1, 2, by decide, by decide⟩)))) := by
  let : K.IsGE 0 := (DerivedCategory.isGE_iff K 0).mpr fun i hi =>
    cohomologyOther i (by omega) (by omega)
  let : K.IsLE 1 := (DerivedCategory.isLE_iff K 1).mpr fun i hi =>
    cohomologyOther i (by omega) (by omega)
  obtain ⟨e⟩ := exists_iso_biproduct_homology_of_constructible ℚ gridMono K 0 1
    boundedConstructible
  exact ⟨e ≪≫ twoCohomologySummands ≪≫
    biprod.mapIso ((singleFunctor Sh 0).mapIso cohomologyZero)
      ((singleFunctor Sh 1).mapIso cohomologyOne)⟩

end Derived
end

end TDA.Sheaf.RealConstructibleDerivedExamples
