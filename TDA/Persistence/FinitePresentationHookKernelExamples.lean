import Init.Core
import Init.Data.Fin.Basic
import Init.Data.Nat.Basic
import Init.Data.NeZero
import Init.Data.Order.Lemmas
import Init.Data.Rat.Basic
import Init.Data.Subtype.Order
import Init.Data.Zero
import Init.Prelude
import Init.SimpLemmas
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Finsupp
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.Submodule.Defs
import Mathlib.Algebra.Module.Submodule.Ker
import Mathlib.Algebra.Order.ZeroLEOne
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Basic.Finite.Defs
import Mathlib.Basic.Finite.Prod
import Mathlib.Basic.Finite.Sigma
import Mathlib.Basic.Finite.Sum
import Mathlib.Basic.FunLike.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Basic.SetLike.Basic
import Mathlib.Basic.UnivLE
import Mathlib.CategoryTheory.Category.Basic
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.CategoryTheory.ConcreteCategory.Basic
import Mathlib.CategoryTheory.ConcreteCategory.Forget
import Mathlib.CategoryTheory.EpiMono
import Mathlib.CategoryTheory.Functor.Basic
import Mathlib.CategoryTheory.Functor.Category
import Mathlib.CategoryTheory.Iso
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
import Mathlib.CategoryTheory.Limits.Shapes.Biproducts
import Mathlib.CategoryTheory.Limits.Shapes.Equalizers
import Mathlib.CategoryTheory.Limits.Shapes.Kernels
import Mathlib.CategoryTheory.Limits.Shapes.RegularMono
import Mathlib.CategoryTheory.Limits.Shapes.StrongEpi
import Mathlib.CategoryTheory.Limits.Shapes.ZeroMorphisms
import Mathlib.CategoryTheory.Limits.Shapes.ZeroObjects
import Mathlib.CategoryTheory.NatTrans
import Mathlib.CategoryTheory.Preadditive.Basic
import Mathlib.CategoryTheory.Types.Basic
import Mathlib.Combinatorics.Quiver.Basic
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finsupp.Defs
import Mathlib.Data.Finsupp.SMul
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.OfMap
import Mathlib.Data.Fintype.Sets
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Set.Defs
import Mathlib.Data.ZMod.Defs
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Logic.Small.Basic
import Mathlib.Order.Basic
import Mathlib.Order.Defs.PartialOrder
import Mathlib.Order.Defs.Prop
import Mathlib.Order.Hom.Basic
import Mathlib.Order.RelClasses
import TDA.Persistence.AffineSliceRank
import TDA.Persistence.Basic
import TDA.Persistence.CoordinateGrid
import TDA.Persistence.CoordinateGridHook
import TDA.Persistence.CoordinateGridKan
import TDA.Persistence.FiniteHookDeflation
import TDA.Persistence.FinitePresentation
import TDA.Persistence.FinitePresentationFiniteDimensional
import TDA.Persistence.FinitePresentationGridKan
import TDA.Persistence.FinitePresentationHookKernel
import TDA.Persistence.FinitePresentationLifting
import TDA.Persistence.GradedFree
import TDA.Persistence.RankExact
import TDA.Persistence.RankProjective
import TDA.Persistence.FinitePresentationKanExamples

/-!
# Consumers and boundary cases for finite-hook cover kernel presentations

The examples apply the actual-cover kernel theorem to a nonzero quotient in
characteristic zero and characteristic two, and exercise empty/zero input
families separately.
-/

set_option autoImplicit false

universe u

namespace TDA.Persistence.FinitePresentationHookKernel.Examples

open CategoryTheory CategoryTheory.Limits GradedFree
open scoped TDA.Persistence ZeroObject

/-- The actual finite-hook cover kernel of the nonzero rational presentation
with its repeated birth and nonzero relation is finitely presented. -/
theorem rational_presentation_actual_cover_kernel_finitelyPresented :
    ∃ (G : CoordinateGrid 2) (A : PModule ℚ G.Point)
      (hA : ∀ p, FiniteDimensional ℚ (A.obj p))
      (e : G.lan.obj A ≅ (FinitePresentationKanExamples.presentation ℚ 2).presented),
      IsRankExact
        (G.lan.map (kernel.ι (FiniteHookDeflation.π A)) ≫
          (G.finiteHookDeflationLanIso A).hom)
        ((G.finiteHookDeflationLanIso A).inv ≫
          G.lan.map (FiniteHookDeflation.π A) ≫ e.hom) ∧
      IsRankProjective (⨁ fun t => G.embeddedCoverFamily A t) ∧
      FinitelyPresented.{0,0,0}
        (kernel ((G.finiteHookDeflationLanIso A).inv ≫
          G.lan.map (FiniteHookDeflation.π A) ≫ e.hom)) := by
  obtain ⟨G, A, hA, e, hrank, hprojective, hkernel⟩ :=
    GradedFree.finitelyPresented_exists_finiteHookRankExactCoverKernel
      ((FinitePresentationKanExamples.presentation ℚ 2).finitelyPresented
        (FinitePresentationKanExamples.presentation_finite ℚ 2))
  exact ⟨G, A, hA, e, hrank, hprojective, hkernel⟩

/-- The same nonzero presentation has a finitely presented actual cover
kernel over the field of two elements. -/
theorem characteristic_two_presentation_actual_cover_kernel_finitelyPresented :
    ∃ (G : CoordinateGrid 2) (A : PModule (ZMod 2) G.Point)
      (hA : ∀ p, FiniteDimensional (ZMod 2) (A.obj p))
      (e : G.lan.obj A ≅ (FinitePresentationKanExamples.presentation (ZMod 2) 2).presented),
      IsRankExact
        (G.lan.map (kernel.ι (FiniteHookDeflation.π A)) ≫
          (G.finiteHookDeflationLanIso A).hom)
        ((G.finiteHookDeflationLanIso A).inv ≫
          G.lan.map (FiniteHookDeflation.π A) ≫ e.hom) ∧
      IsRankProjective (⨁ fun t => G.embeddedCoverFamily A t) ∧
      FinitelyPresented.{0,0,0}
        (kernel ((G.finiteHookDeflationLanIso A).inv ≫
          G.lan.map (FiniteHookDeflation.π A) ≫ e.hom)) := by
  obtain ⟨G, A, hA, e, hrank, hprojective, hkernel⟩ :=
    GradedFree.finitelyPresented_exists_finiteHookRankExactCoverKernel
      ((FinitePresentationKanExamples.presentation (ZMod 2) 2).finitelyPresented
        (FinitePresentationKanExamples.presentation_finite (ZMod 2) 2))
  exact ⟨G, A, hA, e, hrank, hprojective, hkernel⟩

/-- Left Kan extension preserves finite presentation for the empty free
family, including an empty occurrence index. -/
theorem empty_family_lan_finitelyPresented
    {k : Type} [Field k] {n : ℕ} (G : CoordinateGrid n) :
    FinitelyPresented.{0,0,0}
      (G.lan.obj (GradedFree.module (R := k)
        (⟨Empty, Empty.elim⟩ : GradedFree.GradedGenerators.{0,0} G.Point))) := by
  let W : GradedFree.GradedGenerators.{0,0} G.Point := ⟨Empty, Empty.elim⟩
  exact GradedFree.finitelyPresented_lan_of_finiteGrid G
    (GradedFree.free_finitelyPresented W)

/-- The zero module on the zero-dimensional ambient coordinate poset is a
finite-hook cover kernel with a finite presentation. The source presentation
has no generator or relation occurrences. -/
theorem zero_empty_index_actual_cover_kernel_finitelyPresented
    (k : Type) [Field k] :
    ∃ (G : CoordinateGrid 0) (A : PModule k G.Point)
      (hA : ∀ p, FiniteDimensional k (A.obj p))
      (e : G.lan.obj A ≅ (0 : PModule k (Fin 0 → ℝ))),
      FinitelyPresented.{0,0,0}
        (kernel ((G.finiteHookDeflationLanIso A).inv ≫
          G.lan.map (FiniteHookDeflation.π A) ≫ e.hom)) := by
  let W : GradedFree.GradedGenerators.{0,0} (Fin 0 → ℝ) := ⟨Empty, Empty.elim⟩
  have hzero : IsZero (GradedFree.module (R := k) W) := by
    apply (IsZero.iff_id_eq_zero _).mpr
    apply GradedFree.hom_ext_birth W
    intro g
    exact g.elim
  have hfp : FinitelyPresented.{0,0,0}
      (0 : PModule k (Fin 0 → ℝ)) :=
    GradedFree.finitelyPresented_of_iso (GradedFree.free_finitelyPresented W)
      hzero.isoZero
  obtain ⟨G, A, hA, e, _, _, hkernel⟩ :=
    GradedFree.finitelyPresented_exists_finiteHookRankExactCoverKernel hfp
  exact ⟨G, A, hA, e, hkernel⟩

/-- The actual finite-hook cover kernel supplied for a finitely presented
real-coordinate module has finite-dimensional fibers. The only input about
the original module is its finite presentation. -/
theorem finitelyPresented_actual_cover_kernel_finiteDimensional
    {k : Type u} [Field k] {n : ℕ}
    {M : PModule.{u,0,u} k (Fin n → ℝ)}
    (hM : FinitelyPresented (R := k) (P := Fin n → ℝ) M) :
    ∃ (G : CoordinateGrid n) (A : PModule.{u,0,u} k G.Point)
      (hA : ∀ p, FiniteDimensional k (A.obj p))
      (e : G.lan.obj A ≅ M),
      IsRankExact
        (G.lan.map (kernel.ι (FiniteHookDeflation.π A)) ≫
          (G.finiteHookDeflationLanIso A).hom)
        ((G.finiteHookDeflationLanIso A).inv ≫
          G.lan.map (FiniteHookDeflation.π A) ≫ e.hom) ∧
      IsRankProjective (⨁ fun t => G.embeddedCoverFamily A t) ∧
      ∀ p, FiniteDimensional k
        ((kernel ((G.finiteHookDeflationLanIso A).inv ≫
          G.lan.map (FiniteHookDeflation.π A) ≫ e.hom)).obj p) := by
  obtain ⟨G, A, hA, e, hrank, hprojective, hkernel⟩ :=
    GradedFree.finitelyPresented_exists_finiteHookRankExactCoverKernel hM
  refine ⟨G, A, hA, e, hrank, hprojective, ?_⟩
  intro p
  exact GradedFree.finitelyPresented_finiteDimensional _ hkernel p

private def axisGenerators : GradedGenerators.{0,0} (Fin 2 → ℝ) :=
  ⟨Fin 2, fun g i => if i = g then 1 else 0⟩

private def axisRelations : GradedGenerators.{0,0} (Fin 2 → ℝ) := ⟨Unit, fun _ _ => 1⟩

private theorem axisGenerator_le_relation (g : Fin 2) :
    axisGenerators.grade g ≤ axisRelations.grade () := by
  intro i
  by_cases h : i = g <;> simp [axisGenerators, axisRelations, h]

private noncomputable def mergedAxes : Presentation.{0,0,0}
    (R := ℚ) (P := Fin 2 → ℝ) :=
  Presentation.ofRelations axisGenerators axisRelations (fun _ =>
    generator axisGenerators (0 : Fin 2) (axisGenerator_le_relation 0) -
      generator axisGenerators (1 : Fin 2) (axisGenerator_le_relation 1))

private theorem mergedAxesFinite : mergedAxes.IsFinite := by
  change Finite (Fin 2) ∧ Finite Unit
  exact ⟨inferInstance, inferInstance⟩

private local instance mergedAxesGridFiniteDimensional
    (p : (mergedAxes.gridCoordinates mergedAxesFinite).Point) :
    FiniteDimensional ℚ ((mergedAxes.gridModule mergedAxesFinite).obj p) :=
  mergedAxes.finiteDimensional_of_finite_generators mergedAxesFinite.1
    ((mergedAxes.gridCoordinates mergedAxesFinite).embedding p)

example :
    let G := mergedAxes.gridCoordinates mergedAxesFinite
    let A := mergedAxes.gridModule mergedAxesFinite
    let K := kernel (G.lan.map (FiniteHookDeflation.π A))
    ∃ (Q : PModule ℚ (Fin 2 → ℝ)) (π : Q ⟶ K),
      IsRankProjective Q ∧ IsRankExact (kernel.ι π) π ∧
        FinitelyPresented.{0,0,0} (kernel π) := by
  intro G A K
  have hK : FinitelyPresented.{0,0,0} K :=
    finitelyPresented_kernel_lan_finiteHookDeflation G A
  obtain ⟨_, _, _, _, hExact, hProj, hKernel⟩ :=
    finitelyPresented_exists_finiteHookRankExactCoverKernel hK
  exact ⟨_, _, hProj, hExact.isRankDeflation.rankExact_kernel, hKernel⟩

end TDA.Persistence.FinitePresentationHookKernel.Examples
