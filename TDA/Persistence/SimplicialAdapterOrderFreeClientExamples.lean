import Init.Core
import Init.Data.Int.Basic
import Init.Prelude
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Basic.ENNReal.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Basic.SetLike.Basic
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.CategoryTheory.Functor.Basic
import Mathlib.CategoryTheory.Functor.Category
import Mathlib.CategoryTheory.Iso
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Fintype.Sets
import Mathlib.Data.Int.Order.Basic
import Mathlib.Data.Multiset.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.ZMod.Defs
import Mathlib.Order.Defs.LinearOrder
import Mathlib.Order.Defs.PartialOrder
import Mathlib.Order.Fin.Basic
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.MetricSpace.Defs
import TDA.Filtration.CompatibleOrder
import TDA.Filtration.CompatibleOrderPrefix
import TDA.Filtration.Rips
import TDA.Persistence.Basic
import TDA.Persistence.FaceOrderTemplate
import TDA.Persistence.FiniteBarcode
import TDA.Persistence.Interval
import TDA.Persistence.Reduction.FiniteInput
import TDA.Persistence.Reduction.SimplicialAdapterBarcode
import TDA.Persistence.Reduction.SimplicialAdapterOrderFree
import TDA.Simplicial.Bridge
import TDA.Simplicial.HomologyOrderFree

set_option autoImplicit false

/-!
# Client statements of the order-free pivot barcode

Regression fixtures for #1308, family 17 of the downstream-use audit (#1207). Each statement is
written as a downstream client writes it. The inputs are a finite subset `S` of the Euclidean
plane as vertex type `↥S` with the instances found for a subtype of a `Finset`, the field
`ZMod 2`, and a compatible order of the faces of the Rips filtration. The first two statements
choose the vertex order internally; the third takes one supplied linear order on `↥S` and the
fourth two supplied linear orders on `↥S` as explicit arguments.

* The isomorphism of the prefix homology module with the interval module of the pivot barcode.
* The fibres of the prefix homology module as order-free homology of the prefix complexes.
* The equality of the order-free pivot barcode with the pivot barcode of a supplied order, and
  the invariance of the pivot barcode under two supplied orders.
-/

namespace TDA.Persistence.SimplicialAdapterOrderFreeClientExamples

open TDA.Persistence.Reduction TDA.Simplicial TDA.Filtration

/-- The prefix homology of the Rips filtration of a finite subset of the plane is isomorphic to
the interval module of the pivot barcode. -/
theorem plane_prefix_iso_pivot (S : Finset (EuclideanSpace ℝ (Fin 2)))
    (e : CompatibleOrder (Rips.filter (inferInstance : MetricSpace S))) (p : ℕ) :
    Nonempty (facePrefixModuleOrderFree (ZMod 2) e p ≅
      barcodeModule (k := ZMod 2) (facePivotBarcodeOrderFree (ZMod 2) e p)) :=
  nonempty_facePrefixModuleOrderFreeIsoPivotBarcodeOrderFree (ZMod 2) e p

/-- The fibres of the prefix homology module are order-free homology of the prefix complexes. -/
theorem plane_prefix_obj (S : Finset (EuclideanSpace ℝ (Fin 2)))
    (e : CompatibleOrder (Rips.filter (inferInstance : MetricSpace S))) (p : ℕ)
    (i : Fin (faceCount (Rips.fullComplex S) + 1)) :
    (facePrefixModuleOrderFree (ZMod 2) e p).obj i =
      simplicialHomologyOrderFree (e.prefixComplex i.val) (ZMod 2) p :=
  facePrefixModuleOrderFree_obj (ZMod 2) e p i

/-- The order-free pivot barcode equals the pivot barcode of a supplied order on a finite
subset of the plane. -/
theorem plane_pivot_eq (S : Finset (EuclideanSpace ℝ (Fin 2))) [LinearOrder S]
    (e : CompatibleOrder (Rips.filter (inferInstance : MetricSpace S))) (p : ℕ) :
    facePivotBarcodeOrderFree (ZMod 2) e p = facePivotBarcode (ZMod 2) e p :=
  facePivotBarcodeOrderFree_eq_facePivotBarcode (ZMod 2) e p

/-- The pivot barcode of two supplied orders on a finite subset of the plane agree. -/
theorem plane_pivot_congr (S : Finset (EuclideanSpace ℝ (Fin 2))) (o₁ o₂ : LinearOrder S)
    (e : CompatibleOrder (Rips.filter (inferInstance : MetricSpace S))) (p : ℕ) :
    @facePivotBarcode S o₁ ℝ _ _ _ _ (ZMod 2) _ _ e p =
      @facePivotBarcode S o₂ ℝ _ _ _ _ (ZMod 2) _ _ e p :=
  facePivotBarcode_congr_linearOrder (ZMod 2) o₁ o₂ e p

universe u v

example {V : Type u} {α : Type v} [LinearOrder α] {K : PreAbstractSimplicialComplex V}
    [Fintype (TotalFace K)] {k : Type u} [Field k] {f : FilterFunction K α}
    (e : CompatibleOrder f) (n : ℕ) (i : Fin (faceCount K + 1)) :
    FiniteDimensional k ((facePrefixModuleOrderFree k e n).obj i) :=
  inferInstance

section

open TDA.Persistence.Reduction.FiniteInput

private abbrev triangle : Input :=
  [({0}, 0), ({1}, 1), ({2}, 2), ({0, 2}, 4), ({1, 2}, 6), ({0, 1}, 7)]

private theorem triangleValid : Valid triangle := by decide +kernel

local instance : Fintype (TotalFace (complex triangle triangleValid)) :=
  faceFintype triangle triangleValid

private abbrev triangleOrder := compatibleOrder triangle triangleValid

private def vertices : Fin (faceCount (complex triangle triangleValid) + 1) :=
  ⟨3, by decide +kernel⟩

private def firstEdge : Fin (faceCount (complex triangle triangleValid) + 1) :=
  ⟨4, by decide +kernel⟩

example :
    structureMapRank (facePrefixModuleOrderFree (ZMod 2) triangleOrder 0)
        vertices firstEdge (by decide) =
      (facePivotBarcode (ZMod 2) triangleOrder 0).countP
        (fun I => I.birth ≤ vertices.val ∧ firstEdge.val < I.death) := by
  obtain ⟨iso⟩ := nonempty_facePrefixModuleOrderFreeIsoPivotBarcode (ZMod 2) triangleOrder 0
  exact (structureMapRank_eq_of_iso iso vertices firstEdge (by decide)).trans
    (rank_barcodeMap _ vertices firstEdge (by decide))

end

end TDA.Persistence.SimplicialAdapterOrderFreeClientExamples
