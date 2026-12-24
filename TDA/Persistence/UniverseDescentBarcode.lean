import TDA.Persistence.UniverseDescent
import TDA.Persistence.RankBarcodeIso

/-!
# Barcodes of descended finite persistence modules

On a finite chain `Fin N`, the ranks of the descent `PModule.descend M` of a pointwise
finite-dimensional module `M` with carriers in any universe are the ranks of `M`
(`structureMapRank_descend`). Its canonical barcode is therefore the unique barcode whose rank
function is that of `M` (`rankBarcode_descend_eq_iff`); it does not depend on the coordinates
chosen by the descent. For a module already in the field's universe it is the canonical barcode
of `M` (`rankBarcode_descend`), and the descent of a module lifted by `ModuleCat.uliftFunctor`
has the barcode of the module before lifting (`rankBarcode_descend_uliftFunctor`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u w

namespace TDA.Persistence

open CategoryTheory

variable {N : ℕ} {k : Type u} [Field k]

/-- The ranks of the descent are the ranks of the structure maps of `M`. -/
theorem structureMapRank_descend (M : PModule.{u,0,w} k (Fin N))
    [∀ i, FiniteDimensional k (M.obj i)] (i j : Fin N) (hij : i ≤ j) :
    structureMapRank (PModule.descend M) i j hij =
      Module.finrank k (LinearMap.range (structureMapLinear M hij)) :=
  PModule.finrank_range_structureMapLinear_descend M hij

/-- The canonical barcode of the descent is the barcode `B` exactly when, for every `i ≤ j`, the
number of intervals of `B` alive at both `i` and `j` is the rank of the structure map of `M`
from `i` to `j`. -/
theorem rankBarcode_descend_eq_iff (M : PModule.{u,0,w} k (Fin N))
    [∀ i, FiniteDimensional k (M.obj i)] (B : Multiset (FiniteInterval N)) :
    rankBarcode (PModule.descend M) = B ↔
      ∀ (i j : Fin N) (hij : i ≤ j),
        B.countP (fun I => I.birth ≤ i.val ∧ j.val < I.death) =
          Module.finrank k (LinearMap.range (structureMapLinear M hij)) := by
  conv_lhs => rw [← rankBarcode_barcodeModule (k := k) B]
  rw [rankBarcode_eq_iff]
  refine forall_congr' fun i => forall_congr' fun j => forall_congr' fun hij => ?_
  rw [structureMapRank_descend, rank_barcodeMap]
  exact eq_comm

/-- For a module with carriers in the field's universe, the descent has the same ranks. -/
theorem structureMapRank_descend_self (M : PModule.{u,0,u} k (Fin N))
    [∀ i, FiniteDimensional k (M.obj i)] (i j : Fin N) (hij : i ≤ j) :
    structureMapRank (PModule.descend M) i j hij = structureMapRank M i j hij :=
  structureMapRank_descend M i j hij

/-- For a module with carriers in the field's universe, the descent has the canonical barcode
of the module. -/
theorem rankBarcode_descend (M : PModule.{u,0,u} k (Fin N))
    [∀ i, FiniteDimensional k (M.obj i)] :
    rankBarcode (PModule.descend M) = rankBarcode M :=
  (rankBarcode_eq_iff _ M).mpr (structureMapRank_descend_self M)

/-- Isomorphic modules have descents with equal canonical barcodes. -/
theorem rankBarcode_descend_congr {M M' : PModule.{u,0,w} k (Fin N)}
    [∀ i, FiniteDimensional k (M.obj i)] [∀ i, FiniteDimensional k (M'.obj i)] (e : M ≅ M') :
    rankBarcode (PModule.descend M) = rankBarcode (PModule.descend M') :=
  rankBarcode_eq_of_iso (PModule.descendMapIso e)

/-- Lifting the carriers by `ModuleCat.uliftFunctor` and descending again gives the canonical
barcode of the module before lifting. -/
theorem rankBarcode_descend_uliftFunctor (A : PModule.{u,0,u} k (Fin N))
    [∀ i, FiniteDimensional k (A.obj i)] :
    rankBarcode (PModule.descend (A ⋙ ModuleCat.uliftFunctor.{w, u} k)) = rankBarcode A := by
  apply (rankBarcode_eq_iff _ A).mpr
  intro i j hij
  have hlin : structureMapLinear (A ⋙ ModuleCat.uliftFunctor.{w, u} k) hij =
      (ULift.moduleEquiv.symm : A.obj j ≃ₗ[k] ULift.{w} (A.obj j)).toLinearMap ∘ₗ
        structureMapLinear A hij ∘ₗ
          (ULift.moduleEquiv : ULift.{w} (A.obj i) ≃ₗ[k] A.obj i).toLinearMap := rfl
  rw [structureMapRank_descend, hlin, PModule.finrank_range_equiv_comp_comp]
  rfl

end TDA.Persistence
