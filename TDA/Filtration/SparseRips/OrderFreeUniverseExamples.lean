import TDA.Filtration.SparseRips.OrderFreeExamples

/-!
# Order-free sparse Rips fixture with labels in `Type 1`

The three points `triPts` of the plane, lifted to the type `TriPtOne : Type 1`, form a finite
metric space whose labels lie above the universe of the field `ZMod 2 : Type`. For `η = 1/3` the
order-free sparse Rips log-diagram bound holds over `ZMod 2` in every positive degree.
-/

set_option autoImplicit false

namespace TDA.Filtration.SparseRips.OrderFreeUniverseExamples

open TDA.Filtration TDA.Persistence TDA.Filtration.SparseRips
open TDA.Filtration.SparseRips.OrderFreeExamples

noncomputable section

/-- The three points `triPts` with labels in `Type 1`, with the lifted sup metric. -/
abbrev TriPtOne : Type 1 := ULift.{1} TriPt

/-- The lifted point `(0, 0)` as the initial vertex of the greedy net. -/
def triSeedOne : TriPtOne := ULift.up triSeed

/-- The order-free log-diagram bound on `TriPtOne` for `η = 1/3` over `ZMod 2`, in every degree
`n ≥ 1`. -/
theorem triPtOne_sparseLogDiagramOrderFree_bottleneck_le_zmod2 {n : ℕ} (hn : 1 ≤ n) :
    bottleneck (logDgmOrderFree (ZMod 2) (sparseFilter triSeedOne (1 / 3)) n)
      (logDgmOrderFree (ZMod 2) (Rips.filter (V := TriPtOne) inferInstance) n) ≤
        ENNReal.ofReal (Real.log (approximationFactor (1 / 3))) :=
  sparseLogDiagramOrderFree_bottleneck_le (ZMod 2) triSeedOne (by norm_num) le_rfl hn

end

end TDA.Filtration.SparseRips.OrderFreeUniverseExamples
