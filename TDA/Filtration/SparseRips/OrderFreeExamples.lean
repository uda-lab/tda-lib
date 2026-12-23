import TDA.Filtration.SparseRips.OrderFree

/-!
# Order-free sparse Rips fixtures

Three points of the plane `ℝ × ℝ`, a type with no linear order instance, form a finite metric
space `TriPt`.  For `η = 1/3` the order-free sparse Rips bounds hold with the factor
`log((1−2η)⁻¹)`: the module bound over `ZMod 3` in every degree, and the log-diagram bound over
any field in every positive degree.
-/

namespace TDA.Filtration.SparseRips.OrderFreeExamples

open TDA.Simplicial TDA.Filtration TDA.Persistence TDA.Filtration.SparseRips

noncomputable section

open Classical in
/-- The points `(0, 0)`, `(1, 0)` and `(0, 1)` of the plane. -/
def triPts : Finset (ℝ × ℝ) := {(0, 0), (1, 0), (0, 1)}

/-- The three points as a finite metric space with the sup metric of `ℝ × ℝ`. -/
abbrev TriPt : Type := triPts

/-- The point `(0, 0)` as the initial vertex of the greedy net. -/
def triSeed : TriPt := ⟨(0, 0), by classical simp [triPts]⟩

/-- The order-free module bound on `TriPt` over `ZMod 3` for `η = 1/3`. -/
theorem triPt_sparseRipsLogDistanceOrderFree_le (n : ℕ) :
    realInterleavingDistance
      (simplicialHomologyPModuleOrderFree (ZMod 3)
        (Filtration.reindex expHom (sparseFiltration triSeed (1 / 3))) n)
      (simplicialHomologyPModuleOrderFree (ZMod 3)
        (Filtration.reindex expHom (Rips.filter (V := TriPt) inferInstance).sublevelFiltration)
        n) ≤
      ENNReal.ofReal (Real.log (approximationFactor (1 / 3))) :=
  sparseRipsLogDistanceOrderFree_le (ZMod 3) triSeed (by norm_num) le_rfl n

/-- The order-free log-diagram bound on `TriPt` for `η = 1/3`, over any field in universe `0`
and every degree `n ≥ 1`. -/
theorem triPt_sparseLogDiagramOrderFree_bottleneck_le (k : Type) [Field k] {n : ℕ}
    (hn : 1 ≤ n) :
    bottleneck (logDgmOrderFree k (sparseFilter triSeed (1 / 3)) n)
      (logDgmOrderFree k (Rips.filter (V := TriPt) inferInstance) n) ≤
        ENNReal.ofReal (Real.log (approximationFactor (1 / 3))) :=
  sparseLogDiagramOrderFree_bottleneck_le k triSeed (by norm_num) le_rfl hn

end

end TDA.Filtration.SparseRips.OrderFreeExamples
