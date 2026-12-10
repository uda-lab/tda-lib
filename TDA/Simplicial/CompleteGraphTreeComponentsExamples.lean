import TDA.Simplicial.CompleteGraphTreeComponents
import TDA.Simplicial.GraphComponentCountExamples

set_option autoImplicit false

namespace TDA.Simplicial.Graph.Examples

open MeasureTheory

/-- On the complete graph on one vertex, which has no edges, the expected number of one-vertex
components of the threshold graph is `1` at every threshold `p ∈ [0,1]`: all exponents of the
closed form are zero. -/
theorem integral_treeComponentCountOfSize_one_completeGraph_fin_one
    [Fintype (⊤ : SimpleGraph (Fin 1)).edgeSet] {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    ∫ ω, (treeComponentCountOfSize (weightThresholdGraph (⊤ : SimpleGraph (Fin 1)) ω p) 1 : ℝ)
        ∂uniformWeightMeasure (⊤ : SimpleGraph (Fin 1)).edgeSet = 1 := by
  rw [integral_treeComponentCountOfSize_weightThresholdGraph_top le_rfl hp,
    Fintype.card_fin, expectedTreeComponentCount_one_one]

/-- On the complete graph on two vertices with independent uniform `[0,1]` edge weights, the
expected number of two-vertex tree components of the threshold graph at `p ∈ [0,1]` is `p`:
the two vertices form a tree component exactly when the single edge has weight `≤ p`. -/
theorem integral_treeComponentCountOfSize_two_completeGraph_fin_two
    [Fintype (⊤ : SimpleGraph (Fin 2)).edgeSet] {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    ∫ ω, (treeComponentCountOfSize (weightThresholdGraph (⊤ : SimpleGraph (Fin 2)) ω p) 2 : ℝ)
        ∂uniformWeightMeasure (⊤ : SimpleGraph (Fin 2)).edgeSet = p := by
  rw [integral_treeComponentCountOfSize_weightThresholdGraph_top (by norm_num) hp,
    Fintype.card_fin, expectedTreeComponentCount_self]
  norm_num [Nat.choose]

/-- On the complete graph on two vertices with independent uniform `[0,1]` edge weights, the
expected number of one-vertex components (isolated vertices) of the threshold graph at
`p ∈ [0,1]` is `2 * (1 - p)`: both vertices are isolated exactly when the single edge has
weight `> p`. -/
theorem integral_treeComponentCountOfSize_one_completeGraph_fin_two
    [Fintype (⊤ : SimpleGraph (Fin 2)).edgeSet] {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    ∫ ω, (treeComponentCountOfSize (weightThresholdGraph (⊤ : SimpleGraph (Fin 2)) ω p) 1 : ℝ)
        ∂uniformWeightMeasure (⊤ : SimpleGraph (Fin 2)).edgeSet = 2 * (1 - p) := by
  rw [integral_treeComponentCountOfSize_weightThresholdGraph_top (by norm_num) hp,
    Fintype.card_fin, expectedTreeComponentCount_one]
  norm_num

/-- On the complete graph on three vertices with independent uniform `[0,1]` edge weights, the
expected number of three-vertex tree components of the threshold graph at `p ∈ [0,1]` is
`3 * p ^ 2 * (1 - p)`: exactly two of the three edges have weight `≤ p`, in one of three
ways. -/
theorem integral_treeComponentCountOfSize_three_completeGraph_fin_three
    [Fintype (⊤ : SimpleGraph (Fin 3)).edgeSet] {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    ∫ ω, (treeComponentCountOfSize (weightThresholdGraph (⊤ : SimpleGraph (Fin 3)) ω p) 3 : ℝ)
        ∂uniformWeightMeasure (⊤ : SimpleGraph (Fin 3)).edgeSet = 3 * p ^ 2 * (1 - p) := by
  rw [integral_treeComponentCountOfSize_weightThresholdGraph_top (by norm_num) hp,
    Fintype.card_fin, expectedTreeComponentCount_self]
  norm_num [Nat.choose]
  ring

/-- The complete graph on one vertex has a single component, which is a tree, at every
threshold, so its component-count oracle `0` is `I₁,₁ - 1`. The two sides are computed
independently: `componentCountOracle_completeGraph_fin_one` and
`integratedTreeComponentCount_one_one`. -/
example : (componentCountOracle (⊤ : SimpleGraph (Fin 1)) : ℝ) =
    integratedTreeComponentCount 1 1 - 1 := by
  rw [componentCountOracle_completeGraph_fin_one, integratedTreeComponentCount_one_one]
  norm_num

/-- Every connected component of a graph on two vertices is a tree, so the component-count
oracle `1 / 2` of the complete graph on two vertices is `I₂,₁ + I₂,₂ - 1`. The two sides are
computed independently: `componentCountOracle_completeGraph_fin_two`, and
`integratedTreeComponentCount_two_one` with `integratedTreeComponentCount_two_two`. -/
example : (componentCountOracle (⊤ : SimpleGraph (Fin 2)) : ℝ) =
    integratedTreeComponentCount 2 1 + integratedTreeComponentCount 2 2 - 1 := by
  rw [componentCountOracle_completeGraph_fin_two, integratedTreeComponentCount_two_one,
    integratedTreeComponentCount_two_two]
  norm_num

end TDA.Simplicial.Graph.Examples
