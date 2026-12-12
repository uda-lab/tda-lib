import TDA.Simplicial.UniformThresholdComponents
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Order.Interval.Set.ProjIcc

set_option autoImplicit false

/-!
# Expected minimum spanning tree weight and finite H₀ persistence under uniform weights

Let `G` be a connected finite simple graph whose edges carry independent uniform `[0,1]`
weights, modelled by `uniformWeightMeasure G.edgeSet` on `G.edgeSet → ℝ`. The expected
weight of Kruskal's minimum spanning tree is the integral over the threshold `p ∈ [0,1]`
of the expected number of connected components of the threshold graph minus one, and equals
the rational `componentCountOracle G`. The expected sum of the finite degree-zero lifetimes
of the edge-weight filtration, evaluated on the weights clamped to `[0,1]` (which agree with
the sampled weights almost surely), has the same value.
-/

universe u

namespace TDA.Simplicial.Graph

open MeasureTheory TDA.Filtration TDA.Persistence

/-- Clamp every coordinate of a real weight function to `[0,1]`, by `Set.projIcc`. -/
noncomputable def clampUnitWeight {E : Type*} (ω : E → ℝ) : E → ℝ :=
  fun e => (Set.projIcc (0 : ℝ) 1 zero_le_one (ω e) : ℝ)

/-- Clamped weights are nonnegative. -/
theorem clampUnitWeight_nonneg {E : Type*} (ω : E → ℝ) (e : E) : 0 ≤ clampUnitWeight ω e :=
  (Set.projIcc (0 : ℝ) 1 zero_le_one (ω e)).2.1

/-- Clamped weights are at most one. -/
theorem clampUnitWeight_le_one {E : Type*} (ω : E → ℝ) (e : E) : clampUnitWeight ω e ≤ 1 :=
  (Set.projIcc (0 : ℝ) 1 zero_le_one (ω e)).2.2

/-- Clamping does not change a weight function with all values in `[0,1]`. -/
theorem clampUnitWeight_eq_self {E : Type*} {ω : E → ℝ}
    (hω : ∀ e, ω e ∈ Set.Icc (0 : ℝ) 1) : clampUnitWeight ω = ω := by
  funext e
  rw [clampUnitWeight, Set.projIcc_of_mem zero_le_one (hω e)]

/-- Under independent uniform `[0,1]` weights, the clamped weight function equals the
sampled weight function almost surely. -/
theorem ae_clampUnitWeight_eq_self {E : Type*} [Fintype E] :
    ∀ᵐ ω ∂uniformWeightMeasure E, clampUnitWeight ω = ω := by
  filter_upwards [ae_uniformWeightMeasure_mem_Icc] with ω hω
  exact clampUnitWeight_eq_self hω

variable {V : Type u} [Fintype V]

private theorem ae_intervalIntegral_thresholdComponentExcess_eq_mst_weight (G : SimpleGraph V)
    [Fintype G.edgeSet] (hG : G.Connected) :
    ∀ᵐ ω ∂uniformWeightMeasure G.edgeSet,
      (∫ p in (0 : ℝ)..1, thresholdComponentExcess G ω p) =
        spanningTreeWeight G ω (kruskalGraph G ω) := by
  filter_upwards [ae_uniformWeightMeasure_mem_Icc] with ω hω
  exact intervalIntegral_thresholdComponentExcess_eq_mst_weight G ω hG hω

/-- For a connected finite graph with independent uniform `[0,1]` edge weights, the weight
of Kruskal's minimum spanning tree is integrable. -/
theorem integrable_mst_weight (G : SimpleGraph V) [Fintype G.edgeSet] (hG : G.Connected) :
    Integrable (fun ω : G.edgeSet → ℝ => spanningTreeWeight G ω (kruskalGraph G ω))
      (uniformWeightMeasure G.edgeSet) := by
  have : Nonempty V := hG.nonempty
  refine (integrable_thresholdComponentExcess G).integral_prod_left.congr ?_
  filter_upwards [ae_intervalIntegral_thresholdComponentExcess_eq_mst_weight G hG] with ω hω
  rw [← hω, intervalIntegral.integral_of_le zero_le_one]

/-- For a connected finite graph with independent uniform `[0,1]` edge weights, the expected
weight of Kruskal's minimum spanning tree is the integral over the threshold `p ∈ [0,1]` of
the expected number of connected components of the threshold graph (edges of weight `≤ p`)
minus one. -/
theorem integral_mst_weight_eq_integral_thresholdComponentExcess (G : SimpleGraph V)
    [Fintype G.edgeSet] (hG : G.Connected) :
    (∫ ω, spanningTreeWeight G ω (kruskalGraph G ω) ∂uniformWeightMeasure G.edgeSet) =
      ∫ p in (0 : ℝ)..1,
        ∫ ω, thresholdComponentExcess G ω p ∂uniformWeightMeasure G.edgeSet := by
  have : Nonempty V := hG.nonempty
  rw [intervalIntegral_integral_swap (f := fun p ω => thresholdComponentExcess G ω p)]
  · exact (integral_congr_ae (ae_intervalIntegral_thresholdComponentExcess_eq_mst_weight G hG)).symm
  · rw [Set.uIoc_of_le zero_le_one]
    exact (integrable_thresholdComponentExcess G).swap

/-- For a connected finite graph with independent uniform `[0,1]` edge weights, the expected
weight of Kruskal's minimum spanning tree is the rational component-count oracle. -/
theorem integral_mst_weight_eq_componentCountOracle (G : SimpleGraph V)
    [Fintype G.edgeSet] (hG : G.Connected) :
    let _ : Nonempty V := hG.nonempty
    (∫ ω, spanningTreeWeight G ω (kruskalGraph G ω) ∂uniformWeightMeasure G.edgeSet) =
      (componentCountOracle G : ℝ) := by
  dsimp only
  let _ : Nonempty V := hG.nonempty
  rw [integral_mst_weight_eq_integral_thresholdComponentExcess G hG,
    ← componentCountPolynomial_integral_eq_oracle G]
  refine intervalIntegral.integral_congr fun p hp => ?_
  rw [Set.uIcc_of_le zero_le_one] at hp
  exact integral_thresholdComponentExcess_eq_eval_componentCountPolynomial G hp

variable (k : Type u) [Field k] [LinearOrder V]

private theorem ae_totalPersistence_one_eq_mst_weight (G : SimpleGraph V) [Fintype G.edgeSet]
    [Fintype (TDA.Simplicial.TotalFace (complex G))] (hG : G.Connected) :
    ∀ᵐ ω ∂uniformWeightMeasure G.edgeSet,
      Diagram.totalPersistence 1
          (dgm k (edgeSetWeightFilter G (clampUnitWeight ω) (clampUnitWeight_nonneg ω)) 0) =
        spanningTreeWeight G ω (kruskalGraph G ω) := by
  filter_upwards [ae_clampUnitWeight_eq_self] with ω hω
  rw [totalPersistence_one_eq_mst_weight k G _ hG, hω]

/-- For a connected finite graph with independent uniform `[0,1]` edge weights and all
vertices born at zero, the sum of the finite degree-zero lifetimes of the edge-weight
filtration on the weights clamped to `[0,1]` is integrable. -/
theorem integrable_totalPersistence_one (G : SimpleGraph V) [Fintype G.edgeSet]
    [Fintype (TDA.Simplicial.TotalFace (complex G))] (hG : G.Connected) :
    Integrable (fun ω : G.edgeSet → ℝ => Diagram.totalPersistence 1
        (dgm k (edgeSetWeightFilter G (clampUnitWeight ω) (clampUnitWeight_nonneg ω)) 0))
      (uniformWeightMeasure G.edgeSet) :=
  (integrable_mst_weight G hG).congr
    ((ae_totalPersistence_one_eq_mst_weight k G hG).mono fun _ h => h.symm)

/-- For a connected finite graph with independent uniform `[0,1]` edge weights and all
vertices born at zero, the expected sum of the finite degree-zero lifetimes over a field is
the rational component-count oracle. The edge-weight filtration is evaluated on the weights
clamped to `[0,1]`, which equal the sampled weights almost surely
(`ae_clampUnitWeight_eq_self`). -/
theorem integral_totalPersistence_one_eq_componentCountOracle
    (G : SimpleGraph V) [Fintype G.edgeSet]
    [Fintype (TDA.Simplicial.TotalFace (complex G))] (hG : G.Connected) :
    let _ : Nonempty V := hG.nonempty
    (∫ ω, Diagram.totalPersistence 1
        (dgm k (edgeSetWeightFilter G (clampUnitWeight ω) (clampUnitWeight_nonneg ω)) 0)
      ∂uniformWeightMeasure G.edgeSet) = (componentCountOracle G : ℝ) := by
  dsimp only
  let _ : Nonempty V := hG.nonempty
  rw [← integral_mst_weight_eq_componentCountOracle G hG]
  exact integral_congr_ae (ae_totalPersistence_one_eq_mst_weight k G hG)

end TDA.Simplicial.Graph
