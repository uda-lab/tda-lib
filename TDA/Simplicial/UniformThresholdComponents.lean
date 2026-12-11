import TDA.Simplicial.GraphComponentCountPolynomial
import TDA.Simplicial.GraphKruskalIntegral
import TDA.Simplicial.UniformThresholdPattern
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Prod

set_option autoImplicit false

/-!
# Component counts of threshold graphs under independent uniform edge weights

For a finite simple graph `G` and real edge weights `w`, the threshold graph at `p` is the
spanning subgraph on the threshold edge pattern `{e | w e ≤ p}`, so
`thresholdComponentExcess G w p` (its number of connected components minus one) is a function
of that pattern and is jointly measurable in `(w, p)`. Under `uniformWeightMeasure G.edgeSet`
it is integrable jointly with the threshold, and its expectation at a fixed `p ∈ [0,1]` is
the value at `p` of `componentCountPolynomial G`.
-/

universe u

namespace TDA.Simplicial.Graph

open MeasureTheory

variable {V : Type u}

/-- The threshold graph at `p` is the spanning subgraph on the threshold edge pattern
`{e | w e ≤ p}`, isolated vertices included. -/
theorem weightThresholdGraph_eq_acceptedGraph_thresholdEdgePattern (G : SimpleGraph V)
    [Fintype G.edgeSet] (w : G.edgeSet → ℝ) (p : ℝ) :
    weightThresholdGraph G w p = acceptedGraph G (thresholdEdgePattern w p) :=
  weightThresholdGraph_eq_acceptedGraph_filter G w p (thresholdEdgePattern w p)
    fun e => mem_thresholdEdgePattern w p e

/-- The threshold component excess is the component-count contribution of the spanning
subgraph on the threshold edge pattern `{e | w e ≤ p}`. -/
theorem thresholdComponentExcess_eq_componentCountContribution [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [Fintype G.edgeSet] (w : G.edgeSet → ℝ) (p : ℝ) :
    thresholdComponentExcess G w p =
      (componentCountContribution G (thresholdEdgePattern w p) : ℝ) := by
  rw [thresholdComponentExcess, weightThresholdGraph_eq_acceptedGraph_thresholdEdgePattern,
    componentCountContribution]
  push_cast
  rfl

private theorem measurable_comp_thresholdEdgePattern {E : Type*} [Fintype E]
    (c : Finset E → ℝ) :
    Measurable fun z : (E → ℝ) × ℝ => c (thresholdEdgePattern z.1 z.2) := by
  let _ : MeasurableSpace (Finset E) := ⊤
  have hpattern : Measurable fun z : (E → ℝ) × ℝ => thresholdEdgePattern z.1 z.2 :=
    measurable_to_countable' fun A => measurableSet_thresholdEdgePattern_prod A
  exact measurable_from_top.comp hpattern

/-- The threshold component excess is jointly measurable in the edge weights and the
threshold. -/
theorem measurable_thresholdComponentExcess [Finite V] (G : SimpleGraph V) :
    Measurable fun z : (G.edgeSet → ℝ) × ℝ => thresholdComponentExcess G z.1 z.2 := by
  let _ : Fintype G.edgeSet := Fintype.ofFinite _
  simp_rw [thresholdComponentExcess,
    weightThresholdGraph_eq_acceptedGraph_thresholdEdgePattern]
  exact measurable_comp_thresholdEdgePattern fun A =>
    (Nat.card (acceptedGraph G A).ConnectedComponent : ℝ) - 1

/-- The threshold component excess is integrable for the product of the independent uniform
`[0,1]` edge-weight law and Lebesgue measure restricted to the thresholds `Set.Ioc 0 1`:
it is measurable with values in `[0, |V| - 1]` on a finite measure space. -/
theorem integrable_thresholdComponentExcess [Finite V] [Nonempty V] (G : SimpleGraph V)
    [Fintype G.edgeSet] :
    Integrable (fun z : (G.edgeSet → ℝ) × ℝ => thresholdComponentExcess G z.1 z.2)
      ((uniformWeightMeasure G.edgeSet).prod (volume.restrict (Set.Ioc (0 : ℝ) 1))) := by
  refine Integrable.of_bound (measurable_thresholdComponentExcess G).aestronglyMeasurable
    ((Nat.card V : ℝ) - 1) (Filter.Eventually.of_forall fun z => ?_)
  rw [Real.norm_of_nonneg (thresholdComponentExcess_nonneg G z.1 z.2)]
  exact thresholdComponentExcess_le G z.1 z.2

/-- The expected threshold component excess under independent uniform edge weights is
interval integrable on each subinterval of `[0,1]`. -/
theorem intervalIntegrable_integral_thresholdComponentExcess [Finite V] [Nonempty V]
    (G : SimpleGraph V) [Fintype G.edgeSet] {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    IntervalIntegrable (fun p =>
      ∫ ω, thresholdComponentExcess G ω p ∂uniformWeightMeasure G.edgeSet) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  have h : IntegrableOn (fun p => ∫ ω,
      thresholdComponentExcess G ω p ∂uniformWeightMeasure G.edgeSet)
      (Set.Ioc (0 : ℝ) 1) volume :=
    (integrable_thresholdComponentExcess G).swap.integral_prod_left
  exact h.mono_set (Set.Ioc_subset_Ioc ha hb)

/-- At a fixed threshold `p ∈ [0,1]` (endpoints included), the expectation of the threshold
component excess under independent uniform `[0,1]` edge weights is the value at `p` of the
component-count polynomial, that is, the sum over edge subsets `A` of
`componentCountContribution G A * p ^ |A| * (1 - p) ^ (|E| - |A|)`. -/
theorem integral_thresholdComponentExcess_eq_eval_componentCountPolynomial [Fintype V]
    [Nonempty V] (G : SimpleGraph V) [Fintype G.edgeSet] {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    (∫ ω, thresholdComponentExcess G ω p ∂uniformWeightMeasure G.edgeSet) =
      Polynomial.eval₂ (algebraMap ℚ ℝ) p (componentCountPolynomial G) := by
  classical
  have hsum : (fun ω : G.edgeSet → ℝ => thresholdComponentExcess G ω p) = fun ω =>
      ∑ A : Finset G.edgeSet, (componentCountContribution G A : ℝ) *
        Set.indicator {ω | thresholdEdgePattern ω p = A} 1 ω := by
    funext ω
    rw [thresholdComponentExcess_eq_componentCountContribution]
    simp [Set.indicator_apply]
  rw [hsum, integral_finsetSum]
  · simp_rw [integral_const_mul,
      integral_indicator_one (measurableSet_thresholdEdgePattern _ p),
      uniformWeightMeasure_real_thresholdEdgePattern _ hp, componentCountPolynomial_eval,
      Nat.card_eq_fintype_card]
    exact Finset.sum_congr (Finset.ext fun A => by simp) fun A _ => by congr!
  · intro A _
    exact ((integrable_const (1 : ℝ)).indicator
      (measurableSet_thresholdEdgePattern A p)).const_mul _

end TDA.Simplicial.Graph
