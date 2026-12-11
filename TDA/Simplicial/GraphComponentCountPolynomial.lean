import TDA.Simplicial.BernsteinIntegral
import TDA.Simplicial.GraphKruskal
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

set_option autoImplicit false

universe u

namespace TDA.Simplicial.Graph

variable {V : Type u}

private noncomputable local instance edgeSetFintype [Fintype V] (G : SimpleGraph V) :
    Fintype G.edgeSet := Fintype.ofFinite G.edgeSet

/-- The component-count contribution of the spanning subgraph on an edge subset.

`acceptedGraph` keeps the full vertex set, including isolated vertices. -/
noncomputable def componentCountContribution [Fintype V] [Nonempty V]
    (G : SimpleGraph V) (A : Finset G.edgeSet) : ℚ :=
  (Nat.card (acceptedGraph G A).ConnectedComponent : ℚ) - 1

/-- The rational polynomial formed from the contributions of all spanning edge subsets.

The `A`-term is `componentCountContribution G A` times
`X ^ A.card * (1 - X) ^ (Nat.card G.edgeSet - A.card)`. -/
noncomputable def componentCountPolynomial [Fintype V] [Nonempty V]
    (G : SimpleGraph V) : Polynomial ℚ := by
  classical
  exact ∑ A ∈ (Finset.univ : Finset G.edgeSet).powerset,
    Polynomial.C (componentCountContribution G A) *
      (Polynomial.X ^ A.card *
        (1 - Polynomial.X) ^ (Nat.card G.edgeSet - A.card))

/-- The exact rational average of the component-count means across all edge-count layers. -/
noncomputable def componentCountOracle [Fintype V] [Nonempty V]
    (G : SimpleGraph V) : ℚ := by
  classical
  exact ∑ A ∈ (Finset.univ : Finset G.edgeSet).powerset,
    componentCountContribution G A /
      (((Nat.card G.edgeSet + 1 : ℕ) : ℚ) *
        (Nat.choose (Nat.card G.edgeSet) A.card : ℚ))

/-- The sum of component-count contributions over edge subsets of cardinality `j`. -/
noncomputable def componentCountLayerTotal [Fintype V] [Nonempty V]
    (G : SimpleGraph V) (j : ℕ) : ℚ := by
  classical
  exact ∑ A ∈ (Finset.univ : Finset G.edgeSet).powersetCard j,
    componentCountContribution G A

/-- For `j ≤ |G.edgeSet|`, the mean contribution among spanning subgraphs with `j` edges. -/
noncomputable def componentCountLayerMean [Fintype V] [Nonempty V]
    (G : SimpleGraph V) (j : ℕ) : ℚ :=
  componentCountLayerTotal G j /
    (Nat.choose (Nat.card G.edgeSet) j : ℚ)

/-- Evaluating the polynomial gives the finite weighted sum over spanning subgraphs. -/
theorem componentCountPolynomial_eval [Fintype V] [Nonempty V]
    (G : SimpleGraph V) (p : ℝ) :
    Polynomial.eval₂ (algebraMap ℚ ℝ) p (componentCountPolynomial G) =
      ∑ A ∈ (Finset.univ : Finset G.edgeSet).powerset,
        (componentCountContribution G A : ℝ) *
          (p ^ A.card * (1 - p) ^ (Nat.card G.edgeSet - A.card)) := by
  classical
  simp [componentCountPolynomial, componentCountContribution,
    Polynomial.eval₂_finsetSum]

/-- The real evaluation formula using the caller's finite enumeration of the edge set. -/
theorem componentCountPolynomial_eval_of_fintype [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [Fintype G.edgeSet] (p : ℝ) :
    Polynomial.eval₂ (algebraMap ℚ ℝ) p (componentCountPolynomial G) =
      ∑ A ∈ (Finset.univ : Finset G.edgeSet).powerset,
        (componentCountContribution G A : ℝ) *
          (p ^ A.card * (1 - p) ^ (Nat.card G.edgeSet - A.card)) := by
  have huniv : @Finset.univ G.edgeSet (edgeSetFintype G) =
      (Finset.univ : Finset G.edgeSet) := Finset.ext fun e => by simp
  rw [componentCountPolynomial_eval, huniv]

/-- The interval integral of the component-count polynomial is its exact rational oracle. -/
theorem componentCountPolynomial_integral_eq_oracle [Fintype V] [Nonempty V]
    (G : SimpleGraph V) :
    (∫ p : ℝ in 0..1,
      Polynomial.eval₂ (algebraMap ℚ ℝ) p (componentCountPolynomial G)) =
      (componentCountOracle G : ℝ) := by
  classical
  simp_rw [componentCountPolynomial_eval]
  rw [intervalIntegral.integral_finsetSum]
  · unfold componentCountOracle
    push_cast
    refine Finset.sum_congr rfl fun A _ => ?_
    have hA : A.card ≤ Nat.card G.edgeSet := by
      simpa only [Nat.card_eq_fintype_card] using A.card_le_univ
    rw [intervalIntegral.integral_const_mul, integral_pow_mul_one_sub_pow _ _ hA]
    ring
  · intro A _
    exact Continuous.intervalIntegrable (by fun_prop) _ _

/-- The oracle is the uniform average of the normalized equal-edge-count layer means. -/
theorem componentCountOracle_eq_sum_layerMeans [Fintype V] [Nonempty V]
    (G : SimpleGraph V) :
    componentCountOracle G =
      ∑ j ∈ Finset.range (Nat.card G.edgeSet + 1),
        componentCountLayerMean G j /
          ((Nat.card G.edgeSet + 1 : ℕ) : ℚ) := by
  classical
  rw [componentCountOracle, Finset.sum_powerset, Finset.card_univ, ← Nat.card_eq_fintype_card]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold componentCountLayerMean componentCountLayerTotal
  simp only [div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun A hA => ?_
  rw [(Finset.mem_powersetCard.mp hA).2]
  simp only [mul_inv_rev, mul_assoc]

private theorem acceptedGraph_empty_eq_bot [Fintype V] (G : SimpleGraph V) :
    acceptedGraph G (∅ : Finset G.edgeSet) = ⊥ := by
  classical
  ext x y
  rw [acceptedGraph_adj_iff]
  simp

private theorem natCard_bot_connectedComponent [Finite V] :
    Nat.card (⊥ : SimpleGraph V).ConnectedComponent = Nat.card V := by
  have hforest : (⊥ : SimpleGraph V).IsAcyclic := SimpleGraph.isAcyclic_bot
  simpa using hforest.card_edgeSet_add_card_connectedComponent

/-- With no edges, the oracle is the vertex count minus one, including disconnected graphs. -/
theorem componentCountOracle_of_card_edgeSet_eq_zero
    [Fintype V] [Nonempty V] (G : SimpleGraph V)
    (hm : Nat.card G.edgeSet = 0) :
    componentCountOracle G = (Nat.card V : ℚ) - 1 := by
  classical
  have hm' : Fintype.card G.edgeSet = 0 := by
    simpa [Nat.card_eq_fintype_card] using hm
  have hncard : G.edgeSet.ncard = 0 := by
    rw [← Nat.card_coe_set_eq G.edgeSet]
    exact hm
  have huniv : (Finset.univ : Finset G.edgeSet) = ∅ := by
    apply Finset.card_eq_zero.mp
    simp [hm']
  rw [componentCountOracle, huniv]
  simp only [Finset.powerset_empty, Finset.sum_singleton]
  rw [componentCountContribution, acceptedGraph_empty_eq_bot,
    natCard_bot_connectedComponent]
  simp [hncard]

end TDA.Simplicial.Graph
