import TDA.Simplicial.GraphComponentCountPolynomial
import TDA.Simplicial.GraphKruskalBarcode
import Mathlib.Data.Nat.Choose.Sum

set_option autoImplicit false

namespace TDA.Simplicial.Graph.Examples

/-- Every proper edge subset is a forest when the complete graph has at most three edges. -/
private theorem completeGraph_oracle_of_le_three_edges (n : ℕ) [NeZero n]
    (hsmall : n.choose 2 ≤ 3) :
    componentCountOracle (⊤ : SimpleGraph (Fin n)) =
      let m := n.choose 2
      ∑ j ∈ Finset.range (m + 1), m.choose j •
        ((if j = m then 0 else (n : ℚ) - j - 1) / (((m + 1 : ℕ) : ℚ) * m.choose j)) := by
  classical
  let G : SimpleGraph (Fin n) := ⊤
  let S : Finset G.edgeSet := Finset.univ
  have hm : Nat.card G.edgeSet = n.choose 2 := by
    change Nat.card (⊤ : SimpleGraph (Fin n)).edgeSet = _
    let _ : Fintype (⊤ : SimpleGraph (Fin n)).edgeSet :=
      SimpleGraph.fintypeEdgeSet (⊤ : SimpleGraph (Fin n))
    rw [Nat.card_eq_fintype_card, SimpleGraph.card_edgeSet,
      SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
  have hS : S.card = n.choose 2 := by
    simpa only [S, Finset.card_univ, Nat.card_eq_fintype_card] using hm
  have contribution (A : Finset G.edgeSet) :
      componentCountContribution G A =
        if A.card = n.choose 2 then 0 else (n : ℚ) - A.card - 1 := by
    unfold componentCountContribution
    split_ifs with hfull
    · have hall : A = S :=
        Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by omega)
      have hgraph : acceptedGraph G S = G := by
        apply le_antisymm (acceptedGraph_le _ _)
        intro x y hxy
        exact (acceptedGraph_adj_iff G S x y).2
          ⟨⟨_, G.mem_edgeSet.mpr hxy⟩, Finset.mem_univ _, rfl⟩
      rw [hall, hgraph, connectedComponentNatCardEqOne _ SimpleGraph.connected_top]
      norm_num
    · have hlt : A.card < 3 := by
        have := Finset.card_le_card (Finset.subset_univ A)
        change A.card ≤ S.card at this
        omega
      let H := acceptedGraph G A
      have hcard : Nat.card H.edgeSet = A.card := acceptedGraph_card_edgeSet _ _
      have hforest : H.IsAcyclic := by
        intro v w hw
        have hlen := hw.isTrail.length_le_card_edgeFinset
        rw [SimpleGraph.edgeFinset_card, ← Nat.card_eq_fintype_card, hcard] at hlen
        exact (not_le_of_gt hlt) (hw.three_le_length.trans hlen)
      have hcount := hforest.card_edgeSet_add_card_connectedComponent
      rw [hcard, Nat.card_fin] at hcount
      change (Nat.card H.ConnectedComponent : ℚ) - 1 = _
      have heq : (A.card : ℚ) + (Nat.card H.ConnectedComponent : ℚ) = n := by
        exact_mod_cast hcount
      linarith
  change componentCountOracle G = _
  unfold componentCountOracle
  simp_rw [contribution, hm]
  convert Finset.sum_powerset_apply_card
    (fun j => (if j = n.choose 2 then (0 : ℚ) else (n : ℚ) - j - 1) /
      (((n.choose 2 + 1 : ℕ) : ℚ) * (n.choose 2).choose j)) (x := S) using 1
  rw [hS]

/-- The complete graph on one vertex has oracle zero. -/
theorem componentCountOracle_completeGraph_fin_one :
    componentCountOracle (⊤ : SimpleGraph (Fin 1)) = 0 := by
  rw [completeGraph_oracle_of_le_three_edges 1 (by decide)]
  norm_num [Finset.sum_range_succ, Nat.choose, nsmul_eq_mul]

/-- The complete graph on two vertices has oracle one half. -/
theorem componentCountOracle_completeGraph_fin_two :
    componentCountOracle (⊤ : SimpleGraph (Fin 2)) = 1 / 2 := by
  rw [completeGraph_oracle_of_le_three_edges 2 (by decide)]
  norm_num [Finset.sum_range_succ, Nat.choose, nsmul_eq_mul]

/-- The complete graph on three vertices has oracle three quarters. -/
theorem componentCountOracle_completeGraph_fin_three :
    componentCountOracle (⊤ : SimpleGraph (Fin 3)) = 3 / 4 := by
  rw [completeGraph_oracle_of_le_three_edges 3 (by decide)]
  norm_num [Finset.sum_range_succ, Nat.choose, nsmul_eq_mul]

end TDA.Simplicial.Graph.Examples
