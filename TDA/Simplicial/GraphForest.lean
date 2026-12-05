import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Combinatorics.SimpleGraph.Finite

set_option autoImplicit false

namespace SimpleGraph

variable {V : Type*} {F : SimpleGraph V}

private noncomputable def edgePartitionEquiv :
    (Σ c : F.ConnectedComponent, c.toSimpleGraph.edgeSet) ≃ F.edgeSet :=
  (Equiv.sigmaFiberFromRel F.symm (f := F.connectedComponentMk)
    (fun _ _ h => ConnectedComponent.connectedComponentMk_eq_of_adj h)).symm

private def supportPartitionEquiv :
    (Σ c : F.ConnectedComponent, c.supp) ≃ V :=
  Equiv.sigmaFiberEquiv F.connectedComponentMk

private def componentSupportEquiv (c : F.ConnectedComponent) : c ≃ c.supp where
  toFun v := ⟨v.val, v.property⟩
  invFun v := ⟨v.val, v.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- For a finite forest, edges plus connected components equal vertices. -/
theorem IsAcyclic.card_edgeSet_add_card_connectedComponent [Finite V]
    (hF : F.IsAcyclic) :
    Nat.card F.edgeSet + Nat.card F.ConnectedComponent = Nat.card V := by
  classical
  letI : Fintype V := Fintype.ofFinite V
  have hEdges : Nat.card F.edgeSet =
      ∑ c : F.ConnectedComponent, Nat.card c.toSimpleGraph.edgeSet := by
    calc
      Nat.card F.edgeSet = Nat.card (Σ c : F.ConnectedComponent, c.toSimpleGraph.edgeSet) :=
        Nat.card_congr edgePartitionEquiv.symm
      _ = ∑ c : F.ConnectedComponent, Nat.card c.toSimpleGraph.edgeSet := Nat.card_sigma
  have hVertices :
      (∑ c : F.ConnectedComponent, Nat.card c.supp) = Nat.card V := by
    calc
      (∑ c : F.ConnectedComponent, Nat.card c.supp) =
          Nat.card (Σ c : F.ConnectedComponent, c.supp) := Nat.card_sigma.symm
      _ = Nat.card V := Nat.card_congr supportPartitionEquiv
  have hTree (c : F.ConnectedComponent) :
      Nat.card c.toSimpleGraph.edgeSet + 1 = Nat.card c := by
    simpa only [Nat.card_eq_fintype_card, edgeFinset_card] using
      (hF.isTree_connectedComponent c).card_edgeFinset
  have hTreeSupport (c : F.ConnectedComponent) :
      Nat.card c.toSimpleGraph.edgeSet + 1 = Nat.card c.supp := by
    exact (hTree c).trans (Nat.card_congr (componentSupportEquiv c))
  calc
    Nat.card F.edgeSet + Nat.card F.ConnectedComponent =
        (∑ c : F.ConnectedComponent, Nat.card c.toSimpleGraph.edgeSet) +
          (∑ c : F.ConnectedComponent, 1) := by
      rw [hEdges]
      simp [Nat.card_eq_fintype_card]
    _ = ∑ c : F.ConnectedComponent,
          (Nat.card c.toSimpleGraph.edgeSet + 1) := by
      rw [← Finset.sum_add_distrib]
    _ = ∑ c : F.ConnectedComponent, Nat.card c.supp := by
      apply Finset.sum_congr rfl
      intro c _
      exact hTreeSupport c
    _ = Nat.card V := hVertices

end SimpleGraph
