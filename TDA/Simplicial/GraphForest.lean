import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Combinatorics.SimpleGraph.Finite

set_option autoImplicit false

namespace SimpleGraph

variable {V : Type*} {F : SimpleGraph V}

private noncomputable def componentOfEdge (e : F.edgeSet) : F.ConnectedComponent :=
  F.connectedComponentMk e.val.out.1

private lemma edge_adj_out (e : F.edgeSet) : F.Adj e.val.out.1 e.val.out.2 := by
  have he := e.property
  rw [← Sym2.mk_fst_out_snd_out e.val] at he
  simpa only [mem_edgeSet] using he

private lemma edge_endpoint_mem_component (e : F.edgeSet) {v : V} (hv : v ∈ e.val) :
    v ∈ (componentOfEdge (F := F) e).supp := by
  rw [ConnectedComponent.mem_supp_iff]
  rw [← Sym2.mk_fst_out_snd_out e.val] at hv
  simp only [Sym2.mem_iff] at hv
  rcases hv with h | h
  · subst v
    change F.connectedComponentMk e.val.out.1 = F.connectedComponentMk e.val.out.1
    rfl
  · rw [h]
    exact (ConnectedComponent.connectedComponentMk_eq_of_adj (edge_adj_out e)).symm

private noncomputable def edgeFromComponent (c : F.ConnectedComponent) (e : F.edgeSet)
    (hc : componentOfEdge (F := F) e = c) : c.toSimpleGraph.edgeSet := by
  have hfst : e.val.out.1 ∈ c.supp := by
    have h := edge_endpoint_mem_component (F := F) e (Sym2.out_fst_mem _)
    rw [← hc]
    exact h
  have hsnd : e.val.out.2 ∈ c.supp := by
    have h := edge_endpoint_mem_component (F := F) e (Sym2.out_snd_mem _)
    rw [← hc]
    exact h
  refine ⟨s(⟨e.val.out.1, hfst⟩, ⟨e.val.out.2, hsnd⟩), ?_⟩
  rw [mem_edgeSet]
  change (F.induce c.supp).Adj _ _
  rw [induce_adj]
  exact edge_adj_out e

private noncomputable def edgeToComponent (c : F.ConnectedComponent)
    (e : c.toSimpleGraph.edgeSet) :
    F.edgeSet := by
  refine ⟨Sym2.map Subtype.val e.val, ?_⟩
  have he := e.property
  rw [← Sym2.mk_fst_out_snd_out e.val] at he
  have hadj : c.toSimpleGraph.Adj e.val.out.1 e.val.out.2 := by
    simpa only [mem_edgeSet] using he
  have hadj' : F.Adj e.val.out.1.val e.val.out.2.val := by
    simpa only [ConnectedComponent.toSimpleGraph, induce_adj] using hadj
  rw [← Sym2.mk_fst_out_snd_out e.val, Sym2.map_mk, mem_edgeSet]
  exact hadj'

private lemma componentOf_edgeToComponent (c : F.ConnectedComponent)
    (e : c.toSimpleGraph.edgeSet) :
    componentOfEdge (F := F) (edgeToComponent (F := F) c e) = c := by
  apply (ConnectedComponent.mem_supp_iff c _).mp
  have hmem : (Sym2.map Subtype.val e.val).out.1 ∈ Sym2.map Subtype.val e.val :=
    Sym2.out_fst_mem _
  obtain ⟨x, hx, hxval⟩ := Sym2.mem_map.mp hmem
  have hxcomp : F.connectedComponentMk x.val = c :=
    (ConnectedComponent.mem_supp_iff c x.val).mp x.property
  simpa [edgeToComponent, componentOfEdge, hxval] using hxcomp

private lemma edgeToComponent_edgeFromComponent (c : F.ConnectedComponent)
    (e : F.edgeSet) (hc : componentOfEdge (F := F) e = c) :
    edgeToComponent (F := F) c (edgeFromComponent (F := F) c e hc) = e := by
  apply Subtype.ext
  change s(e.val.out.1, e.val.out.2) = e.val
  exact Sym2.mk_fst_out_snd_out e.val

private noncomputable def componentEdgeFiberEquiv (c : F.ConnectedComponent) :
    c.toSimpleGraph.edgeSet ≃ {e : F.edgeSet // componentOfEdge (F := F) e = c} where
  toFun e := ⟨edgeToComponent (F := F) c e,
    componentOf_edgeToComponent (F := F) c e⟩
  invFun e := edgeFromComponent (F := F) c e.val e.property
  left_inv e := by
    apply Subtype.ext
    apply Sym2.map.injective Subtype.val_injective
    exact congrArg Subtype.val
      (edgeToComponent_edgeFromComponent (F := F) c
        (edgeToComponent (F := F) c e) (componentOf_edgeToComponent (F := F) c e))
  right_inv e := by
    apply Subtype.ext
    exact edgeToComponent_edgeFromComponent (F := F) c e.val e.property

private noncomputable def edgePartitionEquiv :
    (Σ c : F.ConnectedComponent, c.toSimpleGraph.edgeSet) ≃ F.edgeSet :=
  (Equiv.sigmaCongrRight fun c => componentEdgeFiberEquiv (F := F) c).trans
    (Equiv.sigmaFiberEquiv (componentOfEdge (F := F)))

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
      Nat.card F.edgeSet = Fintype.card F.edgeSet := Nat.card_eq_fintype_card
      _ = Fintype.card (Σ c : F.ConnectedComponent, c.toSimpleGraph.edgeSet) :=
        Fintype.card_congr edgePartitionEquiv.symm
      _ = ∑ c : F.ConnectedComponent, Fintype.card c.toSimpleGraph.edgeSet :=
        Fintype.card_sigma
      _ = ∑ c : F.ConnectedComponent, Nat.card c.toSimpleGraph.edgeSet := by
        simp [Nat.card_eq_fintype_card]
  have hVertices :
      (∑ c : F.ConnectedComponent, Nat.card c.supp) = Nat.card V := by
    calc
      (∑ c : F.ConnectedComponent, Nat.card c.supp) =
          ∑ c : F.ConnectedComponent, Fintype.card c.supp := by
        simp [Nat.card_eq_fintype_card]
      _ = Fintype.card (Σ c : F.ConnectedComponent, c.supp) :=
        Fintype.card_sigma.symm
      _ = Fintype.card V := Fintype.card_congr supportPartitionEquiv
      _ = Nat.card V := Nat.card_eq_fintype_card.symm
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
