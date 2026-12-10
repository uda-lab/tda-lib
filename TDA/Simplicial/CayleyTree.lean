import TDA.Simplicial.CayleyPrufer
import TDA.Simplicial.GraphKruskal

set_option autoImplicit false

namespace TDA.Simplicial.Graph

variable {V : Type*}

/-- The edgeless graph is the unique tree on one labelled vertex. -/
theorem cayleyTree_count_one :
    Nat.card {T : SimpleGraph (Fin 1) // T.IsTree} = 1 :=
  Nat.card_of_subsingleton ⟨⊥, SimpleGraph.IsTree.of_subsingleton⟩

/-- Cayley's formula for trees on `k` distinct labelled vertices. -/
theorem cayleyTree_count {k : ℕ} (hk : 1 ≤ k) :
    Nat.card {T : SimpleGraph (Fin k) // T.IsTree} = k ^ (k - 2) := by
  cases k with
  | zero => omega
  | succ k =>
    cases k with
    | zero => simpa using cayleyTree_count_one
    | succ m =>
      simpa [Nat.card_fun, Nat.card_fin] using
        (Nat.card_congr (cayleyPruferEquiv m))

/-- Relabeling an arbitrary `k`-element vertex finset preserves Cayley's tree count. -/
theorem cayleyTree_count_finset (S : Finset V) {k : ℕ} (hS : S.card = k)
    (hk : 1 ≤ k) : Nat.card {T : SimpleGraph ↥S // T.IsTree} = k ^ (k - 2) := by
  classical
  let e : ↥S ≃ Fin k := S.equivFinOfCardEq hS
  have htree (T : SimpleGraph ↥S) :
      T.IsTree ↔ (e.simpleGraph T).IsTree :=
    (SimpleGraph.Iso.isTree_iff (SimpleGraph.Iso.comap e.symm T)).symm
  rw [Nat.card_congr (e.simpleGraph.subtypeEquiv htree)]
  exact cayleyTree_count hk

/-- The complete graph on a finite vertex type `W` has `binom(|W|, 2)` edges, for every finite
`W`, including the empty type and a one-element type. -/
theorem natCard_edgeSet_top (W : Type*) [Finite W] :
    Nat.card (⊤ : SimpleGraph W).edgeSet = (Nat.card W).choose 2 := by
  classical
  have : Fintype W := Fintype.ofFinite W
  let _ : Fintype (⊤ : SimpleGraph W).edgeSet := SimpleGraph.fintypeEdgeSet (⊤ : SimpleGraph W)
  rw [Nat.card_eq_fintype_card, SimpleGraph.card_edgeSet,
    SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Nat.card_eq_fintype_card]

/-- The spanning graph of a subset of the complete graph's edges on `S`. The inverse selects
the edges present in the given simple graph on all vertices of `S`. -/
noncomputable def completeGraphEdgeSetEquiv (S : Finset V) :
    Finset (⊤ : SimpleGraph ↥S).edgeSet ≃ SimpleGraph ↥S := by
  classical
  exact
    { toFun := acceptedGraph ⊤
      invFun T := Finset.univ.filter fun e => e.val ∈ T.edgeSet
      left_inv A := by
        ext e
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [acceptedGraph_edgeSet]
        change e.val ∈ A.image Subtype.val ↔ e ∈ A
        simp only [Finset.mem_image]
        constructor
        · rintro ⟨e', he', hval⟩
          exact (Subtype.ext hval) ▸ he'
        · intro he
          exact ⟨e, he, rfl⟩
      right_inv T := by
        ext x y
        rw [acceptedGraph_adj_iff]
        constructor
        · rintro ⟨e, he, hval⟩
          have heT : e.val ∈ T.edgeSet := (Finset.mem_filter.mp he).2
          rw [hval] at heT
          exact heT
        · intro hxy
          let e : (⊤ : SimpleGraph ↥S).edgeSet :=
            ⟨Sym2.mk x y,
              (SimpleGraph.top_adj x y).2 hxy.ne⟩
          refine ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
          exact hxy }

@[simp]
theorem completeGraphEdgeSetEquiv_apply (S : Finset V)
    (A : Finset (⊤ : SimpleGraph ↥S).edgeSet) :
    completeGraphEdgeSetEquiv S A = acceptedGraph ⊤ A := rfl

@[simp]
theorem mem_completeGraphEdgeSetEquiv_symm (S : Finset V) (T : SimpleGraph ↥S)
    (e : (⊤ : SimpleGraph ↥S).edgeSet) :
    e ∈ (completeGraphEdgeSetEquiv S).symm T ↔ e.val ∈ T.edgeSet := by
  classical
  change e ∈ Finset.univ.filter _ ↔ _
  simp

/-- Complete-graph edge subsets whose accepted graphs are trees have Cayley's count. -/
theorem cayleyTree_completeGraphEdgeSet_count (S : Finset V) {k : ℕ}
    (hS : S.card = k) (hk : 1 ≤ k) :
    Nat.card {A : Finset (⊤ : SimpleGraph ↥S).edgeSet //
      (acceptedGraph ⊤ A).IsTree} = k ^ (k - 2) := by
  classical
  let e := completeGraphEdgeSetEquiv S
  have htrees :
      {A : Finset (⊤ : SimpleGraph ↥S).edgeSet // (acceptedGraph ⊤ A).IsTree} ≃
        {T : SimpleGraph ↥S // T.IsTree} :=
    e.subtypeEquiv (fun _ => Iff.rfl)
  rw [Nat.card_congr htrees]
  exact cayleyTree_count_finset S hS hk

/-- There is one labelled tree on two vertices. -/
theorem cayleyTree_count_two :
    Nat.card {T : SimpleGraph (Fin 2) // T.IsTree} = 1 := by
  simpa using (cayleyTree_count (k := 2) (by norm_num))

/-- There are three labelled trees on three vertices. -/
theorem cayleyTree_count_three :
    Nat.card {T : SimpleGraph (Fin 3) // T.IsTree} = 3 := by
  simpa using (cayleyTree_count (k := 3) (by norm_num))

/-- There are sixteen labelled trees on four vertices. -/
theorem cayleyTree_count_four :
    Nat.card {T : SimpleGraph (Fin 4) // T.IsTree} = 16 := by
  simpa using (cayleyTree_count (k := 4) (by norm_num))

end TDA.Simplicial.Graph
