/-
SPDX-FileCopyrightText: 2026 Advameg, Inc.
SPDX-License-Identifier: Apache-2.0

MODIFIED: This file ports and adapts the Prüfer bijection proof from
ProofAtlas, commit f31d011b2b8860bfc9990007697b773f9bc96831, Apache-2.0,
for this repository's pinned Lean and Mathlib toolchain.

Cayley's Formula for Labeled Trees formalization package
Copyright 2026 Advameg, Inc.

This product includes software developed for ProofAtlas.
-/

import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Lean.Elab.Tactic.Omega

/-!
# Prüfer bijection for finite labeled trees

At each deletion the encoder records the neighbour of the least leaf. An increasing embedding
keeps the surviving vertices in their original label order. To recover a tree, the decoder joins
the least remaining label absent from the remaining word to the first label in the word, then
discards that first symbol. When the word is empty, it joins the last two vertices.
-/

namespace TDA.Simplicial.Graph

private def LabeledTree (n : Nat) : Type :=
  {G : SimpleGraph (Fin n) // G.IsTree}

private theorem labeledTree_exists_leaf_of_two_le {n : Nat} (T : LabeledTree n)
    [DecidableRel T.1.Adj] (hn : 2 ≤ n) :
    ∃ v : Fin n, T.1.degree v = 1 := by
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  exact T.2.exists_vert_degree_one_of_nontrivial

private theorem labeledTree_delete_leaf_isTree {n : Nat} (T : LabeledTree n)
    [DecidableRel T.1.Adj] {v : Fin n} (hdeg : T.1.degree v = 1) :
    (T.1.induce ({v}ᶜ : Set (Fin n))).IsTree := by
  exact ⟨T.2.connected.induce_compl_singleton_of_degree_eq_one hdeg,
    T.2.isAcyclic.induce _⟩

private theorem degree_ne_one_of_two_adj {V : Type} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {v w₁ w₂ : V} (h₁ : G.Adj v w₁) (h₂ : G.Adj v w₂)
    (hne : w₁ ≠ w₂) :
    G.degree v ≠ 1 := by
  intro hdeg
  obtain ⟨u, _hu, huniq⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hdeg
  exact hne ((huniq w₁ h₁).trans (huniq w₂ h₂).symm)

private theorem sup_adj_iff_right_of_left_not_adj {V : Type} (G H K : SimpleGraph V)
    {R : Finset V} {u v : V} (hK : K = G ⊔ H)
    (hno : ∀ {a b : V}, a ∈ R → b ∈ R → ¬ G.Adj a b)
    (hu : u ∈ R) (hv : v ∈ R) :
    K.Adj u v ↔ H.Adj u v := by
  subst K
  rw [SimpleGraph.sup_adj]
  constructor
  · intro h
    rcases h with hG | hH
    · exact False.elim (hno hu hv hG)
    · exact hH
  · intro hH
    exact Or.inr hH

private noncomputable def leafNeighbor {n : Nat} (T : LabeledTree n)
    [DecidableRel T.1.Adj] {v : Fin n} (hdeg : T.1.degree v = 1) : Fin n :=
  (SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hdeg).choose

private theorem leafNeighbor_adj {n : Nat} (T : LabeledTree n)
    [DecidableRel T.1.Adj] {v : Fin n} (hdeg : T.1.degree v = 1) :
    T.1.Adj v (leafNeighbor T hdeg) := by
  exact (SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hdeg).choose_spec.1

private theorem leafNeighbor_unique {n : Nat} (T : LabeledTree n)
    [DecidableRel T.1.Adj] {v w : Fin n} (hdeg : T.1.degree v = 1)
    (hw : T.1.Adj v w) : w = leafNeighbor T hdeg := by
  exact (SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hdeg).choose_spec.2 w hw

private theorem leafNeighbor_ne {n : Nat} (T : LabeledTree n)
    [DecidableRel T.1.Adj] {v : Fin n} (hdeg : T.1.degree v = 1) :
    leafNeighbor T hdeg ≠ v := by
  exact (leafNeighbor_adj T hdeg).ne'

private def leafCandidates {n : Nat} (T : LabeledTree (n + 2))
    [DecidableRel T.1.Adj] : Finset (Fin (n + 2)) :=
  Finset.univ.filter fun v => T.1.degree v = 1

private theorem mem_leafCandidates {n : Nat} (T : LabeledTree (n + 2))
    [DecidableRel T.1.Adj] (v : Fin (n + 2)) :
    v ∈ leafCandidates T ↔ T.1.degree v = 1 := by
  simp [leafCandidates]

private theorem leafCandidates_nonempty {n : Nat} (T : LabeledTree (n + 2))
    [DecidableRel T.1.Adj] :
    (leafCandidates T).Nonempty := by
  obtain ⟨v, hv⟩ := labeledTree_exists_leaf_of_two_le T (by omega)
  exact ⟨v, (mem_leafCandidates T v).mpr hv⟩

private abbrev finDeleteEquiv {n : Nat} (p : Fin (n + 1)) :
    Fin n ≃ {x : Fin (n + 1) // x ≠ p} :=
  finSuccAboveEquiv p

private noncomputable def deleteLeafRelabeledGraph {n : Nat} (T : LabeledTree (n + 1))
    (v : Fin (n + 1)) : SimpleGraph (Fin n) :=
  (T.1.induce ({v}ᶜ : Set (Fin (n + 1)))).comap (finDeleteEquiv v).toEmbedding

private theorem deleteLeafRelabeledGraph_adj {n : Nat} (T : LabeledTree (n + 1))
    (v : Fin (n + 1)) (i j : Fin n) :
    (deleteLeafRelabeledGraph T v).Adj i j ↔
      T.1.Adj (finDeleteEquiv v i).1 (finDeleteEquiv v j).1 := by
  rfl

private noncomputable def deleteLeafRelabeledTree {n : Nat} (T : LabeledTree (n + 1))
    [DecidableRel T.1.Adj] {v : Fin (n + 1)} (hdeg : T.1.degree v = 1) :
    LabeledTree n :=
  ⟨deleteLeafRelabeledGraph T v, by
    exact (SimpleGraph.Iso.comap (finDeleteEquiv v)
      (T.1.induce ({v}ᶜ : Set (Fin (n + 1))))).isTree_iff.mpr
      (labeledTree_delete_leaf_isTree T hdeg)⟩

private theorem degree_eq_one_of_deleteLeafRelabeled_existsUnique_adj {n : Nat}
    (T : LabeledTree (n + 2)) [DecidableRel T.1.Adj]
    {v : Fin (n + 2)} (hdeg : T.1.degree v = 1) (i : Fin (n + 1))
    (hneighbor : (finDeleteEquiv v i).1 ≠ leafNeighbor T hdeg)
    (hsmall : ∃! j : Fin (n + 1), (deleteLeafRelabeledTree T hdeg).1.Adj i j) :
    T.1.degree (finDeleteEquiv v i).1 = 1 := by
  classical
  rw [SimpleGraph.degree_eq_one_iff_existsUnique_adj]
  obtain ⟨j, hij, huniq⟩ := hsmall
  refine ⟨(finDeleteEquiv v j).1, ?_, ?_⟩
  · exact (deleteLeafRelabeledGraph_adj T v i j).mp hij
  · intro z hxz
    by_cases hzv : z = v
    · subst z
      have hvx : T.1.Adj v (finDeleteEquiv v i).1 := hxz.symm
      exact False.elim (hneighbor (leafNeighbor_unique T hdeg hvx))
    · let z' : Fin (n + 1) := (finDeleteEquiv v).symm ⟨z, hzv⟩
      have hz' : (finDeleteEquiv v z').1 = z := by
        change ((finDeleteEquiv v) ((finDeleteEquiv v).symm ⟨z, hzv⟩)).1 = z
        simp
      have hsmall_adj : (deleteLeafRelabeledTree T hdeg).1.Adj i z' := by
        change (deleteLeafRelabeledGraph T v).Adj i z'
        rw [deleteLeafRelabeledGraph_adj]
        simpa [hz'] using hxz
      have hzy : z' = j := huniq z' hsmall_adj
      rw [← hz', hzy]

private theorem degree_eq_one_of_deleteLeafRelabeled_degree_eq_one {n : Nat}
    (T : LabeledTree (n + 2)) [DecidableRel T.1.Adj]
    {v : Fin (n + 2)} (hdeg : T.1.degree v = 1)
    [DecidableRel (deleteLeafRelabeledTree T hdeg).1.Adj] (i : Fin (n + 1))
    (hneighbor : (finDeleteEquiv v i).1 ≠ leafNeighbor T hdeg)
    (hsmall : (deleteLeafRelabeledTree T hdeg).1.degree i = 1) :
    T.1.degree (finDeleteEquiv v i).1 = 1 := by
  exact degree_eq_one_of_deleteLeafRelabeled_existsUnique_adj T hdeg i hneighbor
    (SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hsmall)

private noncomputable def chosenLeaf {n : Nat} (T : LabeledTree (n + 2))
    [DecidableRel T.1.Adj] : Fin (n + 2) :=
  (leafCandidates T).min' (leafCandidates_nonempty T)

private theorem chosenLeaf_degree {n : Nat} (T : LabeledTree (n + 2))
    [DecidableRel T.1.Adj] :
    T.1.degree (chosenLeaf T) = 1 := by
  exact (mem_leafCandidates T (chosenLeaf T)).mp (Finset.min'_mem _ _)

private theorem chosenLeaf_le_of_degree {n : Nat} (T : LabeledTree (n + 2))
    [DecidableRel T.1.Adj] {v : Fin (n + 2)} (hdeg : T.1.degree v = 1) :
    chosenLeaf T ≤ v := by
  exact Finset.min'_le _ _ ((mem_leafCandidates T v).mpr hdeg)

/-- The reduced tree and the embedding of its vertices into the original label set. -/
private structure PruferState (N k : Nat) where
  tree : LabeledTree k
  label : Fin k ↪ Fin N

private def PruferState.labelFinset {N k : Nat} (S : PruferState N k) : Finset (Fin N) :=
  Finset.univ.image S.label

private theorem PruferState.mem_labelFinset {N k : Nat} (S : PruferState N k) (v : Fin N) :
    v ∈ S.labelFinset ↔ ∃ i : Fin k, S.label i = v := by
  simp [PruferState.labelFinset]

private def PruferState.liftedGraph {N k : Nat} (S : PruferState N k) : SimpleGraph (Fin N) :=
  S.tree.1.map S.label

private theorem PruferState.liftedGraph_degree_eq_one_iff {N k : Nat} (S : PruferState N k)
    [DecidableRel S.tree.1.Adj] [DecidableRel S.liftedGraph.Adj] (x : Fin k) :
    S.liftedGraph.degree (S.label x) = 1 ↔ S.tree.1.degree x = 1 := by
  have h := @SimpleGraph.degree_map_apply _ _ S.tree.1 S.label x _
    (inferInstance : Fintype (S.liftedGraph.neighborSet (S.label x)))
  exact (congrArg (· = 1) h).to_iff

private theorem PruferState.tree_degree_ne_one_of_liftedGraph_degree_ne_one {N k : Nat}
    (S : PruferState N k) [DecidableRel S.tree.1.Adj] [DecidableRel S.liftedGraph.Adj]
    {x : Fin k} (h : S.liftedGraph.degree (S.label x) ≠ 1) :
    S.tree.1.degree x ≠ 1 := by
  intro hx
  exact h ((PruferState.liftedGraph_degree_eq_one_iff S x).mpr hx)

private def PruferState.LabelStrictMono {N k : Nat} (S : PruferState N k) : Prop :=
  StrictMono S.label

private theorem PruferState.label_le_of_le {N k : Nat} (S : PruferState N k)
    (hS : S.LabelStrictMono) {i j : Fin k} (hij : i ≤ j) :
    S.label i ≤ S.label j :=
  hS.monotone hij

private noncomputable def initialPruferState {n : Nat} (T : LabeledTree n) :
    PruferState n n where
  tree := T
  label := Function.Embedding.refl _

private theorem initialPruferState_labelStrictMono {n : Nat} (T : LabeledTree n) :
    (initialPruferState T).LabelStrictMono := by
  intro i j hij
  exact hij

private theorem initialPruferState_liftedGraph {n : Nat} (T : LabeledTree n) :
    (initialPruferState T).liftedGraph = T.1 :=
  SimpleGraph.map_id _

private noncomputable def PruferState.deleteLeaf {N k : Nat} (S : PruferState N (k + 1))
    [DecidableRel S.tree.1.Adj] {v : Fin (k + 1)} (hdeg : S.tree.1.degree v = 1) :
    PruferState N k where
  tree := deleteLeafRelabeledTree S.tree hdeg
  label :=
    { toFun := fun i => S.label (finDeleteEquiv v i).1
      inj' := by
        intro i j hij
        apply (finDeleteEquiv v).injective
        apply Subtype.ext
        exact S.label.injective hij }

private theorem PruferState.deleteLeaf_label_ne_deleted {N k : Nat}
    (S : PruferState N (k + 1)) [DecidableRel S.tree.1.Adj]
    {v : Fin (k + 1)} (hdeg : S.tree.1.degree v = 1) (i : Fin k) :
    (S.deleteLeaf hdeg).label i ≠ S.label v := by
  change S.label (finDeleteEquiv v i).1 ≠ S.label v
  intro h
  exact (finDeleteEquiv v i).2 (S.label.injective h)

private theorem PruferState.deleteLeaf_labelStrictMono {N k : Nat}
    (S : PruferState N (k + 1)) [DecidableRel S.tree.1.Adj]
    {v : Fin (k + 1)} (hdeg : S.tree.1.degree v = 1)
    (hS : S.LabelStrictMono) :
    (S.deleteLeaf hdeg).LabelStrictMono := by
  intro i j hij
  change S.label (finDeleteEquiv v i).1 < S.label (finDeleteEquiv v j).1
  exact hS ((Fin.strictMono_succAbove v) hij)

private noncomputable def PruferState.deleteLeafStep {N k : Nat} (S : PruferState N (k + 1))
    [DecidableRel S.tree.1.Adj] {v : Fin (k + 1)} (hdeg : S.tree.1.degree v = 1) :
    Fin N × PruferState N k :=
  (S.label (leafNeighbor S.tree hdeg), S.deleteLeaf hdeg)

private noncomputable def PruferState.chosenStep {N k : Nat} (S : PruferState N (k + 2))
    [DecidableRel S.tree.1.Adj] :
    Fin N × PruferState N (k + 1) :=
  S.deleteLeafStep (chosenLeaf_degree S.tree)

private theorem PruferState.chosenStep_fst_ne_chosenLeaf_label {N k : Nat}
    (S : PruferState N (k + 2)) [DecidableRel S.tree.1.Adj] :
    (S.chosenStep).1 ≠ S.label (chosenLeaf S.tree) := by
  dsimp [PruferState.chosenStep, PruferState.deleteLeafStep]
  intro h
  exact leafNeighbor_ne S.tree (chosenLeaf_degree S.tree) (S.label.injective h)

private theorem PruferState.chosenStep_label_ne_chosenLeaf {N k : Nat}
    (S : PruferState N (k + 2)) [DecidableRel S.tree.1.Adj] (i : Fin (k + 1)) :
    (S.chosenStep).2.label i ≠ S.label (chosenLeaf S.tree) := by
  dsimp [PruferState.chosenStep, PruferState.deleteLeafStep]
  exact PruferState.deleteLeaf_label_ne_deleted S (chosenLeaf_degree S.tree) i

private theorem PruferState.chosenStep_labelStrictMono {N k : Nat}
    (S : PruferState N (k + 2)) [DecidableRel S.tree.1.Adj]
    (hS : S.LabelStrictMono) :
    (S.chosenStep).2.LabelStrictMono := by
  dsimp [PruferState.chosenStep, PruferState.deleteLeafStep]
  exact PruferState.deleteLeaf_labelStrictMono S (chosenLeaf_degree S.tree) hS

private theorem PruferState.chosenStep_labelFinset_eq_erase_chosenLeaf {N k : Nat}
    (S : PruferState N (k + 2)) [DecidableRel S.tree.1.Adj] :
    (S.chosenStep).2.labelFinset =
      S.labelFinset.erase (S.label (chosenLeaf S.tree)) := by
  ext a
  rw [PruferState.mem_labelFinset]
  constructor
  · rintro ⟨i, hi⟩
    rw [Finset.mem_erase, PruferState.mem_labelFinset]
    refine ⟨?_, ?_⟩
    · intro ha
      exact PruferState.chosenStep_label_ne_chosenLeaf S i (hi.trans ha)
    · exact ⟨(finDeleteEquiv (chosenLeaf S.tree) i).1, hi⟩
  · intro ha
    rw [Finset.mem_erase, PruferState.mem_labelFinset] at ha
    obtain ⟨hane, x, hx⟩ := ha
    have hxleaf : x ≠ chosenLeaf S.tree := by
      intro h
      subst h
      exact hane hx.symm
    let i : Fin (k + 1) := (finDeleteEquiv (chosenLeaf S.tree)).symm ⟨x, hxleaf⟩
    refine ⟨i, ?_⟩
    dsimp [PruferState.chosenStep, PruferState.deleteLeafStep, PruferState.deleteLeaf]
    change S.label (finDeleteEquiv (chosenLeaf S.tree) i).1 = a
    have hi : (finDeleteEquiv (chosenLeaf S.tree) i).1 = x := by
      change ((finDeleteEquiv (chosenLeaf S.tree))
        ((finDeleteEquiv (chosenLeaf S.tree)).symm ⟨x, hxleaf⟩)).1 = x
      simp
    rw [hi, hx]

private theorem PruferState.chosenStep_edge_adj_liftedGraph {N k : Nat}
    (S : PruferState N (k + 2)) [DecidableRel S.tree.1.Adj] :
    S.liftedGraph.Adj (S.label (chosenLeaf S.tree)) (S.chosenStep).1 := by
  dsimp [PruferState.liftedGraph, PruferState.chosenStep, PruferState.deleteLeafStep]
  rw [SimpleGraph.map_adj S.label S.tree.1]
  exact ⟨chosenLeaf S.tree, leafNeighbor S.tree (chosenLeaf_degree S.tree),
    leafNeighbor_adj S.tree (chosenLeaf_degree S.tree), rfl, rfl⟩

private theorem PruferState.chosenStep_edge_le_liftedGraph {N k : Nat}
    (S : PruferState N (k + 2)) [DecidableRel S.tree.1.Adj] :
    SimpleGraph.edge (S.label (chosenLeaf S.tree)) (S.chosenStep).1 ≤ S.liftedGraph := by
  rw [SimpleGraph.edge_le_iff]
  exact Or.inr (PruferState.chosenStep_edge_adj_liftedGraph S)

private theorem PruferState.chosenStep_liftedGraph_le {N k : Nat}
    (S : PruferState N (k + 2)) [DecidableRel S.tree.1.Adj] :
    (S.chosenStep).2.liftedGraph ≤ S.liftedGraph := by
  intro u v huv
  dsimp [PruferState.liftedGraph] at huv ⊢
  rw [SimpleGraph.map_adj (S.chosenStep).2.label (S.chosenStep).2.tree.1] at huv
  obtain ⟨i, j, hij, hi, hj⟩ := huv
  rw [SimpleGraph.map_adj S.label S.tree.1]
  refine ⟨(finDeleteEquiv (chosenLeaf S.tree) i).1,
    (finDeleteEquiv (chosenLeaf S.tree) j).1, ?_, ?_, ?_⟩
  · exact (deleteLeafRelabeledGraph_adj S.tree (chosenLeaf S.tree) i j).mp hij
  · exact hi
  · exact hj

private theorem PruferState.liftedGraph_le_chosenStep_edge_sup {N k : Nat}
    (S : PruferState N (k + 2)) [DecidableRel S.tree.1.Adj] :
    S.liftedGraph ≤
      SimpleGraph.edge (S.label (chosenLeaf S.tree)) (S.chosenStep).1 ⊔
        (S.chosenStep).2.liftedGraph := by
  intro u v huv
  dsimp [PruferState.liftedGraph] at huv
  rw [SimpleGraph.map_adj S.label S.tree.1] at huv
  obtain ⟨x, y, hxy, hxu, hyv⟩ := huv
  rw [SimpleGraph.sup_adj]
  by_cases hxleaf : x = chosenLeaf S.tree
  · subst hxleaf
    have hy :
        y = leafNeighbor S.tree (chosenLeaf_degree S.tree) :=
      leafNeighbor_unique S.tree (chosenLeaf_degree S.tree) hxy
    subst hy
    left
    rw [SimpleGraph.edge_adj]
    refine ⟨Or.inl ⟨hxu.symm, ?_⟩, ?_⟩
    · dsimp [PruferState.chosenStep, PruferState.deleteLeafStep]
      exact hyv.symm
    · intro huv_eq
      exact hxy.ne (S.label.injective (hxu.trans (huv_eq.trans hyv.symm)))
  · by_cases hyleaf : y = chosenLeaf S.tree
    · subst hyleaf
      have hx :
          x = leafNeighbor S.tree (chosenLeaf_degree S.tree) :=
        leafNeighbor_unique S.tree (chosenLeaf_degree S.tree) hxy.symm
      subst hx
      left
      rw [SimpleGraph.edge_adj]
      refine ⟨Or.inr ⟨?_, hyv.symm⟩, ?_⟩
      · dsimp [PruferState.chosenStep, PruferState.deleteLeafStep]
        exact hxu.symm
      · intro huv_eq
        exact hxy.ne (S.label.injective (hxu.trans (huv_eq.trans hyv.symm)))
    · right
      let i : Fin (k + 1) := (finDeleteEquiv (chosenLeaf S.tree)).symm ⟨x, hxleaf⟩
      let j : Fin (k + 1) := (finDeleteEquiv (chosenLeaf S.tree)).symm ⟨y, hyleaf⟩
      change (SimpleGraph.map (S.chosenStep).2.label (S.chosenStep).2.tree.1).Adj u v
      rw [SimpleGraph.map_adj (S.chosenStep).2.label (S.chosenStep).2.tree.1]
      refine ⟨i, j, ?_, ?_, ?_⟩
      · change (deleteLeafRelabeledGraph S.tree (chosenLeaf S.tree)).Adj i j
        rw [deleteLeafRelabeledGraph_adj]
        have hi : (finDeleteEquiv (chosenLeaf S.tree) i).1 = x := by
          change ((finDeleteEquiv (chosenLeaf S.tree))
            ((finDeleteEquiv (chosenLeaf S.tree)).symm ⟨x, hxleaf⟩)).1 = x
          simp
        have hj : (finDeleteEquiv (chosenLeaf S.tree) j).1 = y := by
          change ((finDeleteEquiv (chosenLeaf S.tree))
            ((finDeleteEquiv (chosenLeaf S.tree)).symm ⟨y, hyleaf⟩)).1 = y
          simp
        simpa [hi, hj] using hxy
      · change S.label (finDeleteEquiv (chosenLeaf S.tree) i).1 = u
        have hi : (finDeleteEquiv (chosenLeaf S.tree) i).1 = x := by
          change ((finDeleteEquiv (chosenLeaf S.tree))
            ((finDeleteEquiv (chosenLeaf S.tree)).symm ⟨x, hxleaf⟩)).1 = x
          simp
        simpa [hi] using hxu
      · change S.label (finDeleteEquiv (chosenLeaf S.tree) j).1 = v
        have hj : (finDeleteEquiv (chosenLeaf S.tree) j).1 = y := by
          change ((finDeleteEquiv (chosenLeaf S.tree))
            ((finDeleteEquiv (chosenLeaf S.tree)).symm ⟨y, hyleaf⟩)).1 = y
          simp
        simpa [hj] using hyv

private theorem PruferState.liftedGraph_eq_chosenStep_edge_sup {N k : Nat}
    (S : PruferState N (k + 2)) [DecidableRel S.tree.1.Adj] :
    S.liftedGraph =
      SimpleGraph.edge (S.label (chosenLeaf S.tree)) (S.chosenStep).1 ⊔
        (S.chosenStep).2.liftedGraph := by
  apply le_antisymm
  · exact PruferState.liftedGraph_le_chosenStep_edge_sup S
  · exact sup_le (PruferState.chosenStep_edge_le_liftedGraph S)
      (PruferState.chosenStep_liftedGraph_le S)

private noncomputable def pruferEncodeState {N : Nat} :
    (m : Nat) → PruferState N (m + 2) → (Fin m → Fin N)
  | 0, _ => Fin.elim0
  | m + 1, S => by
      classical
      let step := S.chosenStep
      exact Fin.cases step.1 (pruferEncodeState m step.2)

private noncomputable def pruferFinalState {N : Nat} :
    (m : Nat) → PruferState N (m + 2) → PruferState N 2
  | 0, S => S
  | m + 1, S => by
      classical
      exact pruferFinalState m (S.chosenStep).2

private noncomputable def pruferEncode {n : Nat} (T : LabeledTree (n + 2)) :
    Fin n → Fin (n + 2) := by
  classical
  exact pruferEncodeState n (initialPruferState T)

private theorem pruferEncodeState_succ_zero {N m : Nat} (S : PruferState N (m + 3)) :
    pruferEncodeState (m + 1) S 0 =
      (@PruferState.chosenStep N (m + 1) S (Classical.decRel S.tree.1.Adj)).1 := by
  rfl

private theorem pruferEncodeState_succ_zero_ne_chosenLeaf_label {N m : Nat}
    (S : PruferState N (m + 3)) :
    pruferEncodeState (m + 1) S 0 ≠
      S.label (@chosenLeaf (m + 1) S.tree (Classical.decRel S.tree.1.Adj)) := by
  rw [pruferEncodeState_succ_zero]
  exact @PruferState.chosenStep_fst_ne_chosenLeaf_label N (m + 1) S
    (Classical.decRel S.tree.1.Adj)

private theorem pruferEncodeState_succ_tail {N m : Nat} (S : PruferState N (m + 3))
    (i : Fin m) :
    pruferEncodeState (m + 1) S i.succ =
      pruferEncodeState m
        (@PruferState.chosenStep N (m + 1) S (Classical.decRel S.tree.1.Adj)).2 i := by
  rfl

private theorem pruferEncodeState_mem_label_range {N : Nat} :
    (m : Nat) → (S : PruferState N (m + 2)) →
      ∀ i : Fin m, ∃ v : Fin (m + 2), S.label v = pruferEncodeState m S i
  | 0, _S, i => Fin.elim0 i
  | m + 1, S, i => by
      classical
      let step := @PruferState.chosenStep N (m + 1) S (Classical.decRel S.tree.1.Adj)
      cases i using Fin.cases with
      | zero =>
        refine
          ⟨leafNeighbor S.tree
            (@chosenLeaf_degree (m + 1) S.tree (Classical.decRel S.tree.1.Adj)), ?_⟩
        rw [pruferEncodeState_succ_zero]
        rfl
      | succ j =>
        obtain ⟨v, hv⟩ := pruferEncodeState_mem_label_range m step.2 j
        refine
          ⟨(finDeleteEquiv
            (@chosenLeaf (m + 1) S.tree (Classical.decRel S.tree.1.Adj)) v).1, ?_⟩
        rw [pruferEncodeState_succ_tail]
        change step.2.label v = pruferEncodeState m step.2 j
        exact hv

private theorem pruferEncodeState_chosenStep_tail_ne_chosenLeaf_label {N m : Nat}
    (S : PruferState N (m + 3)) (i : Fin m) :
    pruferEncodeState m
        (@PruferState.chosenStep N (m + 1) S (Classical.decRel S.tree.1.Adj)).2 i ≠
      S.label (@chosenLeaf (m + 1) S.tree (Classical.decRel S.tree.1.Adj)) := by
  let step := @PruferState.chosenStep N (m + 1) S (Classical.decRel S.tree.1.Adj)
  intro h
  obtain ⟨v, hv⟩ := pruferEncodeState_mem_label_range m step.2 i
  exact (@PruferState.chosenStep_label_ne_chosenLeaf N (m + 1) S
    (Classical.decRel S.tree.1.Adj) v) (hv.trans h)

private theorem pruferEncodeState_succ_tail_ne_chosenLeaf_label {N m : Nat}
    (S : PruferState N (m + 3)) (i : Fin m) :
    pruferEncodeState (m + 1) S i.succ ≠
      S.label (@chosenLeaf (m + 1) S.tree (Classical.decRel S.tree.1.Adj)) := by
  rw [pruferEncodeState_succ_tail]
  exact pruferEncodeState_chosenStep_tail_ne_chosenLeaf_label S i

private def pruferCodeSupport {N m : Nat} (code : Fin m → Fin N) : Finset (Fin N) :=
  Finset.univ.image code

private theorem mem_pruferCodeSupport {N m : Nat} (code : Fin m → Fin N) (v : Fin N) :
    v ∈ pruferCodeSupport code ↔ ∃ i : Fin m, code i = v := by
  simp [pruferCodeSupport]

private theorem mem_pruferCodeSupport_cons {N m : Nat} (head : Fin N)
    (tail : Fin m → Fin N) (v : Fin N) :
    v ∈ pruferCodeSupport (Fin.cases head tail) ↔
      v = head ∨ v ∈ pruferCodeSupport tail := by
  rw [mem_pruferCodeSupport]
  constructor
  · rintro ⟨i, hi⟩
    cases i using Fin.cases with
    | zero =>
        left
        exact hi.symm
    | succ j =>
        right
        exact (mem_pruferCodeSupport tail v).mpr ⟨j, hi⟩
  · intro h
    rcases h with hv | hv
    · exact ⟨0, hv.symm⟩
    · obtain ⟨i, hi⟩ := (mem_pruferCodeSupport tail v).mp hv
      exact ⟨i.succ, hi⟩

private theorem not_mem_pruferCodeSupport_cons_head {N m : Nat} {head v : Fin N}
    {tail : Fin m → Fin N}
    (hnot : v ∉ pruferCodeSupport (Fin.cases head tail)) :
    v ≠ head := by
  intro hv
  exact hnot ((mem_pruferCodeSupport_cons head tail v).mpr (Or.inl hv))

private theorem not_mem_pruferCodeSupport_cons_tail {N m : Nat} {head v : Fin N}
    {tail : Fin m → Fin N}
    (hnot : v ∉ pruferCodeSupport (Fin.cases head tail)) :
    v ∉ pruferCodeSupport tail := by
  intro hv
  exact hnot ((mem_pruferCodeSupport_cons head tail v).mpr (Or.inr hv))

private def decodeLeafCandidates {N m : Nat} (remaining : Finset (Fin N))
    (code : Fin m → Fin N) : Finset (Fin N) :=
  remaining.filter fun v => v ∉ pruferCodeSupport code

private theorem mem_decodeLeafCandidates {N m : Nat} (remaining : Finset (Fin N))
    (code : Fin m → Fin N) (v : Fin N) :
    v ∈ decodeLeafCandidates remaining code ↔
      v ∈ remaining ∧ v ∉ pruferCodeSupport code := by
  simp [decodeLeafCandidates]

private def decodeLeaf {N m : Nat} (remaining : Finset (Fin N))
    (code : Fin m → Fin N) (h : (decodeLeafCandidates remaining code).Nonempty) : Fin N :=
  (decodeLeafCandidates remaining code).min' h

private theorem decodeLeaf_mem_remaining {N m : Nat} (remaining : Finset (Fin N))
    (code : Fin m → Fin N) (h : (decodeLeafCandidates remaining code).Nonempty) :
    decodeLeaf remaining code h ∈ remaining := by
  exact (mem_decodeLeafCandidates remaining code _).mp (Finset.min'_mem _ _) |>.1

private theorem decodeLeaf_not_mem_code {N m : Nat} (remaining : Finset (Fin N))
    (code : Fin m → Fin N) (h : (decodeLeafCandidates remaining code).Nonempty) :
    decodeLeaf remaining code h ∉ pruferCodeSupport code := by
  exact (mem_decodeLeafCandidates remaining code _).mp (Finset.min'_mem _ _) |>.2

private theorem decodeLeaf_le_of_mem {N m : Nat} (remaining : Finset (Fin N))
    (code : Fin m → Fin N) (h : (decodeLeafCandidates remaining code).Nonempty)
    {v : Fin N} (hv : v ∈ remaining) (hvc : v ∉ pruferCodeSupport code) :
    decodeLeaf remaining code h ≤ v := by
  exact Finset.min'_le _ _ ((mem_decodeLeafCandidates remaining code v).mpr ⟨hv, hvc⟩)

private theorem decodeLeafCandidates_nonempty_of_card_lt {N m : Nat}
    (remaining : Finset (Fin N)) (code : Fin m → Fin N)
    (hcard : Finset.card (pruferCodeSupport code) < Finset.card remaining) :
    (decodeLeafCandidates remaining code).Nonempty := by
  obtain ⟨v, hv, hvc⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  exact ⟨v, (mem_decodeLeafCandidates remaining code v).mpr ⟨hv, hvc⟩⟩

private theorem card_pruferCodeSupport_le {N m : Nat} (code : Fin m → Fin N) :
    Finset.card (pruferCodeSupport code) ≤ m := by
  unfold pruferCodeSupport
  calc
    Finset.card (Finset.univ.image code) ≤
        Finset.card (Finset.univ : Finset (Fin m)) := Finset.card_image_le
    _ = m := by simp

private theorem decodeLeafCandidates_nonempty_of_length_lt_remaining {N m : Nat}
    (remaining : Finset (Fin N)) (code : Fin m → Fin N)
    (hcard : m < Finset.card remaining) :
    (decodeLeafCandidates remaining code).Nonempty := by
  exact decodeLeafCandidates_nonempty_of_card_lt remaining code
    (lt_of_le_of_lt (card_pruferCodeSupport_le code) hcard)

private def pruferCodeTail {N m : Nat} (code : Fin (m + 1) → Fin N) : Fin m → Fin N :=
  fun i => code i.succ

private theorem pruferCodeTail_pruferEncodeState_succ {N m : Nat}
    (S : PruferState N (m + 3)) :
    pruferCodeTail (pruferEncodeState (m + 1) S) =
      pruferEncodeState m
        (@PruferState.chosenStep N (m + 1) S (Classical.decRel S.tree.1.Adj)).2 := by
  funext i
  exact pruferEncodeState_succ_tail S i

private theorem pruferEncodeState_succ_not_mem_head {N m : Nat}
    (S : PruferState N (m + 3)) (x : Fin (m + 3))
    (hnot : S.label x ∉ pruferCodeSupport (pruferEncodeState (m + 1) S)) :
    S.label x ≠
      (@PruferState.chosenStep N (m + 1) S (Classical.decRel S.tree.1.Adj)).1 := by
  classical
  let step := @PruferState.chosenStep N (m + 1) S (Classical.decRel S.tree.1.Adj)
  change S.label x ≠ step.1
  change S.label x ∉ pruferCodeSupport (Fin.cases step.1 (pruferEncodeState m step.2)) at hnot
  exact not_mem_pruferCodeSupport_cons_head hnot

private theorem pruferEncodeState_succ_not_mem_tail {N m : Nat}
    (S : PruferState N (m + 3)) (x : Fin (m + 3))
    (hnot : S.label x ∉ pruferCodeSupport (pruferEncodeState (m + 1) S)) :
    S.label x ∉
      pruferCodeSupport
        (pruferEncodeState m
          (@PruferState.chosenStep N (m + 1) S (Classical.decRel S.tree.1.Adj)).2) := by
  classical
  let step := @PruferState.chosenStep N (m + 1) S (Classical.decRel S.tree.1.Adj)
  change S.label x ∉ pruferCodeSupport (pruferEncodeState m step.2)
  change S.label x ∉ pruferCodeSupport (Fin.cases step.1 (pruferEncodeState m step.2)) at hnot
  exact not_mem_pruferCodeSupport_cons_tail hnot

private theorem pruferEncodeState_succ_not_mem_ne_chosenLeaf_neighbor {N m : Nat}
    (S : PruferState N (m + 3)) (x : Fin (m + 3))
    (hnot : S.label x ∉ pruferCodeSupport (pruferEncodeState (m + 1) S)) :
    x ≠ @leafNeighbor (m + 3) S.tree (Classical.decRel S.tree.1.Adj)
      (@chosenLeaf (m + 1) S.tree (Classical.decRel S.tree.1.Adj))
      (@chosenLeaf_degree (m + 1) S.tree (Classical.decRel S.tree.1.Adj)) := by
  intro hx
  have hhead := pruferEncodeState_succ_not_mem_head S x hnot
  exact hhead (by
    dsimp [PruferState.chosenStep, PruferState.deleteLeafStep]
    rw [hx])

private theorem pruferEncodeState_succ_not_mem_support_chosenLeaf_label {N m : Nat}
    (S : PruferState N (m + 3)) :
    S.label (@chosenLeaf (m + 1) S.tree (Classical.decRel S.tree.1.Adj)) ∉
      pruferCodeSupport (pruferEncodeState (m + 1) S) := by
  intro hmem
  rw [mem_pruferCodeSupport] at hmem
  obtain ⟨i, hi⟩ := hmem
  cases i using Fin.cases with
  | zero =>
      exact pruferEncodeState_succ_zero_ne_chosenLeaf_label S hi
  | succ j =>
      exact pruferEncodeState_succ_tail_ne_chosenLeaf_label S j hi

private theorem PruferState.chosenLeaf_label_mem_labelFinset {N m : Nat}
    (S : PruferState N (m + 3)) :
    S.label (@chosenLeaf (m + 1) S.tree (Classical.decRel S.tree.1.Adj)) ∈
      S.labelFinset := by
  exact (PruferState.mem_labelFinset S _).mpr
    ⟨@chosenLeaf (m + 1) S.tree (Classical.decRel S.tree.1.Adj), rfl⟩

/-- The edges already decoded and the labels still available for new edges. -/
private structure PruferDecodeState (N : Nat) where
  graph : SimpleGraph (Fin N)
  remaining : Finset (Fin N)

private def PruferDecodeState.NoRemainingEdge {N : Nat} (S : PruferDecodeState N) : Prop :=
  ∀ {u v : Fin N}, u ∈ S.remaining → v ∈ S.remaining → ¬ S.graph.Adj u v

private def PruferDecodeState.ReachesRemaining {N : Nat} (S : PruferDecodeState N) : Prop :=
  ∀ v : Fin N, ∃ r : Fin N, r ∈ S.remaining ∧ S.graph.Reachable v r

private def initialPruferDecodeState (N : Nat) : PruferDecodeState N where
  graph := ⊥
  remaining := Finset.univ

private theorem PruferDecodeState.noRemainingEdge_initial (N : Nat) :
    (initialPruferDecodeState N).NoRemainingEdge := by
  intro u v hu hv hadj
  simp [initialPruferDecodeState] at hadj

private theorem initialPruferDecodeState_code_mem_remaining {N m : Nat}
    (code : Fin m → Fin N) :
    ∀ i, code i ∈ (initialPruferDecodeState N).remaining := by
  intro i
  simp [initialPruferDecodeState]

private theorem PruferDecodeState.reachesRemaining_initial (N : Nat) :
    (initialPruferDecodeState N).ReachesRemaining := by
  intro v
  exact ⟨v, by simp [initialPruferDecodeState], SimpleGraph.Reachable.rfl⟩

private def PruferDecodeState.step {N m : Nat} (S : PruferDecodeState N)
    (code : Fin (m + 1) → Fin N)
    (h : (decodeLeafCandidates S.remaining code).Nonempty) : PruferDecodeState N :=
  let leaf := decodeLeaf S.remaining code h
  { graph := S.graph ⊔ SimpleGraph.edge leaf (code 0)
    remaining := S.remaining.erase leaf }

private def PruferDecodeState.stepOfLength {N m : Nat} (S : PruferDecodeState N)
    (code : Fin (m + 1) → Fin N)
    (hcard : m + 1 < Finset.card S.remaining) : PruferDecodeState N :=
  S.step code (decodeLeafCandidates_nonempty_of_length_lt_remaining S.remaining code hcard)

private theorem PruferDecodeState.step_remaining_subset {N m : Nat} (S : PruferDecodeState N)
    (code : Fin (m + 1) → Fin N)
    (h : (decodeLeafCandidates S.remaining code).Nonempty) :
    (S.step code h).remaining ⊆ S.remaining := by
  intro v hv
  exact Finset.mem_of_mem_erase hv

private theorem PruferDecodeState.stepOfLength_remaining_subset {N m : Nat}
    (S : PruferDecodeState N) (code : Fin (m + 1) → Fin N)
    (hcard : m + 1 < Finset.card S.remaining) :
    (S.stepOfLength code hcard).remaining ⊆ S.remaining := by
  exact PruferDecodeState.step_remaining_subset S code _

private theorem PruferDecodeState.step_remaining_card_add_one {N m : Nat}
    (S : PruferDecodeState N) (code : Fin (m + 1) → Fin N)
    (h : (decodeLeafCandidates S.remaining code).Nonempty) :
    Finset.card (S.step code h).remaining + 1 = Finset.card S.remaining := by
  dsimp [PruferDecodeState.step]
  exact Finset.card_erase_add_one (decodeLeaf_mem_remaining S.remaining code h)

private theorem PruferDecodeState.stepOfLength_remaining_card_add_one {N m : Nat}
    (S : PruferDecodeState N) (code : Fin (m + 1) → Fin N)
    (hcard : m + 1 < Finset.card S.remaining) :
    Finset.card (S.stepOfLength code hcard).remaining + 1 =
      Finset.card S.remaining := by
  exact PruferDecodeState.step_remaining_card_add_one S code _

private theorem PruferDecodeState.step_leaf_not_remaining {N m : Nat} (S : PruferDecodeState N)
    (code : Fin (m + 1) → Fin N)
    (h : (decodeLeafCandidates S.remaining code).Nonempty) :
    decodeLeaf S.remaining code h ∉ (S.step code h).remaining := by
  simp [PruferDecodeState.step]

private theorem PruferDecodeState.stepOfLength_leaf_not_remaining {N m : Nat}
    (S : PruferDecodeState N) (code : Fin (m + 1) → Fin N)
    (hcard : m + 1 < Finset.card S.remaining) :
    decodeLeaf S.remaining code
        (decodeLeafCandidates_nonempty_of_length_lt_remaining S.remaining code hcard) ∉
      (S.stepOfLength code hcard).remaining := by
  exact PruferDecodeState.step_leaf_not_remaining S code _

private theorem decodeLeaf_ne_code_zero {N m : Nat} (remaining : Finset (Fin N))
    (code : Fin (m + 1) → Fin N)
    (h : (decodeLeafCandidates remaining code).Nonempty) :
    decodeLeaf remaining code h ≠ code 0 := by
  intro heq
  have hmem : decodeLeaf remaining code h ∈ pruferCodeSupport code := by
    exact (mem_pruferCodeSupport code (decodeLeaf remaining code h)).mpr ⟨0, heq.symm⟩
  exact decodeLeaf_not_mem_code remaining code h hmem

private theorem PruferDecodeState.step_new_edge {N m : Nat} (S : PruferDecodeState N)
    (code : Fin (m + 1) → Fin N)
    (h : (decodeLeafCandidates S.remaining code).Nonempty) :
    (S.step code h).graph.Adj (decodeLeaf S.remaining code h) (code 0) := by
  dsimp [PruferDecodeState.step]
  rw [SimpleGraph.sup_adj]
  right
  exact (SimpleGraph.edge_adj (decodeLeaf S.remaining code h) (code 0)
    (decodeLeaf S.remaining code h) (code 0)).mpr
    ⟨Or.inl ⟨rfl, rfl⟩, decodeLeaf_ne_code_zero S.remaining code h⟩

private theorem PruferDecodeState.step_graph_le {N m : Nat} (S : PruferDecodeState N)
    (code : Fin (m + 1) → Fin N)
    (h : (decodeLeafCandidates S.remaining code).Nonempty) :
    S.graph ≤ (S.step code h).graph := by
  dsimp [PruferDecodeState.step]
  exact le_sup_left

private theorem PruferDecodeState.step_reachable_of_graph_reachable {N m : Nat}
    (S : PruferDecodeState N) (code : Fin (m + 1) → Fin N)
    (h : (decodeLeafCandidates S.remaining code).Nonempty) {u v : Fin N}
    (hreach : S.graph.Reachable u v) :
    (S.step code h).graph.Reachable u v := by
  exact hreach.mono (PruferDecodeState.step_graph_le S code h)

private theorem PruferDecodeState.step_leaf_reachable_code_zero {N m : Nat}
    (S : PruferDecodeState N) (code : Fin (m + 1) → Fin N)
    (h : (decodeLeafCandidates S.remaining code).Nonempty) :
    (S.step code h).graph.Reachable (decodeLeaf S.remaining code h) (code 0) := by
  exact (PruferDecodeState.step_new_edge S code h).reachable

private theorem PruferDecodeState.reachesRemaining_step {N m : Nat}
    (S : PruferDecodeState N) (code : Fin (m + 1) → Fin N)
    (h : (decodeLeafCandidates S.remaining code).Nonempty)
    (hS : S.ReachesRemaining) (hcode0 : code 0 ∈ S.remaining) :
    (S.step code h).ReachesRemaining := by
  intro v
  obtain ⟨r, hr, hvr⟩ := hS v
  by_cases hrleaf : r = decodeLeaf S.remaining code h
  · refine ⟨code 0, ?_, ?_⟩
    · dsimp [PruferDecodeState.step]
      exact Finset.mem_erase.mpr
        ⟨(decodeLeaf_ne_code_zero S.remaining code h).symm, hcode0⟩
    · subst hrleaf
      exact (PruferDecodeState.step_reachable_of_graph_reachable S code h hvr).trans
        (PruferDecodeState.step_leaf_reachable_code_zero S code h)
  · refine ⟨r, ?_, ?_⟩
    · dsimp [PruferDecodeState.step]
      exact Finset.mem_erase.mpr ⟨hrleaf, hr⟩
    · exact PruferDecodeState.step_reachable_of_graph_reachable S code h hvr

private theorem PruferDecodeState.stepOfLength_graph_le {N m : Nat}
    (S : PruferDecodeState N) (code : Fin (m + 1) → Fin N)
    (hcard : m + 1 < Finset.card S.remaining) :
    S.graph ≤ (S.stepOfLength code hcard).graph := by
  exact PruferDecodeState.step_graph_le S code _

private theorem PruferDecodeState.stepOfLength_new_edge {N m : Nat}
    (S : PruferDecodeState N) (code : Fin (m + 1) → Fin N)
    (hcard : m + 1 < Finset.card S.remaining) :
    (S.stepOfLength code hcard).graph.Adj
      (decodeLeaf S.remaining code
        (decodeLeafCandidates_nonempty_of_length_lt_remaining S.remaining code hcard))
      (code 0) := by
  exact PruferDecodeState.step_new_edge S code _

private theorem PruferDecodeState.reachesRemaining_stepOfLength {N m : Nat}
    (S : PruferDecodeState N) (code : Fin (m + 1) → Fin N)
    (hcard : m + 1 < Finset.card S.remaining)
    (hS : S.ReachesRemaining) (hcode : ∀ i, code i ∈ S.remaining) :
    (S.stepOfLength code hcard).ReachesRemaining := by
  exact PruferDecodeState.reachesRemaining_step S code _ hS (hcode 0)

private theorem PruferDecodeState.step_code_zero_mem_remaining {N m : Nat}
    (S : PruferDecodeState N) (code : Fin (m + 1) → Fin N)
    (h : (decodeLeafCandidates S.remaining code).Nonempty)
    (hcode : ∀ i, code i ∈ S.remaining) :
    code 0 ∈ (S.step code h).remaining := by
  dsimp [PruferDecodeState.step]
  exact Finset.mem_erase.mpr
    ⟨(decodeLeaf_ne_code_zero S.remaining code h).symm, hcode 0⟩

private theorem PruferDecodeState.stepOfLength_code_zero_mem_remaining {N m : Nat}
    (S : PruferDecodeState N) (code : Fin (m + 1) → Fin N)
    (hcard : m + 1 < Finset.card S.remaining)
    (hcode : ∀ i, code i ∈ S.remaining) :
    code 0 ∈ (S.stepOfLength code hcard).remaining := by
  exact PruferDecodeState.step_code_zero_mem_remaining S code _ hcode

private theorem PruferDecodeState.step_tail_mem_remaining {N m : Nat} (S : PruferDecodeState N)
    (code : Fin (m + 1) → Fin N)
    (h : (decodeLeafCandidates S.remaining code).Nonempty)
    (hcode : ∀ i, code i ∈ S.remaining) :
    ∀ i : Fin m, pruferCodeTail code i ∈ (S.step code h).remaining := by
  intro i
  have hin : code i.succ ∈ S.remaining := hcode i.succ
  have hne : code i.succ ≠ decodeLeaf S.remaining code h := by
    intro heq
    have hmem : decodeLeaf S.remaining code h ∈ pruferCodeSupport code := by
      rw [← heq]
      exact (mem_pruferCodeSupport code (code i.succ)).mpr ⟨i.succ, rfl⟩
    exact decodeLeaf_not_mem_code S.remaining code h hmem
  dsimp [PruferDecodeState.step, pruferCodeTail]
  exact Finset.mem_erase.mpr ⟨hne, hin⟩

private theorem PruferDecodeState.stepOfLength_tail_mem_remaining {N m : Nat}
    (S : PruferDecodeState N) (code : Fin (m + 1) → Fin N)
    (hcard : m + 1 < Finset.card S.remaining)
    (hcode : ∀ i, code i ∈ S.remaining) :
    ∀ i : Fin m, pruferCodeTail code i ∈ (S.stepOfLength code hcard).remaining := by
  exact PruferDecodeState.step_tail_mem_remaining S code _ hcode

private theorem PruferDecodeState.step_adj_iff_of_not_mem_remaining_not_mem_code {N m : Nat}
    (S : PruferDecodeState N) (code : Fin (m + 1) → Fin N)
    (h : (decodeLeafCandidates S.remaining code).Nonempty) {v w : Fin N}
    (hvrem : v ∉ S.remaining) (hvcode : v ∉ pruferCodeSupport code) :
    (S.step code h).graph.Adj v w ↔ S.graph.Adj v w := by
  dsimp [PruferDecodeState.step]
  rw [SimpleGraph.sup_adj]
  constructor
  · intro hadj
    rcases hadj with hadjS | hadjE
    · exact hadjS
    · have hedge := (SimpleGraph.edge_adj (decodeLeaf S.remaining code h) (code 0) v w).mp hadjE
      rcases hedge.1 with hleft | hright
      · exact False.elim (hvrem (by
          rw [hleft.1]
          exact decodeLeaf_mem_remaining S.remaining code h))
      · exact False.elim (hvcode ((mem_pruferCodeSupport code v).mpr ⟨0, hright.1.symm⟩))
  · intro hadj
    exact Or.inl hadj

private theorem PruferDecodeState.stepOfLength_adj_iff_of_not_mem_remaining_not_mem_code
    {N m : Nat} (S : PruferDecodeState N) (code : Fin (m + 1) → Fin N)
    (hcard : m + 1 < Finset.card S.remaining) {v w : Fin N}
    (hvrem : v ∉ S.remaining) (hvcode : v ∉ pruferCodeSupport code) :
    (S.stepOfLength code hcard).graph.Adj v w ↔ S.graph.Adj v w := by
  exact PruferDecodeState.step_adj_iff_of_not_mem_remaining_not_mem_code S code _ hvrem hvcode

private theorem PruferDecodeState.noRemainingEdge_step {N m : Nat} (S : PruferDecodeState N)
    (code : Fin (m + 1) → Fin N)
    (h : (decodeLeafCandidates S.remaining code).Nonempty)
    (hS : S.NoRemainingEdge) :
    (S.step code h).NoRemainingEdge := by
  intro u v hu hv hadj
  have huS : u ∈ S.remaining := Finset.mem_of_mem_erase hu
  have hvS : v ∈ S.remaining := Finset.mem_of_mem_erase hv
  have huleaf : u ≠ decodeLeaf S.remaining code h := (Finset.mem_erase.mp hu).1
  have hvleaf : v ≠ decodeLeaf S.remaining code h := (Finset.mem_erase.mp hv).1
  dsimp [PruferDecodeState.step] at hadj
  rw [SimpleGraph.sup_adj] at hadj
  rcases hadj with hadjS | hadjE
  · exact hS huS hvS hadjS
  · have hedge := (SimpleGraph.edge_adj (decodeLeaf S.remaining code h) (code 0) u v).mp hadjE
    rcases hedge.1 with hleft | hright
    · exact huleaf hleft.1
    · exact hvleaf hright.2

private theorem PruferDecodeState.noRemainingEdge_stepOfLength {N m : Nat}
    (S : PruferDecodeState N) (code : Fin (m + 1) → Fin N)
    (hcard : m + 1 < Finset.card S.remaining)
    (hS : S.NoRemainingEdge) :
    (S.stepOfLength code hcard).NoRemainingEdge := by
  exact PruferDecodeState.noRemainingEdge_step S code _ hS

private theorem PruferDecodeState.card_edgeSet_step_of_noRemainingEdge {N m : Nat}
    (S : PruferDecodeState N) (code : Fin (m + 1) → Fin N)
    (h : (decodeLeafCandidates S.remaining code).Nonempty)
    (hS : S.NoRemainingEdge) (hcode0 : code 0 ∈ S.remaining) :
    Nat.card (S.step code h).graph.edgeSet = Nat.card S.graph.edgeSet + 1 := by
  classical
  dsimp [PruferDecodeState.step]
  have hcard := S.graph.card_edgeFinset_sup_edge
    (hS (decodeLeaf_mem_remaining S.remaining code h) hcode0)
    (decodeLeaf_ne_code_zero S.remaining code h)
  rw [Set.ncard_eq_toFinset_card', Set.ncard_eq_toFinset_card']
  exact hcard

private theorem PruferDecodeState.card_edgeSet_stepOfLength_of_noRemainingEdge {N m : Nat}
    (S : PruferDecodeState N) (code : Fin (m + 1) → Fin N)
    (hcard : m + 1 < Finset.card S.remaining)
    (hS : S.NoRemainingEdge) (hcode : ∀ i, code i ∈ S.remaining) :
    Nat.card (S.stepOfLength code hcard).graph.edgeSet =
      Nat.card S.graph.edgeSet + 1 := by
  exact PruferDecodeState.card_edgeSet_step_of_noRemainingEdge S code _ hS (hcode 0)

private noncomputable def pruferDecodeStateAux {N : Nat} :
    (m : Nat) → (S : PruferDecodeState N) → (code : Fin m → Fin N) →
      (m + 2 = Finset.card S.remaining) → PruferDecodeState N
  | 0, S, _code, _hcard => S
  | m + 1, S, code, hcard => by
      have hstep : m + 1 < Finset.card S.remaining := by omega
      have hnext : m + 2 = Finset.card (S.stepOfLength code hstep).remaining := by
        have hc := PruferDecodeState.stepOfLength_remaining_card_add_one S code hstep
        omega
      exact pruferDecodeStateAux m (S.stepOfLength code hstep) (pruferCodeTail code) hnext

private theorem pruferDecodeStateAux_succ {N m : Nat} (S : PruferDecodeState N)
    (code : Fin (m + 1) → Fin N)
    (hcard : m + 3 = Finset.card S.remaining) :
    pruferDecodeStateAux (m + 1) S code hcard =
      (let hstep : m + 1 < Finset.card S.remaining := by omega
       let hnext : m + 2 = Finset.card (S.stepOfLength code hstep).remaining := by
        have hc := PruferDecodeState.stepOfLength_remaining_card_add_one S code hstep
        omega
       pruferDecodeStateAux m (S.stepOfLength code hstep) (pruferCodeTail code) hnext) := by
  rfl

private theorem pruferDecodeStateAux_remaining_subset {N : Nat} :
    (m : Nat) → (S : PruferDecodeState N) → (code : Fin m → Fin N) →
      (hcard : m + 2 = Finset.card S.remaining) →
      (pruferDecodeStateAux m S code hcard).remaining ⊆ S.remaining
  | 0, _S, _code, _hcard => by
      intro v hv
      exact hv
  | _m + 1, _S, _code, _hcard => by
      unfold pruferDecodeStateAux
      exact subset_trans (pruferDecodeStateAux_remaining_subset _ _ _ _)
        (PruferDecodeState.stepOfLength_remaining_subset _ _ _)

private theorem pruferDecodeStateAux_graph_le {N : Nat} :
    (m : Nat) → (S : PruferDecodeState N) → (code : Fin m → Fin N) →
      (hcard : m + 2 = Finset.card S.remaining) →
      S.graph ≤ (pruferDecodeStateAux m S code hcard).graph
  | 0, _S, _code, _hcard => by
      rfl
  | _m + 1, _S, _code, _hcard => by
      unfold pruferDecodeStateAux
      exact le_trans (PruferDecodeState.stepOfLength_graph_le _ _ _)
        (pruferDecodeStateAux_graph_le _ _ _ _)

private theorem pruferDecodeStateAux_adj_iff_of_not_mem_remaining_not_mem_code {N m : Nat}
    (S : PruferDecodeState N) (code : Fin m → Fin N)
    (hcard : m + 2 = Finset.card S.remaining) {v w : Fin N}
    (hvrem : v ∉ S.remaining) (hvcode : v ∉ pruferCodeSupport code) :
    (pruferDecodeStateAux m S code hcard).graph.Adj v w ↔ S.graph.Adj v w := by
  induction m generalizing S with
  | zero =>
      rfl
  | succ m ih =>
      unfold pruferDecodeStateAux
      have hstep : m + 1 < Finset.card S.remaining := by omega
      have hvstep :
          v ∉ (S.stepOfLength code hstep).remaining := by
        intro hv
        exact hvrem (PruferDecodeState.stepOfLength_remaining_subset S code hstep hv)
      have hvtail : v ∉ pruferCodeSupport (pruferCodeTail code) := by
        intro hv
        rw [mem_pruferCodeSupport] at hv
        obtain ⟨i, hi⟩ := hv
        exact hvcode ((mem_pruferCodeSupport code v).mpr ⟨i.succ, hi⟩)
      rw [ih (S.stepOfLength code hstep) (pruferCodeTail code) _ hvstep hvtail]
      exact PruferDecodeState.stepOfLength_adj_iff_of_not_mem_remaining_not_mem_code
        S code hstep hvrem hvcode

private theorem pruferDecodeStateAux_noRemainingEdge {N : Nat} :
    (m : Nat) → (S : PruferDecodeState N) → (code : Fin m → Fin N) →
      (hcard : m + 2 = Finset.card S.remaining) →
      S.NoRemainingEdge →
      (pruferDecodeStateAux m S code hcard).NoRemainingEdge
  | 0, _S, _code, _hcard, hS => hS
  | _m + 1, _S, _code, _hcard, hS => by
      unfold pruferDecodeStateAux
      exact pruferDecodeStateAux_noRemainingEdge _ _ _ _
        (PruferDecodeState.noRemainingEdge_stepOfLength _ _ _ hS)

private theorem pruferDecodeStateAux_reachesRemaining {N : Nat} :
    (m : Nat) → (S : PruferDecodeState N) → (code : Fin m → Fin N) →
      (hcard : m + 2 = Finset.card S.remaining) →
      (∀ i, code i ∈ S.remaining) → S.ReachesRemaining →
      (pruferDecodeStateAux m S code hcard).ReachesRemaining
  | 0, _S, _code, _hcard, _hcode, hS => hS
  | _m + 1, S, code, hcard, hcode, hS => by
      unfold pruferDecodeStateAux
      exact pruferDecodeStateAux_reachesRemaining _ _ _ _
        (PruferDecodeState.stepOfLength_tail_mem_remaining S code (by omega) hcode)
        (PruferDecodeState.reachesRemaining_stepOfLength S code (by omega) hS hcode)

private theorem pruferDecodeStateAux_edgeSet_card_add_remaining_card {N : Nat} :
    (m : Nat) → (S : PruferDecodeState N) → (code : Fin m → Fin N) →
      (hcard : m + 2 = Finset.card S.remaining) →
      (∀ i, code i ∈ S.remaining) → S.NoRemainingEdge →
      Nat.card (pruferDecodeStateAux m S code hcard).graph.edgeSet +
          Finset.card (pruferDecodeStateAux m S code hcard).remaining =
        Nat.card S.graph.edgeSet + Finset.card S.remaining
  | 0, _S, _code, _hcard, _hcode, _hS => rfl
  | _m + 1, S, code, hcard, hcode, hS => by
      unfold pruferDecodeStateAux
      have hstep : _m + 1 < Finset.card S.remaining := by omega
      have hnext : _m + 2 = Finset.card (S.stepOfLength code hstep).remaining := by
        have hc := PruferDecodeState.stepOfLength_remaining_card_add_one S code hstep
        omega
      have hNo : (S.stepOfLength code hstep).NoRemainingEdge :=
        PruferDecodeState.noRemainingEdge_stepOfLength S code hstep hS
      have hind := pruferDecodeStateAux_edgeSet_card_add_remaining_card _ _ _ hnext
        (PruferDecodeState.stepOfLength_tail_mem_remaining S code hstep hcode) hNo
      rw [hind]
      have hedge :=
        PruferDecodeState.card_edgeSet_stepOfLength_of_noRemainingEdge S code hstep hS hcode
      have hrem := PruferDecodeState.stepOfLength_remaining_card_add_one S code hstep
      omega

private noncomputable def pruferDecodeState {n : Nat} (code : Fin n → Fin (n + 2)) :
    PruferDecodeState (n + 2) :=
  pruferDecodeStateAux n (initialPruferDecodeState (n + 2)) code
    (by simp [initialPruferDecodeState])

private theorem pruferDecodeState_noRemainingEdge {n : Nat} (code : Fin n → Fin (n + 2)) :
    (pruferDecodeState code).NoRemainingEdge := by
  exact pruferDecodeStateAux_noRemainingEdge n (initialPruferDecodeState (n + 2)) code
    (by simp [initialPruferDecodeState]) (PruferDecodeState.noRemainingEdge_initial (n + 2))

private theorem pruferDecodeState_reachesRemaining {n : Nat} (code : Fin n → Fin (n + 2)) :
    (pruferDecodeState code).ReachesRemaining := by
  exact pruferDecodeStateAux_reachesRemaining n (initialPruferDecodeState (n + 2)) code
    (by simp [initialPruferDecodeState])
    (initialPruferDecodeState_code_mem_remaining code)
    (PruferDecodeState.reachesRemaining_initial (n + 2))

private theorem pruferDecodeState_edgeSet_card_add_remaining_card {n : Nat}
    (code : Fin n → Fin (n + 2)) :
    Nat.card (pruferDecodeState code).graph.edgeSet +
        Finset.card (pruferDecodeState code).remaining = n + 2 := by
  have h := pruferDecodeStateAux_edgeSet_card_add_remaining_card n
    (initialPruferDecodeState (n + 2)) code (by simp [initialPruferDecodeState])
    (initialPruferDecodeState_code_mem_remaining code)
    (PruferDecodeState.noRemainingEdge_initial (n + 2))
  simpa [pruferDecodeState, initialPruferDecodeState] using h

private theorem pruferDecodeStateAux_remaining_card {N : Nat} :
    (m : Nat) → (S : PruferDecodeState N) → (code : Fin m → Fin N) →
      (hcard : m + 2 = Finset.card S.remaining) →
      2 = Finset.card (pruferDecodeStateAux m S code hcard).remaining
  | 0, _S, _code, hcard => hcard
  | _m + 1, _S, _code, _hcard => by
      unfold pruferDecodeStateAux
      apply pruferDecodeStateAux_remaining_card

private theorem pruferDecodeState_remaining_card {n : Nat} (code : Fin n → Fin (n + 2)) :
    Finset.card (pruferDecodeState code).remaining = 2 := by
  exact (pruferDecodeStateAux_remaining_card n (initialPruferDecodeState (n + 2)) code
    (by simp [initialPruferDecodeState])).symm

private noncomputable def finalLeft {N : Nat} (S : PruferDecodeState N)
    (hcard : Finset.card S.remaining = 2) : Fin N :=
  (Finset.card_eq_two.mp hcard).choose

private noncomputable def finalRight {N : Nat} (S : PruferDecodeState N)
    (hcard : Finset.card S.remaining = 2) : Fin N :=
  (Finset.card_eq_two.mp hcard).choose_spec.choose

private theorem finalLeft_ne_finalRight {N : Nat} (S : PruferDecodeState N)
    (hcard : Finset.card S.remaining = 2) :
    finalLeft S hcard ≠ finalRight S hcard := by
  exact (Finset.card_eq_two.mp hcard).choose_spec.choose_spec.1

private theorem remaining_eq_finalPair {N : Nat} (S : PruferDecodeState N)
    (hcard : Finset.card S.remaining = 2) :
    S.remaining = {finalLeft S hcard, finalRight S hcard} := by
  exact (Finset.card_eq_two.mp hcard).choose_spec.choose_spec.2

private theorem finalLeft_mem_remaining {N : Nat} (S : PruferDecodeState N)
    (hcard : Finset.card S.remaining = 2) :
    finalLeft S hcard ∈ S.remaining := by
  rw [remaining_eq_finalPair S hcard]
  simp

private theorem finalRight_mem_remaining {N : Nat} (S : PruferDecodeState N)
    (hcard : Finset.card S.remaining = 2) :
    finalRight S hcard ∈ S.remaining := by
  rw [remaining_eq_finalPair S hcard]
  simp

private theorem PruferDecodeState.not_adj_finalPair_of_noRemainingEdge {N : Nat}
    (S : PruferDecodeState N) (hcard : Finset.card S.remaining = 2)
    (hS : S.NoRemainingEdge) :
    ¬ S.graph.Adj (finalLeft S hcard) (finalRight S hcard) := by
  exact hS (finalLeft_mem_remaining S hcard) (finalRight_mem_remaining S hcard)

private noncomputable def PruferDecodeState.finish {N : Nat} (S : PruferDecodeState N)
    (hcard : Finset.card S.remaining = 2) : SimpleGraph (Fin N) :=
  S.graph ⊔ SimpleGraph.edge (finalLeft S hcard) (finalRight S hcard)

private theorem PruferDecodeState.card_edgeSet_finish_of_noRemainingEdge {N : Nat}
    (S : PruferDecodeState N) (hcard : Finset.card S.remaining = 2)
    (hS : S.NoRemainingEdge) :
    Nat.card (S.finish hcard).edgeSet = Nat.card S.graph.edgeSet + 1 := by
  classical
  dsimp [PruferDecodeState.finish]
  have h := S.graph.card_edgeFinset_sup_edge
    (PruferDecodeState.not_adj_finalPair_of_noRemainingEdge S hcard hS)
    (finalLeft_ne_finalRight S hcard)
  rw [Set.ncard_eq_toFinset_card', Set.ncard_eq_toFinset_card']
  exact h

private theorem PruferDecodeState.finish_graph_le {N : Nat} (S : PruferDecodeState N)
    (hcard : Finset.card S.remaining = 2) :
    S.graph ≤ S.finish hcard := by
  dsimp [PruferDecodeState.finish]
  exact le_sup_left

private theorem PruferDecodeState.finish_final_edge {N : Nat} (S : PruferDecodeState N)
    (hcard : Finset.card S.remaining = 2) :
    (S.finish hcard).Adj (finalLeft S hcard) (finalRight S hcard) := by
  dsimp [PruferDecodeState.finish]
  rw [SimpleGraph.sup_adj]
  right
  exact (SimpleGraph.edge_adj (finalLeft S hcard) (finalRight S hcard)
    (finalLeft S hcard) (finalRight S hcard)).mpr
    ⟨Or.inl ⟨rfl, rfl⟩, finalLeft_ne_finalRight S hcard⟩

private theorem PruferDecodeState.finish_adj_iff_of_not_mem_remaining {N : Nat}
    (S : PruferDecodeState N) (hcard : Finset.card S.remaining = 2)
    {v w : Fin N} (hvrem : v ∉ S.remaining) :
    (S.finish hcard).Adj v w ↔ S.graph.Adj v w := by
  dsimp [PruferDecodeState.finish]
  rw [SimpleGraph.sup_adj]
  constructor
  · intro hadj
    rcases hadj with hadjS | hadjE
    · exact hadjS
    · have hedge :=
        (SimpleGraph.edge_adj (finalLeft S hcard) (finalRight S hcard) v w).mp hadjE
      rcases hedge.1 with hleft | hright
      · exact False.elim (hvrem (by
          rw [hleft.1]
          exact finalLeft_mem_remaining S hcard))
      · exact False.elim (hvrem (by
          rw [hright.1]
          exact finalRight_mem_remaining S hcard))
  · intro hadj
    exact Or.inl hadj

private theorem pruferDecodeStateAux_exists_adj_of_mem_remaining_not_mem_code {N : Nat} :
    (m : Nat) → (S : PruferDecodeState N) → (code : Fin m → Fin N) →
      (hcard : m + 2 = Finset.card S.remaining) →
      (∀ i, code i ∈ S.remaining) → {v : Fin N} →
      v ∈ S.remaining → v ∉ pruferCodeSupport code →
      ∃ w, w ∈ S.remaining ∧ w ≠ v ∧
        ((pruferDecodeStateAux m S code hcard).finish
          (pruferDecodeStateAux_remaining_card m S code hcard).symm).Adj v w
  | 0, S, _code, hcard, _hcode, v, hvrem, _hvcode => by
      have hfin : Finset.card S.remaining = 2 := by omega
      by_cases hvleft : v = finalLeft S hfin
      · refine ⟨finalRight S hfin, finalRight_mem_remaining S hfin, ?_, ?_⟩
        · intro hrv
          exact (finalLeft_ne_finalRight S hfin) (hvleft.symm.trans hrv.symm)
        · simpa only [pruferDecodeStateAux, hvleft] using PruferDecodeState.finish_final_edge S hfin
      · have hvpair : v ∈ ({finalLeft S hfin, finalRight S hfin} : Finset (Fin N)) := by
          simpa [remaining_eq_finalPair S hfin] using hvrem
        rw [Finset.mem_insert, Finset.mem_singleton] at hvpair
        rcases hvpair with hvleft' | hvright
        · exact False.elim (hvleft hvleft')
        · refine ⟨finalLeft S hfin, finalLeft_mem_remaining S hfin, ?_, ?_⟩
          · intro hlv
            exact hvleft hlv.symm
          · simpa only [pruferDecodeStateAux, hvright] using
              (PruferDecodeState.finish_final_edge S hfin).symm
  | m + 1, S, code, hcard, hcode, v, hvrem, hvcode => by
      let hstep : m + 1 < Finset.card S.remaining := by omega
      let D1 := S.stepOfLength code hstep
      have hnext : m + 2 = Finset.card D1.remaining := by
        have hc := PruferDecodeState.stepOfLength_remaining_card_add_one S code hstep
        have hD1card : Finset.card D1.remaining + 1 = Finset.card S.remaining := by
          simpa [D1] using hc
        omega
      let Df := pruferDecodeStateAux m D1 (pruferCodeTail code) hnext
      change ∃ w, w ∈ S.remaining ∧ w ≠ v ∧
        (Df.finish
          (pruferDecodeStateAux_remaining_card m D1 (pruferCodeTail code) hnext).symm).Adj v w
      let leaf := decodeLeaf S.remaining code
        (decodeLeafCandidates_nonempty_of_length_lt_remaining S.remaining code hstep)
      by_cases hvleaf : v = leaf
      · refine ⟨code 0, hcode 0, ?_, ?_⟩
        · intro h0v
          exact decodeLeaf_ne_code_zero S.remaining code _ (hvleaf.symm.trans h0v.symm)
        · have hadjD1 : D1.graph.Adj v (code 0) := by
            simpa [D1, leaf, hvleaf] using PruferDecodeState.stepOfLength_new_edge S code hstep
          have hadjDf : Df.graph.Adj v (code 0) :=
            pruferDecodeStateAux_graph_le m D1 (pruferCodeTail code) hnext hadjD1
          exact PruferDecodeState.finish_graph_le Df _ hadjDf
      · have hvD1 : v ∈ D1.remaining := by
          dsimp [D1, PruferDecodeState.stepOfLength, PruferDecodeState.step, leaf]
          exact Finset.mem_erase.mpr ⟨hvleaf, hvrem⟩
        have hvtail : v ∉ pruferCodeSupport (pruferCodeTail code) := by
          intro hmem
          rw [mem_pruferCodeSupport] at hmem
          obtain ⟨i, hi⟩ := hmem
          exact hvcode ((mem_pruferCodeSupport code v).mpr ⟨i.succ, hi⟩)
        have hcodetail : ∀ i : Fin m, pruferCodeTail code i ∈ D1.remaining := by
          exact PruferDecodeState.stepOfLength_tail_mem_remaining S code hstep hcode
        obtain ⟨w, hwD1, hwne, hadj⟩ :=
          pruferDecodeStateAux_exists_adj_of_mem_remaining_not_mem_code m D1
            (pruferCodeTail code) hnext hcodetail hvD1 hvtail
        refine ⟨w, ?_, hwne, hadj⟩
        exact PruferDecodeState.stepOfLength_remaining_subset S code hstep hwD1

private theorem pruferDecodeStateAux_code_support_exists_two_adj_remaining {N : Nat} :
    (m : Nat) → (S : PruferDecodeState N) → (code : Fin m → Fin N) →
      (hcard : m + 2 = Finset.card S.remaining) →
      (∀ i, code i ∈ S.remaining) → {v : Fin N} →
      v ∈ pruferCodeSupport code →
      ∃ w₁ w₂, w₁ ∈ S.remaining ∧ w₂ ∈ S.remaining ∧ w₁ ≠ w₂ ∧
        ((pruferDecodeStateAux m S code hcard).finish
          (pruferDecodeStateAux_remaining_card m S code hcard).symm).Adj v w₁ ∧
        ((pruferDecodeStateAux m S code hcard).finish
          (pruferDecodeStateAux_remaining_card m S code hcard).symm).Adj v w₂
  | 0, _S, code, _hcard, _hcode, v, hv => by
      rw [mem_pruferCodeSupport] at hv
      obtain ⟨i, _hi⟩ := hv
      exact Fin.elim0 i
  | m + 1, S, code, hcard, hcode, v, hv => by
      classical
      let hstep : m + 1 < Finset.card S.remaining := by omega
      let D1 := S.stepOfLength code hstep
      have hnext : m + 2 = Finset.card D1.remaining := by
        have hc := PruferDecodeState.stepOfLength_remaining_card_add_one S code hstep
        have hD1card : Finset.card D1.remaining + 1 = Finset.card S.remaining := by
          simpa [D1] using hc
        omega
      let Df := pruferDecodeStateAux m D1 (pruferCodeTail code) hnext
      let G := Df.finish
        (pruferDecodeStateAux_remaining_card m D1 (pruferCodeTail code) hnext).symm
      change ∃ w₁ w₂, w₁ ∈ S.remaining ∧ w₂ ∈ S.remaining ∧ w₁ ≠ w₂ ∧
        G.Adj v w₁ ∧ G.Adj v w₂
      have hsplit : v = code 0 ∨ v ∈ pruferCodeSupport (pruferCodeTail code) := by
        have hcodeeq : code = Fin.cases (code 0) (pruferCodeTail code) := by
          funext i
          cases i using Fin.cases <;> rfl
        rw [hcodeeq, mem_pruferCodeSupport_cons] at hv
        exact hv
      rcases hsplit with hvhead | hvtail
      · by_cases hvtail' : v ∈ pruferCodeSupport (pruferCodeTail code)
        · obtain ⟨w₁, w₂, hw₁, hw₂, hne, hadj₁, hadj₂⟩ :=
            pruferDecodeStateAux_code_support_exists_two_adj_remaining m D1
              (pruferCodeTail code) hnext
              (PruferDecodeState.stepOfLength_tail_mem_remaining S code hstep hcode)
              hvtail'
          refine ⟨w₁, w₂, ?_, ?_, hne, hadj₁, hadj₂⟩
          · exact PruferDecodeState.stepOfLength_remaining_subset S code hstep hw₁
          · exact PruferDecodeState.stepOfLength_remaining_subset S code hstep hw₂
        · let leaf := decodeLeaf S.remaining code
            (decodeLeafCandidates_nonempty_of_length_lt_remaining S.remaining code hstep)
          have hleafD1 : leaf ∉ D1.remaining :=
            PruferDecodeState.stepOfLength_leaf_not_remaining S code hstep
          have hvD1 : v ∈ D1.remaining := by
            rw [hvhead]
            exact PruferDecodeState.stepOfLength_code_zero_mem_remaining S code hstep hcode
          obtain ⟨w, hwD1, _hwne, hadjFuture⟩ :=
            pruferDecodeStateAux_exists_adj_of_mem_remaining_not_mem_code m D1
              (pruferCodeTail code) hnext
              (PruferDecodeState.stepOfLength_tail_mem_remaining S code hstep hcode)
              hvD1 hvtail'
          refine ⟨leaf, w, ?_, ?_, ?_, ?_, hadjFuture⟩
          · exact decodeLeaf_mem_remaining S.remaining code _
          · exact PruferDecodeState.stepOfLength_remaining_subset S code hstep hwD1
          · intro hleafw
            exact hleafD1 (hleafw ▸ hwD1)
          · have hadjD1 : D1.graph.Adj leaf v := by
              rw [hvhead]
              simpa [D1, leaf] using PruferDecodeState.stepOfLength_new_edge S code hstep
            have hadjDf : Df.graph.Adj leaf v :=
              pruferDecodeStateAux_graph_le m D1 (pruferCodeTail code) hnext hadjD1
            exact (PruferDecodeState.finish_graph_le Df _ hadjDf).symm
      · obtain ⟨w₁, w₂, hw₁, hw₂, hne, hadj₁, hadj₂⟩ :=
          pruferDecodeStateAux_code_support_exists_two_adj_remaining m D1
            (pruferCodeTail code) hnext
            (PruferDecodeState.stepOfLength_tail_mem_remaining S code hstep hcode)
            hvtail
        refine ⟨w₁, w₂, ?_, ?_, hne, hadj₁, hadj₂⟩
        · exact PruferDecodeState.stepOfLength_remaining_subset S code hstep hw₁
        · exact PruferDecodeState.stepOfLength_remaining_subset S code hstep hw₂

private theorem PruferState.tree_degree_ne_one_of_decode_code_support {N m : Nat}
    (D : PruferDecodeState N) (S : PruferState N (m + 2))
    [DecidableRel S.tree.1.Adj] [DecidableRel S.liftedGraph.Adj]
    (code : Fin m → Fin N) (hcard : m + 2 = Finset.card D.remaining)
    (hcode : ∀ i, code i ∈ D.remaining) (hD : D.NoRemainingEdge)
    (hlabel : S.labelFinset = D.remaining)
    (hsup : D.graph ⊔ S.liftedGraph =
      (pruferDecodeStateAux m D code hcard).finish
        (pruferDecodeStateAux_remaining_card m D code hcard).symm)
    {x : Fin (m + 2)} (hx : S.label x ∈ pruferCodeSupport code) :
    S.tree.1.degree x ≠ 1 := by
  classical
  let G := (pruferDecodeStateAux m D code hcard).finish
    (pruferDecodeStateAux_remaining_card m D code hcard).symm
  obtain ⟨w₁, w₂, hw₁, hw₂, hne, hadj₁, hadj₂⟩ :=
    pruferDecodeStateAux_code_support_exists_two_adj_remaining m D code hcard hcode hx
  have hxrem : S.label x ∈ D.remaining := by
    rw [← hlabel]
    exact (PruferState.mem_labelFinset S (S.label x)).mpr ⟨x, rfl⟩
  have hadj₁Lift : S.liftedGraph.Adj (S.label x) w₁ := by
    have hiff := sup_adj_iff_right_of_left_not_adj D.graph S.liftedGraph G
      (R := D.remaining) (by simpa [G] using hsup.symm)
      (by intro a b ha hb; exact hD ha hb) hxrem hw₁
    exact hiff.mp hadj₁
  have hadj₂Lift : S.liftedGraph.Adj (S.label x) w₂ := by
    have hiff := sup_adj_iff_right_of_left_not_adj D.graph S.liftedGraph G
      (R := D.remaining) (by simpa [G] using hsup.symm)
      (by intro a b ha hb; exact hD ha hb) hxrem hw₂
    exact hiff.mp hadj₂
  exact PruferState.tree_degree_ne_one_of_liftedGraph_degree_ne_one S
    (degree_ne_one_of_two_adj S.liftedGraph hadj₁Lift hadj₂Lift hne)

private theorem pruferDecodeStateAux_first_leaf_adj_iff_of_mem_remaining {N m : Nat}
    (D : PruferDecodeState N) (code : Fin (m + 1) → Fin N)
    (hcard : m + 3 = Finset.card D.remaining) (hD : D.NoRemainingEdge)
    {w : Fin N} (hw : w ∈ D.remaining) :
    let hstep : m + 1 < Finset.card D.remaining := by omega
    let leaf := decodeLeaf D.remaining code
      (decodeLeafCandidates_nonempty_of_length_lt_remaining D.remaining code hstep)
    ((pruferDecodeStateAux (m + 1) D code hcard).finish
      (pruferDecodeStateAux_remaining_card (m + 1) D code hcard).symm).Adj leaf w ↔
      w = code 0 := by
  dsimp only
  let hstep : m + 1 < Finset.card D.remaining := by omega
  let leaf := decodeLeaf D.remaining code
    (decodeLeafCandidates_nonempty_of_length_lt_remaining D.remaining code hstep)
  let D1 := D.stepOfLength code hstep
  have hnext : m + 2 = Finset.card D1.remaining := by
    have hc := PruferDecodeState.stepOfLength_remaining_card_add_one D code hstep
    have hD1card : Finset.card D1.remaining + 1 = Finset.card D.remaining := by
      simpa [D1] using hc
    omega
  let Df := pruferDecodeStateAux m D1 (pruferCodeTail code) hnext
  have hleafD1 : leaf ∉ D1.remaining := by
    exact PruferDecodeState.stepOfLength_leaf_not_remaining D code hstep
  have hleafTail : leaf ∉ pruferCodeSupport (pruferCodeTail code) := by
    intro hmem
    rw [mem_pruferCodeSupport] at hmem
    obtain ⟨i, hi⟩ := hmem
    have hfull : leaf ∈ pruferCodeSupport code :=
      (mem_pruferCodeSupport code leaf).mpr ⟨i.succ, hi⟩
    exact decodeLeaf_not_mem_code D.remaining code _ hfull
  have hleafDf : leaf ∉ Df.remaining := by
    intro hmem
    exact hleafD1 (pruferDecodeStateAux_remaining_subset m D1 (pruferCodeTail code) hnext hmem)
  change (Df.finish
      (pruferDecodeStateAux_remaining_card m D1 (pruferCodeTail code) hnext).symm).Adj leaf w ↔
      w = code 0
  rw [PruferDecodeState.finish_adj_iff_of_not_mem_remaining Df
    (pruferDecodeStateAux_remaining_card m D1 (pruferCodeTail code) hnext).symm hleafDf]
  rw [pruferDecodeStateAux_adj_iff_of_not_mem_remaining_not_mem_code D1
    (pruferCodeTail code) hnext hleafD1 hleafTail]
  dsimp [D1, PruferDecodeState.stepOfLength, PruferDecodeState.step]
  rw [SimpleGraph.sup_adj]
  constructor
  · intro hadj
    rcases hadj with hadjD | hedge
    · exact False.elim (hD (decodeLeaf_mem_remaining D.remaining code _) hw hadjD)
    · have he := (SimpleGraph.edge_adj leaf (code 0) leaf w).mp hedge
      rcases he.1 with h | h
      · exact h.2
      · exact False.elim (decodeLeaf_ne_code_zero D.remaining code _ h.1)
  · intro hwcode
    right
    rw [SimpleGraph.edge_adj]
    exact ⟨Or.inl ⟨rfl, hwcode⟩, by
      intro heq
      exact decodeLeaf_ne_code_zero D.remaining code _ (heq.trans hwcode)⟩

private theorem PruferState.chosenLeaf_label_eq_decodeLeaf_of_decode_state {N m : Nat}
    (D : PruferDecodeState N) (S : PruferState N (m + 3))
    [DecidableRel S.tree.1.Adj] [DecidableRel S.liftedGraph.Adj]
    (code : Fin (m + 1) → Fin N) (hcard : m + 3 = Finset.card D.remaining)
    (hcode : ∀ i, code i ∈ D.remaining) (hD : D.NoRemainingEdge)
    (hlabel : S.labelFinset = D.remaining)
    (hsup : D.graph ⊔ S.liftedGraph =
      (pruferDecodeStateAux (m + 1) D code hcard).finish
        (pruferDecodeStateAux_remaining_card (m + 1) D code hcard).symm)
    (hmono : S.LabelStrictMono) :
    let hstep : m + 1 < Finset.card D.remaining := by omega
    S.label (chosenLeaf S.tree) =
      decodeLeaf D.remaining code
        (decodeLeafCandidates_nonempty_of_length_lt_remaining D.remaining code hstep) := by
  classical
  dsimp only
  let hstep : m + 1 < Finset.card D.remaining := by omega
  let leaf := decodeLeaf D.remaining code
    (decodeLeafCandidates_nonempty_of_length_lt_remaining D.remaining code hstep)
  let G := (pruferDecodeStateAux (m + 1) D code hcard).finish
    (pruferDecodeStateAux_remaining_card (m + 1) D code hcard).symm
  have hleafRem : leaf ∈ D.remaining := decodeLeaf_mem_remaining D.remaining code _
  obtain ⟨xleaf, hxleaf⟩ : ∃ x : Fin (m + 3), S.label x = leaf := by
    exact (PruferState.mem_labelFinset S leaf).mp (by simpa [hlabel] using hleafRem)
  have hheadRem : code 0 ∈ D.remaining := hcode 0
  have hadjLiftHead : S.liftedGraph.Adj (S.label xleaf) (code 0) := by
    have hG : G.Adj leaf (code 0) := by
      exact (pruferDecodeStateAux_first_leaf_adj_iff_of_mem_remaining D code hcard hD
        hheadRem).mpr rfl
    have hiff := sup_adj_iff_right_of_left_not_adj D.graph S.liftedGraph G
      (R := D.remaining) (by simpa [G] using hsup.symm)
      (by intro a b ha hb; exact hD ha hb) hleafRem hheadRem
    simpa [hxleaf] using hiff.mp hG
  have hdegLift : S.liftedGraph.degree (S.label xleaf) = 1 := by
    rw [SimpleGraph.degree_eq_one_iff_existsUnique_adj]
    refine ⟨code 0, hadjLiftHead, ?_⟩
    intro w hw
    have hwRem : w ∈ D.remaining := by
      rw [← hlabel]
      rw [PruferState.liftedGraph, SimpleGraph.map_adj S.label S.tree.1] at hw
      obtain ⟨_a, b, _hab, _ha, hb⟩ := hw
      exact (PruferState.mem_labelFinset S w).mpr ⟨b, hb⟩
    have hG : G.Adj leaf w := by
      have hsupAdj : (D.graph ⊔ S.liftedGraph).Adj (S.label xleaf) w := Or.inr hw
      have htarget :
          ((pruferDecodeStateAux (m + 1) D code hcard).finish
            (pruferDecodeStateAux_remaining_card (m + 1) D code hcard).symm).Adj
              (S.label xleaf) w := by
        rw [← hsup]
        exact hsupAdj
      simpa [G, hxleaf] using htarget
    exact (pruferDecodeStateAux_first_leaf_adj_iff_of_mem_remaining D code hcard hD
      hwRem).mp hG
  have hdegTree : S.tree.1.degree xleaf = 1 :=
    (PruferState.liftedGraph_degree_eq_one_iff S xleaf).mp hdegLift
  have hle_chosen_xleaf : chosenLeaf S.tree ≤ xleaf := chosenLeaf_le_of_degree S.tree hdegTree
  have hxleaf_le_chosen : xleaf ≤ chosenLeaf S.tree := by
    let c := chosenLeaf S.tree
    let v := S.label c
    have hcRem : v ∈ D.remaining := by
      rw [← hlabel]
      exact (PruferState.mem_labelFinset S v).mpr ⟨c, rfl⟩
    by_cases hsupport : v ∈ pruferCodeSupport code
    · have hne := PruferState.tree_degree_ne_one_of_decode_code_support D S code hcard
        hcode hD hlabel hsup hsupport
      exact False.elim (hne (chosenLeaf_degree S.tree))
    · have hleaf_le_v : leaf ≤ v := by
        exact decodeLeaf_le_of_mem D.remaining code _ hcRem hsupport
      by_contra hnot
      have hlt : c < xleaf := lt_of_not_ge hnot
      have hltLabel : S.label c < S.label xleaf := hmono hlt
      exact (not_lt_of_ge hleaf_le_v) (by simpa [v, hxleaf] using hltLabel)
  have hchosen : chosenLeaf S.tree = xleaf := le_antisymm hle_chosen_xleaf hxleaf_le_chosen
  rw [hchosen, hxleaf]

private theorem PruferState.chosenStep_fst_eq_code_zero_of_decode_state {N m : Nat}
    (D : PruferDecodeState N) (S : PruferState N (m + 3))
    [DecidableRel S.tree.1.Adj] [DecidableRel S.liftedGraph.Adj]
    (code : Fin (m + 1) → Fin N) (hcard : m + 3 = Finset.card D.remaining)
    (hcode : ∀ i, code i ∈ D.remaining) (hD : D.NoRemainingEdge)
    (hlabel : S.labelFinset = D.remaining)
    (hsup : D.graph ⊔ S.liftedGraph =
      (pruferDecodeStateAux (m + 1) D code hcard).finish
        (pruferDecodeStateAux_remaining_card (m + 1) D code hcard).symm)
    (hmono : S.LabelStrictMono) :
    (PruferState.chosenStep S).1 = code 0 := by
  classical
  let G := (pruferDecodeStateAux (m + 1) D code hcard).finish
    (pruferDecodeStateAux_remaining_card (m + 1) D code hcard).symm
  have hheadRem : code 0 ∈ D.remaining := hcode 0
  obtain ⟨y, hy⟩ : ∃ y : Fin (m + 3), S.label y = code 0 := by
    exact (PruferState.mem_labelFinset S (code 0)).mp (by simpa [hlabel] using hheadRem)
  have hleaf :
      S.label (chosenLeaf S.tree) =
        decodeLeaf D.remaining code
          (decodeLeafCandidates_nonempty_of_length_lt_remaining D.remaining code (by omega)) := by
    simpa using PruferState.chosenLeaf_label_eq_decodeLeaf_of_decode_state D S code hcard
      hcode hD hlabel hsup hmono
  have hleafRem : S.label (chosenLeaf S.tree) ∈ D.remaining := by
    rw [← hlabel]
    exact (PruferState.mem_labelFinset S (S.label (chosenLeaf S.tree))).mpr
      ⟨chosenLeaf S.tree, rfl⟩
  have hG : G.Adj (S.label (chosenLeaf S.tree)) (code 0) := by
    have hfirst := (pruferDecodeStateAux_first_leaf_adj_iff_of_mem_remaining D code hcard hD
      hheadRem).mpr rfl
    simpa [G, hleaf] using hfirst
  have hadjLift : S.liftedGraph.Adj (S.label (chosenLeaf S.tree)) (code 0) := by
    have hiff := sup_adj_iff_right_of_left_not_adj D.graph S.liftedGraph G
      (R := D.remaining) (by simpa [G] using hsup.symm)
      (by intro a b ha hb; exact hD ha hb) hleafRem hheadRem
    exact hiff.mp hG
  have hadjTree : S.tree.1.Adj (chosenLeaf S.tree) y := by
    rw [PruferState.liftedGraph, SimpleGraph.map_adj S.label S.tree.1] at hadjLift
    obtain ⟨a, b, hab, ha, hb⟩ := hadjLift
    have ha' : a = chosenLeaf S.tree := S.label.injective ha
    have hb' : b = y := S.label.injective (hb.trans hy.symm)
    subst a
    subst b
    exact hab
  have hyNeighbor :
      y = leafNeighbor S.tree (chosenLeaf_degree S.tree) :=
    leafNeighbor_unique S.tree (chosenLeaf_degree S.tree) hadjTree
  dsimp [PruferState.chosenStep, PruferState.deleteLeafStep]
  rw [← hyNeighbor, hy]

/-- Encoding recovers the unread suffix when the reduced tree supplies the missing edges. -/
private theorem pruferEncodeState_eq_code_of_decode_state {N : Nat} :
    (m : Nat) → (D : PruferDecodeState N) → (S : PruferState N (m + 2)) →
      (code : Fin m → Fin N) →
      (hcard : m + 2 = Finset.card D.remaining) →
      (∀ i, code i ∈ D.remaining) → D.NoRemainingEdge →
      S.labelFinset = D.remaining →
      D.graph ⊔ S.liftedGraph =
        (pruferDecodeStateAux m D code hcard).finish
          (pruferDecodeStateAux_remaining_card m D code hcard).symm →
      S.LabelStrictMono →
      pruferEncodeState m S = code
  | 0, _D, _S, _code, _hcard, _hcode, _hD, _hlabel, _hsup, _hmono => by
      funext i
      exact Fin.elim0 i
  | m + 1, D, S, code, hcard, hcode, hD, hlabel, hsup, hmono => by
      classical
      let hstep : m + 1 < Finset.card D.remaining := by omega
      let D1 := D.stepOfLength code hstep
      let step := @PruferState.chosenStep N (m + 1) S (Classical.decRel S.tree.1.Adj)
      have hnext : m + 2 = Finset.card D1.remaining := by
        have hc := PruferDecodeState.stepOfLength_remaining_card_add_one D code hstep
        have hD1card : Finset.card D1.remaining + 1 = Finset.card D.remaining := by
          simpa [D1] using hc
        omega
      have hhead : step.1 = code 0 := by
        change (PruferState.chosenStep S).1 = code 0
        exact PruferState.chosenStep_fst_eq_code_zero_of_decode_state D S code hcard
          hcode hD hlabel hsup hmono
      have hleaf :
          S.label (chosenLeaf S.tree) =
            decodeLeaf D.remaining code
              (decodeLeafCandidates_nonempty_of_length_lt_remaining D.remaining code hstep) := by
        simpa [hstep] using
          PruferState.chosenLeaf_label_eq_decodeLeaf_of_decode_state D S code hcard
            hcode hD hlabel hsup hmono
      have hlabelTail : step.2.labelFinset = D1.remaining := by
        rw [@PruferState.chosenStep_labelFinset_eq_erase_chosenLeaf N (m + 1) S
          (Classical.decRel S.tree.1.Adj)]
        dsimp [D1, PruferDecodeState.stepOfLength, PruferDecodeState.step]
        rw [hlabel, hleaf]
      have hDTail : D1.NoRemainingEdge :=
        PruferDecodeState.noRemainingEdge_stepOfLength D code hstep hD
      have hcodeTail : ∀ i : Fin m, pruferCodeTail code i ∈ D1.remaining :=
        PruferDecodeState.stepOfLength_tail_mem_remaining D code hstep hcode
      have hsupTail : D1.graph ⊔ step.2.liftedGraph =
          (pruferDecodeStateAux m D1 (pruferCodeTail code) hnext).finish
            (pruferDecodeStateAux_remaining_card m D1 (pruferCodeTail code) hnext).symm := by
        have hD1graph : D1.graph =
            D.graph ⊔ SimpleGraph.edge
              (S.label (chosenLeaf S.tree)) step.1 := by
          dsimp [D1, PruferDecodeState.stepOfLength, PruferDecodeState.step]
          rw [hleaf, hhead]
        have hdecomp := @PruferState.liftedGraph_eq_chosenStep_edge_sup N (m + 1) S
          (Classical.decRel S.tree.1.Adj)
        change S.liftedGraph =
          SimpleGraph.edge (S.label (chosenLeaf S.tree)) step.1 ⊔ step.2.liftedGraph at hdecomp
        calc
          D1.graph ⊔ step.2.liftedGraph
              = (D.graph ⊔ SimpleGraph.edge (S.label (chosenLeaf S.tree)) step.1) ⊔
                  step.2.liftedGraph := by rw [hD1graph]
          _ = D.graph ⊔
                (SimpleGraph.edge (S.label (chosenLeaf S.tree)) step.1 ⊔ step.2.liftedGraph) := by
                  rw [sup_assoc]
          _ = D.graph ⊔ S.liftedGraph := by rw [hdecomp]
          _ = (pruferDecodeStateAux m D1 (pruferCodeTail code) hnext).finish
                (pruferDecodeStateAux_remaining_card m D1 (pruferCodeTail code) hnext).symm := by
                  exact hsup
      have hmonoTail : step.2.LabelStrictMono :=
        PruferState.chosenStep_labelStrictMono S hmono
      have htail := pruferEncodeState_eq_code_of_decode_state m D1 step.2
        (pruferCodeTail code) hnext hcodeTail hDTail hlabelTail hsupTail hmonoTail
      funext i
      cases i using Fin.cases with
      | zero =>
          rw [pruferEncodeState_succ_zero]
          exact hhead
      | succ j =>
          rw [pruferEncodeState_succ_tail]
          exact congrFun htail j

private noncomputable def pruferDecodeGraph {n : Nat} (code : Fin n → Fin (n + 2)) :
    SimpleGraph (Fin (n + 2)) :=
  let S := pruferDecodeState code
  S.finish (pruferDecodeState_remaining_card code)

private theorem pruferDecodeGraph_final_edge {n : Nat} (code : Fin n → Fin (n + 2)) :
    (pruferDecodeGraph code).Adj
      (finalLeft (pruferDecodeState code) (pruferDecodeState_remaining_card code))
      (finalRight (pruferDecodeState code) (pruferDecodeState_remaining_card code)) := by
  dsimp [pruferDecodeGraph]
  exact PruferDecodeState.finish_final_edge _ _

private theorem pruferDecodeState_graph_le_decodeGraph {n : Nat} (code : Fin n → Fin (n + 2)) :
    (pruferDecodeState code).graph ≤ pruferDecodeGraph code := by
  dsimp [pruferDecodeGraph]
  exact PruferDecodeState.finish_graph_le _ _

private theorem pruferDecodeGraph_edgeSet_card_add_one {n : Nat}
    (code : Fin n → Fin (n + 2)) :
    Nat.card (pruferDecodeGraph code).edgeSet + 1 = n + 2 := by
  let S := pruferDecodeState code
  let hcard := pruferDecodeState_remaining_card code
  have hsum : Nat.card S.graph.edgeSet + Finset.card S.remaining = n + 2 := by
    simpa [S] using pruferDecodeState_edgeSet_card_add_remaining_card code
  have hfin := PruferDecodeState.card_edgeSet_finish_of_noRemainingEdge S hcard
    (pruferDecodeState_noRemainingEdge code)
  change Nat.card (S.finish hcard).edgeSet + 1 = n + 2
  rw [hfin]
  have hcard' : Finset.card S.remaining = 2 := hcard
  omega

private theorem pruferDecodeGraph_reachable_of_decodeState_reachable {n : Nat}
    (code : Fin n → Fin (n + 2)) {u v : Fin (n + 2)}
    (hreach : (pruferDecodeState code).graph.Reachable u v) :
    (pruferDecodeGraph code).Reachable u v := by
  exact hreach.mono (pruferDecodeState_graph_le_decodeGraph code)

private theorem pruferDecodeGraph_connected {n : Nat} (code : Fin n → Fin (n + 2)) :
    (pruferDecodeGraph code).Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  let S := pruferDecodeState code
  let hcard := pruferDecodeState_remaining_card code
  refine ⟨finalLeft S hcard, ?_⟩
  intro v
  obtain ⟨r, hr, hvr⟩ := pruferDecodeState_reachesRemaining code v
  have hrpair : r ∈ ({finalLeft S hcard, finalRight S hcard} : Finset (Fin (n + 2))) := by
    simpa [S, hcard, remaining_eq_finalPair S hcard] using hr
  rw [Finset.mem_insert, Finset.mem_singleton] at hrpair
  rcases hrpair with hrleft | hrright
  · subst hrleft
    exact (pruferDecodeGraph_reachable_of_decodeState_reachable code hvr).symm
  · subst hrright
    exact (pruferDecodeGraph_final_edge code).reachable.trans
      (pruferDecodeGraph_reachable_of_decodeState_reachable code hvr).symm

private theorem pruferDecodeGraph_isTree {n : Nat} (code : Fin n → Fin (n + 2)) :
    (pruferDecodeGraph code).IsTree := by
  rw [SimpleGraph.isTree_iff_connected_and_card]
  constructor
  · exact pruferDecodeGraph_connected code
  · simpa using pruferDecodeGraph_edgeSet_card_add_one code

private noncomputable def pruferDecodeTree {n : Nat} (code : Fin n → Fin (n + 2)) :
    LabeledTree (n + 2) :=
  ⟨pruferDecodeGraph code, pruferDecodeGraph_isTree code⟩

private theorem labeledTree_two_graph_eq_edge (T : LabeledTree 2) :
    T.1 = SimpleGraph.edge (0 : Fin 2) (1 : Fin 2) := by
  have hadj : T.1.Adj (0 : Fin 2) (1 : Fin 2) := by
    by_contra hn
    have hbot : T.1 = ⊥ := by
      ext u v
      fin_cases u <;> fin_cases v <;> simp [hn, SimpleGraph.adj_comm]
    have hreach : T.1.Reachable (0 : Fin 2) (1 : Fin 2) := T.2.connected 0 1
    rw [hbot, SimpleGraph.reachable_bot] at hreach
    norm_num at hreach
  ext u v
  fin_cases u <;> fin_cases v <;> simp [hadj, SimpleGraph.adj_comm, SimpleGraph.edge_adj]

private theorem labeledTree_two_degree_eq_one (T : LabeledTree 2) [DecidableRel T.1.Adj]
    (v : Fin 2) :
    T.1.degree v = 1 := by
  rw [SimpleGraph.degree_eq_one_iff_existsUnique_adj]
  rw [labeledTree_two_graph_eq_edge T]
  fin_cases v
  · refine ⟨1, ?_, ?_⟩
    · simp [SimpleGraph.edge_adj]
    · intro w hw
      fin_cases w <;> simp_all [SimpleGraph.edge_adj]
  · refine ⟨0, ?_, ?_⟩
    · simp [SimpleGraph.edge_adj]
    · intro w hw
      fin_cases w <;> simp_all [SimpleGraph.edge_adj]

private theorem pruferEncodeState_not_mem_support_degree_one_zero {N : Nat}
    (S : PruferState N 2) [DecidableRel S.tree.1.Adj] (x : Fin 2)
    (_hnot : S.label x ∉ pruferCodeSupport (pruferEncodeState 0 S)) :
    S.tree.1.degree x = 1 := by
  exact labeledTree_two_degree_eq_one S.tree x

private theorem pruferEncodeState_not_mem_support_degree_one {N : Nat} :
    (m : Nat) → (S : PruferState N (m + 2)) →
      (x : Fin (m + 2)) →
      S.label x ∉ pruferCodeSupport (pruferEncodeState m S) →
      (letI := Classical.decRel S.tree.1.Adj
       S.tree.1.degree x = 1)
  | 0, S, x, hnot => by
      exact @pruferEncodeState_not_mem_support_degree_one_zero N S
        (Classical.decRel S.tree.1.Adj) x hnot
  | m + 1, S, x, hnot => by
      classical
      let leaf : Fin (m + 3) :=
        @chosenLeaf (m + 1) S.tree (Classical.decRel S.tree.1.Adj)
      let hdeg : S.tree.1.degree leaf = 1 :=
        @chosenLeaf_degree (m + 1) S.tree (Classical.decRel S.tree.1.Adj)
      by_cases hxleaf : x = leaf
      · subst hxleaf
        exact hdeg
      · let i : Fin (m + 2) := (finDeleteEquiv leaf).symm ⟨x, hxleaf⟩
        have hxi : (finDeleteEquiv leaf i).1 = x := by
          change ((finDeleteEquiv leaf) ((finDeleteEquiv leaf).symm ⟨x, hxleaf⟩)).1 = x
          simp
        let step := @PruferState.chosenStep N (m + 1) S (Classical.decRel S.tree.1.Adj)
        have htail : step.2.label i ∉ pruferCodeSupport (pruferEncodeState m step.2) := by
          have htail' := pruferEncodeState_succ_not_mem_tail S x hnot
          change S.label (finDeleteEquiv leaf i).1 ∉ pruferCodeSupport (pruferEncodeState m step.2)
          simpa [hxi] using htail'
        have hsmall : step.2.tree.1.degree i = 1 :=
          pruferEncodeState_not_mem_support_degree_one m step.2 i htail
        have hneighbor :
            (finDeleteEquiv leaf i).1 ≠
              @leafNeighbor (m + 3) S.tree (Classical.decRel S.tree.1.Adj) leaf hdeg := by
          have hneigh' := pruferEncodeState_succ_not_mem_ne_chosenLeaf_neighbor S x hnot
          simpa [hxi, leaf, hdeg] using hneigh'
        have hlift :=
          degree_eq_one_of_deleteLeafRelabeled_degree_eq_one S.tree hdeg i hneighbor
            (by
              change step.2.tree.1.degree i = 1 at hsmall
              exact hsmall)
        rw [← hxi]
        exact hlift

private theorem PruferState.chosenLeaf_label_le_of_encode_decodeCandidate {N m : Nat}
    (S : PruferState N (m + 3)) (hS : S.LabelStrictMono) {v : Fin N}
    (hv : v ∈ decodeLeafCandidates S.labelFinset (pruferEncodeState (m + 1) S)) :
    S.label (@chosenLeaf (m + 1) S.tree (Classical.decRel S.tree.1.Adj)) ≤ v := by
  obtain ⟨hvlabel, hvcode⟩ := (mem_decodeLeafCandidates S.labelFinset
    (pruferEncodeState (m + 1) S) v).mp hv
  obtain ⟨x, hx⟩ := (PruferState.mem_labelFinset S v).mp hvlabel
  have hxcode : S.label x ∉ pruferCodeSupport (pruferEncodeState (m + 1) S) := by
    simpa [hx] using hvcode
  have hxdeg := pruferEncodeState_not_mem_support_degree_one (m + 1) S x hxcode
  have hle :
      @chosenLeaf (m + 1) S.tree (Classical.decRel S.tree.1.Adj) ≤ x :=
    @chosenLeaf_le_of_degree (m + 1) S.tree (Classical.decRel S.tree.1.Adj) x hxdeg
  have hlabel := PruferState.label_le_of_le S hS hle
  simpa [hx] using hlabel

private theorem PruferState.decodeLeaf_encode_eq_chosenLeaf_label {N m : Nat}
    (S : PruferState N (m + 3)) (hS : S.LabelStrictMono)
    (h : (decodeLeafCandidates S.labelFinset (pruferEncodeState (m + 1) S)).Nonempty) :
    decodeLeaf S.labelFinset (pruferEncodeState (m + 1) S) h =
      S.label (@chosenLeaf (m + 1) S.tree (Classical.decRel S.tree.1.Adj)) := by
  apply le_antisymm
  · exact decodeLeaf_le_of_mem S.labelFinset (pruferEncodeState (m + 1) S) h
      (PruferState.chosenLeaf_label_mem_labelFinset S)
      (pruferEncodeState_succ_not_mem_support_chosenLeaf_label S)
  · exact PruferState.chosenLeaf_label_le_of_encode_decodeCandidate S hS
      (Finset.min'_mem _ _)

private theorem PruferState.erase_decodeLeaf_encode_eq_chosenStep_labelFinset {N m : Nat}
    (S : PruferState N (m + 3)) (hS : S.LabelStrictMono)
    (h : (decodeLeafCandidates S.labelFinset (pruferEncodeState (m + 1) S)).Nonempty) :
    S.labelFinset.erase (decodeLeaf S.labelFinset (pruferEncodeState (m + 1) S) h) =
      (@PruferState.chosenStep N (m + 1) S (Classical.decRel S.tree.1.Adj)).2.labelFinset := by
  rw [PruferState.decodeLeaf_encode_eq_chosenLeaf_label S hS h]
  exact (@PruferState.chosenStep_labelFinset_eq_erase_chosenLeaf N (m + 1) S
    (Classical.decRel S.tree.1.Adj)).symm

private theorem PruferState.decodeStep_encode_graph_eq {N m : Nat}
    (S : PruferState N (m + 3)) (hS : S.LabelStrictMono)
    (D : PruferDecodeState N) (hrem : D.remaining = S.labelFinset)
    (h : (decodeLeafCandidates D.remaining (pruferEncodeState (m + 1) S)).Nonempty) :
    (D.step (pruferEncodeState (m + 1) S) h).graph =
      D.graph ⊔ SimpleGraph.edge
        (S.label (@chosenLeaf (m + 1) S.tree (Classical.decRel S.tree.1.Adj)))
        (@PruferState.chosenStep N (m + 1) S (Classical.decRel S.tree.1.Adj)).1 := by
  cases D with
  | mk graph remaining =>
      dsimp at hrem h ⊢
      subst remaining
      dsimp [PruferDecodeState.step]
      rw [PruferState.decodeLeaf_encode_eq_chosenLeaf_label S hS h,
        pruferEncodeState_succ_zero]

private theorem PruferState.decodeStep_encode_remaining_eq {N m : Nat}
    (S : PruferState N (m + 3)) (hS : S.LabelStrictMono)
    (D : PruferDecodeState N) (hrem : D.remaining = S.labelFinset)
    (h : (decodeLeafCandidates D.remaining (pruferEncodeState (m + 1) S)).Nonempty) :
    (D.step (pruferEncodeState (m + 1) S) h).remaining =
      (@PruferState.chosenStep N (m + 1) S (Classical.decRel S.tree.1.Adj)).2.labelFinset := by
  cases D with
  | mk graph remaining =>
      dsimp at hrem h ⊢
      subst remaining
      dsimp [PruferDecodeState.step]
      exact PruferState.erase_decodeLeaf_encode_eq_chosenStep_labelFinset S hS h

private theorem PruferState.decodeStepOfLength_encode_graph_eq {N m : Nat}
    (S : PruferState N (m + 3)) (hS : S.LabelStrictMono)
    (D : PruferDecodeState N) (hrem : D.remaining = S.labelFinset)
    (hcard : m + 1 < Finset.card D.remaining) :
    (D.stepOfLength (pruferEncodeState (m + 1) S) hcard).graph =
      D.graph ⊔ SimpleGraph.edge
        (S.label (@chosenLeaf (m + 1) S.tree (Classical.decRel S.tree.1.Adj)))
        (@PruferState.chosenStep N (m + 1) S (Classical.decRel S.tree.1.Adj)).1 := by
  exact PruferState.decodeStep_encode_graph_eq S hS D hrem
    (decodeLeafCandidates_nonempty_of_length_lt_remaining D.remaining
      (pruferEncodeState (m + 1) S) hcard)

private theorem PruferState.decodeStepOfLength_encode_remaining_eq {N m : Nat}
    (S : PruferState N (m + 3)) (hS : S.LabelStrictMono)
    (D : PruferDecodeState N) (hrem : D.remaining = S.labelFinset)
    (hcard : m + 1 < Finset.card D.remaining) :
    (D.stepOfLength (pruferEncodeState (m + 1) S) hcard).remaining =
      (@PruferState.chosenStep N (m + 1) S (Classical.decRel S.tree.1.Adj)).2.labelFinset := by
  exact PruferState.decodeStep_encode_remaining_eq S hS D hrem
    (decodeLeafCandidates_nonempty_of_length_lt_remaining D.remaining
      (pruferEncodeState (m + 1) S) hcard)

private theorem PruferState.decodeStateAux_encode_succ {N m : Nat}
    (S : PruferState N (m + 3)) (D : PruferDecodeState N)
    (hcard : m + 3 = Finset.card D.remaining) :
    pruferDecodeStateAux (m + 1) D (pruferEncodeState (m + 1) S) hcard =
      (let hstep : m + 1 < Finset.card D.remaining := by omega
       let hnext : m + 2 =
          Finset.card (D.stepOfLength (pruferEncodeState (m + 1) S) hstep).remaining := by
        have hc := PruferDecodeState.stepOfLength_remaining_card_add_one D
          (pruferEncodeState (m + 1) S) hstep
        omega
       pruferDecodeStateAux m (D.stepOfLength (pruferEncodeState (m + 1) S) hstep)
        (pruferEncodeState m
          (@PruferState.chosenStep N (m + 1) S (Classical.decRel S.tree.1.Adj)).2) hnext) := by
  rw [pruferDecodeStateAux_succ]
  dsimp only
  rw [pruferCodeTail_pruferEncodeState_succ]

private theorem PruferState.decodeStepOfLength_encode_graph_sup_liftedGraph_eq {N m : Nat}
    (S : PruferState N (m + 3)) (hS : S.LabelStrictMono)
    (D : PruferDecodeState N) (hrem : D.remaining = S.labelFinset)
    (hcard : m + 1 < Finset.card D.remaining) :
    (D.stepOfLength (pruferEncodeState (m + 1) S) hcard).graph ⊔
        (@PruferState.chosenStep N (m + 1) S (Classical.decRel S.tree.1.Adj)).2.liftedGraph =
      D.graph ⊔ S.liftedGraph := by
  rw [PruferState.decodeStepOfLength_encode_graph_eq S hS D hrem hcard]
  rw [@PruferState.liftedGraph_eq_chosenStep_edge_sup N (m + 1) S
    (Classical.decRel S.tree.1.Adj)]
  rw [sup_assoc]

/-- After decoding an encoded word, the reduced two-vertex tree supplies the final edge. -/
private theorem PruferState.decodeStateAux_encode_graph_sup_final_liftedGraph_eq {N : Nat} :
    (m : Nat) → (S : PruferState N (m + 2)) → S.LabelStrictMono →
      (D : PruferDecodeState N) → D.remaining = S.labelFinset →
      (hcard : m + 2 = Finset.card D.remaining) →
      (pruferDecodeStateAux m D (pruferEncodeState m S) hcard).graph ⊔
          (pruferFinalState m S).liftedGraph =
        D.graph ⊔ S.liftedGraph
  | 0, _S, _hS, _D, _hrem, _hcard => by
      rfl
  | m + 1, S, hS, D, hrem, hcard => by
      classical
      rw [PruferState.decodeStateAux_encode_succ S D hcard]
      dsimp only [pruferFinalState]
      rw [PruferState.decodeStateAux_encode_graph_sup_final_liftedGraph_eq m
        (@PruferState.chosenStep N (m + 1) S (Classical.decRel S.tree.1.Adj)).2
        (PruferState.chosenStep_labelStrictMono S hS)
        (D.stepOfLength (pruferEncodeState (m + 1) S) (by omega))
        (PruferState.decodeStepOfLength_encode_remaining_eq S hS D hrem (by omega))]
      exact PruferState.decodeStepOfLength_encode_graph_sup_liftedGraph_eq S hS D hrem
        (by omega)

private theorem PruferState.decodeStateAux_encode_remaining_eq_final_labelFinset {N : Nat} :
    (m : Nat) → (S : PruferState N (m + 2)) → S.LabelStrictMono →
      (D : PruferDecodeState N) → D.remaining = S.labelFinset →
      (hcard : m + 2 = Finset.card D.remaining) →
      (pruferDecodeStateAux m D (pruferEncodeState m S) hcard).remaining =
        (pruferFinalState m S).labelFinset
  | 0, _S, _hS, _D, hrem, _hcard => hrem
  | m + 1, S, hS, D, hrem, hcard => by
      classical
      rw [PruferState.decodeStateAux_encode_succ S D hcard]
      dsimp only [pruferFinalState]
      rw [PruferState.decodeStateAux_encode_remaining_eq_final_labelFinset m
        (@PruferState.chosenStep N (m + 1) S (Classical.decRel S.tree.1.Adj)).2
        (PruferState.chosenStep_labelStrictMono S hS)
        (D.stepOfLength (pruferEncodeState (m + 1) S) (by omega))
        (PruferState.decodeStepOfLength_encode_remaining_eq S hS D hrem (by omega))]

private theorem pruferDecodeState_encode_graph_sup_final_liftedGraph_eq {n : Nat}
    (T : LabeledTree (n + 2)) :
    (pruferDecodeState (pruferEncode T)).graph ⊔
        (pruferFinalState n (initialPruferState T)).liftedGraph =
      T.1 := by
  simpa [pruferDecodeState, pruferEncode, initialPruferDecodeState,
    initialPruferState_liftedGraph] using
    (PruferState.decodeStateAux_encode_graph_sup_final_liftedGraph_eq n
      (initialPruferState T) (initialPruferState_labelStrictMono T)
      (initialPruferDecodeState (n + 2)) (by ext v; simp [initialPruferDecodeState,
        PruferState.labelFinset, initialPruferState])
      (by simp [initialPruferDecodeState]))

private theorem pruferDecodeState_encode_remaining_eq_final_labelFinset {n : Nat}
    (T : LabeledTree (n + 2)) :
    (pruferDecodeState (pruferEncode T)).remaining =
      (pruferFinalState n (initialPruferState T)).labelFinset := by
  simpa [pruferDecodeState, pruferEncode] using
    (PruferState.decodeStateAux_encode_remaining_eq_final_labelFinset n
      (initialPruferState T) (initialPruferState_labelStrictMono T)
      (initialPruferDecodeState (n + 2)) (by ext v; simp [initialPruferDecodeState,
        PruferState.labelFinset, initialPruferState])
      (by simp [initialPruferDecodeState]))

private theorem PruferState.labelFinset_two_eq {N : Nat} (S : PruferState N 2) :
    S.labelFinset = {S.label 0, S.label 1} := by
  rw [PruferState.labelFinset]
  have huniv : (Finset.univ : Finset (Fin 2)) = {0, 1} := by
    ext i
    fin_cases i <;> simp
  rw [huniv]
  simp

private theorem PruferState.liftedGraph_eq_edge_of_two {N : Nat} (S : PruferState N 2) :
    S.liftedGraph = SimpleGraph.edge (S.label 0) (S.label 1) := by
  ext u v
  rw [PruferState.liftedGraph, labeledTree_two_graph_eq_edge S.tree,
    SimpleGraph.map_adj S.label (SimpleGraph.edge (0 : Fin 2) (1 : Fin 2))]
  constructor
  · rintro ⟨x, y, hxy, hx, hy⟩
    fin_cases x <;> fin_cases y
    · simp at hxy
    · rw [SimpleGraph.edge_adj]
      refine ⟨Or.inl ⟨hx.symm, hy.symm⟩, ?_⟩
      intro huv
      exact Fin.zero_ne_one (S.label.injective (hx.trans (huv.trans hy.symm)))
    · rw [SimpleGraph.edge_adj]
      refine ⟨Or.inr ⟨hx.symm, hy.symm⟩, ?_⟩
      intro huv
      exact (by decide : (1 : Fin 2) ≠ 0)
        (S.label.injective (hx.trans (huv.trans hy.symm)))
    · simp at hxy
  · intro huv
    rw [SimpleGraph.edge_adj] at huv
    rcases huv.1 with h | h
    · refine ⟨0, 1, ?_, h.1.symm, h.2.symm⟩
      simp [SimpleGraph.edge_adj]
    · refine ⟨1, 0, ?_, h.1.symm, h.2.symm⟩
      simp [SimpleGraph.edge_adj]

private theorem edge_eq_edge_of_pair_finset_eq {N : Nat} (a b c d : Fin N)
    (hab : a ≠ b) (_hcd : c ≠ d)
    (hset : ({a, b} : Finset (Fin N)) = {c, d}) :
    SimpleGraph.edge a b = SimpleGraph.edge c d := by
  have ha : a = c ∨ a = d := by
    have ha' : a ∈ ({c, d} : Finset (Fin N)) := by
      rw [← hset]
      simp
    simpa using ha'
  have hb : b = c ∨ b = d := by
    have hb' : b ∈ ({c, d} : Finset (Fin N)) := by
      rw [← hset]
      simp
    simpa using hb'
  rcases ha with hac | had
  · rcases hb with hbc | hbd
    · subst a
      subst b
      exact False.elim (hab rfl)
    · subst a
      subst b
      rfl
  · rcases hb with hbc | hbd
    · subst a
      subst b
      exact SimpleGraph.edge_comm d c
    · subst a
      subst b
      exact False.elim (hab rfl)

private theorem PruferDecodeState.finish_eq_graph_sup_liftedGraph_of_remaining_eq {N : Nat}
    (D : PruferDecodeState N) (hcard : Finset.card D.remaining = 2)
    (S : PruferState N 2) (hrem : D.remaining = S.labelFinset) :
    D.finish hcard = D.graph ⊔ S.liftedGraph := by
  dsimp [PruferDecodeState.finish]
  rw [PruferState.liftedGraph_eq_edge_of_two S]
  congr 1
  apply edge_eq_edge_of_pair_finset_eq
  · exact finalLeft_ne_finalRight D hcard
  · intro h
    exact (zero_ne_one (S.label.injective h))
  · calc
      ({finalLeft D hcard, finalRight D hcard} : Finset (Fin N)) = D.remaining := by
        exact (remaining_eq_finalPair D hcard).symm
      _ = S.labelFinset := hrem
      _ = {S.label 0, S.label 1} := PruferState.labelFinset_two_eq S

private theorem pruferDecodeGraph_encode_eq {n : Nat} (T : LabeledTree (n + 2)) :
    pruferDecodeGraph (pruferEncode T) = T.1 := by
  let D := pruferDecodeState (pruferEncode T)
  let S := pruferFinalState n (initialPruferState T)
  have hgraph : D.graph ⊔ S.liftedGraph = T.1 := by
    simpa [D, S] using pruferDecodeState_encode_graph_sup_final_liftedGraph_eq T
  have hrem : D.remaining = S.labelFinset := by
    simpa [D, S] using pruferDecodeState_encode_remaining_eq_final_labelFinset T
  dsimp [pruferDecodeGraph, D]
  rw [PruferDecodeState.finish_eq_graph_sup_liftedGraph_of_remaining_eq
    (pruferDecodeState (pruferEncode T)) (pruferDecodeState_remaining_card (pruferEncode T)) S hrem]
  exact hgraph

private theorem pruferDecodeTree_encode {n : Nat} (T : LabeledTree (n + 2)) :
    pruferDecodeTree (pruferEncode T) = T := by
  apply Subtype.ext
  exact pruferDecodeGraph_encode_eq T

private theorem pruferEncode_decodeTree {n : Nat} (code : Fin n → Fin (n + 2)) :
    pruferEncode (pruferDecodeTree code) = code := by
  classical
  apply pruferEncodeState_eq_code_of_decode_state n (initialPruferDecodeState (n + 2))
    (initialPruferState (pruferDecodeTree code)) code (by simp [initialPruferDecodeState])
  · exact initialPruferDecodeState_code_mem_remaining code
  · exact PruferDecodeState.noRemainingEdge_initial _
  · change Finset.image id (Finset.univ : Finset (Fin (n + 2))) = Finset.univ
    exact Finset.image_id
  · rw [initialPruferState_liftedGraph]
    change ⊥ ⊔ pruferDecodeGraph code = pruferDecodeGraph code
    exact bot_sup_eq _
  · exact initialPruferState_labelStrictMono _

/-- The Prüfer bijection between trees on `Fin (m + 2)` and words of length `m`. -/
noncomputable def cayleyPruferEquiv (m : ℕ) :
    {T : SimpleGraph (Fin (m + 2)) // T.IsTree} ≃ (Fin m → Fin (m + 2)) where
  toFun := pruferEncode
  invFun := pruferDecodeTree
  left_inv := pruferDecodeTree_encode
  right_inv := pruferEncode_decodeTree

end TDA.Simplicial.Graph
