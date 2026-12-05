import TDA.Simplicial.GraphKruskalBarcode
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Data.Finset.Max

set_option autoImplicit false

/-!
# Minimum spanning trees from Kruskal's algorithm

The weights of Kruskal's accepted edges minimize total edge weight among all spanning
trees of a finite connected simple graph.
-/

universe u

namespace TDA.Simplicial.Graph

open SimpleGraph

noncomputable section

variable {V : Type u} [Fintype V]

local instance : DecidableEq V := Classical.decEq V
local instance (G : SimpleGraph V) : DecidableRel G.Adj := Classical.decRel _
local instance mstGraphComplexFintype [LinearOrder V] (G : SimpleGraph V) :
    Fintype (TDA.Simplicial.TotalFace (TDA.Simplicial.Graph.complex G)) :=
  Fintype.ofFinite _

private def ambientEdgeWeight (G : SimpleGraph V) (w : G.edgeSet → ℝ)
    (e : Sym2 V) : ℝ :=
  if he : e ∈ G.edgeSet then w ⟨e, he⟩ else 0

omit [Fintype V] in
private theorem ambientEdgeWeight_eq (G : SimpleGraph V) (w : G.edgeSet → ℝ)
    (e : G.edgeSet) : ambientEdgeWeight G w e.val = w e := by
  unfold ambientEdgeWeight
  rw [dite_eq_left e.property]

omit [Fintype V] in
private theorem ambientEdgeWeight_eq_of_subgraph (G T : SimpleGraph V)
    (w : G.edgeSet → ℝ) (hTG : T ≤ G) (e : T.edgeSet) :
    ambientEdgeWeight G w e.val = w ⟨e.val, SimpleGraph.edgeSet_mono hTG e.property⟩ := by
  unfold ambientEdgeWeight
  rw [dite_eq_left (SimpleGraph.edgeSet_mono hTG e.property)]

private def treeWeightMultiset (G : SimpleGraph V) (w : G.edgeSet → ℝ)
    (T : SimpleGraph V) : Multiset ℝ :=
  (T.edgeFinset.val.map (ambientEdgeWeight G w))

/-- Sum weights over the edges of `T`, assigning zero to edges outside `G`.
For `T ≤ G`, this is its ambient edge sum. When `T` is a spanning tree, this
is its total tree weight.
-/
noncomputable def spanningTreeWeight (G : SimpleGraph V) (w : G.edgeSet → ℝ)
    (T : SimpleGraph V) : ℝ :=
  (treeWeightMultiset G w T).sum

private theorem spanningTreeWeight_eq (G : SimpleGraph V) (w : G.edgeSet → ℝ)
    (T : SimpleGraph V) :
    spanningTreeWeight G w T = (treeWeightMultiset G w T).sum := rfl

private theorem acceptedGraph_edgeFinset (G : SimpleGraph V)
    (A : Finset G.edgeSet) :
    (acceptedGraph G A).edgeFinset = A.image (fun e => e.val) := by
  classical
  apply Finset.coe_injective
  letI : Fintype (acceptedGraph G A).edgeSet := Fintype.ofFinite _
  rw [SimpleGraph.coe_edgeFinset, acceptedGraph, SimpleGraph.edgeSet_fromEdgeSet]
  ext x
  simp only [Set.mem_sdiff, Finset.mem_coe]
  constructor
  · exact And.left
  · intro hx
    refine ⟨hx, ?_⟩
    rcases Finset.mem_image.mp hx with ⟨e, he, rfl⟩
    exact fun hdiag => G.not_isDiag_of_mem_edgeSet e.property (by simpa using hdiag)

/-- Kruskal's accepted-edge graph is a subgraph of the input graph. -/
theorem kruskalGraph_le (G : SimpleGraph V) (w : G.edgeSet → ℝ) :
    kruskalGraph G w ≤ G :=
  TDA.Simplicial.Graph.acceptedGraph_le G (kruskalAccepted G w)

private theorem edgeWeightMultiset_eq_image (G : SimpleGraph V)
    (w : G.edgeSet → ℝ) (H : SimpleGraph V) {α : Type*} (A : Finset α)
    (edge : α → Sym2 V) (weight : α → ℝ)
    (hEdges : H.edgeFinset = A.image edge)
    (hInj : Set.InjOn edge A)
    (hWeight : ∀ e ∈ A, ambientEdgeWeight G w (edge e) = weight e) :
    treeWeightMultiset G w H = A.val.map weight := by
  unfold treeWeightMultiset
  rw [hEdges, Finset.image_val_of_injOn hInj, Multiset.map_map]
  exact Multiset.map_congr rfl hWeight

/-- For a subgraph, its ambient tree weight is the sum of the inherited edge weights. -/
theorem spanningTreeWeight_eq_edgeFinset_sum (G : SimpleGraph V)
    (w : G.edgeSet → ℝ) (T : SimpleGraph V) (hTG : T ≤ G) :
    let edges : Finset (Sym2 V) :=
      @SimpleGraph.edgeFinset V T (Fintype.ofFinite T.edgeSet)
    spanningTreeWeight G w T = edges.attach.sum (fun e =>
      w ⟨e.val, SimpleGraph.edgeSet_mono hTG
        ((@SimpleGraph.mem_edgeFinset V T e.val (Fintype.ofFinite T.edgeSet)).mp
          e.property)⟩) := by
  classical
  letI : Fintype T.edgeSet := Fintype.ofFinite T.edgeSet
  let A := T.edgeFinset.attach
  let weight : ↥T.edgeFinset → ℝ := fun e =>
    w ⟨e.val, SimpleGraph.edgeSet_mono hTG ((T.mem_edgeFinset).mp e.property)⟩
  have hEdges : T.edgeFinset = A.image (fun e => e.val) := by
    simp [A]
  have hInj : Set.InjOn (fun e : ↥T.edgeFinset => e.val) (↑A) := by
    intro e _ f _ hval
    exact Subtype.ext hval
  have hWeight : ∀ e ∈ A,
      ambientEdgeWeight G w e.val = weight e := by
    intro e _
    exact ambientEdgeWeight_eq_of_subgraph G T w hTG
      ⟨e.val, (T.mem_edgeFinset).mp e.property⟩
  calc
    spanningTreeWeight G w T = (treeWeightMultiset G w T).sum := spanningTreeWeight_eq G w T
    _ = (A.val.map weight).sum := by
      rw [edgeWeightMultiset_eq_image G w T A Subtype.val weight hEdges hInj hWeight]
    _ = A.sum weight := by simp

private theorem kruskalGraph_weightMultiset_eq (G : SimpleGraph V)
    (w : G.edgeSet → ℝ) :
    treeWeightMultiset G w (kruskalGraph G w) =
      (kruskalAccepted G w).val.map w := by
  apply edgeWeightMultiset_eq_image G w (kruskalGraph G w)
    (kruskalAccepted G w) Subtype.val w
  · change (acceptedGraph G (kruskalAccepted G w)).edgeFinset =
      (kruskalAccepted G w).image (fun e => e.val)
    exact acceptedGraph_edgeFinset G (kruskalAccepted G w)
  · intro e he f hf hval
    exact Subtype.ext hval
  · intro e he
    exact ambientEdgeWeight_eq G w e

/-- Kruskal's tree weight is the sum of its accepted edge weights, with repetitions retained. -/
theorem kruskalGraph_weight_eq_accepted_sum (G : SimpleGraph V)
    (w : G.edgeSet → ℝ) :
    spanningTreeWeight G w (kruskalGraph G w) =
      ((kruskalAccepted G w).val.map w).sum := by
  rw [spanningTreeWeight_eq, kruskalGraph_weightMultiset_eq]

private theorem treeWeightMultiset_eq_kruskalAccepted (G T : SimpleGraph V)
    (w : G.edgeSet → ℝ) (hTG : T ≤ G) (hT : T.IsTree) :
    treeWeightMultiset G w T =
      (kruskalAccepted T (fun e =>
        w ⟨e.val, SimpleGraph.edgeSet_mono hTG e.property⟩)).val.map
          (fun e => w ⟨e.val, SimpleGraph.edgeSet_mono hTG e.property⟩) := by
  classical
  let wT : T.edgeSet → ℝ := fun e =>
    w ⟨e.val, SimpleGraph.edgeSet_mono hTG e.property⟩
  let K := kruskalGraph T wT
  let A := kruskalAccepted T wT
  have hKtree : K.IsTree := by
    exact ⟨kruskalGraph_connected T wT hT.connected, kruskalGraph_isAcyclic T wT⟩
  have hKle : K ≤ T := by
    change acceptedGraph T A ≤ T
    exact TDA.Simplicial.Graph.acceptedGraph_le T A
  have hKedges : K.edgeFinset ⊆ T.edgeFinset :=
    SimpleGraph.edgeFinset_mono hKle
  have hKcard : K.edgeFinset.card + 1 = Fintype.card V := hKtree.card_edgeFinset
  have hTcard : T.edgeFinset.card + 1 = Fintype.card V := hT.card_edgeFinset
  have hKedgeEq : K.edgeFinset = T.edgeFinset :=
    Finset.eq_of_subset_of_card_le hKedges (by omega)
  have hImage : T.edgeFinset = A.image (fun e => e.val) := by
    calc
      T.edgeFinset = K.edgeFinset := hKedgeEq.symm
      _ = A.image (fun e => e.val) := by
        change (acceptedGraph T A).edgeFinset = _
        exact acceptedGraph_edgeFinset T A
  have hWeights : ∀ e ∈ A, ambientEdgeWeight G w e.val = wT e := by
    intro e he
    exact ambientEdgeWeight_eq_of_subgraph G T w hTG e
  simpa [wT, A] using
    (edgeWeightMultiset_eq_image G w T A Subtype.val wT hImage
      (by
        intro e he f hf hval
        exact Subtype.ext hval) hWeights)

private def countLE (s : Multiset ℝ) (t : ℝ) : ℕ :=
  (s.filter fun x => x ≤ t).card

private def countGT (s : Multiset ℝ) (t : ℝ) : ℕ :=
  (s.filter fun x => t < x).card

private theorem countLE_le_card (s : Multiset ℝ) (t : ℝ) :
    countLE s t ≤ s.card := by
  exact Multiset.card_le_card (Multiset.filter_le _ _)

private theorem countLE_eq_card_of_forall (s : Multiset ℝ) (t : ℝ)
    (h : ∀ x ∈ s, x ≤ t) : countLE s t = s.card := by
  unfold countLE
  rw [Multiset.filter_eq_self.mpr h]

private theorem countLE_singleton_add (a : ℝ) (s : Multiset ℝ) (t : ℝ) :
    countLE ({a} + s) t = (if a ≤ t then 1 else 0) + countLE s t := by
  classical
  by_cases h : a ≤ t <;>
    simp [countLE, h, Nat.add_comm]

private theorem countLE_add_countGT (s : Multiset ℝ) (t : ℝ) :
    countLE s t + countGT s t = s.card := by
  classical
  have h := congrArg Multiset.card
    (Multiset.filter_add_not (p := fun x : ℝ => x ≤ t) s)
  simpa [countLE, countGT, not_le] using h

private theorem countGT_map_finset {α : Type*} (s : Finset α) (f : α → ℝ) (t : ℝ) :
    countGT (s.val.map f) t = (s.filter fun x => t < f x).card := by
  classical
  unfold countGT
  rw [Multiset.filter_map, Multiset.card_map, Finset.card_def, Finset.filter_val]
  rfl

private theorem multiset_sum_le_of_countLE (A B : Multiset ℝ)
    (hcard : A.card = B.card)
    (hcount : ∀ t, countLE A t ≥ countLE B t) : A.sum ≤ B.sum := by
  classical
  revert B hcard hcount
  induction A using Multiset.strongInductionOn with
  | ih A ih =>
    intro B hcard hcount
    by_cases hA0 : A = 0
    · have hB0 : B = 0 := Multiset.card_eq_zero.mp (by simpa [hA0] using hcard.symm)
      simp [hA0, hB0]
    · have hBne : B ≠ 0 := by
        intro hB0
        apply hA0
        apply Multiset.card_eq_zero.mp
        simpa [hB0] using hcard
      obtain ⟨a, ha, hmaxA⟩ := Multiset.exists_max_image id hA0
      obtain ⟨b, hb, hmaxB⟩ := Multiset.exists_max_image id hBne
      have hBcount : countLE B b = B.card :=
        countLE_eq_card_of_forall B b (fun x hx => hmaxB x hx)
      have hAcount : countLE A b = A.card := by
        have hle := countLE_le_card A b
        have hge := hcount b
        omega
      have hAfilter : A.filter (fun x => x ≤ b) = A :=
        Multiset.eq_of_le_of_card_le (Multiset.filter_le _ _)
          (by simpa [countLE] using hAcount.ge)
      have hab : a ≤ b := by
        have ha' : a ∈ A.filter (fun x => x ≤ b) := by rw [hAfilter]; exact ha
        exact (Multiset.mem_filter.mp ha').2
      have hAdecomp : A = {a} + A.erase a := by
        calc
          A = a ::ₘ A.erase a := (Multiset.cons_erase ha).symm
          _ = {a} + A.erase a := (Multiset.singleton_add a _).symm
      have hBdecomp : B = {b} + B.erase b := by
        calc
          B = b ::ₘ B.erase b := (Multiset.cons_erase hb).symm
          _ = {b} + B.erase b := (Multiset.singleton_add b _).symm
      have hAcard := Multiset.card_erase_add_one ha
      have hBcard := Multiset.card_erase_add_one hb
      have hcardErase : (A.erase a).card = (B.erase b).card := by
        omega
      have hcountErase : ∀ t, countLE (A.erase a) t ≥ countLE (B.erase b) t := by
        intro t
        have hA := countLE_singleton_add a (A.erase a) t
        have hB := countLE_singleton_add b (B.erase b) t
        have hcountA : countLE A t =
            (if a ≤ t then 1 else 0) + countLE (A.erase a) t := by
          calc
            _ = countLE ({a} + A.erase a) t :=
              congrArg (fun s => countLE s t) hAdecomp
            _ = _ := hA
        have hcountB : countLE B t =
            (if b ≤ t then 1 else 0) + countLE (B.erase b) t := by
          calc
            _ = countLE ({b} + B.erase b) t :=
              congrArg (fun s => countLE s t) hBdecomp
            _ = _ := hB
        have hraw : (if a ≤ t then 1 else 0) + countLE (A.erase a) t ≥
            (if b ≤ t then 1 else 0) + countLE (B.erase b) t := by
          calc
            _ = countLE A t := hcountA.symm
            _ ≥ countLE B t := hcount t
            _ = _ := hcountB
        by_cases hbt : b ≤ t
        · have hat : a ≤ t := le_trans hab hbt
          have hraw' : 1 + countLE (B.erase b) t ≤
              1 + countLE (A.erase a) t := by
            simpa [hat, hbt] using hraw
          exact Nat.add_le_add_iff_left.mp hraw'
        · by_cases hat : a ≤ t
          · have hAall : ∀ x ∈ A.erase a, x ≤ t := by
              intro x hx
              exact (hmaxA x (Multiset.mem_of_mem_erase hx)).trans hat
            have hAerase : countLE (A.erase a) t = (A.erase a).card :=
              countLE_eq_card_of_forall _ _ hAall
            have hBerase : countLE (B.erase b) t ≤ (B.erase b).card :=
              countLE_le_card _ _
            rw [hAerase, hcardErase]
            exact hBerase
          · simpa [hat, hbt] using hraw
      have hsumA : A.sum = a + (A.erase a).sum := by
        rw [hAdecomp]
        simp
      have hsumB : B.sum = b + (B.erase b).sum := by
        rw [hBdecomp]
        simp
      have hsumErase := ih (A.erase a) (Multiset.erase_lt.mpr ha)
        (B.erase b) hcardErase hcountErase
      rw [hsumA, hsumB]
      exact add_le_add hab hsumErase

/-- Kruskal's tree has no greater weight than any spanning tree of `G`. -/
theorem kruskalGraph_weight_le (G : SimpleGraph V) (w : G.edgeSet → ℝ)
    (T : SimpleGraph V) (hTG : T ≤ G) (hT : T.IsTree) :
    spanningTreeWeight G w (kruskalGraph G w) ≤ spanningTreeWeight G w T := by
  classical
  have hG : G.Connected := SimpleGraph.Connected.mono hTG hT.connected
  let wT : T.edgeSet → ℝ := fun e =>
    w ⟨e.val, SimpleGraph.edgeSet_mono hTG e.property⟩
  let acceptedG : Multiset ℝ := (kruskalAccepted G w).val.map w
  let treeT : Multiset ℝ := treeWeightMultiset G w T
  have hcard : acceptedG.card = treeT.card := by
    have hGcard := kruskalAccepted_card G w hG
    have hTcard := hT.card_edgeFinset
    have hAcard : acceptedG.card = (kruskalAccepted G w).card := by
      simp [acceptedG]
    have hBcard : treeT.card = T.edgeFinset.card := by
      simp [treeT, treeWeightMultiset]
    omega
  have hTweights : treeT = (kruskalAccepted T wT).val.map wT := by
    simpa [wT] using treeWeightMultiset_eq_kruskalAccepted G T w hTG hT
  have htail : ∀ t, countGT acceptedG t ≤ countGT treeT t := by
    intro t
    have hGcount := kruskalThreshold_component_count G w hG t
    have hTcount := kruskalThreshold_component_count T wT hT.connected t
    have hThresholdLe : weightThresholdGraph T wT t ≤ weightThresholdGraph G w t := by
      intro u v huv
      rcases (weightThresholdGraph_adj_iff T wT t u v).mp huv with ⟨hTuv, hwt⟩
      have hGuv : G.Adj u v := hTG hTuv
      let eG : G.edgeSet := ⟨Sym2.mk u v, G.mem_edgeSet.mpr hGuv⟩
      have hwtG : w eG ≤ t := by
        simpa [wT, eG] using hwt
      exact (weightThresholdGraph_adj_iff G w t u v).mpr ⟨hGuv, hwtG⟩
    have hcomponents :=
      SimpleGraph.ConnectedComponent.card_le_card_of_le hThresholdLe
    have hGtail : countGT acceptedG t =
        ((kruskalAccepted G w).filter fun e => t < w e).card := by
      simp [acceptedG, countGT_map_finset]
    have hTtail : countGT treeT t =
        ((kruskalAccepted T wT).filter fun e => t < wT e).card := by
      rw [hTweights]
      exact countGT_map_finset _ _ _
    rw [hGtail, hTtail]
    omega
  have hcounts : ∀ t, countLE acceptedG t ≥ countLE treeT t := by
    intro t
    have hsplitG := countLE_add_countGT acceptedG t
    have hsplitT := countLE_add_countGT treeT t
    have htail' := htail t
    omega
  have hsum := multiset_sum_le_of_countLE acceptedG treeT hcard hcounts
  rw [kruskalGraph_weight_eq_accepted_sum G w, spanningTreeWeight_eq G w T]
  exact hsum

/-- Kruskal's spanning tree attains the minimum total weight among all spanning trees of `G`. -/
theorem kruskalGraph_isMinimumSpanningTree (G : SimpleGraph V)
    (w : G.edgeSet → ℝ) (hG : G.Connected) :
    kruskalGraph G w ≤ G ∧ (kruskalGraph G w).IsTree ∧
      ∀ T : SimpleGraph V, ∀ _hTG : T ≤ G, ∀ _hT : T.IsTree,
        spanningTreeWeight G w (kruskalGraph G w) ≤ spanningTreeWeight G w T := by
  refine ⟨kruskalGraph_le G w,
    ⟨kruskalGraph_connected G w hG, kruskalGraph_isAcyclic G w⟩, ?_⟩
  intro T hTG hT
  exact kruskalGraph_weight_le G w T hTG hT

/-- The total finite H₀ persistence equals the weight of Kruskal's minimum spanning tree. -/
theorem totalPersistence_one_eq_mst_weight (k : Type u) [Field k] [LinearOrder V]
    (G : SimpleGraph V) (w : G.edgeSet → ℝ) (hG : G.Connected)
    (hw : ∀ e, 0 ≤ w e) :
    TDA.Persistence.Diagram.totalPersistence 1
        (TDA.Persistence.dgm k (TDA.Filtration.edgeSetWeightFilter G w hw) 0) =
      spanningTreeWeight G w (kruskalGraph G w) := by
  rw [TDA.Simplicial.Graph.totalPersistence_one_eq_kruskalAccepted_weight
    k G w hG hw]
  exact (kruskalGraph_weight_eq_accepted_sum G w).symm

/-- Total finite H₀ persistence is bounded by the weight of every spanning tree. -/
theorem totalPersistence_one_le_spanningTreeWeight (k : Type u) [Field k] [LinearOrder V]
    (G : SimpleGraph V) (w : G.edgeSet → ℝ) (hw : ∀ e, 0 ≤ w e)
    (T : SimpleGraph V) (hTG : T ≤ G) (hT : T.IsTree) :
    TDA.Persistence.Diagram.totalPersistence 1
        (TDA.Persistence.dgm k (TDA.Filtration.edgeSetWeightFilter G w hw) 0) ≤
      spanningTreeWeight G w T := by
  have hG : G.Connected := SimpleGraph.Connected.mono hTG hT.connected
  rw [totalPersistence_one_eq_mst_weight k G w hG hw]
  exact kruskalGraph_weight_le G w T hTG hT

end
end TDA.Simplicial.Graph
