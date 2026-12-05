import TDA.Filtration.GraphEdgeWeight
import TDA.Simplicial.GraphComponentH0Inclusion
import TDA.Simplicial.GraphKruskalCut
import TDA.Persistence.DiagramRankUniqueness
import TDA.Persistence.TotalPersistence

set_option autoImplicit false

universe u v w

namespace TDA.Simplicial.Graph

open TDA.Filtration TDA.Persistence

variable {V : Type u} [LinearOrder V] [Fintype V]
variable (k : Type u) [Field k]

noncomputable section

local instance graphComplexFintype (G : SimpleGraph V) :
    Fintype (TDA.Simplicial.TotalFace (TDA.Simplicial.Graph.complex G)) :=
  Fintype.ofFinite _

omit [LinearOrder V] [Fintype V] in
private theorem connectedComponentNatCardEqOne (H : SimpleGraph V)
    (hH : H.Connected) : Nat.card H.ConnectedComponent = 1 := by
  classical
  have hsub : Subsingleton H.ConnectedComponent :=
    ⟨fun c d => SimpleGraph.ConnectedComponent.ind₂
      (fun u v => SimpleGraph.ConnectedComponent.sound (hH u v)) c d⟩
  have hne : Nonempty H.ConnectedComponent := by
    obtain ⟨v⟩ := hH.nonempty
    exact ⟨H.connectedComponentMk v⟩
  exact Nat.card_eq_one_iff_unique.2 ⟨hsub, hne⟩

omit [LinearOrder V] in
/-- A connected finite input graph gives Kruskal a spanning tree with `|V| - 1` edges. -/
theorem kruskalAccepted_card (G : SimpleGraph V) (w : G.edgeSet → ℝ)
    (hG : G.Connected) : (kruskalAccepted G w).card + 1 = Fintype.card V := by
  have hconnected := kruskalGraph_connected G w hG
  have hcomponents : Nat.card (kruskalGraph G w).ConnectedComponent = 1 :=
    connectedComponentNatCardEqOne (kruskalGraph G w) hconnected
  have hEdges : Nat.card (kruskalGraph G w).edgeSet = (kruskalAccepted G w).card := by
    simpa [kruskalGraph] using acceptedGraph_card_edgeSet G (kruskalAccepted G w)
  have hforest := SimpleGraph.IsAcyclic.card_edgeSet_add_card_connectedComponent
    (kruskalGraph_isAcyclic G w)
  rw [hEdges, hcomponents, Nat.card_eq_fintype_card] at hforest
  exact hforest

omit [LinearOrder V] in
/-- For a connected input, the threshold components are one plus the accepted
edges whose weights exceed the threshold. -/
theorem kruskalThreshold_component_count (G : SimpleGraph V) (w : G.edgeSet → ℝ)
    (hG : G.Connected) (t : ℝ) :
    Nat.card (weightThresholdGraph G w t).ConnectedComponent =
      1 + ((kruskalAccepted G w).filter (fun e => t < w e)).card := by
  have hTotal : (kruskalAccepted G w).card + 1 = Nat.card V := by
    calc
      (kruskalAccepted G w).card + 1 = Fintype.card V := kruskalAccepted_card G w hG
      _ = Nat.card V := Nat.card_eq_fintype_card.symm
  have hThreshold := kruskalAccepted_filter_card_add_threshold_component_card G w t
  have hPartition :
      ((kruskalAccepted G w).filter (fun e => w e ≤ t)).card +
          ((kruskalAccepted G w).filter (fun e => t < w e)).card =
        (kruskalAccepted G w).card := by
    simpa only [not_le] using
      (Finset.card_filter_add_card_filter_not
        (s := kruskalAccepted G w) (p := fun e => w e ≤ t))
  omega

/-- The ordinary H₀ barcode predicted by Kruskal: one essential class and one
finite bar for each accepted edge of positive weight. -/
def kruskalH0Barcode (G : SimpleGraph V) (w : G.edgeSet → ℝ) : Diagram ℝ where
  points := {(0, ⊤)} +
    ((kruskalAccepted G w).filter (fun e => 0 < w e)).val.map
      (fun e => (0, (w e : WithTop ℝ)))
  offDiagonal := by
    intro p hp
    rcases Multiset.mem_add.mp hp with hp | hp
    · simp only [Multiset.mem_singleton] at hp
      rw [hp]
      simp
    · rcases Multiset.mem_map.mp hp with ⟨e, he, rfl⟩
      exact ne_of_lt (WithTop.coe_lt_coe.mpr (Finset.mem_filter.mp he).2)

omit [LinearOrder V] in
private theorem kruskalH0Barcode_isPositive (G : SimpleGraph V)
    (w : G.edgeSet → ℝ) : (kruskalH0Barcode G w).IsPositive := by
  intro p hp
  rcases Multiset.mem_add.mp hp with hp | hp
  · simp only [Multiset.mem_singleton] at hp
    rw [hp]
    exact WithTop.coe_lt_top _
  · rcases Multiset.mem_map.mp hp with ⟨e, he, rfl⟩
    exact WithTop.coe_lt_coe.mpr (Finset.mem_filter.mp he).2

omit [LinearOrder V] in
private theorem kruskalH0Barcode_finitePart (G : SimpleGraph V)
    (w : G.edgeSet → ℝ) :
    finitePart (kruskalH0Barcode G w).points =
      ((kruskalAccepted G w).filter (fun e => 0 < w e)).val.map
        (fun e => (0, w e)) := by
  classical
  rw [kruskalH0Barcode]
  have hEss : finitePart ({(0, ⊤)} : Multiset (ℝ × WithTop ℝ)) = 0 := by
    let f : ℝ × WithTop ℝ → Option (ℝ × ℝ) := fun p =>
      match p.2 with
      | none => none
      | some d => some (p.1, d)
    change Multiset.filterMap
      f ((0, ⊤) ::ₘ 0) = 0
    have hnone : f (0, ⊤) = none := rfl
    rw [Multiset.filterMap_cons_none (f := f) (a := (0, ⊤)) (s := 0) hnone]
    simp
  have hAdd (s t : Multiset (ℝ × WithTop ℝ)) :
      finitePart (s + t) = finitePart s + finitePart t :=
    Multiset.filterMap_add _ _ _
  rw [hAdd, hEss, zero_add]
  rw [finitePart, Multiset.filterMap_map]
  have hFun :
      (fun p : ℝ × WithTop ℝ =>
        match p.2 with
        | none => none
        | some d => some (p.1, d)) ∘
        (fun e : G.edgeSet => (0, (w e : WithTop ℝ))) =
        some ∘ fun e : G.edgeSet => (0, w e) := by
    funext e
    simp
  calc
    _ = Multiset.filterMap (some ∘ fun e : G.edgeSet => (0, w e))
        ((kruskalAccepted G w).filter (fun e => 0 < w e)).val :=
      congrArg (fun f : G.edgeSet → Option (ℝ × ℝ) =>
        Multiset.filterMap f
          ((kruskalAccepted G w).filter (fun e => 0 < w e)).val) hFun
    _ = _ := by rw [Multiset.filterMap_eq_map]

omit [LinearOrder V] in
private theorem acceptedPositive_sliceCount (G : SimpleGraph V)
    (w : G.edgeSet → ℝ) (r s : ℝ) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    (((kruskalAccepted G w).filter (fun e => 0 < w e)).val.map
        (fun e => (0, (w e : WithTop ℝ)))).countP
      (fun p => p.1 ≤ r ∧ (s : WithTop ℝ) < p.2) =
      ((kruskalAccepted G w).filter (fun e => s < w e)).card := by
  classical
  rw [Multiset.countP_map]
  simp only [WithTop.coe_lt_coe, hr, true_and]
  have hfilter :
      ((kruskalAccepted G w).filter (fun e => 0 < w e)).filter
          (fun e => s < w e) =
        (kruskalAccepted G w).filter (fun e => s < w e) := by
    ext e
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨he, _⟩, hse⟩
      exact ⟨he, hse⟩
    · rintro ⟨he, hse⟩
      exact ⟨⟨he, lt_of_le_of_lt hs hse⟩, hse⟩
  calc
    _ = (((kruskalAccepted G w).filter (fun e => 0 < w e)).filter
          (fun e => s < w e)).card := by
      rw [Finset.card_def, Finset.filter_val]
      rfl
    _ = ((kruskalAccepted G w).filter (fun e => s < w e)).card :=
      congrArg Finset.card hfilter

omit [LinearOrder V] in
private theorem kruskalH0Barcode_sliceCount_nonneg (G : SimpleGraph V)
    (w : G.edgeSet → ℝ) (r s : ℝ) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    (kruskalH0Barcode G w).points.countP
      (fun p => p.1 ≤ r ∧ (s : WithTop ℝ) < p.2) =
      1 + ((kruskalAccepted G w).filter (fun e => s < w e)).card := by
  classical
  unfold kruskalH0Barcode
  rw [Multiset.countP_add, acceptedPositive_sliceCount G w r s hr hs]
  have hEssential :
      Multiset.countP (fun p : ℝ × WithTop ℝ =>
        p.1 ≤ r ∧ (s : WithTop ℝ) < p.2) {(0, ⊤)} = 1 := by
    change Multiset.countP (fun p : ℝ × WithTop ℝ =>
      p.1 ≤ r ∧ (s : WithTop ℝ) < p.2) ((0, ⊤) ::ₘ 0) = 1
    rw [Multiset.countP_cons, Multiset.countP_zero]
    simp [hr]
  rw [hEssential]

omit [Fintype V] in
private theorem bottomHomology_subsingleton (n : ℕ) :
    Subsingleton (simplicialHomology (⊥ : PreAbstractSimplicialComplex V) k n) := by
  letI : Subsingleton (Chain (⊥ : PreAbstractSimplicialComplex V) k n) :=
    ⟨fun a b => (emptyChain_eq_zero k n a).trans (emptyChain_eq_zero k n b).symm⟩
  letI : Subsingleton (simplicialCycles (⊥ : PreAbstractSimplicialComplex V) k n) :=
    inferInstance
  letI : HasQuotient (simplicialCycles (⊥ : PreAbstractSimplicialComplex V) k n)
      (Submodule k (simplicialCycles (⊥ : PreAbstractSimplicialComplex V) k n)) :=
    Submodule.hasQuotient (R := k)
      (M := simplicialCycles (⊥ : PreAbstractSimplicialComplex V) k n)
  letI : Subsingleton (simplicialCycles (⊥ : PreAbstractSimplicialComplex V) k n ⧸
      simplicialBoundaries (⊥ : PreAbstractSimplicialComplex V) k n) := inferInstance
  letI : Subsingleton
      (↑(ModuleCat.of k (LinearMap.ker
        ((simplicialChainComplex (⊥ : PreAbstractSimplicialComplex V) k).sc n).g.hom ⧸
        LinearMap.range ((simplicialChainComplex
          (⊥ : PreAbstractSimplicialComplex V) k).sc n).moduleCatToCycles))) := by
    change Subsingleton (simplicialCycles (⊥ : PreAbstractSimplicialComplex V) k n ⧸
      simplicialBoundaries (⊥ : PreAbstractSimplicialComplex V) k n)
    infer_instance
  let e := (homologyKernelQuotient.{u,u,u} k
    (simplicialChainComplex (⊥ : PreAbstractSimplicialComplex V) k) n).toLinearEquiv
  exact ⟨fun a b => e.injective (Subsingleton.elim _ _)⟩

omit [Fintype V] in
private theorem bottomMapRank_zero {L : PreAbstractSimplicialComplex V}
    (h : (⊥ : PreAbstractSimplicialComplex V) ≤ L) :
    Module.finrank k (LinearMap.range (simplicialHomologyIncl k h 0).hom) = 0 := by
  letI := bottomHomology_subsingleton k (V := V) 0
  have hz : (simplicialHomologyIncl k h 0).hom = 0 := by
    ext x
    have hx : x = 0 := Subsingleton.elim _ _
    simp [hx]
  rw [hz, LinearMap.range_zero]
  exact Module.finrank_zero_of_subsingleton (R := k)

omit [Fintype V] in
private theorem incl_rank_congr {A B A' B' : PreAbstractSimplicialComplex V}
    (hA : A = A') (hB : B = B') (h : A ≤ B) (h' : A' ≤ B') (n : ℕ) :
    Module.finrank k (LinearMap.range (simplicialHomologyIncl k h n).hom) =
      Module.finrank k (LinearMap.range (simplicialHomologyIncl k h' n).hom) := by
  subst A'
  subst B'
  rfl

private theorem h0_sublevel_rank_eq_component_count (G : SimpleGraph V)
    (w : G.edgeSet → ℝ) (hw : ∀ e, 0 ≤ w e) (hG : G.Connected)
    (r s : ℝ) (hr : 0 ≤ r) (hrs : r ≤ s) :
    Module.finrank k (LinearMap.range
      (simplicialHomologyIncl k
        ((edgeSetWeightFilter G w hw).sublevel_mono hrs) 0).hom) =
      Nat.card (weightThresholdGraph G w s).ConnectedComponent := by
  let f := edgeSetWeightFilter G w hw
  have hsubr := weightThresholdGraph_complex_eq_sublevel G w hw r hr
  have hsubs := weightThresholdGraph_complex_eq_sublevel G w hw s
    (hr.trans hrs)
  have hgraph := weightThresholdGraph_mono G w hrs
  calc
    _ = Module.finrank k (LinearMap.range
        (simplicialHomologyIncl k (TDA.Simplicial.Graph.complex_mono hgraph) 0).hom) :=
      incl_rank_congr k hsubr.symm hsubs.symm (f.sublevel_mono hrs)
        (TDA.Simplicial.Graph.complex_mono hgraph) 0
    _ = Fintype.card (weightThresholdGraph G w s).ConnectedComponent :=
      finrank_homologyIncl_range_eq_card_connectedComponent k hgraph
    _ = 1 + ((kruskalAccepted G w).filter (fun e => s < w e)).card :=
      calc
        _ = Nat.card (weightThresholdGraph G w s).ConnectedComponent :=
          Nat.card_eq_fintype_card.symm
        _ = 1 + ((kruskalAccepted G w).filter (fun e => s < w e)).card :=
          kruskalThreshold_component_count G w hG s
    _ = Nat.card (weightThresholdGraph G w s).ConnectedComponent :=
      (kruskalThreshold_component_count G w hG s).symm

private theorem kruskalH0Barcode_sliceCount (G : SimpleGraph V)
    (w : G.edgeSet → ℝ) (hG : G.Connected) (hw : ∀ e, 0 ≤ w e)
    (r s : ℝ) (hrs : r ≤ s) :
    (dgm k (edgeSetWeightFilter G w hw) 0).points.countP
      (fun p => p.1 ≤ r ∧ (s : WithTop ℝ) < p.2) =
    (kruskalH0Barcode G w).points.countP
      (fun p => p.1 ≤ r ∧ (s : WithTop ℝ) < p.2) := by
  classical
  rw [← rank_sublevelHomologyMap k (edgeSetWeightFilter G w hw) 0 r s hrs]
  by_cases hrneg : r < 0
  · have hsubbot : (edgeSetWeightFilter G w hw).sublevel r = ⊥ := by
      apply FilterFunction.sublevel_eq_bot_of_forall_lt
      intro σ
      have hnonneg : 0 ≤ (edgeSetWeightFilter G w hw).value σ := by
        change 0 ≤ if h : σ.val.card = 2 then
          w (edgeOfFace G ⟨σ.val, σ.property, h⟩) else 0
        split_ifs <;> simp [hw]
      exact lt_of_lt_of_le hrneg hnonneg
    have hIncl := (edgeSetWeightFilter G w hw).sublevel_mono hrs
    have hBot : ⊥ ≤ (edgeSetWeightFilter G w hw).sublevel s := by
      simp
    have hrank : Module.finrank k (LinearMap.range
        (simplicialHomologyIncl k
          ((edgeSetWeightFilter G w hw).sublevel_mono hrs) 0).hom) = 0 := by
      calc
        _ = Module.finrank k (LinearMap.range
            (simplicialHomologyIncl k hBot 0).hom) :=
          incl_rank_congr k hsubbot rfl hIncl hBot 0
        _ = 0 := bottomMapRank_zero k hBot
    have hcount : (kruskalH0Barcode G w).points.countP
        (fun p => p.1 ≤ r ∧ (s : WithTop ℝ) < p.2) = 0 := by
      simp [kruskalH0Barcode, Multiset.countP_map, not_le_of_gt hrneg]
    rw [hrank, hcount]
  · have hr0 : 0 ≤ r := le_of_not_gt hrneg
    have hs0 : 0 ≤ s := hr0.trans hrs
    calc
      _ = Nat.card (weightThresholdGraph G w s).ConnectedComponent :=
        h0_sublevel_rank_eq_component_count k G w hw hG r s hr0 hrs
      _ = 1 + ((kruskalAccepted G w).filter (fun e => s < w e)).card :=
        kruskalThreshold_component_count G w hG s
      _ = (kruskalH0Barcode G w).points.countP
          (fun p => p.1 ≤ r ∧ (s : WithTop ℝ) < p.2) :=
        (kruskalH0Barcode_sliceCount_nonneg G w r s hr0 hs0).symm

/-- The ordinary degree-zero sublevel diagram consists of one essential class and
positive finite deaths at the accepted Kruskal weights, with equal weights repeated. -/
theorem dgm_edgeSetWeightFilter_eq_kruskalH0Barcode (G : SimpleGraph V)
    (w : G.edgeSet → ℝ) (hG : G.Connected) (hw : ∀ e, 0 ≤ w e) :
    dgm k (edgeSetWeightFilter G w hw) 0 = kruskalH0Barcode G w := by
  apply Diagram.eq_of_sliceCounts_eq
  · exact dgm_isPositive k (edgeSetWeightFilter G w hw) 0
  · exact kruskalH0Barcode_isPositive G w
  · intro r s hrs
    exact kruskalH0Barcode_sliceCount k G w hG hw r s hrs

omit [LinearOrder V] in
private theorem kruskalH0Barcode_finitePersistence_sum (G : SimpleGraph V)
    (w : G.edgeSet → ℝ) (hw : ∀ e, 0 ≤ w e) :
    (kruskalH0Barcode G w).totalPersistence 1 =
      ∑ e ∈ kruskalAccepted G w, w e := by
  classical
  let A := kruskalAccepted G w
  have hmap :
      (((A.filter (fun e => 0 < w e)).val.map (fun e => (0, w e))).map
        (fun p : ℝ × ℝ => |p.2 - p.1| ^ 1)) =
        (A.filter (fun e => 0 < w e)).val.map w := by
    rw [Multiset.map_map]
    apply Multiset.map_congr rfl
    intro e he
    simp only [Function.comp_apply, pow_one, sub_zero]
    rw [abs_of_nonneg (hw e)]
  have hsum :
      ∑ e ∈ A.filter (fun e => 0 < w e), w e = ∑ e ∈ A, w e := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro e he
    by_cases hp : 0 < w e
    · simp [hp]
    · have hz : w e = 0 := le_antisymm (le_of_not_gt hp) (hw e)
      simp [hz]
  unfold Diagram.totalPersistence
  rw [kruskalH0Barcode_finitePart G w, hmap]
  calc
    _ = ∑ e ∈ A.filter (fun e => 0 < w e), w e := rfl
    _ = ∑ e ∈ A, w e := hsum

/-- The first total persistence of ordinary H₀ is the sum of the accepted edge weights. -/
theorem totalPersistence_one_eq_kruskalAccepted_weight (G : SimpleGraph V)
    (w : G.edgeSet → ℝ) (hG : G.Connected) (hw : ∀ e, 0 ≤ w e) :
    (dgm k (edgeSetWeightFilter G w hw) 0).totalPersistence 1 =
      ∑ e ∈ kruskalAccepted G w, w e := by
  rw [dgm_edgeSetWeightFilter_eq_kruskalH0Barcode k G w hG hw]
  exact kruskalH0Barcode_finitePersistence_sum G w hw

end
end TDA.Simplicial.Graph
