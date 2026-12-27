import TDAFrontier.Persistence.Morse.Optimal.HardnessEmit
import TDAFrontier.Persistence.Morse.Optimal.HardnessEncoding
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.OutputLength

/-!
# NP-hardness of the Morse pair threshold

`emitWire n es k` computes a Morse wire directly from the vertex count, the edge list and the
budget: the rooted, size-bucketed faces emitted from the raw port columns, and the threshold
`31 * n + 187 * es.length + 4 - k`. On the data of a local graph it is `toWire`
(`emitWire_eq_toWire`). `emitVC` applies it to the dense graph of a vertex-cover instance and,
when the budget exceeds the number of distinct declared vertices, returns the wire of the
single-edge graph with budget `0`.

`emitVC_poly` certifies the emitter from `Cslib.Complexity.encVertexCoverInstance` to `encMorse`,
and `emitVC_eq_reduceVC` identifies it with the reduction `reduceVC`. The budget is binary and is
only compared and subtracted in binary; vertex positions, rows and face IDs are unary.
`morse_hard` concludes that deciding `morseYes`, whether some certified matching of the decoded
input has at least the threshold number of pairs, is NP-hard under `encMorse`. This says nothing
about checking a supplied matching.
-/

set_option autoImplicit false

open Cslib.Encoding Turing.MultiTapeTM

namespace TDA.Persistence.Morse.Optimal

/-! ### The direct emitter -/

/-- The Morse wire computed from a vertex count, an edge list and a budget. -/
def emitWire (n : ℕ) (es : List (ℕ × ℕ)) (k : ℕ) : MorseWire :=
  (rawRootedFaces (n + 2 * es.length) (rawPortColumns n es), 31 * n + 187 * es.length + 4 - k)

/-- On the vertex count and edges of a local graph, `emitWire` is `toWire`. -/
theorem emitWire_eq_toWire (G : Graph) (k : ℕ) :
    emitWire G.n (G.edges.map fun e => (e.1.val, e.2.val)) k = toWire G k := by
  refine Prod.ext ?_ ?_
  · rw [toWire_faces_eq_rawRootedFaces, emitWire, rawPortColumns_eq, List.length_map]
    rfl
  · rw [toWire_threshold, capacity_eq, emitWire, List.length_map]

/-- The direct emitter of the reduction: the wire of the dense graph when the budget is at most
the number of distinct declared vertices, and the wire of the single-edge graph with budget `0`
otherwise. -/
def emitVC (x : Cslib.Complexity.VertexCoverInstance) : MorseWire :=
  if x.k ≤ x.graph.distinctVertices.length then
    emitWire x.graph.distinctVertices.length (denseEdges x.graph) x.k
  else emitWire 2 [(0, 1)] 0

/-- The direct emitter is the reduction, on both branches and in the exact face order. -/
theorem emitVC_eq_reduceVC (x : Cslib.Complexity.VertexCoverInstance) :
    emitVC x = reduceVC x := by
  rw [emitVC, Cslib.Complexity.Graph.length_distinctVertices]
  split_ifs with h
  · rw [reduceVC_of_le x h, ← emitWire_eq_toWire, denseGraph_edges, denseGraph_n,
      Cslib.Complexity.Graph.length_distinctVertices]
  · rw [reduceVC_of_lt x (by omega), ← emitWire_eq_toWire]
    rfl

/-! ### Size bounds -/

/-- The dense graph on `n` positions has at most `n * (n - 1) / 2` edges. -/
theorem denseEdges_length_le (G : Cslib.Complexity.Graph) :
    (denseEdges G).length ≤ G.distinctVertices.length * (G.distinctVertices.length - 1) / 2 := by
  have hlt : ∀ e ∈ (denseEdges G).toFinset, e.1 < e.2 ∧ e.2 < G.distinctVertices.length := by
    rintro ⟨i, j⟩ he
    have h := (mem_denseEdges G i j).mp (List.mem_toFinset.mp he)
    exact ⟨h.1, h.2.1⟩
  have hdisj : Disjoint (denseEdges G).toFinset ((denseEdges G).toFinset.image Prod.swap) := by
    refine Finset.disjoint_left.mpr fun e he he' => ?_
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp he'
    exact lt_asymm (hlt _ hd).1 (hlt _ he).1
  have hsub : (denseEdges G).toFinset ∪ (denseEdges G).toFinset.image Prod.swap ⊆
      (Finset.range G.distinctVertices.length).offDiag := by
    refine Finset.union_subset (fun e he => ?_) (fun e he => ?_)
    · have h := hlt e he
      exact Finset.mem_offDiag.mpr
        ⟨Finset.mem_range.mpr (h.1.trans h.2), Finset.mem_range.mpr h.2, h.1.ne⟩
    · obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp he
      have h := hlt d hd
      exact Finset.mem_offDiag.mpr
        ⟨Finset.mem_range.mpr h.2, Finset.mem_range.mpr (h.1.trans h.2), h.1.ne'⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ Prod.swap_injective,
    List.toFinset_card_of_nodup (denseEdges_nodup G), Finset.offDiag_card,
    Finset.card_range, ← Nat.mul_sub_one] at hcard
  omega

/-- Within the budget guard, `k` is at most the capacity of the dense graph, so the threshold
subtraction does not truncate. -/
theorem budget_le_capacity (x : Cslib.Complexity.VertexCoverInstance)
    (h : x.k ≤ x.graph.vertices.toFinset.card) : x.k ≤ capacity (denseGraph x.graph) := by
  have hn : (denseGraph x.graph).n = x.graph.vertices.toFinset.card :=
    (denseGraph_n x.graph).trans (Cslib.Complexity.Graph.length_distinctVertices x.graph)
  rw [capacity_eq]
  omega

/-! ### Certificates -/

/-- `emitWire` is polynomial time from a unary vertex count, an edge list with unary endpoints and
a binary budget. -/
theorem emitWire_poly :
    ComputableInPolyTime (fun p : ℕ × List (ℕ × ℕ) × ℕ => emitWire p.1 p.2.1 p.2.2)
      (encProd encUnary (encProd (encList (encProd encUnary encUnary)) encNat)) encMorse := by
  have hn : ComputableInPolyTime (fun p : ℕ × List (ℕ × ℕ) × ℕ => p.1)
      (encProd encUnary (encProd (encList (encProd encUnary encUnary)) encNat)) encUnary :=
    ComputableInPolyTime.fst _ _
  have hes : ComputableInPolyTime (fun p : ℕ × List (ℕ × ℕ) × ℕ => p.2.1)
      (encProd encUnary (encProd (encList (encProd encUnary encUnary)) encNat))
      (encList (encProd encUnary encUnary)) :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)
  have hcols : ComputableInPolyTime (fun p : ℕ × List (ℕ × ℕ) × ℕ => rawPortColumns p.1 p.2.1)
      (encProd encUnary (encProd (encList (encProd encUnary encUnary)) encNat)) encRawFaces :=
    rawPortColumns_poly.comp (hn.prod hes)
  have hr : ComputableInPolyTime (fun p : ℕ × List (ℕ × ℕ) × ℕ => p.1 + 2 * p.2.1.length)
      (encProd encUnary (encProd (encList (encProd encUnary encUnary)) encNat)) encUnary := by
    polytime
  have ht : ComputableInPolyTime
      (fun p : ℕ × List (ℕ × ℕ) × ℕ => 31 * p.1 + 187 * p.2.1.length + 4 - p.2.2)
      (encProd encUnary (encProd (encList (encProd encUnary encUnary)) encNat)) encNat := by
    polytime
  exact morse_id_poly.comp ((rawRootedFaces_poly hr hcols).prod ht)

/-- The direct emitter of the reduction is polynomial time. -/
theorem emitVC_poly :
    ComputableInPolyTime emitVC Cslib.Complexity.encVertexCoverInstance encMorse := by
  have hg := Cslib.Complexity.encVertexCoverInstance_graph_polyTime
    (ComputableInPolyTime.id' (encIn := Cslib.Complexity.encVertexCoverInstance))
  have hk := Cslib.Complexity.encVertexCoverInstance_k_polyTime
    (ComputableInPolyTime.id' (encIn := Cslib.Complexity.encVertexCoverInstance))
  have hvs := Cslib.Complexity.Graph.computableInPolyTime_distinctVertices.comp hg
  have hwire := emitWire_poly.comp
    ((ComputableInPolyTime.length_list' hvs).prod (denseEdgesVC_poly.prod hk))
  have hguard := ComputableInPolyTime.binary_le' hk
    ((ComputableInPolyTime.length_list_binary _).comp hvs)
  have h := ComputableInPolyTime.ite hguard hwire
    (ComputableInPolyTime.const (emitWire 2 [(0, 1)] 0))
  exact h.of_enc_eq fun x => congrArg encMorse (by
    simp only [emitVC, Function.comp_apply, decide_eq_true_eq])

/-- The reduction from vertex cover to Morse wires is polynomial time. -/
theorem reduceVC_poly :
    ComputableInPolyTime reduceVC Cslib.Complexity.encVertexCoverInstance encMorse :=
  emitVC_poly.of_enc_eq fun x => congrArg encMorse (emitVC_eq_reduceVC x).symm

/-- The encoded output of the reduction is bounded by a polynomial in the encoded source length. -/
theorem reduceVC_length_le : ∃ P : Polynomial ℕ, ∀ x : Cslib.Complexity.VertexCoverInstance,
    (encMorse (reduceVC x)).length ≤ P.eval (Cslib.Complexity.encVertexCoverInstance x).length := by
  simpa using reduceVC_poly.exists_polynomial_eval_length_le Polynomial.X

/-! ### Hardness -/

/-- Vertex cover reduces in polynomial time to the Morse pair threshold. -/
theorem reduceVC_reducible :
    Cslib.Complexity.PolyTimeReducible Cslib.Complexity.encVertexCoverInstance encMorse
      Cslib.Complexity.VertexCover morseYes :=
  ⟨reduceVC, reduceVC_poly, reduceVC_iff⟩

/-- Deciding whether a Morse wire admits a certified matching with at least its threshold number
of pairs is NP-hard. -/
theorem morse_hard : Cslib.Complexity.NPHard encMorse morseYes :=
  Cslib.Complexity.VertexCover_npHard.trans reduceVC_reducible

end TDA.Persistence.Morse.Optimal
