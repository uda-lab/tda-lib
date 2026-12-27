import TDAFrontier.Persistence.Morse.Optimal.Hardness
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimePrimitives

/-!
# Encodings and first certificates for the vertex-cover reduction

This module fixes the wire encoding of the vertex-cover reduction and certifies its first
machine stages.

A list is length-framed by encoding the pair of its binary length and the list itself
(`encLengthFramedList`). A face is a length-framed list of unary vertex IDs (`encFace`), a face
list is a length-framed list of faces (`encFaces`), and a Morse wire is a face list followed by its
binary threshold (`encMorse`). Turning the plain list encoding into the length-framed one is
polynomial time (`lengthFramed_id_poly`), and so is the conversion of plain nested unary lists into
encoded face lists (`faces_id_poly`).

`denseEdges_poly` certifies the dense edge scan of `denseEdges` on the encoded source graph, with
unary endpoint positions. `rawPortColumns n es` lists the port columns of the local graph with
`n` vertices and edge list `es` as natural row lists: vertex columns then edge columns, with the
row and repeated-occurrence order of `ports`. `rawPortColumns_eq` identifies them with the columns
of `ports`, and `portColumnsVC_poly` certifies their computation from the source instance. All
indices count from `0`.
-/

set_option autoImplicit false

open Cslib.Encoding Turing.MultiTapeTM TDA.Simplicial

namespace TDA.Persistence.Morse.Optimal

/-! ### Length-framed encodings -/

/-- The embedding of a list as the pair of its length and the list. -/
def listLengthPair {α : Type*} : List α ↪ ℕ × List α :=
  ⟨fun xs => (xs.length, xs), fun _ _ h => (Prod.mk.inj h).2⟩

/-- Encode a list as its binary length followed by the list encoded with `E`. -/
def encLengthFramedList {α : Type*} (E : α ↪ List Bool) : List α ↪ List Bool :=
  listLengthPair.trans (encProd encNat (encList E))

/-- The length-framed encoding of `xs` is the pair encoding of `(xs.length, xs)`. -/
theorem encLengthFramedList_apply {α : Type*} (E : α ↪ List Bool) (xs : List α) :
    encLengthFramedList E xs = encProd encNat (encList E) (xs.length, xs) := rfl

/-- A face: a length-framed list of unary vertex IDs. -/
def encFace : List ℕ ↪ List Bool := encLengthFramedList encUnary

/-- A face list: a length-framed list of faces. -/
def encFaces : List (List ℕ) ↪ List Bool := encLengthFramedList encFace

/-- A Morse wire: its face list followed by its binary threshold. -/
def encMorse : MorseWire ↪ List Bool := encProd encFaces encNat

/-- Passing from the plain list encoding to the length-framed one is polynomial time. -/
theorem lengthFramed_id_poly {α : Type} (E : α ↪ List Bool) :
    ComputableInPolyTime (id : List α → List α) (encList E) (encLengthFramedList E) := by
  have hpair : ComputableInPolyTime (fun xs : List α => (xs.length, xs)) (encList E)
      (encProd encNat (encList E)) :=
    (ComputableInPolyTime.length_list_binary E).prod ComputableInPolyTime.id'
  exact hpair.of_enc_eq fun _ => rfl

/-- A list computed under the plain list encoding is also computed under the length-framed one. -/
theorem lengthFramed_poly {γ α : Type} {encIn : γ ↪ List Bool} {E : α ↪ List Bool}
    {f : γ → List α} (hf : ComputableInPolyTime f encIn (encList E)) :
    ComputableInPolyTime f encIn (encLengthFramedList E) :=
  (lengthFramed_id_poly E).comp hf

/-- Passing from plain nested unary lists to encoded face lists is polynomial time. -/
theorem faces_id_poly :
    ComputableInPolyTime (id : List (List ℕ) → List (List ℕ))
      (encList (encList encUnary)) encFaces :=
  lengthFramed_poly
    (ComputableInPolyTime.reencodeList ComputableInPolyTime.id' (lengthFramed_id_poly encUnary))

/-- Passing from plain nested unary faces with a binary threshold to `encMorse` is polynomial
time. -/
theorem morse_id_poly :
    ComputableInPolyTime (id : MorseWire → MorseWire)
      (encProd (encList (encList encUnary)) encNat) encMorse :=
  (faces_id_poly.comp (ComputableInPolyTime.fst _ _)).prod (ComputableInPolyTime.snd _ _)

/-! ### The dense edge scan -/

/-- The dense edge scan is polynomial time, with unary endpoint positions. -/
theorem denseEdges_poly :
    ComputableInPolyTime denseEdges Cslib.Complexity.encGraph
      (encList (encProd encUnary encUnary)) := by
  polytime [denseEdges]

/-- The dense edge scan of the source graph is polynomial time on encoded instances. -/
theorem denseEdgesVC_poly :
    ComputableInPolyTime (fun x : Cslib.Complexity.VertexCoverInstance => denseEdges x.graph)
      Cslib.Complexity.encVertexCoverInstance (encList (encProd encUnary encUnary)) :=
  denseEdges_poly.comp
    (Cslib.Complexity.encVertexCoverInstance_graph_polyTime ComputableInPolyTime.id')

/-! ### Raw port columns -/

/-- The column of vertex `v`: its vertex row, then both copies of row `n + 2 * e` for each edge
position `e` whose first endpoint is `v`, then both copies of row `n + 2 * e + 1` for each edge
position `e` whose second endpoint is `v`. -/
def rawVertexColumn (n : ℕ) (es : List (ℕ × ℕ)) (v : ℕ) : List ℕ :=
  [v] ++ (es.zipIdx.flatMap fun p => if p.1.1 = v then [n + 2 * p.2, n + 2 * p.2] else []) ++
    (es.zipIdx.flatMap fun p =>
      if p.1.2 = v then [n + 2 * p.2 + 1, n + 2 * p.2 + 1] else [])

/-- The column of the edge `p.1` at position `p.2`: its two endpoint rows, then two copies of
each endpoint's vertex row. -/
def rawEdgeColumn (n : ℕ) (p : (ℕ × ℕ) × ℕ) : List ℕ :=
  [n + 2 * p.2, n + 2 * p.2 + 1, p.1.1, p.1.1, p.1.2, p.1.2]

/-- The port columns of the graph with `n` vertices and edge list `es`, as natural row lists:
the `n` vertex columns, then one column per edge. -/
def rawPortColumns (n : ℕ) (es : List (ℕ × ℕ)) : List (List ℕ) :=
  (List.range n).map (rawVertexColumn n es) ++ es.zipIdx.map (rawEdgeColumn n)

private theorem zipIdx_map_edges (H : Graph) :
    (H.edges.map fun e => (e.1.val, e.2.val)).zipIdx =
      (List.finRange H.edges.length).map fun e =>
        (((H.edges.get e).1.val, (H.edges.get e).2.val), e.val) := by
  apply List.ext_getElem
  · simp
  · intro i h₁ h₂
    simp [List.getElem_zipIdx]

private theorem ports_rows_vertexCol (H : Graph) (v : Fin H.n) :
    ((ports H).rows (vertexCol H v)).map Fin.val =
      rawVertexColumn H.n (H.edges.map fun e => (e.1.val, e.2.val)) v.val := by
  have hrows : (ports H).rows (vertexCol H v) =
      [vertexRow H v] ++
        ((List.finRange H.edges.length).flatMap fun e =>
          if endVertex H e 0 = v then [incidenceRow H e 0, incidenceRow H e 0] else []) ++
        ((List.finRange H.edges.length).flatMap fun e =>
          if endVertex H e 1 = v then [incidenceRow H e 1, incidenceRow H e 1] else []) := by
    show Sum.elim _ _ ((columnLabelEquiv H).symm (columnLabelEquiv H (.inl v))) = _
    rw [Equiv.symm_apply_apply]
    rfl
  rw [hrows, rawVertexColumn, zipIdx_map_edges]
  simp only [List.map_append, List.map_cons, List.map_nil, vertexRow_val, List.flatMap_map,
    List.map_flatMap]
  congr 2 <;>
  · congr 1
    funext e
    simp only [endVertex_zero, endVertex_one, List.get_eq_getElem, Fin.val_inj]
    split_ifs <;> simp

private theorem ports_rows_edgeCol (H : Graph) (e : Fin H.edges.length) :
    ((ports H).rows (edgeCol H e)).map Fin.val =
      rawEdgeColumn H.n (((H.edges.get e).1.val, (H.edges.get e).2.val), e.val) := by
  have hrows : (ports H).rows (edgeCol H e) =
      [incidenceRow H e 0, incidenceRow H e 1,
        vertexRow H (H.edges.get e).1, vertexRow H (H.edges.get e).1,
        vertexRow H (H.edges.get e).2, vertexRow H (H.edges.get e).2] := by
    show Sum.elim _ _ ((columnLabelEquiv H).symm (columnLabelEquiv H (.inr e))) = _
    rw [Equiv.symm_apply_apply]
    rfl
  rw [hrows, rawEdgeColumn]
  simp

/-- The raw port columns of a local graph are the columns of `ports`, read as natural rows. -/
theorem rawPortColumns_eq (H : Graph) :
    rawPortColumns H.n (H.edges.map fun e => (e.1.val, e.2.val)) =
      (List.ofFn (ports H).rows).map (List.map Fin.val) := by
  unfold rawPortColumns
  apply List.ext_getElem
  · simp
  · intro j h₁ h₂
    have hj : j < H.n + H.edges.length := by simpa using h₂
    simp only [List.getElem_map, List.getElem_ofFn]
    by_cases hv : j < H.n
    · have hcol : (⟨j, hj⟩ : Fin (H.n + H.edges.length)) = vertexCol H ⟨j, hv⟩ :=
        Fin.ext (by simp)
      rw [hcol, ports_rows_vertexCol, List.getElem_append_left (by simpa)]
      simp
    · have he : j - H.n < H.edges.length := by omega
      have hcol : (⟨j, hj⟩ : Fin (H.n + H.edges.length)) = edgeCol H ⟨j - H.n, he⟩ :=
        Fin.ext (by simp; omega)
      rw [hcol, ports_rows_edgeCol, List.getElem_append_right (by simp; omega)]
      simp [zipIdx_map_edges]

/-- The raw port columns computed from the dense edge list are the columns of
`ports (denseGraph G)`, read as natural rows. -/
theorem rawPortColumns_denseGraph (G : Cslib.Complexity.Graph) :
    rawPortColumns G.distinctVertices.length (denseEdges G) =
      (List.ofFn (ports (denseGraph G)).rows).map (List.map Fin.val) := by
  rw [← rawPortColumns_eq, denseGraph_edges, denseGraph_n]

/-- The raw port columns are polynomial time from the unary vertex count and the edge list with
unary endpoints. -/
theorem rawPortColumns_poly :
    ComputableInPolyTime (fun p : ℕ × List (ℕ × ℕ) => rawPortColumns p.1 p.2)
      (encProd encUnary (encList (encProd encUnary encUnary)))
      (encList (encList encUnary)) := by
  polytime [rawPortColumns, rawVertexColumn, rawEdgeColumn]

/-- The raw port columns of the dense graph are polynomial time on encoded instances. -/
theorem portColumnsVC_poly :
    ComputableInPolyTime
      (fun x : Cslib.Complexity.VertexCoverInstance =>
        rawPortColumns x.graph.distinctVertices.length (denseEdges x.graph))
      Cslib.Complexity.encVertexCoverInstance (encList (encList encUnary)) := by
  have hn : ComputableInPolyTime
      (fun x : Cslib.Complexity.VertexCoverInstance => x.graph.distinctVertices.length)
      Cslib.Complexity.encVertexCoverInstance encUnary :=
    ComputableInPolyTime.length_list'
      (Cslib.Complexity.Graph.computableInPolyTime_distinctVertices.comp
        (Cslib.Complexity.encVertexCoverInstance_graph_polyTime ComputableInPolyTime.id'))
  exact rawPortColumns_poly.comp (hn.prod denseEdgesVC_poly)

end TDA.Persistence.Morse.Optimal
