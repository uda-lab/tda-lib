import TDA.Simplicial.Patch.EmitDefinitions
import TDA.Persistence.Morse.Optimal.WireCore
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.PrefixSums
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat

/-!
# Raw patch emission for the Morse hardness reduction

Natural-number emitters for the B7 patch stream of `TDA.Simplicial.Patch.emit` and for the
rooted, size-bucketed face list of `toWire`. They take a row count `r` and the row values
`cols : List (List ℕ)` of each column and return faces as ID lists.

* `rawEmit_eq`: `rawEmit s.r (rawCols s) = (Patch.emit s).map Patch.Record.ids`.
* `toWire_faces_eq_rawRootedFaces`: the faces of `toWire G k` are
  `rawRootedFaces (G.n + 2 * G.edges.length) (graphCols G)`.
* `rawEmit_poly`, `rawRootedFaces_poly` and the public `*_poly` certificates of the templates and
  streams: polynomial time with unary IDs and counts (`encUnary`) and face lists under
  `encRawFaces = encList (encList encUnary)`; the closed forms on
  `encRawPatch = encProd encUnary (encList (encList encUnary))` are `rawEmit_patch_poly` and
  `rawRootedFaces_patch_poly`. The helpers `rawRowBlock`, `rawPortEdge`, `rawStripInner`,
  `rawStripOuter` and `rawStripTriangle` are certified inside `rawRows_poly` and
  `rawPort_poly`; `rawCols` and `graphCols` are the specification maps used by the
  correspondence theorems.

The declarations live in `TDA.Persistence.Morse.Optimal`, beside `toWire`, because the rooted
list and its certificates serve the Morse hardness reduction.
-/

set_option autoImplicit false

open TDA.Simplicial
open Turing.MultiTapeTM

namespace TDA.Persistence.Morse.Optimal

/-! ### Raw record templates -/

/-- The ID list of an edge with its two IDs in increasing order. -/
def rawEdge (a b : ℕ) : List ℕ := if a ≤ b then [a, b] else [b, a]

/-- The ID list of a triangle, sorted by the three-comparison network of
`Patch.triangleRecord`. -/
def rawTriangle (a b c : ℕ) : List ℕ :=
  if a ≤ b then
    if b ≤ c then [a, b, c] else if a ≤ c then [a, c, b] else [c, a, b]
  else
    if a ≤ c then [b, a, c] else if b ≤ c then [b, c, a] else [c, b, a]

/-- The raw edge is the ID list of `Patch.edgeRecord`. -/
theorem rawEdge_eq (a b : ℕ) : rawEdge a b = (Patch.edgeRecord a b).ids := by
  unfold rawEdge Patch.edgeRecord
  split_ifs <;> rfl

/-- The raw triangle is the ID list of `Patch.triangleRecord`. -/
theorem rawTriangle_eq (a b c : ℕ) :
    rawTriangle a b c = (Patch.triangleRecord a b c).ids := by
  by_cases hab : a ≤ b <;> by_cases hbc : b ≤ c <;> by_cases hac : a ≤ c <;>
    by_cases hba : b ≤ a <;>
    simp only [rawTriangle, Patch.triangleRecord, hab, hbc, hac, hba, ↓reduceIte,
      Patch.Record.ids, List.cons.injEq, and_true] <;> omega

/-! ### Rows, column shells, ports and the pad -/

/-- The six ID lists of the row block at zero-based row position `i`. -/
def rawRowBlock (i : ℕ) : List (List ℕ) :=
  [[3 * i], [3 * i + 1], [3 * i + 2], rawEdge (3 * i) (3 * i + 1),
    rawEdge (3 * i + 1) (3 * i + 2), rawEdge (3 * i + 2) (3 * i)]

/-- The row blocks for `r` rows, in row order. -/
def rawRows (r : ℕ) : List (List ℕ) := (List.range r).flatMap rawRowBlock

/-- The two pole vertices and the `k+3` rim vertices of a column with base `base`. -/
def rawShellVertices (base k : ℕ) : List (List ℕ) :=
  [[base], [base + 1]] ++ (List.range (k + 3)).map fun i => [base + 2 + i]

/-- The rim, top-spoke and bottom-spoke edges of a column, in index order. -/
def rawShellEdges (base k : ℕ) : List (List ℕ) :=
  (List.range (k + 3)).map (fun i =>
      rawEdge (Patch.rimId base i) (Patch.rimId base (Patch.rimNext k i))) ++
    (List.range (k + 3)).map (fun i => rawEdge base (Patch.rimId base i)) ++
    (List.range (k + 3)).map (fun i => rawEdge (base + 1) (Patch.rimId base i))

/-- The bottom rim triangles and the three top cap triangles of a column. -/
def rawShellTriangles (base k : ℕ) : List (List ℕ) :=
  (List.range (k + 3)).map (fun i =>
      rawTriangle (base + 1) (Patch.rimId base i) (Patch.rimId base (Patch.rimNext k i))) ++
    (List.range 3).map fun i =>
      rawTriangle base (Patch.rimId base (k + i)) (Patch.rimId base (Patch.rimNext k (k + i)))

/-- One port edge of edge family `q` at cyclic position `t`, for the row at position `row`. -/
def rawPortEdge (base k s row q t : ℕ) : List ℕ :=
  if q = 0 then
    rawEdge (Patch.collarId base k s t) (Patch.collarId base k s (Patch.nextThree t))
  else if q = 1 then rawEdge (Patch.gapId base s t) (Patch.collarId base k s t)
  else if q = 2 then
    rawEdge (Patch.gapId base s t) (Patch.collarId base k s (Patch.nextThree t))
  else if q = 3 then rawEdge (Patch.collarId base k s t) (Patch.rowId row t)
  else rawEdge (Patch.collarId base k s t) (Patch.rowId row (Patch.nextThree t))

/-- The first vertex of a strip triangle: a gap vertex at stage `0`, else a collar vertex. -/
def rawStripInner (base k s stage t : ℕ) : ℕ :=
  if stage = 0 then Patch.gapId base s t else Patch.collarId base k s t

/-- The second vertex of a strip triangle: a collar vertex at stage `0`, else a row vertex. -/
def rawStripOuter (base k s row stage t : ℕ) : ℕ :=
  if stage = 0 then Patch.collarId base k s t else Patch.rowId row t

/-- One strip triangle at stage `stage`, shape `shape` and cyclic position `t`. -/
def rawStripTriangle (base k s row stage shape t : ℕ) : List ℕ :=
  if shape = 0 then
    rawTriangle (rawStripInner base k s stage t)
      (rawStripInner base k s stage (Patch.nextThree t))
      (rawStripOuter base k s row stage (Patch.nextThree t))
  else
    rawTriangle (rawStripInner base k s stage t) (rawStripOuter base k s row stage t)
      (rawStripOuter base k s row stage (Patch.nextThree t))

/-- The 30 ID lists of the port occurrence at zero-based position `s` on row `row`. -/
def rawPort (base k s row : ℕ) : List (List ℕ) :=
  (List.range 3).map (fun t => [Patch.collarId base k s t]) ++
    (List.range 5).flatMap (fun q => (List.range 3).map fun t => rawPortEdge base k s row q t) ++
    (List.range 2).flatMap fun stage => (List.range 2).flatMap fun shape =>
      (List.range 3).map fun t => rawStripTriangle base k s row stage shape t

/-- All port occurrences of a column, numbered from zero in list order. -/
def rawPorts (base k : ℕ) (rows : List ℕ) : List (List ℕ) :=
  rows.zipIdx.flatMap fun p => rawPort base k p.2 p.1

/-- One column block: shell vertices, shell edges, shell triangles, then its ports. -/
def rawColumn (base : ℕ) (rows : List ℕ) : List (List ℕ) :=
  rawShellVertices base rows.length ++ rawShellEdges base rows.length ++
    rawShellTriangles base rows.length ++ rawPorts base rows.length rows

/-- The pad: three vertices, three edges and the filled triangle. -/
def rawPad (base : ℕ) : List (List ℕ) :=
  [[base], [base + 1], [base + 2], rawEdge base (base + 1), rawEdge base (base + 2),
    rawEdge (base + 1) (base + 2), rawTriangle base (base + 1) (base + 2)]

/-! ### Correspondence with the indexed records -/

/-- One raw row block is the ID-list image of `Patch.emitRowBlock`. -/
theorem rawRowBlock_eq (i : ℕ) : rawRowBlock i = (Patch.emitRowBlock i).map Patch.Record.ids := by
  simp [rawRowBlock, Patch.emitRowBlock, Patch.rowId, rawEdge_eq, Patch.Record.ids]

/-- The raw rows are the ID-list image of `Patch.emitRows`. -/
theorem rawRows_eq (r : ℕ) : rawRows r = (Patch.emitRows r).map Patch.Record.ids := by
  simp only [rawRows, Patch.emitRows, List.map_flatMap]
  congr 1
  funext i
  exact rawRowBlock_eq i

/-- The raw shell vertices are the ID-list image of `Patch.emitColumnShellVertices`. -/
theorem rawShellVertices_eq (base k : ℕ) :
    rawShellVertices base k =
      (Patch.emitColumnShellVertices base k).map Patch.Record.ids := by
  simp [rawShellVertices, Patch.emitColumnShellVertices, Patch.rimId, Patch.Record.ids]

/-- The raw shell edges are the ID-list image of `Patch.emitColumnShellEdges`. -/
theorem rawShellEdges_eq (base k : ℕ) :
    rawShellEdges base k = (Patch.emitColumnShellEdges base k).map Patch.Record.ids := by
  simp [rawShellEdges, Patch.emitColumnShellEdges, rawEdge_eq, Function.comp_def]

/-- The raw shell triangles are the ID-list image of `Patch.emitColumnShellTriangles`. -/
theorem rawShellTriangles_eq (base k : ℕ) :
    rawShellTriangles base k =
      (Patch.emitColumnShellTriangles base k).map Patch.Record.ids := by
  simp [rawShellTriangles, Patch.emitColumnShellTriangles, rawTriangle_eq, Function.comp_def]

/-- A raw port edge at row value `row.val` is the ID list of `Patch.portEdgeRecord`. -/
theorem rawPortEdge_eq {r : ℕ} (base k s : ℕ) (row : Fin r) (q t : ℕ) :
    rawPortEdge base k s row.val q t = (Patch.portEdgeRecord base k s row q t).ids := by
  unfold rawPortEdge Patch.portEdgeRecord
  split_ifs <;> simp [rawEdge_eq]

/-- A raw strip triangle at row value `row.val` is the ID list of `Patch.stripTriangleRecord`. -/
theorem rawStripTriangle_eq {r : ℕ} (base k s : ℕ) (row : Fin r) (stage shape t : ℕ) :
    rawStripTriangle base k s row.val stage shape t =
      (Patch.stripTriangleRecord base k s row stage shape t).ids := by
  unfold rawStripTriangle Patch.stripTriangleRecord rawStripInner rawStripOuter
  split_ifs <;> simp [rawTriangle_eq]

/-- One raw port occurrence is the ID-list image of `Patch.emitColumnPort`. -/
theorem rawPort_eq {r : ℕ} (base k s : ℕ) (row : Fin r) :
    rawPort base k s row.val = (Patch.emitColumnPort base k s row).map Patch.Record.ids := by
  simp [rawPort, Patch.emitColumnPort, List.map_flatMap, rawPortEdge_eq, rawStripTriangle_eq,
    Patch.Record.ids.eq_1, Function.comp_def]

private theorem rawPorts_zipIdx_eq {r : ℕ} (base k s : ℕ) (rows : List (Fin r)) :
    ((rows.map Fin.val).zipIdx s).flatMap (fun p => rawPort base k p.2 p.1) =
      (Patch.emitColumnPorts base k s rows).map Patch.Record.ids := by
  induction rows generalizing s with
  | nil => rfl
  | cons row rows ih =>
      simp only [List.map_cons, List.zipIdx_cons, List.flatMap_cons,
        Patch.emitColumnPorts_cons, List.map_append]
      rw [rawPort_eq, ih]

/-- The raw ports of a column, numbered from zero, are the ID-list image of
`Patch.emitColumnPorts`. -/
theorem rawPorts_eq {r : ℕ} (base k : ℕ) (rows : List (Fin r)) :
    rawPorts base k (rows.map Fin.val) =
      (Patch.emitColumnPorts base k 0 rows).map Patch.Record.ids :=
  rawPorts_zipIdx_eq base k 0 rows

/-- One raw column is the ID-list image of `Patch.emitColumn`. -/
theorem rawColumn_eq {r : ℕ} (base : ℕ) (rows : List (Fin r)) :
    rawColumn base (rows.map Fin.val) =
      (Patch.emitColumn base rows.length rows rfl).map Patch.Record.ids := by
  simp only [rawColumn, Patch.emitColumn, List.map_append, List.length_map,
    rawShellVertices_eq, rawShellEdges_eq, rawShellTriangles_eq, rawPorts_eq]

/-- The raw pad is the ID-list image of `Patch.emitPad`. -/
theorem rawPad_eq (base : ℕ) : rawPad base = (Patch.emitPad base).map Patch.Record.ids := by
  simp [rawPad, Patch.emitPad, rawEdge_eq, rawTriangle_eq, Patch.Record.ids]

/-! ### Columns, offsets and the whole patch stream -/

/-- The number of IDs reserved by each column: two poles, `k+3` rim and `3k` collar vertices. -/
def rawColumnWidths (cols : List (List ℕ)) : List ℕ := cols.map fun rows => 4 * rows.length + 5

/-- The prefix offsets: entry `j < cols.length` is the base of column `j`, namely `3*r` plus the
sum of the earlier column widths; the final entry, number `cols.length`, is the pad base. -/
def rawColumnBases (r : ℕ) (cols : List (List ℕ)) : List ℕ :=
  (rawColumnWidths cols).partialSums.map fun o => 3 * r + o

/-- The base of the pad triangle: `3*r` plus the sum of all column widths. -/
def rawPadBase (r : ℕ) (cols : List (List ℕ)) : ℕ := 3 * r + (rawColumnWidths cols).sum

/-- All column blocks, each placed at its prefix-sum base. -/
def rawColumns (r : ℕ) (cols : List (List ℕ)) : List (List ℕ) :=
  (cols.zip (rawColumnBases r cols)).flatMap fun p => rawColumn p.2 p.1

/-- Emit the raw patch stream as row, column and pad ID lists. `cols` contains natural row IDs;
when built from a sparse patch input, `rawCols` converts IDs from `Fin r` with `Fin.val`. This
function accepts arbitrary natural lists and does not check their range or uniqueness. -/
def rawEmit (r : ℕ) (cols : List (List ℕ)) : List (List ℕ) :=
  rawRows r ++ rawColumns r cols ++ rawPad (rawPadBase r cols)

/-- The natural row lists of a sparse patch input. -/
def rawCols (s : Patch.Sparse) : List (List ℕ) := s.cols.map fun rows => rows.map Fin.val

private theorem columns_zip_partialSums {r : ℕ} (base : ℕ) (cols : List (List (Fin r))) :
    (((cols.map fun rows => rows.map Fin.val).zip
        ((rawColumnWidths (cols.map fun rows => rows.map Fin.val)).partialSums.map
          fun o => base + o)).flatMap fun p => rawColumn p.2 p.1) =
      (Patch.emitColumns base cols).1.map Patch.Record.ids ∧
    (Patch.emitColumns base cols).2 =
      base + (rawColumnWidths (cols.map fun rows => rows.map Fin.val)).sum := by
  induction cols generalizing base with
  | nil => simp [rawColumnWidths, Patch.emitColumns_nil]
  | cons rows cols ih =>
      obtain ⟨hrec, hbase⟩ := ih (base + 4 * rows.length + 5)
      have hps : (rawColumnWidths ((rows :: cols).map fun rows => rows.map Fin.val)).partialSums.map
            (fun o => base + o) =
          base :: (rawColumnWidths (cols.map fun rows => rows.map Fin.val)).partialSums.map
            (fun o => base + 4 * rows.length + 5 + o) := by
        simp [rawColumnWidths, List.partialSums_cons, Function.comp_def, Nat.add_assoc]
      have hsum : (rawColumnWidths ((rows :: cols).map fun rows => rows.map Fin.val)).sum =
          4 * rows.length + 5 + (rawColumnWidths (cols.map fun rows => rows.map Fin.val)).sum := by
        simp [rawColumnWidths]
      rw [hps, hsum]
      refine ⟨?_, ?_⟩
      · simp only [List.map_cons, List.zip_cons_cons, List.flatMap_cons,
          Patch.emitColumns_cons, List.map_append]
        rw [rawColumn_eq, hrec]
      · simp only [Patch.emitColumns_cons]
        omega

/-- The prefix-sum placement of the raw columns is the ID-list image of the recursive
`Patch.emitColumnRun`. -/
theorem rawColumns_eq (s : Patch.Sparse) :
    rawColumns s.r (rawCols s) = (Patch.emitColumnRun s).1.map Patch.Record.ids :=
  (columns_zip_partialSums (3 * s.r) s.cols).1

/-- The raw pad base is the offset returned by `Patch.emitColumnRun`. -/
theorem rawPadBase_eq (s : Patch.Sparse) :
    rawPadBase s.r (rawCols s) = (Patch.emitColumnRun s).2 :=
  (columns_zip_partialSums (3 * s.r) s.cols).2.symm

/-- The raw patch stream is literally the ID-list image of `Patch.emit`. -/
theorem rawEmit_eq (s : Patch.Sparse) :
    rawEmit s.r (rawCols s) = (Patch.emit s).map Patch.Record.ids := by
  rw [Patch.emit_eq, rawEmit, List.map_append, List.map_append, rawRows_eq, rawColumns_eq,
    rawPadBase_eq, rawPad_eq]

/-! ### Offsets, IDs and lengths -/

private theorem sum_widths (cols : List (List ℕ)) :
    (rawColumnWidths cols).sum = 4 * (cols.map List.length).sum + 5 * cols.length := by
  induction cols with
  | nil => rfl
  | cons rows cols ih =>
      simp only [rawColumnWidths, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
      omega

/-- There is one column base per column, plus the final prefix, which is the pad base. -/
theorem rawColumnBases_length (r : ℕ) (cols : List (List ℕ)) :
    (rawColumnBases r cols).length = cols.length + 1 := by
  simp [rawColumnBases, rawColumnWidths]

/-- Every prefix offset lies between the end `3*r` of the row IDs and the pad base. -/
theorem rawColumnBases_bounds (r : ℕ) (cols : List (List ℕ)) {b : ℕ}
    (hb : b ∈ rawColumnBases r cols) : 3 * r ≤ b ∧ b ≤ rawPadBase r cols := by
  unfold rawColumnBases at hb
  obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hb
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ho
  rw [List.getElem_partialSums]
  have hsplit := List.sum_take_add_sum_drop (rawColumnWidths cols) i
  simp only [rawPadBase]
  omega

/-- The final prefix offset is the pad base. -/
theorem rawColumnBases_getLast (r : ℕ) (cols : List (List ℕ)) :
    (rawColumnBases r cols).getLast? = some (rawPadBase r cols) := by
  rw [List.getLast?_eq_getElem?, rawColumnBases_length, Nat.add_sub_cancel]
  have hlen : (rawColumnWidths cols).length = cols.length := by simp [rawColumnWidths]
  have hlt : cols.length < (rawColumnWidths cols).partialSums.length := by
    rw [List.length_partialSums, hlen]
    omega
  simp only [rawColumnBases, List.getElem?_map, List.getElem?_eq_getElem hlt,
    List.getElem_partialSums, rawPadBase, Option.map_some]
  rw [← hlen, List.take_length]

/-- For a sparse input the pad base plus three is the patch size. -/
theorem rawPadBase_add_three (s : Patch.Sparse) :
    rawPadBase s.r (rawCols s) + 3 = Patch.size s.ports := by
  have hmass : Patch.mass s.ports = ((rawCols s).map List.length).sum := by
    simp [Patch.mass, Patch.Sparse.ports, rawCols, Function.comp_def]
  rw [rawPadBase, sum_widths, Patch.size, hmass]
  simp only [rawCols, List.length_map]
  omega

/-- Every raw face of a sparse input is strictly increasing with IDs below the patch size. -/
theorem rawEmit_ids (s : Patch.Sparse) {face : List ℕ}
    (hface : face ∈ rawEmit s.r (rawCols s)) :
    face.Pairwise (· < ·) ∧ ∀ i ∈ face, i < rawPadBase s.r (rawCols s) + 3 := by
  rw [rawEmit_eq] at hface
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hface
  rw [rawPadBase_add_three]
  exact Patch.emit_ids s hq

/-- The raw stream has six faces per row, 35 per occurrence, 20 per column and seven for the
pad. -/
theorem rawEmit_length (s : Patch.Sparse) :
    (rawEmit s.r (rawCols s)).length =
      6 * s.r + 35 * Patch.mass s.ports + 20 * s.cols.length + 7 := by
  rw [rawEmit_eq, List.length_map, Patch.emit_length]

/-! ### The rooted, cardinality-bucketed face list -/

/-- The raw patch stream followed by the root singleton `[N]` and the increasing spokes `[i, N]`
for `i < N`, where `N` is the pad base plus three. -/
def rawRootedStream (r : ℕ) (cols : List (List ℕ)) : List (List ℕ) :=
  rawEmit r cols ++ [[rawPadBase r cols + 3]] ++
    (List.range (rawPadBase r cols + 3)).map fun i => [i, rawPadBase r cols + 3]

/-- The faces of one size, in stream order. -/
def rawBucket (faces : List (List ℕ)) (size : ℕ) : List (List ℕ) :=
  faces.filter fun face => decide (face.length = size)

/-- The rooted stream reordered by stable filters for sizes `1`, `2` and `3`. -/
def rawRootedFaces (r : ℕ) (cols : List (List ℕ)) : List (List ℕ) :=
  rawBucket (rawRootedStream r cols) 1 ++ rawBucket (rawRootedStream r cols) 2 ++
    rawBucket (rawRootedStream r cols) 3

/-- The natural row lists of the port data of a graph, column by column. -/
def graphCols (G : Graph) : List (List ℕ) :=
  (List.ofFn (ports G).rows).map fun rows => rows.map Fin.val

private def graphSparse (G : Graph) : Patch.Sparse where
  r := G.n + 2 * G.edges.length
  cols := List.ofFn (ports G).rows

private def graphRooted (G : Graph) : List (Finset ℕ) :=
  let N := Patch.size (ports G)
  (Patch.decoded (graphSparse G) ++ [{N}]) ++ (List.range N).map fun i => ({i, N} : Finset ℕ)

private def graphBucket (faces : List (Finset ℕ)) (card : ℕ) : List (Finset ℕ) :=
  faces.filter fun face => decide (face.card = card)

private def graphOrdered (G : Graph) : List (Finset ℕ) :=
  (graphBucket (graphRooted G) 1 ++ graphBucket (graphRooted G) 2) ++ graphBucket (graphRooted G) 3

private theorem toWire_faces_graphOrdered (G : Graph) (k : ℕ) :
    (toWire G k).1 = (graphOrdered G).map fun face => face.sort := by
  rw [toWire_faces]
  unfold input
  rw [List.map_map]
  rfl

private theorem graphCols_eq (G : Graph) : graphCols G = rawCols (graphSparse G) := rfl

private theorem size_ports_eq (G : Graph) :
    Patch.size (ports G) = rawPadBase (G.n + 2 * G.edges.length) (graphCols G) + 3 := by
  simp only [Patch.size, Patch.mass, rawPadBase, rawColumnWidths, graphCols, List.map_ofFn,
    List.sum_ofFn, Function.comp_def, List.length_map, Finset.sum_add_distrib,
    ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  omega

private theorem sort_record (s : Patch.Sparse) {q : Patch.Record} (hq : q ∈ Patch.emit s) :
    (Patch.vertices q).sort = q.ids := by
  have hsorted : q.ids.SortedLT := (Patch.emit_ids s hq).1.sortedLT
  exact hsorted.sort_toFinset

private theorem sort_spoke {i N : ℕ} (hi : i < N) : ({i, N} : Finset ℕ).sort = [i, N] := by
  have hsorted : ([i, N] : List ℕ).SortedLT := List.Pairwise.sortedLT (by simp [hi])
  simpa using hsorted.sort_toFinset

private theorem graphRooted_sort (G : Graph) :
    (graphRooted G).map (fun face => face.sort) =
      rawRootedStream (G.n + 2 * G.edges.length) (graphCols G) := by
  unfold graphRooted rawRootedStream
  rw [← size_ports_eq, graphCols_eq]
  simp only [List.map_append, List.map_cons, List.map_nil, Finset.sort_singleton, List.map_map]
  congr 1
  · congr 1
    unfold Patch.decoded
    rw [List.map_map]
    change _ = rawEmit (graphSparse G).r (rawCols (graphSparse G))
    rw [rawEmit_eq]
    apply List.map_congr_left
    intro q hq
    exact sort_record (graphSparse G) hq
  · apply List.map_congr_left
    intro i hi
    exact sort_spoke (List.mem_range.mp hi)

private theorem bucket_sort (faces : List (Finset ℕ)) (card : ℕ) :
    (graphBucket faces card).map (fun face => face.sort) =
      rawBucket (faces.map fun face => face.sort) card := by
  unfold graphBucket rawBucket
  rw [List.filter_map]
  congr 1
  apply List.filter_congr
  intro face _
  simp [Finset.length_sort]

/-- The raw rooted bucket stream is literally the face list of `toWire`. -/
theorem toWire_faces_eq_rawRootedFaces (G : Graph) (k : ℕ) :
    (toWire G k).1 = rawRootedFaces (G.n + 2 * G.edges.length) (graphCols G) := by
  rw [toWire_faces_graphOrdered]
  unfold graphOrdered rawRootedFaces
  simp only [List.map_append, bucket_sort, graphRooted_sort]

/-! ### Machine certificates

Every certificate below is compositional: the arguments are computed from an arbitrary encoded
input, IDs and counts in unary (`encUnary`), and face lists under `encList (encList encUnary)`.
The closed forms on `encRawPatch` are `rawEmit_patch_poly` and `rawRootedFaces_patch_poly`. -/

/-- The intermediate encoding of the raw emitter input `(r, cols)`: unary row count, then the
columns as lists of unary row positions. -/
def encRawPatch : ℕ × List (List ℕ) ↪ List Bool :=
  encProd encUnary (encList (encList encUnary))

/-- The intermediate encoding of an emitted face list: a list of unary ID lists. -/
def encRawFaces : List (List ℕ) ↪ List Bool := encList (encList encUnary)

section Certificates

variable {γ : Type} {encIn : γ ↪ List Bool}

private theorem nextThree_poly₁ : ComputableInPolyTime Patch.nextThree encUnary encUnary := by
  polytime [Patch.nextThree]

@[fun_prop] private theorem nextThree_poly {t : γ → ℕ}
    (ht : ComputableInPolyTime t encIn encUnary) :
    ComputableInPolyTime (fun x => Patch.nextThree (t x)) encIn encUnary :=
  (nextThree_poly₁.comp ht :)

private theorem rimNext_poly₂ :
    ComputableInPolyTime (fun p : ℕ × ℕ => Patch.rimNext p.1 p.2)
      (encProd encUnary encUnary) encUnary := by
  polytime [Patch.rimNext]

@[fun_prop] private theorem rimNext_poly {k i : γ → ℕ}
    (hk : ComputableInPolyTime k encIn encUnary) (hi : ComputableInPolyTime i encIn encUnary) :
    ComputableInPolyTime (fun x => Patch.rimNext (k x) (i x)) encIn encUnary :=
  (rimNext_poly₂.comp (hk.prod hi) :)

private theorem gapId_poly₃ :
    ComputableInPolyTime (fun p : ℕ × ℕ × ℕ => Patch.gapId p.1 p.2.1 p.2.2)
      (encProd encUnary (encProd encUnary encUnary)) encUnary := by
  polytime [Patch.gapId]

@[fun_prop] private theorem gapId_poly {base s t : γ → ℕ}
    (hbase : ComputableInPolyTime base encIn encUnary)
    (hs : ComputableInPolyTime s encIn encUnary) (ht : ComputableInPolyTime t encIn encUnary) :
    ComputableInPolyTime (fun x => Patch.gapId (base x) (s x) (t x)) encIn encUnary :=
  (gapId_poly₃.comp (hbase.prod (hs.prod ht)) :)

private theorem rawEdge_poly₂ :
    ComputableInPolyTime (fun p : ℕ × ℕ => rawEdge p.1 p.2)
      (encProd encUnary encUnary) (encList encUnary) := by
  polytime [rawEdge]

/-- `rawEdge` is polynomial time with unary IDs. -/
@[fun_prop] theorem rawEdge_poly {a b : γ → ℕ}
    (ha : ComputableInPolyTime a encIn encUnary) (hb : ComputableInPolyTime b encIn encUnary) :
    ComputableInPolyTime (fun x => rawEdge (a x) (b x)) encIn (encList encUnary) :=
  (rawEdge_poly₂.comp (ha.prod hb) :)

private theorem rawTriangle_poly₃ :
    ComputableInPolyTime (fun p : ℕ × ℕ × ℕ => rawTriangle p.1 p.2.1 p.2.2)
      (encProd encUnary (encProd encUnary encUnary)) (encList encUnary) := by
  polytime [rawTriangle]

/-- `rawTriangle` is polynomial time with unary IDs. -/
@[fun_prop] theorem rawTriangle_poly {a b c : γ → ℕ}
    (ha : ComputableInPolyTime a encIn encUnary) (hb : ComputableInPolyTime b encIn encUnary)
    (hc : ComputableInPolyTime c encIn encUnary) :
    ComputableInPolyTime (fun x => rawTriangle (a x) (b x) (c x)) encIn (encList encUnary) :=
  (rawTriangle_poly₃.comp (ha.prod (hb.prod hc)) :)

private theorem rawRows_poly₁ : ComputableInPolyTime rawRows encUnary encRawFaces := by
  polytime [rawRows, rawRowBlock, encRawFaces]

/-- `rawRows` is polynomial time from a unary row count. -/
@[fun_prop] theorem rawRows_poly {r : γ → ℕ} (hr : ComputableInPolyTime r encIn encUnary) :
    ComputableInPolyTime (fun x => rawRows (r x)) encIn encRawFaces :=
  (rawRows_poly₁.comp hr :)

private theorem rawShellVertices_poly₂ :
    ComputableInPolyTime (fun p : ℕ × ℕ => rawShellVertices p.1 p.2)
      (encProd encUnary encUnary) encRawFaces := by
  polytime [rawShellVertices, encRawFaces]

/-- `rawShellVertices` is polynomial time from a unary base and occurrence count. -/
@[fun_prop] theorem rawShellVertices_poly {base k : γ → ℕ}
    (hbase : ComputableInPolyTime base encIn encUnary)
    (hk : ComputableInPolyTime k encIn encUnary) :
    ComputableInPolyTime (fun x => rawShellVertices (base x) (k x)) encIn encRawFaces :=
  (rawShellVertices_poly₂.comp (hbase.prod hk) :)

private theorem rawShellEdges_poly₂ :
    ComputableInPolyTime (fun p : ℕ × ℕ => rawShellEdges p.1 p.2)
      (encProd encUnary encUnary) encRawFaces := by
  polytime [rawShellEdges, Patch.rimId, encRawFaces]

/-- `rawShellEdges` is polynomial time from a unary base and occurrence count. -/
@[fun_prop] theorem rawShellEdges_poly {base k : γ → ℕ}
    (hbase : ComputableInPolyTime base encIn encUnary)
    (hk : ComputableInPolyTime k encIn encUnary) :
    ComputableInPolyTime (fun x => rawShellEdges (base x) (k x)) encIn encRawFaces :=
  (rawShellEdges_poly₂.comp (hbase.prod hk) :)

private theorem rawShellTriangles_poly₂ :
    ComputableInPolyTime (fun p : ℕ × ℕ => rawShellTriangles p.1 p.2)
      (encProd encUnary encUnary) encRawFaces := by
  polytime [rawShellTriangles, Patch.rimId, encRawFaces]

/-- `rawShellTriangles` is polynomial time from a unary base and occurrence count. -/
@[fun_prop] theorem rawShellTriangles_poly {base k : γ → ℕ}
    (hbase : ComputableInPolyTime base encIn encUnary)
    (hk : ComputableInPolyTime k encIn encUnary) :
    ComputableInPolyTime (fun x => rawShellTriangles (base x) (k x)) encIn encRawFaces :=
  (rawShellTriangles_poly₂.comp (hbase.prod hk) :)

/-- The five unary port parameters `(base, k, s, row, q-or-stage)` as one nested pair. -/
private abbrev encPortArgs : ℕ × ℕ × ℕ × ℕ ↪ List Bool :=
  encProd encUnary (encProd encUnary (encProd encUnary encUnary))

private theorem rawPortEdge_poly₆ :
    ComputableInPolyTime (fun p : (ℕ × ℕ × ℕ × ℕ) × ℕ × ℕ =>
        rawPortEdge p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 p.2.1 p.2.2)
      (encProd encPortArgs (encProd encUnary encUnary)) (encList encUnary) := by
  polytime [rawPortEdge, Patch.collarId, Patch.rowId]

@[fun_prop] private theorem rawPortEdge_poly {base k s row q t : γ → ℕ}
    (hbase : ComputableInPolyTime base encIn encUnary)
    (hk : ComputableInPolyTime k encIn encUnary) (hs : ComputableInPolyTime s encIn encUnary)
    (hrow : ComputableInPolyTime row encIn encUnary) (hq : ComputableInPolyTime q encIn encUnary)
    (ht : ComputableInPolyTime t encIn encUnary) :
    ComputableInPolyTime (fun x => rawPortEdge (base x) (k x) (s x) (row x) (q x) (t x))
      encIn (encList encUnary) :=
  (rawPortEdge_poly₆.comp ((hbase.prod (hk.prod (hs.prod hrow))).prod (hq.prod ht)) :)

private theorem rawStripInner_poly₅ :
    ComputableInPolyTime (fun p : (ℕ × ℕ × ℕ × ℕ) × ℕ =>
        rawStripInner p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 p.2)
      (encProd encPortArgs encUnary) encUnary := by
  polytime [rawStripInner, Patch.collarId]

@[fun_prop] private theorem rawStripInner_poly {base k s stage t : γ → ℕ}
    (hbase : ComputableInPolyTime base encIn encUnary)
    (hk : ComputableInPolyTime k encIn encUnary) (hs : ComputableInPolyTime s encIn encUnary)
    (hstage : ComputableInPolyTime stage encIn encUnary)
    (ht : ComputableInPolyTime t encIn encUnary) :
    ComputableInPolyTime (fun x => rawStripInner (base x) (k x) (s x) (stage x) (t x))
      encIn encUnary :=
  (rawStripInner_poly₅.comp ((hbase.prod (hk.prod (hs.prod hstage))).prod ht) :)

private theorem rawStripOuter_poly₆ :
    ComputableInPolyTime (fun p : (ℕ × ℕ × ℕ × ℕ) × ℕ × ℕ =>
        rawStripOuter p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 p.2.1 p.2.2)
      (encProd encPortArgs (encProd encUnary encUnary)) encUnary := by
  polytime [rawStripOuter, Patch.collarId, Patch.rowId]

@[fun_prop] private theorem rawStripOuter_poly {base k s row stage t : γ → ℕ}
    (hbase : ComputableInPolyTime base encIn encUnary)
    (hk : ComputableInPolyTime k encIn encUnary) (hs : ComputableInPolyTime s encIn encUnary)
    (hrow : ComputableInPolyTime row encIn encUnary)
    (hstage : ComputableInPolyTime stage encIn encUnary)
    (ht : ComputableInPolyTime t encIn encUnary) :
    ComputableInPolyTime (fun x => rawStripOuter (base x) (k x) (s x) (row x) (stage x) (t x))
      encIn encUnary :=
  (rawStripOuter_poly₆.comp ((hbase.prod (hk.prod (hs.prod hrow))).prod (hstage.prod ht)) :)

private theorem rawStripTriangle_poly₇ :
    ComputableInPolyTime (fun p : (ℕ × ℕ × ℕ × ℕ) × ℕ × ℕ × ℕ =>
        rawStripTriangle p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 p.2.1 p.2.2.1 p.2.2.2)
      (encProd encPortArgs (encProd encUnary (encProd encUnary encUnary)))
      (encList encUnary) := by
  polytime [rawStripTriangle]

@[fun_prop] private theorem rawStripTriangle_poly {base k s row stage shape t : γ → ℕ}
    (hbase : ComputableInPolyTime base encIn encUnary)
    (hk : ComputableInPolyTime k encIn encUnary) (hs : ComputableInPolyTime s encIn encUnary)
    (hrow : ComputableInPolyTime row encIn encUnary)
    (hstage : ComputableInPolyTime stage encIn encUnary)
    (hshape : ComputableInPolyTime shape encIn encUnary)
    (ht : ComputableInPolyTime t encIn encUnary) :
    ComputableInPolyTime
      (fun x => rawStripTriangle (base x) (k x) (s x) (row x) (stage x) (shape x) (t x))
      encIn (encList encUnary) :=
  (rawStripTriangle_poly₇.comp
    ((hbase.prod (hk.prod (hs.prod hrow))).prod (hstage.prod (hshape.prod ht))) :)

private theorem rawPort_poly₄ :
    ComputableInPolyTime (fun p : ℕ × ℕ × ℕ × ℕ => rawPort p.1 p.2.1 p.2.2.1 p.2.2.2)
      encPortArgs encRawFaces := by
  polytime [rawPort, Patch.collarId, encRawFaces]

/-- `rawPort` is polynomial time from unary base, occurrence count, position and row. -/
@[fun_prop] theorem rawPort_poly {base k s row : γ → ℕ}
    (hbase : ComputableInPolyTime base encIn encUnary)
    (hk : ComputableInPolyTime k encIn encUnary) (hs : ComputableInPolyTime s encIn encUnary)
    (hrow : ComputableInPolyTime row encIn encUnary) :
    ComputableInPolyTime (fun x => rawPort (base x) (k x) (s x) (row x)) encIn encRawFaces :=
  (rawPort_poly₄.comp (hbase.prod (hk.prod (hs.prod hrow))) :)

private theorem rawPorts_poly₃ :
    ComputableInPolyTime (fun p : ℕ × ℕ × List ℕ => rawPorts p.1 p.2.1 p.2.2)
      (encProd encUnary (encProd encUnary (encList encUnary))) encRawFaces := by
  polytime [rawPorts, encRawFaces]

/-- `rawPorts` is polynomial time from a unary base and count and a list of unary rows. -/
@[fun_prop] theorem rawPorts_poly {base k : γ → ℕ} {rows : γ → List ℕ}
    (hbase : ComputableInPolyTime base encIn encUnary)
    (hk : ComputableInPolyTime k encIn encUnary)
    (hrows : ComputableInPolyTime rows encIn (encList encUnary)) :
    ComputableInPolyTime (fun x => rawPorts (base x) (k x) (rows x)) encIn encRawFaces :=
  (rawPorts_poly₃.comp (hbase.prod (hk.prod hrows)) :)

private theorem rawColumn_poly₂ :
    ComputableInPolyTime (fun p : ℕ × List ℕ => rawColumn p.1 p.2)
      (encProd encUnary (encList encUnary)) encRawFaces := by
  polytime [rawColumn, encRawFaces]

/-- `rawColumn` is polynomial time from a unary base and a list of unary rows. -/
@[fun_prop] theorem rawColumn_poly {base : γ → ℕ} {rows : γ → List ℕ}
    (hbase : ComputableInPolyTime base encIn encUnary)
    (hrows : ComputableInPolyTime rows encIn (encList encUnary)) :
    ComputableInPolyTime (fun x => rawColumn (base x) (rows x)) encIn encRawFaces :=
  (rawColumn_poly₂.comp (hbase.prod hrows) :)

private theorem rawPad_poly₁ : ComputableInPolyTime rawPad encUnary encRawFaces := by
  polytime [rawPad, encRawFaces]

/-- `rawPad` is polynomial time from a unary base. -/
@[fun_prop] theorem rawPad_poly {base : γ → ℕ}
    (hbase : ComputableInPolyTime base encIn encUnary) :
    ComputableInPolyTime (fun x => rawPad (base x)) encIn encRawFaces :=
  (rawPad_poly₁.comp hbase :)

private theorem rawColumnWidths_poly₁ :
    ComputableInPolyTime rawColumnWidths encRawFaces (encList encUnary) := by
  polytime [rawColumnWidths, encRawFaces]

/-- `rawColumnWidths` is polynomial time with unary widths. -/
@[fun_prop] theorem rawColumnWidths_poly {cols : γ → List (List ℕ)}
    (hcols : ComputableInPolyTime cols encIn encRawFaces) :
    ComputableInPolyTime (fun x => rawColumnWidths (cols x)) encIn (encList encUnary) :=
  (rawColumnWidths_poly₁.comp hcols :)

private theorem rawColumnBases_poly₂ :
    ComputableInPolyTime (fun x : ℕ × List (List ℕ) => rawColumnBases x.1 x.2) encRawPatch
      (encList encUnary) := by
  polytime [rawColumnBases, encRawPatch]

/-- The prefix-sum column bases are polynomial time with unary entries. -/
@[fun_prop] theorem rawColumnBases_poly {r : γ → ℕ} {cols : γ → List (List ℕ)}
    (hr : ComputableInPolyTime r encIn encUnary)
    (hcols : ComputableInPolyTime cols encIn encRawFaces) :
    ComputableInPolyTime (fun x => rawColumnBases (r x) (cols x)) encIn (encList encUnary) :=
  (rawColumnBases_poly₂.comp (hr.prod hcols) :)

private theorem rawPadBase_poly₂ :
    ComputableInPolyTime (fun x : ℕ × List (List ℕ) => rawPadBase x.1 x.2) encRawPatch
      encUnary := by
  polytime [rawPadBase, encRawPatch]

/-- The pad base is polynomial time in unary. -/
@[fun_prop] theorem rawPadBase_poly {r : γ → ℕ} {cols : γ → List (List ℕ)}
    (hr : ComputableInPolyTime r encIn encUnary)
    (hcols : ComputableInPolyTime cols encIn encRawFaces) :
    ComputableInPolyTime (fun x => rawPadBase (r x) (cols x)) encIn encUnary :=
  (rawPadBase_poly₂.comp (hr.prod hcols) :)

private theorem rawColumns_poly₂ :
    ComputableInPolyTime (fun x : ℕ × List (List ℕ) => rawColumns x.1 x.2) encRawPatch
      encRawFaces := by
  polytime [rawColumns, encRawPatch, encRawFaces]

/-- `rawColumns` is polynomial time. -/
@[fun_prop] theorem rawColumns_poly {r : γ → ℕ} {cols : γ → List (List ℕ)}
    (hr : ComputableInPolyTime r encIn encUnary)
    (hcols : ComputableInPolyTime cols encIn encRawFaces) :
    ComputableInPolyTime (fun x => rawColumns (r x) (cols x)) encIn encRawFaces :=
  (rawColumns_poly₂.comp (hr.prod hcols) :)

private theorem rawEmit_poly₂ :
    ComputableInPolyTime (fun x : ℕ × List (List ℕ) => rawEmit x.1 x.2) encRawPatch
      encRawFaces := by
  polytime [rawEmit, encRawPatch, encRawFaces]

/-- `rawEmit` is polynomial time. -/
@[fun_prop] theorem rawEmit_poly {r : γ → ℕ} {cols : γ → List (List ℕ)}
    (hr : ComputableInPolyTime r encIn encUnary)
    (hcols : ComputableInPolyTime cols encIn encRawFaces) :
    ComputableInPolyTime (fun x => rawEmit (r x) (cols x)) encIn encRawFaces :=
  (rawEmit_poly₂.comp (hr.prod hcols) :)

private theorem rawRootedStream_poly₂ :
    ComputableInPolyTime (fun x : ℕ × List (List ℕ) => rawRootedStream x.1 x.2) encRawPatch
      encRawFaces := by
  polytime [rawRootedStream, encRawPatch, encRawFaces]

/-- `rawRootedStream` is polynomial time. -/
@[fun_prop] theorem rawRootedStream_poly {r : γ → ℕ} {cols : γ → List (List ℕ)}
    (hr : ComputableInPolyTime r encIn encUnary)
    (hcols : ComputableInPolyTime cols encIn encRawFaces) :
    ComputableInPolyTime (fun x => rawRootedStream (r x) (cols x)) encIn encRawFaces :=
  (rawRootedStream_poly₂.comp (hr.prod hcols) :)

private theorem rawBucket_poly₂ :
    ComputableInPolyTime (fun x : List (List ℕ) × ℕ => rawBucket x.1 x.2)
      (encProd encRawFaces encUnary) encRawFaces := by
  polytime [rawBucket, encRawFaces]

/-- `rawBucket` is polynomial time with a unary size. -/
@[fun_prop] theorem rawBucket_poly {faces : γ → List (List ℕ)} {size : γ → ℕ}
    (hfaces : ComputableInPolyTime faces encIn encRawFaces)
    (hsize : ComputableInPolyTime size encIn encUnary) :
    ComputableInPolyTime (fun x => rawBucket (faces x) (size x)) encIn encRawFaces :=
  (rawBucket_poly₂.comp (hfaces.prod hsize) :)

private theorem rawRootedFaces_poly₂ :
    ComputableInPolyTime (fun x : ℕ × List (List ℕ) => rawRootedFaces x.1 x.2) encRawPatch
      encRawFaces := by
  polytime [rawRootedFaces, encRawPatch, encRawFaces]

/-- `rawRootedFaces` is polynomial time. -/
@[fun_prop] theorem rawRootedFaces_poly {r : γ → ℕ} {cols : γ → List (List ℕ)}
    (hr : ComputableInPolyTime r encIn encUnary)
    (hcols : ComputableInPolyTime cols encIn encRawFaces) :
    ComputableInPolyTime (fun x => rawRootedFaces (r x) (cols x)) encIn encRawFaces :=
  (rawRootedFaces_poly₂.comp (hr.prod hcols) :)

end Certificates

/-- The raw patch stream is polynomial time under `encRawPatch` and `encRawFaces`. -/
theorem rawEmit_patch_poly :
    ComputableInPolyTime (fun x : ℕ × List (List ℕ) => rawEmit x.1 x.2) encRawPatch
      encRawFaces :=
  rawEmit_poly₂

/-- The rooted bucket stream is polynomial time under `encRawPatch` and `encRawFaces`. -/
theorem rawRootedFaces_patch_poly :
    ComputableInPolyTime (fun x : ℕ × List (List ℕ) => rawRootedFaces x.1 x.2) encRawPatch
      encRawFaces :=
  rawRootedFaces_poly₂

end TDA.Persistence.Morse.Optimal
