import TDA.Simplicial.Patch.Emit
import TDA.Simplicial.Patch.Rank
import TDA.Simplicial.Patch.WordCost.Wire

set_option autoImplicit false

namespace TDA.Simplicial.Patch

/-- The declared input size: two headers, one slot per column, and one per row occurrence. -/
def inputWords (s : Sparse) : ℕ := 2 + s.cols.length + mass s.ports

/-- The input size including all declared rows, even those with no occurrences. -/
def scale (s : Sparse) : ℕ := inputWords s + s.r

/-- Result of the counted list emitter, its serialization pass, and envelope construction. -/
structure RunResult where
  /-- The emitted record stream in B7 order. -/
  stream : List Record
  /-- The fixed tag and vertex-word encoding of `stream`. -/
  wire : List ℕ
  /-- The conservative word-operation charge for emission, serialization, envelope and decoding. -/
  work : ℕ
  /-- The column count retained from the outer traversal of `Sparse.cols`. -/
  columnCount : ℕ
  /-- A verified envelope for all input, index, offset, wire-position and counter words. -/
  wordBound : ℕ

private structure ColumnRun where
  /-- Records emitted by the columns in this suffix. -/
  stream : List Record
  /-- Base offset after the columns in this suffix. -/
  nextBase : ℕ
  /-- Number of column cons cells consumed by this run. -/
  columnCount : ℕ
  /-- Charge for header reads, column loops, emission, and local appends. -/
  work : ℕ

/-- Walk the row indices in order, charging a fixed block budget per row. The budget covers
the loop test and advance, nine `rowId` expressions, three edge compare-and-branch steps,
and the six-record block construction. The final stream serialization separately charges its
tag and vertex writes. -/
private def rowRun (indices : List ℕ) : List Record × ℕ :=
  match indices with
  | [] => ([], 1)
  | i :: is =>
      let tail := rowRun is
      (emitRowBlock i ++ tail.1, tail.2 + 128)

private theorem rowRun_tail_work_le (i : ℕ) (indices : List ℕ) :
    (rowRun indices).2 ≤ (rowRun (i :: indices)).2 := by
  simp only [rowRun]
  omega

/-- Process the columns in the same recursion as `emitColumns`, retaining the count and
charging their length traversals, shell and port loops, arithmetic, and appends. The
`2048 + 2048*k` budget for a column of length `k` covers its fixed shell and loop setup, every
one of the 30 records per occurrence, and the column-list traversals and appends. -/
private def columnRun {r : ℕ} (base : ℕ) : List (List (Fin r)) → ColumnRun
  | [] => ⟨[], base, 0, 1⟩
  | rows :: cols =>
      let k := rows.length
      let tail := columnRun (base + 4 * k + 5) cols
      ⟨emitColumn base k rows rfl ++ tail.stream,
        tail.nextBase, tail.columnCount + 1,
        tail.work + 2048 + 2048 * k⟩

private theorem columnRun_tail_work_le {r : ℕ} (base : ℕ) (rows : List (Fin r))
    (cols : List (List (Fin r))) :
    (columnRun (base + 4 * rows.length + 5) cols).work ≤
      (columnRun base (rows :: cols)).work := by
  simp only [columnRun]
  omega

private def columnBases {r : ℕ} (base : ℕ) : List (List (Fin r)) → List ℕ
  | [] => []
  | rows :: cols => base :: columnBases (base + 4 * rows.length + 5) cols

private theorem columnRun_nextBase_formula {r : ℕ} (base : ℕ)
    (cols : List (List (Fin r))) :
    (columnRun base cols).nextBase =
      base + 4 * (cols.map List.length).sum + 5 * cols.length := by
  induction cols generalizing base with
  | nil => rfl
  | cons rows cols ih =>
      simp only [columnRun, List.map_cons, List.sum_cons, List.length_cons]
      rw [ih]
      omega

private theorem columnBases_le_nextBase {r : ℕ} (base : ℕ)
    (cols : List (List (Fin r))) {b : ℕ} (hb : b ∈ columnBases base cols) :
    b ≤ (columnRun base cols).nextBase := by
  induction cols generalizing base with
  | nil => simp [columnBases] at hb
  | cons rows cols ih =>
      simp only [columnBases, List.mem_cons] at hb
      rcases hb with rfl | hb
      · rw [columnRun_nextBase_formula]
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        omega
      · have ht := ih (base + 4 * rows.length + 5) hb
        simpa [columnRun] using ht

private theorem mem_column_length_le_sum {r : ℕ} (cols : List (List (Fin r)))
    {rows : List (Fin r)} (hrows : rows ∈ cols) :
    rows.length ≤ (cols.map List.length).sum := by
  induction cols with
  | nil => simp at hrows
  | cons first cols ih =>
      simp only [List.mem_cons] at hrows
      rcases hrows with rfl | hrows
      · simp
      · have ht := ih hrows
        simp only [List.map_cons, List.sum_cons]
        omega

private theorem run_loop_indices_bounded (s : Sparse) :
    s.r ≤ size s.ports ∧
      s.cols.length ≤ size s.ports ∧
      (∀ rows ∈ s.cols, rows.length + 3 ≤ size s.ports) ∧
      (∀ b ∈ columnBases (3 * s.r) s.cols, b ≤ size s.ports) := by
  have hm : (s.cols.map List.length).sum = mass s.ports := by
    cases s with
    | mk r cols => simp [mass, Sparse.ports]
  have hr : s.r ≤ size s.ports := by simp [size]; omega
  have hc : s.cols.length ≤ size s.ports := by simp [size]; omega
  have hrows : ∀ rows ∈ s.cols, rows.length ≤ mass s.ports := by
    intro rows hrows
    rw [← hm]
    exact mem_column_length_le_sum s.cols hrows
  have hterminal : (columnRun (3 * s.r) s.cols).nextBase + 3 = size s.ports := by
    rw [columnRun_nextBase_formula, hm]
    simp only [size]
  have hbases : ∀ b ∈ columnBases (3 * s.r) s.cols, b ≤ size s.ports := by
    intro b hb
    have hle := columnBases_le_nextBase (3 * s.r) s.cols hb
    omega
  refine ⟨hr, hc, ?_, hbases⟩
  intro rows hrow
  have hlen := hrows rows hrow
  simp only [size]
  omega

private structure SerializationRun where
  wire : List ℕ
  work : ℕ

/-- Serialize one record at a time. Each record step charges its read/branch, one write per
tag or vertex word, and one traversal step per appended output word. -/
private def serializationRun : List Record → SerializationRun
  | [] => ⟨[], 1⟩
  | q :: qs =>
      let tail := serializationRun qs
      let recordWire := encodeRecord q
      ⟨recordWire ++ tail.wire, tail.work + 3 + 2 * recordWire.length⟩

private theorem serializationRun_tail_work_le (record : Record) (records : List Record) :
    (serializationRun records).work ≤ (serializationRun (record :: records)).work := by
  simp only [serializationRun]
  omega

/-- Emit rows, the counted column recursion, the disjoint pad, and the serialized wire. The
row and column charges are conservative operation budgets derived from B7's equations; the
serialization charge is computed from each record's actual encoded length. The final envelope
charge covers one occurrence-mass traversal, one wire-length traversal, and fixed size/max
arithmetic. One operation is reserved for `decodeRank`'s subtraction after the oracle answer
arrives. No reversal is used by this evaluator. -/
def runEval (s : Sparse) : RunResult :=
  let rows := rowRun (List.range s.r)
  let cols := columnRun (3 * s.r) s.cols
  let pad := emitPad cols.nextBase
  let stream := rows.1 ++ cols.stream ++ pad
  let serialized := serializationRun stream
  let occurrences := mass s.ports
  let vertices := 3 * s.r + 4 * occurrences + 5 * s.cols.length + 3
  let envelopeWork := 16 + s.cols.length + occurrences + serialized.wire.length
  let work :=
    1 + rows.2 + cols.work + 128 + 2 * stream.length + serialized.work + envelopeWork + 1
  let bound := max vertices (max serialized.wire.length work)
  ⟨stream, serialized.wire, work, cols.columnCount, bound⟩

/-- The output stream and its charged work total. -/
def run (s : Sparse) : List Record × ℕ :=
  let result := runEval s
  (result.stream, result.work)

/-- Decode one ordinary second Betti number from the retained column count. -/
def decodeRank (c ans : ℕ) : ℕ := c - ans

private theorem rowRun_records (indices : List ℕ) :
    (rowRun indices).1 = indices.flatMap emitRowBlock := by
  induction indices with
  | nil => rfl
  | cons i is ih => simp [rowRun, ih]

private theorem columnRun_records {r : ℕ} (base : ℕ)
    (cols : List (List (Fin r))) :
    (columnRun base cols).stream = (emitColumns base cols).1 ∧
      (columnRun base cols).nextBase = (emitColumns base cols).2 ∧
      (columnRun base cols).columnCount = cols.length := by
  induction cols generalizing base with
  | nil => simp [columnRun, emitColumns]
  | cons rows cols ih =>
      simp only [columnRun, emitColumns, List.length_cons]
      obtain ⟨hstream, hbase, hcount⟩ := ih (base + 4 * rows.length + 5)
      rw [hstream, hbase]
      constructor
      · rfl
      constructor
      · rfl
      · simp [hcount]

private theorem serializationRun_wire (records : List Record) :
    (serializationRun records).wire = serialize records := by
  induction records with
  | nil => rfl
  | cons q qs ih => simp [serializationRun, serialize, ih]

private theorem rowRun_work (indices : List ℕ) :
    (rowRun indices).2 = 1 + 128 * indices.length := by
  induction indices with
  | nil => rfl
  | cons i is ih => simp [rowRun, ih]; omega

private theorem columnRun_work {r : ℕ} (base : ℕ)
    (cols : List (List (Fin r))) :
    (columnRun base cols).work =
      1 + 2048 * cols.length + 2048 * (cols.map List.length).sum := by
  induction cols generalizing base with
  | nil => rfl
  | cons rows cols ih =>
      simp [columnRun, ih, List.map_cons, List.length_cons, List.sum_cons]
      omega

private theorem serializationRun_work (records : List Record) :
    (serializationRun records).work =
      1 + 3 * records.length + 2 * (serializationRun records).wire.length := by
  induction records with
  | nil => rfl
  | cons q qs ih =>
      simp [serializationRun, ih, List.length_append]
      omega

private def recordWireSize : Record → ℕ
  | .v _ => 2
  | .e _ _ => 3
  | .t _ _ _ => 4

@[simp] private theorem recordWireSize_vertex (a : ℕ) :
    recordWireSize (.v a) = 2 := rfl

@[simp] private theorem recordWireSize_edgeRecord (a b : ℕ) :
    recordWireSize (edgeRecord a b) = 3 := by
  by_cases h : a ≤ b <;> simp [edgeRecord, recordWireSize, h]

@[simp] private theorem recordWireSize_triangleRecord (a b c : ℕ) :
    recordWireSize (triangleRecord a b c) = 4 := by
  simp [triangleRecord, recordWireSize]

@[simp] private theorem recordWireSize_portEdgeRecord {r : ℕ} (base k s : ℕ)
    (row : Fin r) (q t : ℕ) :
    recordWireSize (portEdgeRecord base k s row q t) = 3 := by
  unfold portEdgeRecord
  split_ifs <;> simp

@[simp] private theorem recordWireSize_stripTriangleRecord {r : ℕ} (base k s : ℕ)
    (row : Fin r) (stage shape t : ℕ) :
    recordWireSize (stripTriangleRecord base k s row stage shape t) = 4 := by
  unfold stripTriangleRecord
  split_ifs <;> simp

private theorem encodeRecord_length (q : Record) :
    (encodeRecord q).length = recordWireSize q := by
  cases q <;> rfl

private theorem serialize_length (records : List Record) :
    (serialize records).length = (records.map recordWireSize).sum := by
  induction records with
  | nil => rfl
  | cons q qs ih =>
      simp only [serialize, List.length_append, encodeRecord_length, List.map_cons,
        List.sum_cons, ih]

private theorem serialize_append (xs ys : List Record) :
    serialize (xs ++ ys) = serialize xs ++ serialize ys := by
  induction xs with
  | nil => rfl
  | cons q xs ih => simp [serialize, ih, List.append_assoc]

private theorem sum_map_const {α : Type*} (xs : List α) (n : ℕ) :
    (xs.map fun _ => n).sum = xs.length * n := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih, Nat.succ_mul, Nat.add_comm]

private theorem sum_flatMap {α : Type*} (xs : List α) (f : α → List ℕ) :
    (xs.flatMap f).sum = (xs.map fun x => (f x).sum).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [List.flatMap_cons, List.sum_append, ih]

private theorem emitRowBlock_words (i : ℕ) :
    (serialize (emitRowBlock i)).length = 15 := by
  rw [serialize_length]
  simp [emitRowBlock]

private theorem emitColumnShellVertices_words (base k : ℕ) :
    (serialize (emitColumnShellVertices base k)).length = 2 * (k + 5) := by
  rw [serialize_length]
  simp [emitColumnShellVertices, recordWireSize, sum_map_const, List.sum_append,
    Function.comp_def]
  omega

private theorem emitColumnShellEdges_words (base k : ℕ) :
    (serialize (emitColumnShellEdges base k)).length = 9 * (k + 3) := by
  rw [serialize_length]
  simp [emitColumnShellEdges, sum_map_const, Function.comp_def]
  omega

private theorem emitColumnShellTriangles_words (base k : ℕ) :
    (serialize (emitColumnShellTriangles base k)).length = 4 * (k + 6) := by
  rw [serialize_length]
  simp [emitColumnShellTriangles, sum_map_const, Function.comp_def]
  omega

private theorem emitColumnPort_words {r : ℕ} (base k s : ℕ) (row : Fin r) :
    (serialize (emitColumnPort base k s row)).length = 99 := by
  rw [serialize_length]
  simp [emitColumnPort, sum_flatMap, Function.comp_def, List.map_flatMap, List.map_map]

private theorem emitColumnPorts_words {r : ℕ} (base k s : ℕ)
    (rows : List (Fin r)) :
    (serialize (emitColumnPorts base k s rows)).length = 99 * rows.length := by
  induction rows generalizing s with
  | nil => simp [emitColumnPorts, serialize]
  | cons row rows ih =>
      rw [emitColumnPorts_cons, serialize_append, List.length_append]
      rw [emitColumnPort_words, ih]
      simp only [List.length_cons]
      omega

private theorem emitColumn_words {r : ℕ} (base k : ℕ) (rows : List (Fin r))
    (hrows : rows.length = k) :
    (serialize (emitColumn base k rows hrows)).length = 114 * k + 61 := by
  change (serialize (emitColumnShellVertices base k ++ emitColumnShellEdges base k ++
    emitColumnShellTriangles base k ++ emitColumnPorts base k 0 rows)).length = _
  rw [serialize_append, serialize_append, serialize_append, List.length_append,
    List.length_append, List.length_append]
  rw [emitColumnShellVertices_words, emitColumnShellEdges_words,
    emitColumnShellTriangles_words, emitColumnPorts_words]
  rw [hrows]
  omega

private theorem serialize_flatMap {α : Type*} (xs : List α) (f : α → List Record) :
    serialize (xs.flatMap f) = xs.flatMap (fun x => serialize (f x)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [List.flatMap_cons, serialize_append, ih]

private theorem emitRows_words (r : ℕ) : (serialize (emitRows r)).length = 15 * r := by
  rw [emitRows, serialize_flatMap, List.length_flatMap]
  simp [emitRowBlock_words, sum_map_const]
  rw [Nat.mul_comm _ 15]

private theorem emitColumns_words {r : ℕ} (base : ℕ)
    (cols : List (List (Fin r))) :
    (serialize (emitColumns base cols).1).length =
      114 * (cols.map List.length).sum + 61 * cols.length := by
  induction cols generalizing base with
  | nil => rfl
  | cons rows cols ih =>
      change (serialize (emitColumn base rows.length rows rfl ++
        (emitColumns (base + 4 * rows.length + 5) cols).1)).length = _
      rw [serialize_append, List.length_append, emitColumn_words, ih]
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      omega

private theorem emitPad_words (base : ℕ) : (serialize (emitPad base)).length = 19 := by
  rw [serialize_length]
  simp [emitPad]

/-- The counted row recursion emits exactly B7's row prefix. -/
theorem run_fst (s : Sparse) : (run s).1 = emit s := by
  simp only [run, runEval]
  have hrows := rowRun_records (List.range s.r)
  have hcols := columnRun_records (3 * s.r) s.cols
  rw [hrows, hcols.1, hcols.2.1]
  change emitRows s.r ++ (emitColumnRun s).1 ++ emitPad (emitColumnRun s).2 = emit s
  exact (emit_eq s).symm

/-- The column count retained by the evaluator is the length of the input column list. -/
theorem run_columnCount (s : Sparse) :
    (runEval s).columnCount = s.cols.length := by
  exact (columnRun_records (3 * s.r) s.cols).2.2

/-- The serialization pass is a roundtrip for the exact counted stream. -/
theorem run_wire_roundtrip (s : Sparse) :
    parseWire (runEval s).wire = some (run s).1 := by
  change parseWire (serializationRun (runEval s).stream).wire =
    some (runEval s).stream
  rw [serializationRun_wire]
  exact parseWire_serialize (runEval s).stream

private theorem runEval_stream (s : Sparse) : (runEval s).stream = emit s := by
  simpa [run] using run_fst s

private theorem emit_wire_length (s : Sparse) :
    (serialize (emit s)).length =
      15 * s.r + 114 * mass s.ports + 61 * s.cols.length + 19 := by
  rw [emit_eq]
  unfold emitColumnRun
  simp only [serialize_append, List.length_append]
  rw [emitRows_words, emitColumns_words, emitPad_words]
  have hm : (s.cols.map List.length).sum = mass s.ports := by
    cases s with
    | mk r cols => simp [mass, Sparse.ports]
  omega

/-- The emitted stream's serialized length includes every tag and vertex word. -/
theorem run_wire_length (s : Sparse) :
    (runEval s).wire.length =
      15 * s.r + 114 * mass s.ports + 61 * s.cols.length + 19 := by
  have hw : (runEval s).wire = serialize (runEval s).stream :=
    serializationRun_wire _
  rw [hw, runEval_stream]
  exact emit_wire_length s

/-- Exact value of the evaluator's conservative charge for its declared operation model. -/
theorem run_work_exact (s : Sparse) :
    (run s).2 =
    203 * s.r + 2332 * s.cols.length + 2566 * mass s.ports + 241 := by
  have hs := runEval_stream s
  have hl := emit_length s
  have hm : (s.cols.map List.length).sum = mass s.ports := by
    cases s with
    | mk r cols => simp [mass, Sparse.ports]
  change 1 + (rowRun (List.range s.r)).2 +
      (columnRun (3 * s.r) s.cols).work + 128 +
        2 * (runEval s).stream.length +
        (serializationRun (runEval s).stream).work +
        (16 + s.cols.length + mass s.ports + (runEval s).wire.length) + 1 = _
  rw [rowRun_work, columnRun_work, serializationRun_work, serializationRun_wire,
    hs, hl, List.length_range, emit_wire_length, hm, run_wire_length]
  omega

/-- The emission and serialization charge is linear in declared rows, columns and ports. -/
theorem run_work_bound (s : Sparse) :
    (run s).2 + 1 ≤ 4096 * scale s := by
  rw [run_work_exact]
  simp only [scale, inputWords, mass]
  omega

/-- Every represented word is bounded by the same linear input-size envelope. -/
theorem run_word_bound (s : Sparse) :
    (runEval s).wordBound + 1 ≤ 4096 * scale s := by
  have hsize : size s.ports + 1 ≤ 4096 * scale s := by
    simp only [size, scale, inputWords, mass, Sparse.ports]
    omega
  have hwire : (runEval s).wire.length + 1 ≤ 4096 * scale s := by
    rw [run_wire_length]
    simp only [scale, inputWords, mass, Sparse.ports]
    omega
  have hwork := run_work_bound s
  have hmax : max (size s.ports)
      (max (runEval s).wire.length (run s).2) ≤ 4096 * scale s - 1 := by
    apply max_le
    · omega
    · apply max_le
      · omega
      · omega
  change max (size s.ports)
    (max (runEval s).wire.length (run s).2) + 1 ≤ 4096 * scale s
  omega

private theorem run_counter_components_bound (s : Sparse) :
    (rowRun (List.range s.r)).2 ≤ (runEval s).work ∧
      (columnRun (3 * s.r) s.cols).work ≤ (runEval s).work ∧
      (serializationRun (runEval s).stream).work ≤ (runEval s).work := by
  constructor
  · change (rowRun (List.range s.r)).2 ≤
      1 + (rowRun (List.range s.r)).2 + (columnRun (3 * s.r) s.cols).work + 128 +
        2 * (runEval s).stream.length + (serializationRun (runEval s).stream).work +
        (16 + s.cols.length + mass s.ports + (runEval s).wire.length) + 1
    omega
  constructor
  · change (columnRun (3 * s.r) s.cols).work ≤
      1 + (rowRun (List.range s.r)).2 + (columnRun (3 * s.r) s.cols).work + 128 +
        2 * (runEval s).stream.length + (serializationRun (runEval s).stream).work +
        (16 + s.cols.length + mass s.ports + (runEval s).wire.length) + 1
    omega
  · change (serializationRun (runEval s).stream).work ≤
      1 + (rowRun (List.range s.r)).2 + (columnRun (3 * s.r) s.cols).work + 128 +
        2 * (runEval s).stream.length + (serializationRun (runEval s).stream).work +
        (16 + s.cols.length + mass s.ports + (runEval s).wire.length) + 1
    omega

/-- Row and column loop indices, shell/occurrence indices, running column bases and each
recursive counter total fit inside `wordBound`. Recursive counter prefixes are bounded by
their totals because each recursion only adds nonnegative charges. -/
private theorem run_word_intermediates_bound (s : Sparse) :
    s.r ≤ (runEval s).wordBound ∧
      s.cols.length ≤ (runEval s).wordBound ∧
      (∀ rows ∈ s.cols, rows.length + 3 ≤ (runEval s).wordBound) ∧
      (∀ b ∈ columnBases (3 * s.r) s.cols, b ≤ (runEval s).wordBound) ∧
      (rowRun (List.range s.r)).2 ≤ (runEval s).wordBound ∧
      (columnRun (3 * s.r) s.cols).work ≤ (runEval s).wordBound ∧
      (serializationRun (runEval s).stream).work ≤ (runEval s).wordBound := by
  obtain ⟨hr, hc, hocc, hbases⟩ := run_loop_indices_bounded s
  obtain ⟨hrow, hcol, hserialization⟩ := run_counter_components_bound s
  have hsize : size s.ports ≤ (runEval s).wordBound := by
    change size s.ports ≤ max (size s.ports)
      (max (runEval s).wire.length (run s).2)
    exact le_max_left _ _
  have hwork : (runEval s).work ≤ (runEval s).wordBound := by
    change (run s).2 ≤ max (size s.ports)
      (max (runEval s).wire.length (run s).2)
    exact (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨hr.trans hsize, hc.trans hsize, ?_, ?_, hrow.trans hwork,
    hcol.trans hwork, hserialization.trans hwork⟩
  · intro rows hrows
    exact (hocc rows hrows).trans hsize
  · intro b hb
    exact (hbases b hb).trans hsize

/-- A uniform linear constant follows from the explicit evaluator bound. -/
theorem linear_work : ∃ C : ℕ, ∀ s : Sparse, (run s).2 + 1 ≤ C * scale s := by
  exact ⟨4096, fun s => run_work_bound s⟩

/-- One ordinary F₂ second Betti answer decodes the rank from the retained column count. -/
theorem oracle_decode (s : Sparse) (ans : ℕ) (h : ans = beta2 s.ports) :
    decodeRank (runEval s).columnCount ans = (mat s.ports).rank := by
  rw [run_columnCount, h]
  exact recover_rank s.ports

end TDA.Simplicial.Patch
