import TDA.Simplicial.Patch.Emit
import TDA.Simplicial.Patch.Rank
import TDA.Simplicial.Patch.WordCost.Wire

set_option autoImplicit false

namespace TDA.Simplicial.Patch

/-!
Source-equation word-operation charges:

| Source step | Units |
| --- | ---: |
| Read a list cell or record field | 1 |
| Choose a constructor or conditional branch | 1 |
| Compare or perform arithmetic, including successor | 1 |
| Add the two `Counted.work` totals in a bind | 1 |
| Construct/write one list cell in a cons or append step | 1 |

Aggregate row, column, serialization and envelope charges are conservative budgets under this
table. Proof-only helper evaluations and the β₂ oracle's computation are outside the evaluator.
-/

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
  /-- A verified input-derived envelope for all input, index, offset, wire-position and counters. -/
  wordBound : ℕ

private structure ColumnRun where
  /-- Records emitted by the columns in this suffix. -/
  stream : List Record
  /-- Base offset after the columns in this suffix. -/
  nextBase : ℕ
  /-- Number of column cons cells consumed by this run. -/
  columnCount : ℕ
  /-- Number of row occurrences counted while reading the columns. -/
  occurrenceCount : ℕ
  /-- Source-equation charge accumulated by the counted column binds. -/
  work : ℕ

private structure Counted (α : Type) where
  /-- The emitted value. -/
  value : α
  /-- Source-equation operation charge accumulated by counted binds. -/
  work : ℕ

private def Counted.pure {α : Type} (value : α) : Counted α := ⟨value, 0⟩

private def Counted.bind {α β : Type} (run : Counted α)
    (next : α → Counted β) : Counted β :=
  let tail := next run.value
  ⟨tail.value, run.work + tail.work⟩

private def Counted.charge (work : ℕ) : Counted Unit := ⟨(), work⟩

/-- Walk the row indices in order. The empty case charges its constructor branch and bind
addition. The fixed 128-unit block per row reserves
32 for range/flatMap/row-loop reads, branches and index updates; 36 for the nine `rowId`
multiply/add pairs and three edge compare/branch normalizations; and 60 for six record
constructions, list-cell writes, the two counted-bind work additions, and the six-cell append
into the suffix. The separate
serialization pass charges its tag and vertex writes. -/
private def rowRun (indices : List ℕ) : List Record × ℕ :=
  match indices with
  | [] =>
      let counted := (Counted.charge 2).bind fun _ => Counted.pure []
      (counted.value, counted.work)
  | i :: is =>
      let tail := rowRun is
      let accumulated : Counted (List Record) := ⟨tail.1, tail.2⟩
      let counted := accumulated.bind fun records =>
        (Counted.charge 128).bind fun _ =>
          Counted.pure (emitRowBlock i ++ records)
      (counted.value, counted.work)

private theorem rowRun_tail_work_le (i : ℕ) (indices : List ℕ) :
    (rowRun indices).2 ≤ (rowRun (i :: indices)).2 := by
  simp only [rowRun, Counted.bind, Counted.charge, Counted.pure]
  omega

/-- Process the columns in the same recursion as `emitColumns`, retaining both counts while
charging their length traversals, shell and port loops, arithmetic, and appends. The empty
case charges its constructor branch and bind addition. For length
`k`, 2048 units cover the column/header setup, the fixed cap loop, recursion and branch work.
They also cover retained-count updates and the two counted-bind work additions. The
2048-per-occurrence portion covers one `rows.length` pass, the five `k+3` shell range/map
families, the `emitColumnPorts` recursion and append, and each occurrence's nested port loops:
3 private vertices, 5×3 port edges, and 2×2×3 strip triangles (41 loop-body visits, 30 port
records). It also covers the five shell records contributed by each rim position, their
`rowId`/`rimId`/`collarId`/`gapId` arithmetic, edge comparisons and triangle compare-swaps.
It includes occurrence-count accumulation and charges local appends by the left-list lengths
they traverse. -/
private def columnRun {r : ℕ} (base : ℕ) : List (List (Fin r)) → ColumnRun
  | [] =>
      let counted : Counted ColumnRun := (Counted.charge 2).bind fun _ =>
        Counted.pure (⟨[], base, 0, 0, 0⟩ : ColumnRun)
      { counted.value with work := counted.work }
  | rows :: cols =>
      let k := rows.length
      let tail := columnRun (base + 4 * k + 5) cols
      let accumulated : Counted ColumnRun := ⟨tail, tail.work⟩
      let counted : Counted ColumnRun := accumulated.bind fun tailRun =>
        (Counted.charge (2048 + 2048 * k)).bind fun _ =>
          Counted.pure (⟨emitColumn base k rows rfl ++ tailRun.stream,
            tailRun.nextBase, tailRun.columnCount + 1,
            tailRun.occurrenceCount + k, 0⟩ : ColumnRun)
      { counted.value with work := counted.work }

private theorem columnRun_tail_work_le {r : ℕ} (base : ℕ) (rows : List (Fin r))
    (cols : List (List (Fin r))) :
    (columnRun (base + 4 * rows.length + 5) cols).work ≤
      (columnRun base (rows :: cols)).work := by
  simp only [columnRun, Counted.bind, Counted.charge, Counted.pure]
  omega

private def columnBases {r : ℕ} (base : ℕ) : List (List (Fin r)) → List ℕ
  | [] => []
  | rows :: cols => base :: columnBases (base + 4 * rows.length + 5) cols

private def columnSpans {r : ℕ} (base : ℕ) :
    List (List (Fin r)) → List (ℕ × ℕ)
  | [] => []
  | rows :: cols => (base, rows.length) ::
      columnSpans (base + 4 * rows.length + 5) cols

private theorem columnRun_nextBase_formula {r : ℕ} (base : ℕ)
    (cols : List (List (Fin r))) :
    (columnRun base cols).nextBase =
      base + 4 * (cols.map List.length).sum + 5 * cols.length := by
  induction cols generalizing base with
  | nil => rfl
  | cons rows cols ih =>
      simp only [columnRun, Counted.bind, Counted.charge, Counted.pure,
        List.map_cons, List.sum_cons, List.length_cons]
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
        simpa [columnRun, Counted.bind, Counted.charge, Counted.pure] using ht

private theorem columnSpan_end_le_nextBase {r : ℕ} (base : ℕ)
    (cols : List (List (Fin r))) {b k : ℕ}
    (h : (b, k) ∈ columnSpans base cols) :
    b + 4 * k + 5 ≤ (columnRun base cols).nextBase := by
  induction cols generalizing base with
  | nil => simp [columnSpans] at h
  | cons rows cols ih =>
      simp only [columnSpans, List.mem_cons] at h
      rcases h with hhead | htail
      · have hp := Prod.mk.inj hhead
        rcases hp with ⟨rfl, rfl⟩
        rw [columnRun_nextBase_formula]
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        omega
      · have ht := ih (base + 4 * rows.length + 5) htail
        simpa [columnRun, Counted.bind, Counted.charge, Counted.pure] using ht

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

private theorem columnRun_terminal_size (s : Sparse) :
    (columnRun (3 * s.r) s.cols).nextBase + 3 = size s.ports := by
  have hm : (s.cols.map List.length).sum = mass s.ports := by
    cases s with
    | mk r cols => simp [mass, Sparse.ports]
  rw [columnRun_nextBase_formula, hm]
  simp only [size]

private theorem row_helper_words_bound (s : Sparse) {i t : ℕ}
    (hi : i < s.r) (ht : t < 3) :
    3 * i ≤ size s.ports ∧ rowId i t ≤ size s.ports := by
  simp only [rowId, size]
  constructor <;> omega

private theorem column_helper_words_bound (s : Sparse) {base k : ℕ}
    (hspan : (base, k) ∈ columnSpans (3 * s.r) s.cols) :
    base + 4 * k + 5 ≤ size s.ports ∧
      base ≤ size s.ports ∧
      k + 3 ≤ size s.ports ∧
      base + 1 ≤ size s.ports ∧
      base + 2 ≤ size s.ports ∧
      4 * k + 5 ≤ size s.ports ∧
      (∀ i, i < k + 3 → rimId base i ≤ size s.ports ∧
        rimNext k i ≤ size s.ports) ∧
      (∀ j, j < k → ∀ t, t < 3 →
        3 * j ≤ size s.ports ∧
          base + k + 5 + 3 * j ≤ size s.ports ∧
          base + 2 + j ≤ size s.ports ∧
          base + 3 + j ≤ size s.ports ∧
          collarId base k j t ≤ size s.ports ∧ gapId base j t ≤ size s.ports) := by
  have hend := columnSpan_end_le_nextBase (3 * s.r) s.cols hspan
  have hendSize : base + 4 * k + 5 ≤ size s.ports := by
    calc
      base + 4 * k + 5 ≤ (columnRun (3 * s.r) s.cols).nextBase := hend
      _ ≤ (columnRun (3 * s.r) s.cols).nextBase + 3 := by omega
      _ = size s.ports := columnRun_terminal_size s
  refine ⟨hendSize, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro i hi
    constructor
    · simp only [rimId]
      omega
    · unfold rimNext
      split_ifs <;> omega
  · intro j hj t ht
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · omega
    · omega
    · omega
    · omega
    · simp only [collarId]
      omega
    · simp only [gapId]
      split_ifs <;> omega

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
  have hterminal := columnRun_terminal_size s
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

/-- Serialize one record at a time. The fixed eight units cover its input case/read, the two
charge-expression arithmetic operations, both counted-bind work additions, and the terminal
branches of the encoded-word length and append traversals. For encoded length `w`, the `9*w`
charge covers temporary encoding cell writes, each length-pass read/branch/successor, each
append branch/read/output-cell step, and two units of reserve per word for local position and
copy work. The empty case charges its constructor branch and bind addition. -/
private def serializationRun : List Record → SerializationRun
  | [] =>
      let counted : Counted (List ℕ) :=
        (Counted.charge 2).bind fun _ => Counted.pure []
      ⟨counted.value, counted.work⟩
  | q :: qs =>
      let tail := serializationRun qs
      let recordWire := encodeRecord q
      let accumulated : Counted (List ℕ) := ⟨tail.wire, tail.work⟩
      let counted : Counted (List ℕ) := accumulated.bind fun wire =>
        (Counted.charge (8 + 9 * recordWire.length)).bind fun _ =>
          Counted.pure (recordWire ++ wire)
      ⟨counted.value, counted.work⟩

private theorem serializationRun_tail_work_le (record : Record) (records : List Record) :
    (serializationRun records).work ≤ (serializationRun (record :: records)).work := by
  simp only [serializationRun, Counted.bind, Counted.charge, Counted.pure]
  omega

/-- Emit rows, the counted column recursion, the disjoint pad, and the serialized wire. The
source-equation tally counts B7's range/map/flatMap loops and append traversals; these equations
use no explicit reversal. Per record, serialization charges its temporary encoding, the length
pass including its branch and successor, and append branches, reads and output writes. The `9*R`
stream charge covers both top-level appends (at most `6*R` for branch/read/cell-write steps) and
the separate `stream.length` pass (`3*R` for read/branch/successor). The `3*W` envelope charge
covers the `wire.length` pass. Its fixed 32 units include the terminal branches of both top-level
appends and length passes, plus envelope field reads and arithmetic forming the bound and
combined work total. The leading fixed unit charges the terminal branch of `List.range s.r`; the
trailing fixed unit charges the one subtraction in `decodeRank` after the oracle answer arrives.
The separate fixed 128 charge covers the seven
records in `emitPad` and their bounded identifier arithmetic. Compiler substitutions and
processor instructions are outside this source-equation model. -/
def runEval (s : Sparse) : RunResult :=
  let rows := rowRun (List.range s.r)
  let cols := columnRun (3 * s.r) s.cols
  let pad := emitPad cols.nextBase
  let stream := rows.1 ++ cols.stream ++ pad
  let serialized := serializationRun stream
  let occurrences := cols.occurrenceCount
  let envelopeWork := 32 + cols.columnCount + occurrences + 3 * serialized.wire.length
  let work :=
    1 + rows.2 + cols.work + 128 + 9 * stream.length + serialized.work + envelopeWork + 1
  let bound := 4096 * (1 + s.r + cols.columnCount + occurrences) + 4095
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
  | cons i is ih =>
      simp [rowRun, Counted.bind, Counted.charge, Counted.pure, ih]

private theorem columnRun_records {r : ℕ} (base : ℕ)
    (cols : List (List (Fin r))) :
    (columnRun base cols).stream = (emitColumns base cols).1 ∧
      (columnRun base cols).nextBase = (emitColumns base cols).2 ∧
      (columnRun base cols).columnCount = cols.length ∧
      (columnRun base cols).occurrenceCount = (cols.map List.length).sum := by
  induction cols generalizing base with
  | nil => simp [columnRun, Counted.bind, Counted.charge, Counted.pure, emitColumns]
  | cons rows cols ih =>
      simp only [columnRun, Counted.bind, Counted.charge, Counted.pure,
        emitColumns, List.length_cons]
      obtain ⟨hstream, hbase, hcount, hocc⟩ := ih (base + 4 * rows.length + 5)
      rw [hstream, hbase]
      constructor
      · rfl
      constructor
      · rfl
      constructor
      · simp [hcount]
      · simp [hocc, Nat.add_comm]

private theorem columnRun_occurrenceCount {r : ℕ} (base : ℕ)
    (cols : List (List (Fin r))) :
    (columnRun base cols).occurrenceCount = (cols.map List.length).sum :=
  (columnRun_records base cols).2.2.2

private theorem serializationRun_wire (records : List Record) :
    (serializationRun records).wire = serialize records := by
  induction records with
  | nil => rfl
  | cons q qs ih =>
      simp [serializationRun, Counted.bind, Counted.charge, Counted.pure, serialize, ih]

private theorem rowRun_work (indices : List ℕ) :
    (rowRun indices).2 = 2 + 128 * indices.length := by
  induction indices with
  | nil => rfl
  | cons i is ih =>
      simp [rowRun, Counted.bind, Counted.charge, Counted.pure, ih]
      omega

private theorem columnRun_work {r : ℕ} (base : ℕ)
    (cols : List (List (Fin r))) :
    (columnRun base cols).work =
      2 + 2048 * cols.length + 2048 * (cols.map List.length).sum := by
  induction cols generalizing base with
  | nil => simp [columnRun, Counted.bind, Counted.charge, Counted.pure]
  | cons rows cols ih =>
      simp [columnRun, Counted.bind, Counted.charge, Counted.pure, ih,
        List.map_cons, List.length_cons, List.sum_cons]
      omega

private theorem serializationRun_work (records : List Record) :
    (serializationRun records).work =
      2 + 8 * records.length + 9 * (serializationRun records).wire.length := by
  induction records with
  | nil => rfl
  | cons q qs ih =>
      simp [serializationRun, Counted.bind, Counted.charge, Counted.pure,
        ih, List.length_append]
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
  exact (columnRun_records (3 * s.r) s.cols).2.2.1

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
    410 * s.r + 3121 * s.cols.length + 4012 * mass s.ports + 515 := by
  have hs := runEval_stream s
  have hl := emit_length s
  have hm : (s.cols.map List.length).sum = mass s.ports := by
    cases s with
    | mk r cols => simp [mass, Sparse.ports]
  have hcount : (columnRun (3 * s.r) s.cols).columnCount = s.cols.length :=
    (columnRun_records (3 * s.r) s.cols).2.2.1
  have hocc : (columnRun (3 * s.r) s.cols).occurrenceCount = mass s.ports := by
    rw [columnRun_occurrenceCount, hm]
  change 1 + (rowRun (List.range s.r)).2 +
      (columnRun (3 * s.r) s.cols).work + 128 +
        9 * (runEval s).stream.length +
        (serializationRun (runEval s).stream).work +
        (32 + (columnRun (3 * s.r) s.cols).columnCount +
          (columnRun (3 * s.r) s.cols).occurrenceCount +
          3 * (runEval s).wire.length) + 1 = _
  rw [rowRun_work, columnRun_work, serializationRun_work, hs, hl,
    List.length_range, hcount, hocc, run_wire_length, serializationRun_wire,
    emit_wire_length]
  omega

private theorem runEval_wordBound_eq (s : Sparse) :
    (runEval s).wordBound + 1 = 4096 * scale s := by
  change (4096 * (1 + s.r + (columnRun (3 * s.r) s.cols).columnCount +
      (columnRun (3 * s.r) s.cols).occurrenceCount) + 4095) + 1 = _
  rw [show (columnRun (3 * s.r) s.cols).columnCount = s.cols.length from
    (columnRun_records (3 * s.r) s.cols).2.2.1]
  have hm : (s.cols.map List.length).sum = mass s.ports := by
    cases s with
    | mk r cols => simp [mass, Sparse.ports]
  rw [columnRun_occurrenceCount, hm]
  simp [scale, inputWords]
  omega

/-- The emission and serialization charge is linear in declared rows, columns and ports. -/
theorem run_work_bound (s : Sparse) :
    (run s).2 + 1 ≤ 4096 * scale s := by
  rw [run_work_exact]
  simp only [scale, inputWords, mass]
  omega

/-- The input-derived envelope is bounded by the declared linear input size. -/
theorem run_word_bound (s : Sparse) :
    (runEval s).wordBound + 1 ≤ 4096 * scale s := by
  rw [runEval_wordBound_eq]

private theorem run_counter_components_bound (s : Sparse) :
    (rowRun (List.range s.r)).2 ≤ (runEval s).work ∧
      (columnRun (3 * s.r) s.cols).work ≤ (runEval s).work ∧
      (serializationRun (runEval s).stream).work ≤ (runEval s).work := by
  constructor
  · change (rowRun (List.range s.r)).2 ≤
      1 + (rowRun (List.range s.r)).2 + (columnRun (3 * s.r) s.cols).work + 128 +
        9 * (runEval s).stream.length + (serializationRun (runEval s).stream).work +
        (32 + (columnRun (3 * s.r) s.cols).columnCount +
          (columnRun (3 * s.r) s.cols).occurrenceCount + 3 * (runEval s).wire.length) + 1
    omega
  constructor
  · change (columnRun (3 * s.r) s.cols).work ≤
      1 + (rowRun (List.range s.r)).2 + (columnRun (3 * s.r) s.cols).work + 128 +
        9 * (runEval s).stream.length + (serializationRun (runEval s).stream).work +
        (32 + (columnRun (3 * s.r) s.cols).columnCount +
          (columnRun (3 * s.r) s.cols).occurrenceCount + 3 * (runEval s).wire.length) + 1
    omega
  · change (serializationRun (runEval s).stream).work ≤
      1 + (rowRun (List.range s.r)).2 + (columnRun (3 * s.r) s.cols).work + 128 +
        9 * (runEval s).stream.length + (serializationRun (runEval s).stream).work +
        (32 + (columnRun (3 * s.r) s.cols).columnCount +
          (columnRun (3 * s.r) s.cols).occurrenceCount + 3 * (runEval s).wire.length) + 1
    omega

/-- Row and column loop indices, shell/occurrence indices, running column bases and each
recursive counter total fit inside `wordBound`. Recursive counter prefixes are bounded by
their totals because each recursion only adds nonnegative charges. -/
private theorem run_word_intermediates_bound (s : Sparse) :
    s.r ≤ (runEval s).wordBound ∧
      s.cols.length ≤ (runEval s).wordBound ∧
      mass s.ports ≤ (runEval s).wordBound ∧
      (columnRun (3 * s.r) s.cols).occurrenceCount ≤ (runEval s).wordBound ∧
      (∀ rows ∈ s.cols, rows.length + 3 ≤ (runEval s).wordBound) ∧
      (∀ b ∈ columnBases (3 * s.r) s.cols, b ≤ (runEval s).wordBound) ∧
      (rowRun (List.range s.r)).2 ≤ (runEval s).wordBound ∧
      (columnRun (3 * s.r) s.cols).work ≤ (runEval s).wordBound ∧
      (serializationRun (runEval s).stream).work ≤ (runEval s).wordBound ∧
      (runEval s).wire.length ≤ (runEval s).wordBound ∧
      (runEval s).stream.length ≤ (runEval s).wordBound ∧
      (columnRun (3 * s.r) s.cols).nextBase ≤ (runEval s).wordBound ∧
      (∀ q ∈ (runEval s).stream, ∀ i ∈ q.ids,
        i ≤ (runEval s).wordBound) ∧
      (∀ i, i < s.r → ∀ t, t < 3 →
        3 * i ≤ (runEval s).wordBound ∧ rowId i t ≤ (runEval s).wordBound) ∧
      (∀ t, t < 3 → nextThree t ≤ (runEval s).wordBound) ∧
      (∀ base k, (base, k) ∈ columnSpans (3 * s.r) s.cols →
        base + 4 * k + 5 ≤ (runEval s).wordBound ∧
          base + 1 ≤ (runEval s).wordBound ∧
          base + 2 ≤ (runEval s).wordBound ∧
          4 * k + 5 ≤ (runEval s).wordBound ∧
          (∀ i, i < k + 3 → rimId base i ≤ (runEval s).wordBound ∧
            rimNext k i ≤ (runEval s).wordBound) ∧
          (∀ j, j < k → ∀ t, t < 3 →
            3 * j ≤ (runEval s).wordBound ∧
            base + k + 5 + 3 * j ≤ (runEval s).wordBound ∧
            base + 2 + j ≤ (runEval s).wordBound ∧
            base + 3 + j ≤ (runEval s).wordBound ∧
            collarId base k j t ≤ (runEval s).wordBound ∧
            gapId base j t ≤ (runEval s).wordBound)) ∧
      (1 + s.r + (columnRun (3 * s.r) s.cols).columnCount +
        (columnRun (3 * s.r) s.cols).occurrenceCount ≤ (runEval s).wordBound) ∧
      (4096 * (1 + s.r + (columnRun (3 * s.r) s.cols).columnCount +
        (columnRun (3 * s.r) s.cols).occurrenceCount) ≤ (runEval s).wordBound) ∧
      (4095 ≤ (runEval s).wordBound) := by
  obtain ⟨hr, hc, hocc, hbases⟩ := run_loop_indices_bounded s
  obtain ⟨hrow, hcol, hserialization⟩ := run_counter_components_bound s
  have hsize : size s.ports ≤ (runEval s).wordBound := by
    have hbound := runEval_wordBound_eq s
    have hsize' : size s.ports + 1 ≤ 4096 * scale s := by
      simp only [size, scale, inputWords, mass, Sparse.ports]
      omega
    omega
  have hwork : (runEval s).work ≤ (runEval s).wordBound := by
    have hbound := runEval_wordBound_eq s
    have hwork' : (runEval s).work + 1 ≤ 4096 * scale s := by
      simpa [run] using run_work_bound s
    omega
  have hwire : (runEval s).wire.length ≤ (runEval s).wordBound := by
    have hbound := runEval_wordBound_eq s
    have hwire' : (runEval s).wire.length + 1 ≤ 4096 * scale s := by
      rw [run_wire_length]
      simp only [scale, inputWords, mass, Sparse.ports]
      omega
    omega
  have hstream : (runEval s).stream.length ≤ (runEval s).wordBound := by
    have hstreamWork : (runEval s).stream.length ≤ (runEval s).work := by
      change (runEval s).stream.length ≤
        1 + (rowRun (List.range s.r)).2 + (columnRun (3 * s.r) s.cols).work + 128 +
          9 * (runEval s).stream.length +
          (serializationRun (runEval s).stream).work +
          (32 + (columnRun (3 * s.r) s.cols).columnCount +
            (columnRun (3 * s.r) s.cols).occurrenceCount +
            3 * (runEval s).wire.length) + 1
      omega
    exact hstreamWork.trans hwork
  have hnext : (columnRun (3 * s.r) s.cols).nextBase ≤ (runEval s).wordBound := by
    have hterminal := columnRun_terminal_size s
    omega
  have hmass : mass s.ports ≤ (runEval s).wordBound := by
    have hbound := runEval_wordBound_eq s
    simp only [size] at hsize
    omega
  have hocccount : (columnRun (3 * s.r) s.cols).occurrenceCount ≤
      (runEval s).wordBound := by
    rw [columnRun_occurrenceCount]
    have hm : (s.cols.map List.length).sum = mass s.ports := by
      cases s with
      | mk r cols => simp [mass, Sparse.ports]
    rw [hm]
    have hbound := runEval_wordBound_eq s
    simp only [size] at hsize
    omega
  have hrecordIds : ∀ q ∈ (runEval s).stream, ∀ i ∈ q.ids,
      i ≤ (runEval s).wordBound := by
    intro q hq i hi
    have hqEmit : q ∈ emit s := by
      rw [← runEval_stream]
      exact hq
    exact (Nat.le_of_lt ((emit_ids s hqEmit).2 i hi)).trans hsize
  refine ⟨hr.trans hsize, hc.trans hsize, hmass, hocccount, ?_, ?_,
    hrow.trans hwork, hcol.trans hwork, hserialization.trans hwork,
    hwire, hstream, hnext, hrecordIds, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro rows hrows
    exact (hocc rows hrows).trans hsize
  · intro b hb
    exact (hbases b hb).trans hsize
  · intro i hi t ht
    exact ⟨(row_helper_words_bound s hi ht).1.trans hsize,
      (row_helper_words_bound s hi ht).2.trans hsize⟩
  · intro t ht
    have hnextThree : nextThree t ≤ 3 := by
      unfold nextThree
      split_ifs <;> omega
    have hthree : 3 ≤ (runEval s).wordBound := by
      simp only [size] at hsize
      omega
    exact hnextThree.trans hthree
  · intro base k hspan
    obtain ⟨hend, _, _, hbase1, hbase2, hfourk, hrim, hcollar⟩ :=
      column_helper_words_bound s hspan
    refine ⟨hend.trans hsize, ?_, ?_, hfourk.trans hsize, ?_, ?_⟩
    · exact hbase1.trans hsize
    · exact hbase2.trans hsize
    · intro i hi
      exact ⟨(hrim i hi).1.trans hsize, (hrim i hi).2.trans hsize⟩
    · intro j hj t ht
      obtain ⟨h3j, hbaseJ, hgapLeft, hgapRight, hcollarBound, hgapBound⟩ :=
        hcollar j hj t ht
      exact ⟨h3j.trans hsize, hbaseJ.trans hsize, hgapLeft.trans hsize,
        hgapRight.trans hsize, hcollarBound.trans hsize, hgapBound.trans hsize⟩
  · change 1 + s.r + (columnRun (3 * s.r) s.cols).columnCount +
      (columnRun (3 * s.r) s.cols).occurrenceCount ≤
        4096 * (1 + s.r + (columnRun (3 * s.r) s.cols).columnCount +
          (columnRun (3 * s.r) s.cols).occurrenceCount) + 4095
    omega
  · change 4096 * (1 + s.r + (columnRun (3 * s.r) s.cols).columnCount +
      (columnRun (3 * s.r) s.cols).occurrenceCount) ≤
        4096 * (1 + s.r + (columnRun (3 * s.r) s.cols).columnCount +
          (columnRun (3 * s.r) s.cols).occurrenceCount) + 4095
    omega
  · change 4095 ≤ 4096 * (1 + s.r + (columnRun (3 * s.r) s.cols).columnCount +
      (columnRun (3 * s.r) s.cols).occurrenceCount) + 4095
    omega

/-- A uniform linear constant follows from the explicit evaluator bound. -/
theorem linear_work : ∃ C : ℕ, ∀ s : Sparse, (run s).2 + 1 ≤ C * scale s := by
  exact ⟨4096, fun s => run_work_bound s⟩

/-- One ordinary F₂ second Betti answer decodes the rank from the retained column count. -/
theorem oracle_decode (s : Sparse) (ans : ℕ) (h : ans = beta2 s.ports) :
    decodeRank (runEval s).columnCount ans = (mat s.ports).rank := by
  rw [run_columnCount, h]
  exact recover_rank s.ports

end TDA.Simplicial.Patch
