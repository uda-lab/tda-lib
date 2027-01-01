import TDA.Simplicial.Patch.Index

set_option autoImplicit false

namespace TDA.Simplicial.Patch

/-- Sparse row occurrences, stored as one list for each column. -/
structure Sparse where
  r : ℕ
  cols : List (List (Fin r))

/-- The port data `Ports` represented by a sparse input. -/
def Sparse.ports (s : Sparse) : Ports s.r s.cols.length := ⟨s.cols.get⟩

/-- One vertex, edge, or triangle record in the explicit simplex stream. -/
inductive Record where
  | v (a : ℕ)
  | e (a b : ℕ)
  | t (a b c : ℕ)
  deriving DecidableEq, Repr

/-- The vertex IDs carried by a record, in its wire order. -/
def Record.ids : Record → List ℕ
  | .v a => [a]
  | .e a b => [a, b]
  | .t a b c => [a, b, c]

/-- The finite simplex represented by a record. -/
def vertices (q : Record) : Finset ℕ := q.ids.toFinset

/-- Sort an edge's endpoint IDs into increasing wire order. -/
def edgeRecord (a b : ℕ) : Record :=
  if a ≤ b then .e a b else .e b a

private theorem edgeRecord_ids_sorted {a b : ℕ} (hab : a ≠ b) :
    (edgeRecord a b).ids.Pairwise (· < ·) := by
  by_cases h : a ≤ b
  · have hlt : a < b := Nat.lt_of_le_of_ne h hab
    simp [edgeRecord, h, Record.ids, hlt]
  · have hlt : b < a := Nat.lt_of_not_ge h
    simp [edgeRecord, h, Record.ids, hlt]

private theorem edgeRecord_vertices {a b : ℕ} :
    vertices (edgeRecord a b) = {a, b} := by
  by_cases h : a ≤ b
  · simp [vertices, edgeRecord, h, Record.ids]
  · simp [vertices, edgeRecord, h, Record.ids, Finset.pair_comm]

private theorem edgeRecord_eq_pair {a b c d : ℕ} (h : edgeRecord a b = edgeRecord c d) :
    ({a, b} : Finset ℕ) = {c, d} := by
  have hv := congrArg vertices h
  rw [edgeRecord_vertices, edgeRecord_vertices] at hv
  exact hv

private theorem pair_eq_pair_iff {α : Type*} [DecidableEq α] {x y z w : α} :
    ({x, y} : Finset α) = {z, w} ↔ x = z ∧ y = w ∨ x = w ∧ y = z := by
  rw [← Finset.coe_inj, Finset.coe_pair, Finset.coe_pair, Set.pair_eq_pair_iff]

/-- Sort three vertex IDs by a fixed three-comparison compare-swap network. -/
def triangleRecord (a b c : ℕ) : Record :=
  let (a₁, b₁) := if a ≤ b then (a, b) else (b, a)
  let (b₂, c₂) := if b₁ ≤ c then (b₁, c) else (c, b₁)
  let (a₃, b₃) := if a₁ ≤ b₂ then (a₁, b₂) else (b₂, a₁)
  .t a₃ b₃ c₂

private theorem triangleRecord_ids_sorted {a b c : ℕ} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) : (triangleRecord a b c).ids.Pairwise (· < ·) := by
  simp [triangleRecord, Record.ids, List.pairwise_cons]
  split_ifs <;> omega

/-- The successor on three zero-based cyclic positions. -/
def nextThree (i : ℕ) : ℕ := if i = 2 then 0 else i + 1

/-- The successor on a column rim, wrapping its final index `k+2` to zero. -/
def rimNext (k i : ℕ) : ℕ := if i = k + 2 then 0 else i + 1

/-- The natural ID of rim position `i` in a column with base `base`. -/
def rimId (base i : ℕ) : ℕ := base + 2 + i

private theorem rimNext_no_two_cycle (k i j : ℕ) (hij : rimNext k i = j)
    (hji : rimNext k j = i) : False := by
  unfold rimNext at hij hji
  split_ifs at hij <;> split_ifs at hji <;> omega

private theorem shellRimRecord_injective (base k : ℕ) :
    Function.Injective (fun i : ℕ =>
      edgeRecord (rimId base i) (rimId base (rimNext k i))) := by
  intro i j h
  have hp := edgeRecord_eq_pair h
  rcases pair_eq_pair_iff.mp hp with ⟨hij, hnext⟩ | ⟨hcross, hcross'⟩
  · have : i = j := by simp [rimId] at hij; omega
    exact this
  · have hcycle₁ : rimNext k i = j := by simp [rimId] at hcross'; omega
    have hcycle₂ : rimNext k j = i := by simp [rimId] at hcross; omega
    exact False.elim (rimNext_no_two_cycle k i j hcycle₁ hcycle₂)

private theorem shellTopRecord_injective (base : ℕ) :
    Function.Injective (fun i : ℕ => edgeRecord base (rimId base i)) := by
  intro i j h
  have hp := edgeRecord_eq_pair h
  rcases pair_eq_pair_iff.mp hp with ⟨_, hij⟩ | ⟨hbad, _⟩
  · simp [rimId] at hij
    omega
  · simp [rimId] at hbad
    omega

private theorem shellBottomRecord_injective (base : ℕ) :
    Function.Injective (fun i : ℕ => edgeRecord (base + 1) (rimId base i)) := by
  intro i j h
  have hp := edgeRecord_eq_pair h
  rcases pair_eq_pair_iff.mp hp with ⟨_, hij⟩ | ⟨hbad, _⟩
  · simp [rimId] at hij
    omega
  · simp [rimId] at hbad
    omega

private theorem shellRim_ne_shellTop (base k i j : ℕ) :
    edgeRecord (rimId base i) (rimId base (rimNext k i)) ≠
      edgeRecord base (rimId base j) := by
  intro h
  have hp := edgeRecord_eq_pair h
  rcases pair_eq_pair_iff.mp hp with ⟨hbad, _⟩ | ⟨_, hbad⟩
  · simp [rimId] at hbad
    omega
  · simp [rimId] at hbad
    omega

private theorem shellRim_ne_shellBottom (base k i j : ℕ) :
    edgeRecord (rimId base i) (rimId base (rimNext k i)) ≠
      edgeRecord (base + 1) (rimId base j) := by
  intro h
  have hp := edgeRecord_eq_pair h
  rcases pair_eq_pair_iff.mp hp with ⟨hbad, _⟩ | ⟨_, hbad⟩
  · simp [rimId] at hbad
    omega
  · simp [rimId] at hbad
    omega

private theorem shellTop_ne_shellBottom (base i j : ℕ) :
    edgeRecord base (rimId base i) ≠ edgeRecord (base + 1) (rimId base j) := by
  intro h
  have hp := edgeRecord_eq_pair h
  rcases pair_eq_pair_iff.mp hp with ⟨hbad, _⟩ | ⟨hbad, _⟩
  · omega
  · simp [rimId] at hbad
    omega

/-- The natural ID at zero-based row position `i` and cyclic position `t`. -/
def rowId (i t : ℕ) : ℕ := 3 * i + t

/-- The natural ID at column base `base`, occurrence `s`, and cyclic position `t`. -/
def collarId (base k s t : ℕ) : ℕ := base + k + 5 + 3 * s + t

/-- The natural ID of one of the three gap-ring positions at occurrence `s`. -/
def gapId (base s t : ℕ) : ℕ :=
  if t = 0 then base else if t = 1 then base + 2 + s else base + 3 + s

/-- Emit the three row vertices followed by their three cyclic row edges. -/
def emitRowBlock (i : ℕ) : List Record :=
    [ .v (rowId i 0), .v (rowId i 1), .v (rowId i 2)
    , edgeRecord (rowId i 0) (rowId i 1)
    , edgeRecord (rowId i 1) (rowId i 2)
    , edgeRecord (rowId i 2) (rowId i 0)
    ]

def emitRows (r : ℕ) : List Record :=
  (List.range r).flatMap emitRowBlock

/-- Emit the two column poles and all `k+3` rim vertices. -/
def emitColumnShellVertices (base k : ℕ) : List Record :=
  [.v base, .v (base + 1)] ++
    (List.range (k + 3)).map fun i => .v (rimId base i)

/-- Emit the rim, top-spoke, and bottom-spoke edge families in index order. -/
def emitColumnShellEdges (base k : ℕ) : List Record :=
  let rim := (List.range (k + 3)).map fun i =>
    edgeRecord (rimId base i) (rimId base (rimNext k i))
  let top := (List.range (k + 3)).map fun i => edgeRecord base (rimId base i)
  let bottom := (List.range (k + 3)).map fun i =>
    edgeRecord (base + 1) (rimId base i)
  rim ++ top ++ bottom

private theorem emitColumnShellEdges_nodup (base k : ℕ) :
    (emitColumnShellEdges base k).Nodup := by
  unfold emitColumnShellEdges
  dsimp
  have hrim :
      ((List.range (k + 3)).map fun i =>
        edgeRecord (rimId base i) (rimId base (rimNext k i))).Nodup :=
    (List.nodup_range).map (shellRimRecord_injective base k)
  have htop :
      ((List.range (k + 3)).map fun i => edgeRecord base (rimId base i)).Nodup :=
    (List.nodup_range).map (shellTopRecord_injective base)
  have hbottom :
      ((List.range (k + 3)).map fun i => edgeRecord (base + 1) (rimId base i)).Nodup :=
    (List.nodup_range).map (shellBottomRecord_injective base)
  apply List.nodup_append.mpr
  refine ⟨?_, hbottom, ?_⟩
  · apply List.nodup_append.mpr
    refine ⟨hrim, htop, ?_⟩
    intro a ha b hb heq
    rcases List.mem_map.mp ha with ⟨i, hi, rfl⟩
    rcases List.mem_map.mp hb with ⟨j, hj, rfl⟩
    exact shellRim_ne_shellTop base k i j heq
  · intro a ha b hb heq
    simp only [List.mem_append] at ha
    rcases ha with hrim | htop
    · rcases List.mem_map.mp hrim with ⟨i, hi, rfl⟩
      rcases List.mem_map.mp hb with ⟨j, hj, rfl⟩
      exact shellRim_ne_shellBottom base k i j heq
    · rcases List.mem_map.mp htop with ⟨i, hi, rfl⟩
      rcases List.mem_map.mp hb with ⟨j, hj, rfl⟩
      exact shellTop_ne_shellBottom base i j heq

/-- Emit every bottom rim triangle and the three top cap triangles. -/
def emitColumnShellTriangles (base k : ℕ) : List Record :=
  let bottom := (List.range (k + 3)).map fun i =>
    triangleRecord (base + 1) (rimId base i) (rimId base (rimNext k i))
  let top := (List.range 3).map fun i =>
    let gap := k + i
    triangleRecord base (rimId base gap) (rimId base (rimNext k gap))
  bottom ++ top

/-- Encode one outer or inner triangle from a port's two cyclic strip stages. -/
def stripTriangleRecord {r : ℕ} (base k s : ℕ) (row : Fin r)
    (stage shape t : ℕ) : Record :=
  let next := nextThree t
  let a := if stage = 0 then gapId base s t else collarId base k s t
  let aNext := if stage = 0 then gapId base s next else collarId base k s next
  let b := if stage = 0 then collarId base k s t else rowId row.val t
  let bNext := if stage = 0 then collarId base k s next else rowId row.val next
  if shape = 0 then triangleRecord a aNext bNext else triangleRecord a b bNext

/-- Encode one of the five edge families for a port occurrence. -/
def portEdgeRecord {r : ℕ} (base k s : ℕ) (row : Fin r) (q t : ℕ) : Record :=
  let next := nextThree t
  if q = 0 then edgeRecord (collarId base k s t) (collarId base k s next)
  else if q = 1 then edgeRecord (gapId base s t) (collarId base k s t)
  else if q = 2 then edgeRecord (gapId base s t) (collarId base k s next)
  else if q = 3 then edgeRecord (collarId base k s t) (rowId row.val t)
  else edgeRecord (collarId base k s t) (rowId row.val next)

/-- The 30 records contributed by one port occurrence, indexed by its zero-based position. -/
def emitColumnPort (base k s : ℕ) {r : ℕ} (row : Fin r) : List Record :=
  let privateVertices := (List.range 3).map fun t => .v (collarId base k s t)
  let portEdges := (List.range 5).flatMap fun q =>
    (List.range 3).map fun t =>
      portEdgeRecord base k s row q t
  let stripTriangles := (List.range 2).flatMap fun stage =>
    (List.range 2).flatMap fun shape =>
      (List.range 3).map fun t => stripTriangleRecord base k s row stage shape t
  privateVertices ++ portEdges ++ stripTriangles

/-- Emit all column occurrences once, advancing their zero-based positions with the input list. -/
def emitColumnPorts {r : ℕ} (base k s : ℕ) :
    List (Fin r) → List Record
  | [] => []
  | row :: rows =>
      emitColumnPort base k s row ++ emitColumnPorts base k (s + 1) rows

/-- An empty occurrence list emits no records. -/
theorem emitColumnPorts_nil {r : ℕ} (base k s : ℕ) :
    emitColumnPorts (r := r) base k s [] = [] := rfl

/-- The first occurrence precedes the recursively emitted remaining occurrences. -/
theorem emitColumnPorts_cons {r : ℕ} (base k s : ℕ) (row : Fin r)
    (rows : List (Fin r)) :
    emitColumnPorts base k s (row :: rows) =
      emitColumnPort base k s row ++ emitColumnPorts base k (s + 1) rows := rfl

/-- Emit one column block after the caller supplies `rows.length = k`, having read the row count
once. -/
def emitColumn {r : ℕ} (base k : ℕ) (rows : List (Fin r))
    (_hrows : rows.length = k) : List Record :=
  emitColumnShellVertices base k ++ emitColumnShellEdges base k ++
    emitColumnShellTriangles base k ++ emitColumnPorts base k 0 rows

/-- Emit all columns in order while carrying the next column base offset. -/
def emitColumns {r : ℕ} (base : ℕ) (cols : List (List (Fin r))) :
    List Record × ℕ :=
  match cols with
  | [] => ([], base)
  | rows :: cols =>
      let k := rows.length
      let tail := emitColumns (base + 4 * k + 5) cols
      (emitColumn base k rows rfl ++ tail.1, tail.2)

/-- The three padding vertices, three boundary edges, and the filled triangle. -/
def emitPad (base : ℕ) : List Record :=
  [ .v base, .v (base + 1), .v (base + 2)
  , edgeRecord base (base + 1), edgeRecord base (base + 2)
  , edgeRecord (base + 1) (base + 2), triangleRecord base (base + 1) (base + 2)
  ]

/-- Emit the column records and return the base of the following padding triangle. -/
def emitColumnRun (s : Sparse) : List Record × ℕ := emitColumns (3 * s.r) s.cols

/-- Emit the row block, one block per input column, then the padding triangle. -/
def emit (s : Sparse) : List Record :=
  let run := emitColumnRun s
  emitRows s.r ++ run.1 ++ emitPad run.2

/-- Decode the emitted records to their finite vertex sets. -/
def decoded (s : Sparse) : List (Finset ℕ) := (emit s).map vertices

/-- The empty column list emits no column records and preserves its starting offset. -/
theorem emitColumns_nil {r : ℕ} (base : ℕ) : emitColumns (r := r) base [] = ([], base) := rfl

/-- One column is emitted before the recursive tail, with its base advanced by `4*k+5`. -/
theorem emitColumns_cons {r : ℕ} (base : ℕ) (rows : List (Fin r))
    (cols : List (List (Fin r))) :
    emitColumns base (rows :: cols) =
      let tail := emitColumns (base + 4 * rows.length + 5) cols
      (emitColumn base rows.length rows rfl ++ tail.1, tail.2) := rfl

/-- Top-level emission places the rows before column records and padding. -/
theorem emit_eq (s : Sparse) :
    emit s = emitRows s.r ++ (emitColumnRun s).1 ++ emitPad (emitColumnRun s).2 := rfl

private theorem emitRows_length (r : ℕ) : (emitRows r).length = 6 * r := by
  simp [emitRows, emitRowBlock, List.length_flatMap]
  omega

private theorem emitColumnPort_length {r : ℕ} (base k s : ℕ) (row : Fin r) :
    (emitColumnPort base k s row).length = 30 := by
  simp [emitColumnPort, List.length_flatMap, stripTriangleRecord]

private theorem emitColumnPorts_length {r : ℕ} (base k s : ℕ) (rows : List (Fin r)) :
    (emitColumnPorts base k s rows).length = 30 * rows.length := by
  induction rows generalizing s with
  | nil => simp [emitColumnPorts]
  | cons row rows ih =>
      simp only [emitColumnPorts, List.length_append]
      rw [emitColumnPort_length, ih]
      simp only [List.length_cons]
      omega

private theorem emitColumn_length {r : ℕ} (base k : ℕ) (rows : List (Fin r))
    (hrows : rows.length = k) : (emitColumn base k rows hrows).length = 35 * k + 20 := by
  simp [emitColumn, emitColumnShellVertices, emitColumnShellEdges,
    emitColumnShellTriangles, emitColumnPorts_length, hrows]
  omega

private theorem emitColumns_length {r : ℕ} (base : ℕ) (cols : List (List (Fin r))) :
    (emitColumns base cols).1.length = 35 * (cols.map List.length).sum + 20 * cols.length ∧
      (emitColumns base cols).2 = base + 4 * (cols.map List.length).sum + 5 * cols.length := by
  induction cols generalizing base with
  | nil => simp [emitColumns]
  | cons rows cols ih =>
      have ⟨hrecords, hbase⟩ := ih (base + 4 * rows.length + 5)
      simp only [emitColumns, List.length_append]
      rw [emitColumn_length base rows.length rows rfl, hrecords, hbase]
      simp only [List.map_cons, List.length_cons, List.sum_cons]
      omega

private theorem ports_mass_eq_list_mass (s : Sparse) :
    mass s.ports = (s.cols.map List.length).sum := by
  cases s with
  | mk r cols => simp [mass, Sparse.ports]

private def recordValid (bound : ℕ) (q : Record) : Prop :=
  q.ids.Pairwise (· < ·) ∧ ∀ i ∈ q.ids, i < bound

private theorem vertexRecord_valid {bound i : ℕ} (hi : i < bound) :
    recordValid bound (.v i) := by
  simp [recordValid, Record.ids, hi]

private theorem rowId_lt {r i t : ℕ} (hi : i < r) (ht : t < 3) :
    rowId i t < 3 * r := by
  simp only [rowId]
  omega

private theorem nextThree_lt (t : ℕ) (ht : t < 3) : nextThree t < 3 := by
  by_cases h : t = 2
  · simp [nextThree, h]
  · simp [nextThree, h]
    omega

private theorem nextThree_ne (t : ℕ) : nextThree t ≠ t := by
  by_cases h : t = 2
  · simp [nextThree, h]
  · simp [nextThree, h]

private theorem rimNext_lt (k i : ℕ) (hi : i < k + 3) : rimNext k i < k + 3 := by
  by_cases h : i = k + 2
  · simp [rimNext, h]
  · simp [rimNext, h]
    omega

private theorem rimNext_ne (k i : ℕ) : rimNext k i ≠ i := by
  by_cases h : i = k + 2
  · simp [rimNext, h]
  · simp [rimNext, h]

private theorem rimId_lt {base k i : ℕ} (hi : i < k + 3) :
    rimId base i < base + 4 * k + 5 := by
  simp only [rimId]
  omega

private theorem collarId_lt {base k s t : ℕ} (hs : s < k) (ht : t < 3) :
    collarId base k s t < base + 4 * k + 5 := by
  simp only [collarId]
  omega

private theorem gapId_lt {base k s t : ℕ} (hs : s < k) :
    gapId base s t < base + 4 * k + 5 := by
  unfold gapId
  split_ifs <;> omega

private theorem gapId_ne_collarId {base k s t s' t' : ℕ} (hs : s < k) :
    gapId base s t ≠ collarId base k s' t' := by
  have hgap : gapId base s t < base + k + 5 := by
    unfold gapId
    split_ifs <;> omega
  have hcollar : base + k + 5 ≤ collarId base k s' t' := by
    simp only [collarId]
    omega
  omega

private theorem edgeRecord_valid {bound a b : ℕ} (hab : a ≠ b)
    (ha : a < bound) (hb : b < bound) : recordValid bound (edgeRecord a b) := by
  constructor
  · exact edgeRecord_ids_sorted hab
  · intro i hi
    by_cases h : a ≤ b
    · simp [edgeRecord, h, Record.ids] at hi
      rcases hi with rfl | rfl <;> assumption
    · simp [edgeRecord, h, Record.ids] at hi
      rcases hi with rfl | rfl <;> assumption

private theorem triangleRecord_valid {bound a b c : ℕ} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) (ha : a < bound) (hb : b < bound) (hc : c < bound) :
    recordValid bound (triangleRecord a b c) := by
  constructor
  · exact triangleRecord_ids_sorted hab hac hbc
  · intro i hi
    simp [triangleRecord, Record.ids] at hi ⊢
    split_ifs at hi <;> simp at hi
    all_goals rcases hi with rfl | rfl | rfl <;> omega

private theorem portEdgeRecord_valid {r : ℕ} {base k s : ℕ} (row : Fin r)
    (hs : s < k) (hbase : 3 * r ≤ base) (q t : ℕ) (hq : q < 5) (ht : t < 3) :
    recordValid (base + 4 * k + 5) (portEdgeRecord base k s row q t) := by
  have hnlt := nextThree_lt t ht
  have hcollar := collarId_lt (base := base) hs ht
  have hcollarNext := collarId_lt (base := base) hs hnlt
  have hgap := gapId_lt (base := base) (t := t) hs
  have hrow := rowId_lt row.isLt ht
  have hrowNext := rowId_lt row.isLt hnlt
  by_cases h0 : q = 0
  · have hne : collarId base k s t ≠ collarId base k s (nextThree t) := by
      intro heq
      have htn : t = nextThree t := by
        unfold collarId at heq
        omega
      exact (nextThree_ne t) htn.symm
    simpa [portEdgeRecord, h0] using
      (edgeRecord_valid hne hcollar hcollarNext)
  · by_cases h1 : q = 1
    · simpa [portEdgeRecord, h0, h1] using
        (edgeRecord_valid (gapId_ne_collarId hs) hgap hcollar)
    · by_cases h2 : q = 2
      · simpa [portEdgeRecord, h0, h1, h2] using
          (edgeRecord_valid (gapId_ne_collarId hs) hgap hcollarNext)
      · by_cases h3 : q = 3
        · have hne : collarId base k s t ≠ rowId row.val t := by
            intro heq
            unfold collarId rowId at heq
            omega
          simpa [portEdgeRecord, h0, h1, h2, h3] using
            (edgeRecord_valid hne hcollar (by omega))
        · have h4 : q = 4 := by omega
          have hne : collarId base k s t ≠ rowId row.val (nextThree t) := by
            intro heq
            unfold collarId rowId at heq
            omega
          simpa [portEdgeRecord, h0, h1, h2, h3, h4] using
            (edgeRecord_valid hne hcollar (by omega))

private theorem gapId_injective {base s t u : ℕ} (ht : t < 3) (hu : u < 3)
    (h : gapId base s t = gapId base s u) : t = u := by
  unfold gapId at h
  split_ifs at h <;> omega

private theorem stripTriangleRecord_valid {r : ℕ} {base k s : ℕ} (row : Fin r)
    (hs : s < k) (hbase : 3 * r ≤ base) (stage shape t : ℕ) (ht : t < 3) :
    recordValid (base + 4 * k + 5)
      (stripTriangleRecord base k s row stage shape t) := by
  have hnlt := nextThree_lt t ht
  have hgap := gapId_lt (base := base) (t := t) hs
  have hgapNext := gapId_lt (base := base) (t := nextThree t) hs
  have hcollar := collarId_lt (base := base) hs ht
  have hcollarNext := collarId_lt (base := base) hs hnlt
  have hrow := rowId_lt row.isLt ht
  have hrowNext := rowId_lt row.isLt hnlt
  have hgapNe : gapId base s t ≠ gapId base s (nextThree t) := by
    intro heq
    have htn := gapId_injective ht hnlt heq
    exact (nextThree_ne t) htn.symm
  have hcollarNe : collarId base k s t ≠ collarId base k s (nextThree t) := by
    intro heq
    have htn : t = nextThree t := by
      unfold collarId at heq
      omega
    exact (nextThree_ne t) htn.symm
  have hrowNe : rowId row.val t ≠ rowId row.val (nextThree t) := by
    intro heq
    have htn : t = nextThree t := by
      unfold rowId at heq
      omega
    exact (nextThree_ne t) htn.symm
  have hgapCollar : gapId base s t ≠ collarId base k s t := gapId_ne_collarId hs
  have hgapCollarNext : gapId base s t ≠ collarId base k s (nextThree t) :=
    gapId_ne_collarId hs
  have hcollarRow : collarId base k s t ≠ rowId row.val t := by
    intro heq
    unfold collarId rowId at heq
    omega
  have hcollarRowNext : collarId base k s t ≠ rowId row.val (nextThree t) := by
    intro heq
    unfold collarId rowId at heq
    omega
  have hgapNextCollarNext : gapId base s (nextThree t) ≠
      collarId base k s (nextThree t) := gapId_ne_collarId hs
  have hcollarNextRowNext : collarId base k s (nextThree t) ≠
      rowId row.val (nextThree t) := by
    intro heq
    unfold collarId rowId at heq
    omega
  have hrowBound : rowId row.val t < base + 4 * k + 5 := by omega
  have hrowNextBound : rowId row.val (nextThree t) < base + 4 * k + 5 := by omega
  by_cases hst : stage = 0
  · by_cases hsh : shape = 0
    · simpa [stripTriangleRecord, hst, hsh] using
        (triangleRecord_valid hgapNe hgapCollarNext hgapNextCollarNext
          hgap hgapNext hcollarNext)
    · simpa [stripTriangleRecord, hst, hsh] using
        (triangleRecord_valid hgapCollar hgapCollarNext hcollarNe
          hgap hcollar hcollarNext)
  · by_cases hsh : shape = 0
    · simpa [stripTriangleRecord, hst, hsh] using
        (triangleRecord_valid hcollarNe hcollarRowNext hcollarNextRowNext
          hcollar hcollarNext hrowNextBound)
    · simpa [stripTriangleRecord, hst, hsh] using
        (triangleRecord_valid hcollarRow hcollarRowNext hrowNe
          hcollar hrowBound hrowNextBound)

private theorem emitColumnPort_valid {r : ℕ} (base k s : ℕ) (row : Fin r)
    (hs : s < k) (hbase : 3 * r ≤ base) :
    ∀ q ∈ emitColumnPort base k s row, recordValid (base + 4 * k + 5) q := by
  intro q hq
  unfold emitColumnPort at hq
  simp only [List.mem_append] at hq
  rcases hq with hprefix | htriangles
  · rcases hprefix with hvertices | hedges
    · rcases List.mem_map.mp hvertices with ⟨t, ht, heq⟩
      have ht := List.mem_range.mp ht
      rw [← heq]
      exact vertexRecord_valid (collarId_lt (base := base) hs ht)
    · rcases List.mem_flatMap.mp hedges with ⟨qIndex, hqIndex, hmap⟩
      have hqIndex := List.mem_range.mp hqIndex
      rcases List.mem_map.mp hmap with ⟨t, ht, heq⟩
      have ht := List.mem_range.mp ht
      rw [← heq]
      exact portEdgeRecord_valid row hs hbase qIndex t hqIndex ht
  · rcases List.mem_flatMap.mp htriangles with ⟨stage, hstage, hshapes⟩
    have hstage := List.mem_range.mp hstage
    rcases List.mem_flatMap.mp hshapes with ⟨shape, hshape, htriangles⟩
    have hshape := List.mem_range.mp hshape
    rcases List.mem_map.mp htriangles with ⟨t, ht, heq⟩
    have ht := List.mem_range.mp ht
    rw [← heq]
    exact stripTriangleRecord_valid row hs hbase stage shape t ht

private theorem emitColumnPorts_valid {r : ℕ} (base k s : ℕ) (rows : List (Fin r))
    (hbase : 3 * r ≤ base) (hslots : s + rows.length ≤ k) :
    ∀ q ∈ emitColumnPorts base k s rows, recordValid (base + 4 * k + 5) q := by
  induction rows generalizing s with
  | nil => simp [emitColumnPorts]
  | cons row rows ih =>
      intro q hq
      simp only [emitColumnPorts, List.mem_append] at hq
      rcases hq with hport | htail
      · have hs : s < k := by simp only [List.length_cons] at hslots; omega
        exact emitColumnPort_valid base k s row hs hbase q hport
      · have htailSlots : (s + 1) + rows.length ≤ k := by
          simp only [List.length_cons] at hslots
          omega
        exact ih (s + 1) htailSlots q htail

private theorem emitColumnShellVertices_valid (base k : ℕ) :
    ∀ q ∈ emitColumnShellVertices base k, recordValid (base + 4 * k + 5) q := by
  intro q hq
  unfold emitColumnShellVertices at hq
  simp only [List.mem_append] at hq
  rcases hq with hpoles | hrim
  · simp only [List.mem_cons] at hpoles
    rcases hpoles with hbase | htail
    · rw [hbase]
      exact vertexRecord_valid (by omega)
    · rcases htail with hbase1 | hnil
      · rw [hbase1]
        exact vertexRecord_valid (by omega)
      · simp at hnil
  · rcases List.mem_map.mp hrim with ⟨i, hi, heq⟩
    have hi := List.mem_range.mp hi
    rw [← heq]
    exact vertexRecord_valid (rimId_lt hi)

private theorem emitColumnShellVertices_nodup (base k : ℕ) :
    (emitColumnShellVertices base k).Nodup := by
  unfold emitColumnShellVertices
  apply List.nodup_append.mpr
  refine ⟨by simp, ?_, ?_⟩
  · have hrange : (List.range (k + 3)).Nodup := List.nodup_range
    apply hrange.map
    intro i j hij
    have h : rimId base i = rimId base j := by injection hij
    simp [rimId] at h
    omega
  · intro a ha b hb heq
    simp at ha
    rcases ha with rfl | rfl
    · rcases List.mem_map.mp hb with ⟨i, hi, rfl⟩
      injection heq with h
      simp [rimId] at h
      omega
    · rcases List.mem_map.mp hb with ⟨i, hi, rfl⟩
      injection heq with h
      simp [rimId] at h
      omega

private theorem emitColumnShellEdges_valid (base k : ℕ) :
    ∀ q ∈ emitColumnShellEdges base k, recordValid (base + 4 * k + 5) q := by
  intro q hq
  unfold emitColumnShellEdges at hq
  simp only [List.mem_append] at hq
  rcases hq with hprefix | hbottom
  · rcases hprefix with hrim | htop
    · rcases List.mem_map.mp hrim with ⟨i, hi, heq⟩
      have hi := List.mem_range.mp hi
      rw [← heq]
      have hn := rimNext_lt k i hi
      have hne := rimNext_ne k i
      apply edgeRecord_valid
      · intro heq
        apply hne
        unfold rimId at heq
        omega
      · exact rimId_lt hi
      · exact rimId_lt hn
    · rcases List.mem_map.mp htop with ⟨i, hi, heq⟩
      have hi := List.mem_range.mp hi
      rw [← heq]
      have hr := rimId_lt (base := base) hi
      apply edgeRecord_valid
      · intro heq
        unfold rimId at heq
        omega
      · omega
      · exact hr
  · rcases List.mem_map.mp hbottom with ⟨i, hi, heq⟩
    have hi := List.mem_range.mp hi
    rw [← heq]
    have hr := rimId_lt (base := base) hi
    apply edgeRecord_valid
    · intro heq
      unfold rimId at heq
      omega
    · omega
    · exact hr

private theorem emitColumnShellTriangles_valid (base k : ℕ) :
    ∀ q ∈ emitColumnShellTriangles base k, recordValid (base + 4 * k + 5) q := by
  intro q hq
  unfold emitColumnShellTriangles at hq
  simp only [List.mem_append] at hq
  rcases hq with hbottom | htop
  · rcases List.mem_map.mp hbottom with ⟨i, hi, heq⟩
    have hi := List.mem_range.mp hi
    rw [← heq]
    have hn := rimNext_lt k i hi
    have hne := rimNext_ne k i
    apply triangleRecord_valid
    · intro heq
      apply hne
      unfold rimId at heq
      omega
    · intro heq
      unfold rimId at heq
      omega
    · intro heq
      unfold rimId at heq
      omega
    · omega
    · exact rimId_lt hi
    · exact rimId_lt hn

  · rcases List.mem_map.mp htop with ⟨i, hi, heq⟩
    have hi := List.mem_range.mp hi
    rw [← heq]
    have hgap : k + i < k + 3 := by omega
    have hn := rimNext_lt k (k + i) hgap
    have hne := rimNext_ne k (k + i)
    apply triangleRecord_valid
    · intro heq
      apply hne
      unfold rimId at heq
      omega
    · intro heq
      unfold rimId at heq
      omega
    · intro heq
      unfold rimId at heq
      omega
    · omega
    · exact rimId_lt hgap
    · exact rimId_lt hn

private theorem emitColumn_valid {r : ℕ} (base k : ℕ) (rows : List (Fin r))
    (hrows : rows.length = k) (hbase : 3 * r ≤ base) :
    ∀ q ∈ emitColumn base k rows hrows, recordValid (base + 4 * k + 5) q := by
  intro q hq
  unfold emitColumn at hq
  rcases List.mem_append.mp hq with hprefix | hports
  · rcases List.mem_append.mp hprefix with hprefix | htriangles
    · rcases List.mem_append.mp hprefix with hvertices | hedges
      · exact emitColumnShellVertices_valid base k q hvertices
      · exact emitColumnShellEdges_valid base k q hedges
    · exact emitColumnShellTriangles_valid base k q htriangles
  · exact emitColumnPorts_valid base k 0 rows hbase
          (by simp [hrows]) q hports

private theorem emitRows_valid (r : ℕ) :
    ∀ q ∈ emitRows r, recordValid (3 * r) q := by
  intro q hq
  rcases List.mem_flatMap.mp hq with ⟨i, hi, hq⟩
  have hir : i < r := List.mem_range.mp hi
  simp only [emitRowBlock, List.mem_cons] at hq
  simp at hq
  rcases hq with hq | hq | hq | hq | hq | hq <;> subst q
  all_goals
    simp [recordValid, Record.ids, edgeRecord, rowId]; omega

private theorem emitRowBlock_lower {r : ℕ} {q : Record} (hq : q ∈ emitRowBlock r) :
    ∀ i ∈ q.ids, 3 * r ≤ i := by
  simp [emitRowBlock] at hq
  rcases hq with hq | hq | hq | hq | hq | hq <;> subst q <;>
    intro i hi <;> simp [Record.ids, edgeRecord, rowId] at hi ⊢ <;> omega

private theorem emitRows_nodup (r : ℕ) : (emitRows r).Nodup := by
  induction r with
  | zero => simp [emitRows]
  | succ r ih =>
      have hsplit : emitRows (r + 1) = emitRows r ++ emitRowBlock r := by
        simp [emitRows, List.range_succ, List.flatMap_append]
      rw [hsplit]
      apply List.nodup_append.mpr
      refine ⟨ih, ?_, ?_⟩
      · simp [emitRowBlock, edgeRecord, rowId]
      · intro q hqOld p hqNew heq
        subst p
        have hvalid := emitRows_valid r q hqOld
        have hlower := emitRowBlock_lower hqNew
        cases q with
        | v a =>
            have hlt := hvalid.2 a (by simp [Record.ids])
            have hge := hlower a (by simp [Record.ids])
            omega
        | e a b =>
            have hlt := hvalid.2 a (by simp [Record.ids])
            have hge := hlower a (by simp [Record.ids])
            omega
        | t a b c =>
            have hlt := hvalid.2 a (by simp [Record.ids])
            have hge := hlower a (by simp [Record.ids])
            omega

private theorem recordValid_mono {a b : ℕ} (hab : a ≤ b) {q : Record}
    (hq : recordValid a q) : recordValid b q := by
  rcases hq with ⟨hsorted, hbound⟩
  exact ⟨hsorted, fun i hi => lt_of_lt_of_le (hbound i hi) hab⟩

private theorem emitPad_valid (base : ℕ) :
    ∀ q ∈ emitPad base, recordValid (base + 3) q := by
  intro q hq
  simp only [emitPad, List.mem_cons] at hq
  rcases hq with h0 | hrest
  · rw [h0]
    exact vertexRecord_valid (by omega)
  · rcases hrest with h1 | hrest
    · rw [h1]
      exact vertexRecord_valid (by omega)
    · rcases hrest with h2 | hrest
      · rw [h2]
        exact vertexRecord_valid (by omega)
      · rcases hrest with he01 | hrest
        · rw [he01]
          exact edgeRecord_valid (by omega) (by omega) (by omega)
        · rcases hrest with he02 | hrest
          · rw [he02]
            exact edgeRecord_valid (by omega) (by omega) (by omega)
          · rcases hrest with he12 | hrest
            · rw [he12]
              exact edgeRecord_valid (by omega) (by omega) (by omega)
            · rcases hrest with htri | hnil
              · rw [htri]
                exact triangleRecord_valid (by omega) (by omega) (by omega)
                  (by omega) (by omega) (by omega)
              · simp at hnil

private theorem emitPad_nodup (base : ℕ) : (emitPad base).Nodup := by
  simp [emitPad, edgeRecord, triangleRecord]

private theorem emitColumns_valid {r : ℕ} (base : ℕ)
    (cols : List (List (Fin r))) (hbase : 3 * r ≤ base) :
    ∀ q ∈ (emitColumns base cols).1, recordValid (emitColumns base cols).2 q := by
  induction cols generalizing base with
  | nil => simp [emitColumns]
  | cons rows cols ih =>
      intro q hq
      simp only [emitColumns, List.mem_append] at hq
      rcases hq with hcolumn | htail
      · have hnext : 3 * r ≤ base + 4 * rows.length + 5 := by omega
        have hcolumnValid := emitColumn_valid base rows.length rows rfl hbase q hcolumn
        have hfinal := (emitColumns_length (base + 4 * rows.length + 5) cols).2
        have hmono : base + 4 * rows.length + 5 ≤
            (emitColumns (base + 4 * rows.length + 5) cols).2 := by omega
        exact recordValid_mono hmono hcolumnValid
      · have hnext : 3 * r ≤ base + 4 * rows.length + 5 := by omega
        exact ih (base + 4 * rows.length + 5) hnext q htail

/-- Every emitted record has strictly increasing vertex IDs, all below the port complex size. -/
theorem emit_ids (s : Sparse) {q : Record} (hq : q ∈ emit s) :
    q.ids.Pairwise (· < ·) ∧ ∀ i ∈ q.ids, i < size s.ports := by
  have hfinal : (emitColumnRun s).2 + 3 = size s.ports := by
    unfold emitColumnRun
    have hcols := emitColumns_length (3 * s.r) s.cols
    simp only [size]
    rw [ports_mass_eq_list_mass, hcols.2]
  rw [emit_eq] at hq
  simp only [List.mem_append] at hq
  rcases hq with hprefix | hpad
  · rcases hprefix with hrows | hcols
    · have hrow := emitRows_valid s.r q hrows
      exact recordValid_mono (by simp [size, Sparse.ports]; omega) hrow
    · have hcols' : q ∈ (emitColumnRun s).1 := by simpa [emitColumnRun] using hcols
      have hcolumn := emitColumns_valid (3 * s.r) s.cols (by omega) q hcols'
      have hcolumnBound : recordValid (emitColumnRun s).2 q := by
        simpa [emitColumnRun] using hcolumn
      exact recordValid_mono (by omega) hcolumnBound
  · have hpad' := emitPad_valid (emitColumnRun s).2 q hpad
    rw [hfinal] at hpad'
    exact hpad'

private theorem record_eq_of_vertices_eq {q p : Record}
    (hq : q.ids.Pairwise (· < ·)) (hp : p.ids.Pairwise (· < ·))
    (h : vertices q = vertices p) : q = p := by
  have hids : q.ids.toFinset = p.ids.toFinset := h
  have hperm : List.Perm q.ids p.ids :=
    List.perm_of_nodup_nodup_toFinset_eq hq.nodup hp.nodup hids
  have hidsEq : q.ids = p.ids := hperm.eq_of_pairwise' hq hp
  cases q <;> cases p <;> simp only [Record.ids] at hidsEq ⊢
  all_goals
    injection hidsEq
    all_goals simp_all

private theorem decoded_nodup_of_emit_nodup (s : Sparse) (h : (emit s).Nodup) :
    (decoded s).Nodup := by
  unfold decoded
  apply h.map_on
  intro q hq p hp heq
  exact record_eq_of_vertices_eq (emit_ids s hq).1 (emit_ids s hp).1 heq

/-- The stream contains six records per row, 35 per occurrence, 20 per column, and seven
padding records. -/
theorem emit_length (s : Sparse) :
    (emit s).length = 6 * s.r + 35 * mass s.ports + 20 * s.cols.length + 7 := by
  have hcolumns := emitColumns_length (3 * s.r) s.cols
  rw [emit_eq]
  unfold emitColumnRun
  simp only [List.length_append, emitRows_length, emitPad, List.length_cons, List.length_nil]
  rw [hcolumns.1, ports_mass_eq_list_mass]
  omega

end TDA.Simplicial.Patch
