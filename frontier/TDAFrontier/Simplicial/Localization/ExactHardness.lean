import TDA.Simplicial.Localization.Wire
import TDA.Simplicial.Localization.ExactSource
import TDAFrontier.Basic.ListCounts
import CslibFrontier.Computability.Complexity.Problems.ThreeDimensionalMatching
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Bool
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Bits
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.PrefixSums
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Prefix
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeBinaryPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeNatFrontends
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimePrimitives
import Batteries.Tactic.OpenPrivate

set_option autoImplicit false

namespace TDA.Simplicial.Localization

open Cslib.Complexity Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInPolyTime
open TDAFrontier.Basic
open scoped Matrix

open private equationValidBits sparseColumns wireRecords wireRecords_faces wireRecords_edges
  equationRowLt edgeRecords edgeRecords_asLists triangleRecords baseFaces vertexCount wireEdges
  from TDA.Simplicial.Localization.Wire
open private edgeRecords_length_each triangleRecords_length_each
  from TDA.Simplicial.Localization.Wire

/-- The right-nested binary encoding of an equation wire. -/
def encEq : EquationWire ↪ List Bool :=
  encProd encUnary (encProd (encList (encList encUnary))
    (encProd (encList encBool) encNat))

/-- The right-nested binary encoding of a cycle wire. -/
def encCycle : CycleWire ↪ List Bool :=
  encProd (encList (encList encUnary)) (encProd (encList encBool) encNat)

private def encFin (r : ℕ) : Fin r ↪ List Bool :=
  ⟨fun i => encUnary i.val, fun {_i _j} h => Fin.ext (encUnary.injective h)⟩

private theorem encFin_apply (r : ℕ) (i : Fin r) : encFin r i = encUnary i.val := rfl

private def encSparseCols (r : ℕ) : List (List (Fin r)) ↪ List Bool :=
  encList (encList (encFin r))

private theorem encSparseCols_inj (r : ℕ) : Function.Injective (encSparseCols r) :=
  (encSparseCols r).injective

private enc_structure encSparse : Patch.Sparse where
  r : encUnary,
  cols : (encSparseCols r) using (encSparseCols_inj r)

private abbrev SparseWire := ℕ × List (List ℕ)

private def encSparseWire : SparseWire ↪ List Bool :=
  encProd encUnary (encList (encList encUnary))

private def encSparseWireData (s : SparseWire) : List Bool := encSparseWire s

private abbrev ValidSparseWire :=
  {s : SparseWire // ∀ col ∈ s.2, ∀ row ∈ col, row < s.1}

private def encValidSparseWire : ValidSparseWire ↪ List Bool :=
  ⟨fun s => encSparseWireData s.1,
    fun {_s _t} h => Subtype.ext (encSparseWire.injective h)⟩

private def sparseOfValidSparseWire (s : ValidSparseWire) : Patch.Sparse :=
  ⟨s.1.1, s.1.2.attach.map fun col =>
    col.1.attach.map fun row => ⟨row.1, s.2 col.1 col.2 row.1 row.2⟩⟩

private theorem encFinList (r : ℕ) (xs : List ℕ) (hxs : ∀ x ∈ xs, x < r) :
    encList (encFin r) (xs.attach.map fun x => ⟨x.1, hxs x.1 x.2⟩) =
      encList encUnary xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      have hx : x < r := hxs x (by simp)
      have htail : ∀ y ∈ xs, y < r := by
        intro y hy
        exact hxs y (by simp [hy])
      simp only [List.attach_cons, List.map_cons, List.map_map, Function.comp_def,
        encList_cons, encFin_apply]
      rw [ih htail]

private theorem encFinCols (r : ℕ) (cols : List (List ℕ))
    (hcols : ∀ col ∈ cols, ∀ row ∈ col, row < r) :
    encList (encList (encFin r))
      (cols.attach.map fun col =>
        col.1.attach.map fun row => ⟨row.1, hcols col.1 col.2 row.1 row.2⟩) =
      encList (encList encUnary) cols := by
  induction cols with
  | nil => rfl
  | cons col cols ih =>
      have hcol : ∀ row ∈ col, row < r := hcols col (by simp)
      have htail : ∀ xs ∈ cols, ∀ row ∈ xs, row < r := by
        intro xs hxs row hrow
        exact hcols xs (by simp [hxs]) row hrow
      simp only [List.attach_cons, List.map_cons, List.map_map, Function.comp_def,
        encList_cons]
      rw [encFinList r col hcol, ih htail]

private theorem encFinVals (r : ℕ) (xs : List (Fin r)) :
    encList (encFin r) xs = encList encUnary (xs.map Fin.val) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      simp only [List.map_cons, encList_cons, encFin_apply]
      rw [ih]

private theorem encFinColsVals (r : ℕ) (cols : List (List (Fin r))) :
    encList (encList (encFin r)) cols =
      encList (encList encUnary) (cols.map fun col => col.map Fin.val) := by
  induction cols with
  | nil => rfl
  | cons col cols ih =>
      simp only [List.map_cons, encList_cons]
      rw [encFinVals r col, ih]

private theorem encSparse_ofValidSparseWire (s : ValidSparseWire) :
    encSparse (sparseOfValidSparseWire s) = encValidSparseWire s := by
  rcases s with ⟨⟨r, cols⟩, hcols⟩
  change Cslib.Encoding.delimit (encUnary r) ++
      encList (encList (encFin r))
        (cols.attach.map fun col =>
          col.1.attach.map fun row => ⟨row.1, hcols col.1 col.2 row.1 row.2⟩) =
    Cslib.Encoding.delimit (encUnary r) ++ encList (encList encUnary) cols
  congr 1
  exact encFinCols r cols hcols

private def checkedEquation (s : EquationWire) : Unit ⊕ ValidSparseWire :=
  haveI : Decidable (equationValid s) := inferInstanceAs (Decidable (equationValidBits s = true))
  if hs : equationValid s then
    Sum.inr ⟨(s.1, s.2.1), fun col hcol row hrow => equationRowLt s hs col hcol row hrow⟩
  else Sum.inl ()

private def checkedEquationWord (s : EquationWire) : List Bool :=
  if equationValidBits s then true :: encSparseWireData (s.1, s.2.1) else [false]

private def sparseOfChecked : Unit ⊕ ValidSparseWire → Patch.Sparse :=
  Sum.elim (fun _ => (⟨0, []⟩ : Patch.Sparse)) sparseOfValidSparseWire

private def sparseOfEquation (s : EquationWire) : Patch.Sparse :=
  sparseOfChecked (checkedEquation s)

private theorem sparseOfEquation_eq (s : EquationWire) (hs : equationValid s) :
    sparseOfEquation s = ⟨s.1, sparseColumns s hs⟩ := by
  simp [sparseOfEquation, sparseOfChecked, sparseOfValidSparseWire, checkedEquation,
    sparseColumns, hs]

private theorem equationValidBits_poly :
    ComputableInPolyTime equationValidBits encEq encBool := by
  polytime [equationValidBits, encEq]

private theorem checkedEquation_poly :
    ComputableInPolyTime checkedEquation encEq (encSum encUnit encValidSparseWire) := by
  have hraw : ComputableInPolyTime checkedEquationWord encEq encBits := by
    polytime [checkedEquationWord, equationValidBits, encSparseWireData, encEq]
  exact hraw.of_enc_eq fun s => by
    cases hb : equationValidBits s with
    | false =>
        simp [checkedEquation, checkedEquationWord, equationValid, hb, encSum, encUnit,
          encValidSparseWire]
    | true =>
        simp [checkedEquation, checkedEquationWord, equationValid, hb, encSum,
          encValidSparseWire, encSparseWireData]

private theorem sparseOfValidSparseWire_poly :
    ComputableInPolyTime sparseOfValidSparseWire encValidSparseWire encSparse := by
  apply ComputableInPolyTime.of_eq
  exact encSparse_ofValidSparseWire

private theorem sparseOfChecked_poly :
    ComputableInPolyTime sparseOfChecked (encSum encUnit encValidSparseWire) encSparse := by
  have hleft : ComputableInPolyTime (fun _ : Unit => (⟨0, []⟩ : Patch.Sparse))
      encUnit encSparse := by
    polytime [encSparse]
  exact ComputableInPolyTime.sumElim hleft sparseOfValidSparseWire_poly

private theorem sparseOfEquation_poly :
    ComputableInPolyTime sparseOfEquation encEq encSparse := by
  change ComputableInPolyTime (sparseOfChecked ∘ checkedEquation) encEq encSparse
  exact sparseOfChecked_poly.comp checkedEquation_poly

private def erasedB7Edge (p : ℕ × ℕ) : List ℕ :=
  if p.1 ≤ p.2 then [p.1, p.2] else [p.2, p.1]

private def erasedB7Triangle (p : ℕ × (ℕ × ℕ)) : List ℕ :=
  let (a₁, b₁) := if p.1 ≤ p.2.1 then (p.1, p.2.1) else (p.2.1, p.1)
  let (b₂, c₂) := if b₁ ≤ p.2.2 then (b₁, p.2.2) else (p.2.2, b₁)
  let (a₃, b₃) := if a₁ ≤ b₂ then (a₁, b₂) else (b₂, a₁)
  [a₃, b₃, c₂]

private abbrev B7PortParams := ℕ × (ℕ × (ℕ × ℕ))
private abbrev B7PortEdgeParams := ℕ × (ℕ × (ℕ × (ℕ × (ℕ × ℕ))))
private abbrev B7StripParams := ℕ × (ℕ × (ℕ × (ℕ × (ℕ × (ℕ × ℕ)))))

private def erasedB7PortEdge (p : B7PortEdgeParams) : List ℕ :=
  let base := p.1
  let k := p.2.1
  let s := p.2.2.1
  let row := p.2.2.2.1
  let q := p.2.2.2.2.1
  let t := p.2.2.2.2.2
  let next := if t = 2 then 0 else t + 1
  if q = 0 then erasedB7Edge (base + k + 5 + 3 * s + t, base + k + 5 + 3 * s + next)
  else if q = 1 then erasedB7Edge
      ((if t = 0 then base else if t = 1 then base + 2 + s else base + 3 + s),
        base + k + 5 + 3 * s + t)
  else if q = 2 then erasedB7Edge
      ((if t = 0 then base else if t = 1 then base + 2 + s else base + 3 + s),
        base + k + 5 + 3 * s + next)
  else if q = 3 then erasedB7Edge
      (base + k + 5 + 3 * s + t, 3 * row + t)
  else erasedB7Edge (base + k + 5 + 3 * s + t, 3 * row + next)

private def erasedB7StripArgs (p : B7StripParams) : ℕ × (ℕ × ℕ) :=
  let base := p.1
  let k := p.2.1
  let s := p.2.2.1
  let row := p.2.2.2.1
  let stage := p.2.2.2.2.1
  let shape := p.2.2.2.2.2.1
  let t := p.2.2.2.2.2.2
  let next := if t = 2 then 0 else t + 1
  let gap (i : ℕ) := if i = 0 then base else if i = 1 then base + 2 + s else base + 3 + s
  let collar (i : ℕ) := base + k + 5 + 3 * s + i
  let rowId (i : ℕ) := 3 * row + i
  let a := if stage = 0 then gap t else collar t
  let aNext := if stage = 0 then gap next else collar next
  let b := if stage = 0 then collar t else rowId t
  let bNext := if stage = 0 then collar next else rowId next
  if shape = 0 then (a, (aNext, bNext)) else (a, (b, bNext))

private def erasedB7StripTriangle (p : B7StripParams) : List ℕ :=
  erasedB7Triangle (erasedB7StripArgs p)

private def erasedB7ColumnPort (p : B7PortParams) : List (List ℕ) :=
  let base := p.1
  let k := p.2.1
  let s := p.2.2.1
  let row := p.2.2.2
  let privateVertices := (List.range 3).map fun t => [base + k + 5 + 3 * s + t]
  let portEdges := (List.range 5).flatMap fun q =>
    (List.range 3).map fun t => erasedB7PortEdge (base, (k, (s, (row, (q, t)))))
  let stripTriangles := (List.range 2).flatMap fun stage =>
    (List.range 2).flatMap fun shape =>
      (List.range 3).map fun t =>
        erasedB7StripTriangle (base, (k, (s, (row, (stage, (shape, t))))))
  privateVertices ++ portEdges ++ stripTriangles

private def erasedB7ColumnPortsFrom (p : ℕ × (ℕ × (ℕ × List ℕ))) : List (List ℕ) :=
  (p.2.2.2.zipIdx).flatMap fun q =>
    erasedB7ColumnPort (p.1, (p.2.1, (p.2.2.1 + q.2, q.1)))

private def erasedB7ColumnPorts (p : ℕ × (ℕ × List ℕ)) : List (List ℕ) :=
  erasedB7ColumnPortsFrom (p.1, (p.2.1, (0, p.2.2)))

private def erasedB7Column (p : ℕ × List ℕ) : List (List ℕ) :=
  let base := p.1
  let rows := p.2
  let k := rows.length
  let rimNext (i : ℕ) := if i = k + 2 then 0 else i + 1
  let rimId (i : ℕ) := base + 2 + i
  let shellVertices := [[base], [base + 1]] ++
    (List.range (k + 3)).map fun i => [rimId i]
  let rimEdges := (List.range (k + 3)).map fun i => erasedB7Edge (rimId i, rimId (rimNext i))
  let topEdges := (List.range (k + 3)).map fun i => erasedB7Edge (base, rimId i)
  let bottomEdges := (List.range (k + 3)).map fun i => erasedB7Edge (base + 1, rimId i)
  let shellEdges := rimEdges ++ topEdges ++ bottomEdges
  let bottomTriangles := (List.range (k + 3)).map fun i =>
    erasedB7Triangle (base + 1, (rimId i, rimId (rimNext i)))
  let topTriangles := (List.range 3).map fun i =>
    let gap := k + i
    erasedB7Triangle (base, (rimId gap, rimId (rimNext gap)))
  let shellTriangles := bottomTriangles ++ topTriangles
  shellVertices ++ shellEdges ++ shellTriangles ++ erasedB7ColumnPorts (base, (k, rows))

private def erasedB7Rows (s : SparseWire) : List (List ℕ) :=
  (List.range s.1).flatMap fun i =>
    [[3 * i], [3 * i + 1], [3 * i + 2], [3 * i, 3 * i + 1],
      [3 * i + 1, 3 * i + 2], [3 * i, 3 * i + 2]]

private def columnWidth (rows : List ℕ) : ℕ := 4 * rows.length + 5

private def columnWidths (s : SparseWire) : List ℕ :=
  s.2.map columnWidth

private def columnOffsets (p : ℕ × List (List ℕ)) : List ℕ :=
  (p.2.map columnWidth).partialSums.dropLast.map (p.1 + ·)

private def columnBases (s : SparseWire) : List ℕ :=
  columnOffsets (3 * s.1, s.2)

private def columnPairs (p : ℕ × List (List ℕ)) : List (ℕ × List ℕ) :=
  (columnOffsets p).zip p.2

private def erasedB7ColumnsAt (p : ℕ × List (List ℕ)) : List (List ℕ) :=
  (columnPairs p).flatMap fun q => erasedB7Column (q.1, q.2)

private def erasedB7ColumnRun (s : SparseWire) : List (List ℕ) × ℕ :=
  (erasedB7ColumnsAt (3 * s.1, s.2),
    3 * s.1 + (columnWidths s).sum)

private def erasedB7Pad (base : ℕ) : List (List ℕ) :=
  [[base], [base + 1], [base + 2], [base, base + 1], [base, base + 2],
    [base + 1, base + 2], [base, base + 1, base + 2]]

private def erasedB7SkeletonWire (s : SparseWire) : List (List ℕ) :=
  erasedB7Rows s ++ (erasedB7ColumnRun s).1 ++ erasedB7Pad (erasedB7ColumnRun s).2

private def wireOfSparse (s : Patch.Sparse) : SparseWire :=
  (s.r, s.cols.map fun rows => rows.map Fin.val)

private def erasedB7Skeleton (s : Patch.Sparse) : List (List ℕ) :=
  erasedB7SkeletonWire (wireOfSparse s)

private theorem erasedB7Edge_eq (a b : ℕ) :
    erasedB7Edge (a, b) = (Patch.edgeRecord a b).ids := by
  unfold erasedB7Edge Patch.edgeRecord Patch.Record.ids
  split_ifs <;> rfl

private theorem erasedB7Triangle_eq (a b c : ℕ) :
    erasedB7Triangle (a, (b, c)) = (Patch.triangleRecord a b c).ids := rfl

private theorem erasedB7PortEdge_eq {r : ℕ} (base k s : ℕ) (row : Fin r) (q t : ℕ) :
    erasedB7PortEdge (base, (k, (s, (row.val, (q, t))))) =
      (Patch.portEdgeRecord base k s row q t).ids := by
  simp only [erasedB7PortEdge, Patch.portEdgeRecord, Patch.nextThree, Patch.collarId,
    Patch.gapId, Patch.rowId, erasedB7Edge_eq, Patch.Record.ids]
  split_ifs <;> rfl

private theorem erasedB7StripTriangle_eq {r : ℕ} (base k s : ℕ) (row : Fin r)
    (stage shape t : ℕ) :
    erasedB7StripTriangle (base, (k, (s, (row.val, (stage, (shape, t)))))) =
      (Patch.stripTriangleRecord base k s row stage shape t).ids := by
  unfold erasedB7StripTriangle
  rw [erasedB7Triangle_eq]
  by_cases hshape : shape = 0
  · simp [erasedB7StripArgs, Patch.stripTriangleRecord, Patch.nextThree,
      Patch.collarId, Patch.gapId, Patch.rowId, hshape]
    rfl
  · simp [erasedB7StripArgs, Patch.stripTriangleRecord, Patch.nextThree,
      Patch.collarId, Patch.gapId, Patch.rowId, hshape]

private theorem erasedB7ColumnPort_eq {r : ℕ} (base k s : ℕ) (row : Fin r) :
    erasedB7ColumnPort (base, (k, (s, row.val))) =
      (Patch.emitColumnPort base k s row).map Patch.Record.ids := by
  simp [erasedB7ColumnPort, Patch.emitColumnPort, erasedB7PortEdge_eq,
    erasedB7StripTriangle_eq, Patch.collarId, List.map_flatMap, List.map_map,
    Function.comp_def, Patch.Record.ids]

private theorem zipIdx_start_eq {α : Type} (xs : List α) (start : ℕ) :
    xs.zipIdx start = xs.zipIdx.map fun p => (p.1, start + p.2) := by
  have h := List.map_snd_add_zipIdx_eq_zipIdx (l := xs) (n := start) (k := 0)
  simp only [Nat.add_zero] at h
  rw [← h]
  apply List.map_congr_left
  intro p hp
  simp [Prod.map, Nat.add_comm]

private theorem erasedB7ColumnPortsFrom_eq {r : ℕ} (base k start : ℕ)
    (rows : List (Fin r)) :
    erasedB7ColumnPortsFrom (base, (k, (start, rows.map Fin.val))) =
      (Patch.emitColumnPorts base k start rows).map Patch.Record.ids := by
  induction rows generalizing start with
  | nil => simp [erasedB7ColumnPortsFrom, Patch.emitColumnPorts]
  | cons row rows ih =>
      simp only [erasedB7ColumnPortsFrom, List.map_cons, List.zipIdx_cons,
        List.flatMap_cons, Patch.emitColumnPorts, List.map_append, Nat.zero_add]
      rw [zipIdx_start_eq (rows.map Fin.val) 1]
      have hhead :
          erasedB7ColumnPort (base, (k, (start, row.val))) =
            (Patch.emitColumnPort base k start row).map Patch.Record.ids :=
        erasedB7ColumnPort_eq base k start row
      have htail :
          List.flatMap
              (fun q => erasedB7ColumnPort (base, (k, (start + q.2, q.1))))
              ((rows.map Fin.val).zipIdx.map fun p => (p.1, 1 + p.2)) =
            (Patch.emitColumnPorts base k (start + 1) rows).map Patch.Record.ids := by
        calc
          _ = (rows.map Fin.val).zipIdx.flatMap
                (fun q => erasedB7ColumnPort (base, (k, (start + (1 + q.2), q.1)))) := by
              simp only [List.flatMap_map]
          _ = (rows.map Fin.val).zipIdx.flatMap
                (fun q => erasedB7ColumnPort (base, (k, (start + 1 + q.2, q.1)))) := by
              apply List.flatMap_congr
              intro q hq
              exact congrArg (fun n => erasedB7ColumnPort (base, (k, (n, q.1)))) (by omega)
          _ = (Patch.emitColumnPorts base k (start + 1) rows).map Patch.Record.ids := by
              simpa [erasedB7ColumnPortsFrom] using ih (start + 1)
      simp only [Nat.add_zero]
      rw [hhead, htail]

private theorem erasedB7ColumnPorts_eq {r : ℕ} (base k : ℕ) (rows : List (Fin r)) :
    erasedB7ColumnPorts (base, (k, rows.map Fin.val)) =
      (Patch.emitColumnPorts base k 0 rows).map Patch.Record.ids := by
  simpa [erasedB7ColumnPorts] using erasedB7ColumnPortsFrom_eq base k 0 rows

private theorem erasedB7Column_eq {r : ℕ} (base : ℕ) (rows : List (Fin r)) :
    erasedB7Column (base, rows.map Fin.val) =
      (Patch.emitColumn base rows.length rows rfl).map Patch.Record.ids := by
  simp [erasedB7Column, Patch.emitColumn, Patch.emitColumnShellVertices,
    Patch.emitColumnShellEdges, Patch.emitColumnShellTriangles, Patch.rimNext,
    Patch.rimId, erasedB7ColumnPorts_eq, erasedB7Edge_eq, erasedB7Triangle_eq,
    Patch.Record.ids, List.map_append, List.map_map, Function.comp_def]

private theorem dropLast_map_eq {α β : Type} (f : α → β) (xs : List α) :
    (xs.map f).dropLast = xs.dropLast.map f := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      cases xs with
      | nil => rfl
      | cons y ys =>
          simp only [List.dropLast_cons_cons, List.map_cons]
          exact congrArg (fun zs => f x :: zs) ih

private theorem columnOffsets_cons (base : ℕ) (rows : List ℕ) (cols : List (List ℕ)) :
    columnOffsets (base, rows :: cols) = base :: columnOffsets (base + columnWidth rows, cols) := by
  have hne : (cols.map columnWidth).partialSums ≠ [] := List.partialSums_ne_nil
  simp only [columnOffsets, List.map_cons, List.partialSums_cons]
  rw [show (0 :: (cols.map columnWidth).partialSums.map (columnWidth rows + ·)).dropLast =
      0 :: (cols.map columnWidth).partialSums.dropLast.map (columnWidth rows + ·) by
    cases h : (cols.map columnWidth).partialSums with
    | nil => exact False.elim (hne h)
    | cons head tail =>
      cases tail with
      | nil => rfl
      | cons next tail =>
          calc
            (0 :: (head :: next :: tail).map (columnWidth rows + ·)).dropLast =
                0 :: ((head :: next :: tail).map (columnWidth rows + ·)).dropLast := rfl
            _ = 0 :: (head :: next :: tail).dropLast.map (columnWidth rows + ·) :=
              congrArg (fun xs => 0 :: xs) <| dropLast_map_eq (columnWidth rows + ·)
                (head :: next :: tail)]
  simp [List.map_map, Function.comp_def, Nat.add_assoc]

private theorem erasedB7ColumnsAt_cons (base : ℕ) (rows : List ℕ)
    (cols : List (List ℕ)) :
    erasedB7ColumnsAt (base, rows :: cols) =
      erasedB7Column (base, rows) ++ erasedB7ColumnsAt (base + columnWidth rows, cols) := by
  simp [erasedB7ColumnsAt, columnPairs, columnOffsets_cons]

private theorem erasedB7ColumnsAt_eq {r : ℕ} (base : ℕ) (cols : List (List (Fin r))) :
    erasedB7ColumnsAt (base, cols.map fun rows => rows.map Fin.val) =
      (Patch.emitColumns base cols).1.map Patch.Record.ids := by
  induction cols generalizing base with
  | nil => simp [erasedB7ColumnsAt, columnPairs, columnOffsets,
      Patch.emitColumns]
  | cons rows cols ih =>
      simp only [List.map_cons]
      rw [erasedB7ColumnsAt_cons, Patch.emitColumns_cons]
      simp only [List.map_append]
      have htail :
          erasedB7ColumnsAt (base + columnWidth (rows.map Fin.val),
            cols.map fun xs => xs.map Fin.val) =
            (Patch.emitColumns (base + 4 * rows.length + 5) cols).1.map Patch.Record.ids := by
        have hbase : base + columnWidth (rows.map Fin.val) = base + 4 * rows.length + 5 := by
          simp [columnWidth, List.length_map]
          omega
        simpa only [hbase] using ih (base + columnWidth (rows.map Fin.val))
      rw [erasedB7Column_eq, htail]

private theorem emittedColumnEnd_eq {r : ℕ} (base : ℕ) (cols : List (List (Fin r))) :
    base + (cols.map fun rows => 4 * rows.length + 5).sum =
      (Patch.emitColumns base cols).2 := by
  induction cols generalizing base with
  | nil => simp [Patch.emitColumns]
  | cons rows cols ih =>
      calc
        base + (4 * rows.length + 5 + (cols.map fun xs => 4 * xs.length + 5).sum) =
            (base + (4 * rows.length + 5)) + (cols.map fun xs => 4 * xs.length + 5).sum := by omega
        _ = (Patch.emitColumns (base + 4 * rows.length + 5) cols).2 := ih _

private theorem erasedB7ColumnRun_eq (s : Patch.Sparse) :
    erasedB7ColumnRun (wireOfSparse s) =
      ((Patch.emitColumnRun s).1.map Patch.Record.ids, (Patch.emitColumnRun s).2) := by
  apply Prod.ext
  · simpa [erasedB7ColumnRun, wireOfSparse, Patch.emitColumnRun] using
      erasedB7ColumnsAt_eq (3 * s.r) s.cols
  · simpa [erasedB7ColumnRun, columnWidths, columnWidth, wireOfSparse,
      Patch.emitColumnRun, List.length_map, List.map_map, Function.comp_def] using
        emittedColumnEnd_eq (3 * s.r) s.cols

private theorem erasedB7Rows_eq (s : Patch.Sparse) :
    erasedB7Rows (wireOfSparse s) = (Patch.emitRows s.r).map Patch.Record.ids := by
  simp [erasedB7Rows, wireOfSparse, Patch.emitRows, Patch.emitRowBlock,
    Patch.rowId, Patch.edgeRecord, Patch.Record.ids, List.map_flatMap]

private theorem erasedB7Pad_eq (base : ℕ) :
    erasedB7Pad base = (Patch.emitPad base).map Patch.Record.ids := by
  simp [erasedB7Pad, Patch.emitPad, Patch.edgeRecord, Patch.triangleRecord,
    Patch.Record.ids]

private theorem erasedB7Skeleton_eq (s : Patch.Sparse) :
    erasedB7Skeleton s = (Patch.emit s).map Patch.Record.ids := by
  unfold erasedB7Skeleton erasedB7SkeletonWire
  rw [erasedB7Rows_eq, erasedB7ColumnRun_eq]
  simp [erasedB7Pad_eq, Patch.emit, List.map_append]

private theorem erasedB7Rows_poly :
    ComputableInPolyTime erasedB7Rows encSparseWire (encList (encList encUnary)) := by
  polytime [erasedB7Rows]

private theorem erasedB7Edge_poly :
    ComputableInPolyTime erasedB7Edge (encProd encUnary encUnary) (encList encUnary) := by
  polytime [erasedB7Edge]

private theorem erasedB7Triangle_poly :
    ComputableInPolyTime erasedB7Triangle
      (encProd encUnary (encProd encUnary encUnary)) (encList encUnary) := by
  polytime [erasedB7Triangle]

attribute [local fun_prop] erasedB7Edge_poly erasedB7Triangle_poly

private theorem erasedB7PortEdge_poly :
    ComputableInPolyTime erasedB7PortEdge
      (encProd encUnary (encProd encUnary (encProd encUnary
        (encProd encUnary (encProd encUnary encUnary))))) (encList encUnary) := by
  polytime [erasedB7PortEdge, erasedB7Edge]

attribute [local fun_prop] erasedB7PortEdge_poly

private theorem erasedB7StripTriangle_poly :
    ComputableInPolyTime erasedB7StripTriangle
      (encProd encUnary (encProd encUnary (encProd encUnary
        (encProd encUnary (encProd encUnary (encProd encUnary encUnary))))))
      (encList encUnary) := by
  exact erasedB7Triangle_poly.comp (by polytime [erasedB7StripArgs])

attribute [local fun_prop] erasedB7StripTriangle_poly

private theorem erasedB7ColumnPort_poly :
    ComputableInPolyTime erasedB7ColumnPort
      (encProd encUnary (encProd encUnary (encProd encUnary encUnary)))
      (encList (encList encUnary)) := by
  polytime [erasedB7ColumnPort]

attribute [local fun_prop] erasedB7ColumnPort_poly

private theorem erasedB7ColumnPortsFrom_poly :
    ComputableInPolyTime erasedB7ColumnPortsFrom
      (encProd encUnary (encProd encUnary (encProd encUnary (encList encUnary))))
      (encList (encList encUnary)) := by
  polytime [erasedB7ColumnPortsFrom]

attribute [local fun_prop] erasedB7ColumnPortsFrom_poly

private theorem erasedB7ColumnPorts_poly :
    ComputableInPolyTime erasedB7ColumnPorts
      (encProd encUnary (encProd encUnary (encList encUnary)))
      (encList (encList encUnary)) := by
  polytime [erasedB7ColumnPorts]

attribute [local fun_prop] erasedB7ColumnPorts_poly

private theorem erasedB7Column_poly :
    ComputableInPolyTime erasedB7Column (encProd encUnary (encList encUnary))
      (encList (encList encUnary)) := by
  polytime [erasedB7Column, erasedB7ColumnPorts]

attribute [local fun_prop] erasedB7Column_poly

private theorem columnWidth_poly :
    ComputableInPolyTime columnWidth (encList encUnary) encUnary := by
  polytime [columnWidth]

attribute [local fun_prop] columnWidth_poly

private theorem columnWidths_poly :
    ComputableInPolyTime columnWidths encSparseWire (encList encUnary) := by
  exact (ComputableInPolyTime.map columnWidth_poly).comp
    (ComputableInPolyTime.snd encUnary (encList (encList encUnary)))

attribute [local fun_prop] columnWidths_poly

private theorem columnOffsets_poly :
    ComputableInPolyTime columnOffsets
      (encProd encUnary (encList (encList encUnary))) (encList encUnary) := by
  polytime [columnOffsets, columnWidth]

attribute [local fun_prop] columnOffsets_poly

private theorem columnBases_poly :
    ComputableInPolyTime columnBases encSparseWire (encList encUnary) := by
  polytime [columnBases]

attribute [local fun_prop] columnBases_poly

private theorem erasedB7ColumnsAt_poly :
    ComputableInPolyTime erasedB7ColumnsAt
      (encProd encUnary (encList (encList encUnary))) (encList (encList encUnary)) := by
  have hpairs : ComputableInPolyTime columnPairs
      (encProd encUnary (encList (encList encUnary)))
      (encList (encProd encUnary (encList encUnary))) := by
    polytime [columnPairs]
  have hbody : ComputableInPolyTime
      (fun q : (ℕ × List (List ℕ)) × (ℕ × List ℕ) => erasedB7Column q.2)
      (encProd (encProd encUnary (encList (encList encUnary)))
        (encProd encUnary (encList encUnary))) (encList (encList encUnary)) := by
    exact erasedB7Column_poly.comp
      (ComputableInPolyTime.snd (encProd encUnary (encList (encList encUnary)))
        (encProd encUnary (encList encUnary)))
  exact ComputableInPolyTime.flatMapWithInput hpairs hbody

attribute [local fun_prop] erasedB7ColumnsAt_poly

private theorem erasedB7ColumnRun_poly :
    ComputableInPolyTime erasedB7ColumnRun encSparseWire
      (encProd (encList (encList encUnary)) encUnary) := by
  polytime [erasedB7ColumnRun]

attribute [local fun_prop] erasedB7ColumnRun_poly

private theorem erasedB7Pad_poly :
    ComputableInPolyTime erasedB7Pad encUnary (encList (encList encUnary)) := by
  polytime [erasedB7Pad]

attribute [local fun_prop] erasedB7Rows_poly erasedB7ColumnRun_poly erasedB7Pad_poly
  columnBases_poly

private theorem patchEmitWire_poly :
    ComputableInPolyTime erasedB7SkeletonWire encSparseWire (encList (encList encUnary)) := by
  polytime [erasedB7SkeletonWire]

private theorem patchEmit_poly :
    ComputableInPolyTime erasedB7Skeleton encSparse (encList (encList encUnary)) := by
  have hwire : ComputableInPolyTime wireOfSparse encSparse encSparseWire := by
    apply ComputableInPolyTime.of_eq
    intro s
    -- The dependent finite encoding stores each index in the same unary word.
    cases s with
    | mk r cols =>
      rw [encSparse_apply]
      simp only [wireOfSparse, encSparseWire, encProd_apply, encSparseFields,
        encSparseCols]
      simp only [encBits_apply]
      rw [encFinColsVals]
  exact (by
    change ComputableInPolyTime (erasedB7SkeletonWire ∘ wireOfSparse) encSparse
      (encList (encList encUnary))
    exact patchEmitWire_poly.comp hwire)

private def wireTriangles (w : List (List ℕ) × List Bool × ℕ) : List (List ℕ) :=
  w.1.filter fun q => q.length == 3

private theorem wireRecords_triangles (P : Patch.Sparse) (target : List Bool) (k : ℕ) :
    wireTriangles (wireRecords P target k) = triangleRecords P := by
  have hv : List.filter (fun q : List ℕ => q.length == 3)
      ((List.range (vertexCount P)).map fun v => [v]) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro q hq
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp hq
    simp
  have he : List.filter (fun q : List ℕ => q.length == 3) (edgeRecords P) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro q hq
    simp [edgeRecords_length_each P q hq]
  have ht : List.filter (fun q : List ℕ => q.length == 3) (triangleRecords P) =
      triangleRecords P := by
    apply List.filter_eq_self.mpr
    intro q hq
    simp [triangleRecords_length_each P q hq]
  rw [wireTriangles, wireRecords_faces, List.filter_append, List.filter_append, hv, he, ht]
  simp

private def tripleInRange (q : ℕ) (t : ThreeDMTriple) : Bool :=
  decide (t.w < q) && decide (t.x < q) && decide (t.y < q)

private def candidatesInRange (inst : ThreeDMInstance) : Bool :=
  inst.triples.all (tripleInRange inst.size)

private theorem candidatesInRange_iff (inst : ThreeDMInstance) :
    candidatesInRange inst = true ↔
      ∀ t ∈ inst.triples, t.w < inst.size ∧ t.x < inst.size ∧ t.y < inst.size := by
  simp [candidatesInRange, tripleInRange, List.all_eq_true, Bool.and_eq_true,
    decide_eq_true_eq, and_assoc]

private def coordinateEquivModel (q : ℕ) :
    (Fin 3 × Fin q) × Fin (q + 1) ≃ Fin (3 * q * (q + 1)) :=
  (Equiv.prodCongr finProdFinEquiv (Equiv.refl _)).trans finProdFinEquiv

private def rowEquivModel (q m : ℕ) :
    ((Fin 3 × Fin q) × Fin (q + 1)) ⊕ Fin m ≃ Fin (3 * q * (q + 1) + m) :=
  (Equiv.sumCongr (coordinateEquivModel q) (Equiv.refl _)).trans finSumFinEquiv

@[simp] private theorem finCast_val {n m : ℕ} (h : n = m) (i : Fin n) :
    (Fin.cast h i).val = i.val := by
  cases h
  rfl

private def rowCastEquiv (q m : ℕ) :
    Fin (3 * q * (q + 1) + m) ≃ Fin (rows q m) :=
  finCongr (by simp [rows])

@[simp] private theorem rowCastEquiv_val (q m : ℕ) (i : Fin (3 * q * (q + 1) + m)) :
    (rowCastEquiv q m i).val = i.val := by
  exact finCongr_apply_coe (by simp [rows]) i

private theorem rowEquivModel_selector_val (q m : ℕ) (j : Fin m) :
    (rowEquivModel q m (Sum.inr j)).val = 3 * q * (q + 1) + j.val := by
  rfl

@[simp] private theorem rhs_eq_one_iff (q m : ℕ) (i : Fin (rows q m)) :
    rhs q m i = 1 ↔ i.val < 3 * q * (q + 1) := by
  unfold rhs
  change (match (rowEquivModel q m).symm i with
    | Sum.inl _ => (1 : F)
    | Sum.inr _ => 0) = 1 ↔ i.val < 3 * q * (q + 1)
  refine Fin.addCases ?_ ?_ i
  · intro j
    simp [rowEquivModel, coordinateEquivModel, rows]
  · intro j
    simp [rowEquivModel, coordinateEquivModel, rows]

private def coordinateRows (q a p : ℕ) : List ℕ :=
  (List.range (q + 1)).map fun t => (p * q + a) * (q + 1) + t

private def coordinateCopiesModel (q m : ℕ) (p : Fin 3) (a : Fin q) :
    List (Fin (rows q m)) :=
  (List.finRange (q + 1)).map fun t =>
    rowCastEquiv q m (rowEquivModel q m (Sum.inl ((p, a), t)))

private theorem coordinateCopiesModel_val (q m : ℕ) (p : Fin 3) (a : Fin q) :
    (coordinateCopiesModel q m p a).map Fin.val = coordinateRows q a.val p.val := by
  apply List.ext_getElem
  · simp [coordinateCopiesModel, coordinateRows, List.length_finRange]
  · intro i hi₁ hi₂
    simp only [coordinateCopiesModel, List.getElem_map, List.getElem_finRange,
      Fin.cast_mk]
    rw [rowCastEquiv_val]
    simp [coordinateRows, rowEquivModel, coordinateEquivModel, finProdFinEquiv]
    ac_rfl

private def rawColumn (q : ℕ) (entry : ThreeDMTriple × ℕ) : List ℕ :=
  coordinateRows q entry.1.w 0 ++ coordinateRows q entry.1.x 1 ++
    coordinateRows q entry.1.y 2 ++ [3 * q * (q + 1) + entry.2]

private def rawValidWire (inst : ThreeDMInstance) : EquationWire :=
  let q := inst.size
  let m := inst.triples.length
  let coordinates := 3 * q * (q + 1)
  (coordinates + m, inst.triples.zipIdx.map (rawColumn q),
    (List.range (coordinates + m)).map fun i => decide (i < coordinates), q)

private theorem systemColumn_raw (q : ℕ) (T : List (Fin q × Fin q × Fin q))
    (j : Fin T.length) :
    ((system q T).rows j).map Fin.val =
      rawColumn q (⟨(T.get j).1.val, (T.get j).2.1.val, (T.get j).2.2.val⟩, j.val) := by
  change ((coordinateCopiesModel q T.length 0 (T.get j).1 ++
      coordinateCopiesModel q T.length 1 (T.get j).2.1 ++
        coordinateCopiesModel q T.length 2 (T.get j).2.2 ++
          [rowCastEquiv q T.length (rowEquivModel q T.length (Sum.inr j))]).map Fin.val) = _
  simp only [List.map_append, coordinateCopiesModel_val, List.map_singleton]
  have hlast :
      (rowCastEquiv q T.length (rowEquivModel q T.length (Sum.inr j))).val =
        3 * q * (q + 1) + j.val := by
    calc
      _ = (rowEquivModel q T.length (Sum.inr j)).val := rowCastEquiv_val _ _ _
      _ = 3 * q * (q + 1) + j.val := rowEquivModel_selector_val q T.length j
  rw [hlast]
  rfl

private def rejectedWire (q : ℕ) : EquationWire :=
  (q + 1, [], List.replicate (q + 1) true, q)

private def finiteTripleAt (inst : ThreeDMInstance)
    (hbound : ∀ t ∈ inst.triples,
      t.w < inst.size ∧ t.x < inst.size ∧ t.y < inst.size)
    (i : Fin inst.triples.length) : Fin inst.size × Fin inst.size × Fin inst.size :=
  let t := inst.triples.get i
  (⟨t.w, (hbound t (List.get_mem ..)).1⟩,
    ⟨t.x, (hbound t (List.get_mem ..)).2.1⟩,
    ⟨t.y, (hbound t (List.get_mem ..)).2.2⟩)

private def finiteTriples (inst : ThreeDMInstance)
    (hbound : ∀ t ∈ inst.triples,
      t.w < inst.size ∧ t.x < inst.size ∧ t.y < inst.size) :
    List (Fin inst.size × Fin inst.size × Fin inst.size) :=
  List.ofFn (finiteTripleAt inst hbound)

private def toFiniteIndex (inst : ThreeDMInstance)
    (hbound : ∀ t ∈ inst.triples,
      t.w < inst.size ∧ t.x < inst.size ∧ t.y < inst.size)
    (i : Fin inst.triples.length) : Fin (finiteTriples inst hbound).length :=
  Fin.cast (by simp [finiteTriples]) i

private def toSourceIndex (inst : ThreeDMInstance)
    (hbound : ∀ t ∈ inst.triples,
      t.w < inst.size ∧ t.x < inst.size ∧ t.y < inst.size)
    (i : Fin (finiteTriples inst hbound).length) : Fin inst.triples.length :=
  Fin.cast (by simp [finiteTriples]) i

private theorem toSourceIndex_toFiniteIndex (inst : ThreeDMInstance)
    (hbound : ∀ t ∈ inst.triples,
      t.w < inst.size ∧ t.x < inst.size ∧ t.y < inst.size)
    (i : Fin inst.triples.length) :
    toSourceIndex inst hbound (toFiniteIndex inst hbound i) = i := by
  apply Fin.ext
  rfl

private theorem finiteTriples_get (inst : ThreeDMInstance)
    (hbound : ∀ t ∈ inst.triples,
      t.w < inst.size ∧ t.x < inst.size ∧ t.y < inst.size)
    (i : Fin (finiteTriples inst hbound).length) :
    (finiteTriples inst hbound).get i = finiteTripleAt inst hbound (toSourceIndex inst hbound i) := by
  simpa [finiteTriples, toSourceIndex] using
    (List.get_ofFn (finiteTripleAt inst hbound) i)

private theorem finiteTriples_w_val (inst : ThreeDMInstance)
    (hbound : ∀ t ∈ inst.triples,
      t.w < inst.size ∧ t.x < inst.size ∧ t.y < inst.size)
    (i : Fin (finiteTriples inst hbound).length) :
    ((finiteTriples inst hbound).get i).1.val =
      (inst.triples.get (toSourceIndex inst hbound i)).w := by
  rw [finiteTriples_get]
  rfl

private theorem finiteTriples_x_val (inst : ThreeDMInstance)
    (hbound : ∀ t ∈ inst.triples,
      t.w < inst.size ∧ t.x < inst.size ∧ t.y < inst.size)
    (i : Fin (finiteTriples inst hbound).length) :
    ((finiteTriples inst hbound).get i).2.1.val =
      (inst.triples.get (toSourceIndex inst hbound i)).x := by
  rw [finiteTriples_get]
  rfl

private theorem finiteTriples_y_val (inst : ThreeDMInstance)
    (hbound : ∀ t ∈ inst.triples,
      t.w < inst.size ∧ t.x < inst.size ∧ t.y < inst.size)
    (i : Fin (finiteTriples inst hbound).length) :
    ((finiteTriples inst hbound).get i).2.2.val =
      (inst.triples.get (toSourceIndex inst hbound i)).y := by
  rw [finiteTriples_get]
  rfl

private def h6Wire (q : ℕ) (T : List (Fin q × Fin q × Fin q)) : EquationWire :=
  let P := system q T
  (rows q T.length,
    (List.finRange T.length).map fun j => (P.rows j).map Fin.val,
    List.ofFn fun i : Fin (rows q T.length) => decide (rhs q T.length i = 1),
    q)

private theorem rhsBits_eq_range (q m : ℕ) :
    List.ofFn (fun i : Fin (rows q m) => decide (rhs q m i = 1)) =
      (List.range (rows q m)).map (fun i => decide (i < 3 * q * (q + 1))) := by
  apply List.ext_getElem
  · simp
  · intro i hi₁ hi₂
    simp only [List.getElem_ofFn, List.getElem_map, List.getElem_range]
    have hir : i < rows q m := by simpa [rows] using hi₂
    have hiff := rhs_eq_one_iff q m ⟨i, hir⟩
    by_cases hp : rhs q m ⟨i, hir⟩ = 1
    · have hq := hiff.mp hp
      simp [hp, hq]
    · have hq : ¬ i < 3 * q * (q + 1) := fun h => hp (hiff.mpr h)
      simp [hp, hq]

private theorem h6Columns_eq_raw (inst : ThreeDMInstance)
    (hbound : ∀ t ∈ inst.triples,
      t.w < inst.size ∧ t.x < inst.size ∧ t.y < inst.size) :
    (List.finRange (finiteTriples inst hbound).length).map
      (fun j => ((system inst.size (finiteTriples inst hbound)).rows j).map Fin.val) =
      inst.triples.zipIdx.map (rawColumn inst.size) := by
  apply List.ext_getElem
  · simp [finiteTriples]
  · intro i hleft hright
    have hi : i < inst.triples.length := by simpa [finiteTriples] using hleft
    let j : Fin (finiteTriples inst hbound).length :=
      ⟨i, by simpa [finiteTriples] using hleft⟩
    have hsource : toSourceIndex inst hbound j = (⟨i, hi⟩ : Fin inst.triples.length) := by
      apply Fin.ext
      rfl
    simp only [List.getElem_map, List.getElem_finRange, Fin.cast_mk, List.getElem_zipIdx]
    rw [systemColumn_raw]
    have hget : (finiteTriples inst hbound).get j =
        finiteTripleAt inst hbound (⟨i, hi⟩ : Fin inst.triples.length) := by
      rw [finiteTriples_get, hsource]
    rw [hget]
    apply congrArg (rawColumn inst.size)
    apply Prod.ext
    · apply ThreeDMTriple.ext
      · simp [finiteTripleAt]
      · simp [finiteTripleAt]
      · simp [finiteTripleAt]
    · simp

/-- Serialize a 3DM instance to H6's equation system, rejecting any instance with an
out-of-range candidate coordinate. Candidate occurrences retain their input order and
multiplicity. -/
def systemOfDM (inst : ThreeDMInstance) : EquationWire :=
  if h : candidatesInRange inst = true then
    h6Wire inst.size (finiteTriples inst ((candidatesInRange_iff inst).mp h))
  else rejectedWire inst.size

private def rawSystemOfDM (inst : ThreeDMInstance) : EquationWire :=
  if candidatesInRange inst = true then rawValidWire inst else rejectedWire inst.size

private theorem h6Wire_eq_rawValid (inst : ThreeDMInstance)
    (hbound : ∀ t ∈ inst.triples,
      t.w < inst.size ∧ t.x < inst.size ∧ t.y < inst.size) :
    h6Wire inst.size (finiteTriples inst hbound) = rawValidWire inst := by
  have hlen : (finiteTriples inst hbound).length = inst.triples.length := by
    simp [finiteTriples]
  apply Prod.ext
  · simp [h6Wire, rawValidWire, rows, finiteTriples]
  · apply Prod.ext
    · exact h6Columns_eq_raw inst hbound
    · apply Prod.ext
      · simpa [h6Wire, rawValidWire, rows, hlen] using
          rhsBits_eq_range inst.size (finiteTriples inst hbound).length
      · rfl

private theorem systemOfDM_eq_raw (inst : ThreeDMInstance) :
    systemOfDM inst = rawSystemOfDM inst := by
  by_cases h : candidatesInRange inst = true
  · have hbound := (candidatesInRange_iff inst).mp h
    simp [systemOfDM, rawSystemOfDM, h, h6Wire_eq_rawValid]
  · simp [systemOfDM, rawSystemOfDM, h]

private theorem h6Wire_valid (q : ℕ) (T : List (Fin q × Fin q × Fin q)) :
    equationValid (h6Wire q T) := by
  change (((h6Wire q T).2.2.1.length == (h6Wire q T).1) &&
    ((h6Wire q T).2.1.all fun col => col.all fun row => row < (h6Wire q T).1)) = true
  simp only [Bool.and_eq_true]
  constructor
  · simp [h6Wire, rows]
  · apply List.all_eq_true.mpr
    intro col hcol
    rcases List.mem_map.mp hcol with ⟨j, hj, rfl⟩
    apply List.all_eq_true.mpr
    intro row hrow
    rcases List.mem_map.mp hrow with ⟨r, hr, rfl⟩
    exact decide_eq_true r.isLt

private theorem decodePorts_h6Wire_row (q : ℕ) (T : List (Fin q × Fin q × Fin q))
    (hvalid : equationValid (h6Wire q T))
    (hcols : (h6Wire q T).2.1.length = T.length)
    (j : Fin (h6Wire q T).2.1.length) :
    (decodePorts (h6Wire q T) hvalid).rows j =
      (system q T).rows (Fin.cast hcols j) := by
  apply (List.map_injective_iff.2 Fin.val_injective)
  rw [decodePorts_row_values]
  change (((List.finRange T.length).map
      (fun j => ((system q T).rows j).map Fin.val)).get (Fin.cast (by rfl) j)) =
    ((system q T).rows (Fin.cast hcols j)).map Fin.val
  rw [List.get_eq_getElem, List.getElem_map, List.getElem_finRange]
  have hj : Fin.cast hcols j = ⟨j.val, by simpa [h6Wire] using j.isLt⟩ := by
    apply Fin.ext
    rfl
  rw [hj]
  apply congrArg (fun i : Fin T.length => ((system q T).rows i).map Fin.val)
  apply Fin.ext
  rfl

private theorem residualLE_cast
    {r c c' : ℕ} {P : Patch.Ports r c} {Q : Patch.Ports r c'}
    (hcols : c' = c)
    (hrows : ∀ j : Fin c', Q.rows j = P.rows (Fin.cast hcols j))
    (b : Fin r → F) (k : ℕ) :
    residualLE Q b k ↔ residualLE P b k := by
  cases hcols
  cases P with
  | mk pRows =>
    cases Q with
    | mk qRows =>
      have hPQ : qRows = pRows := funext hrows
      subst qRows
      rfl

private theorem decodeEquationBit (a : F) :
    (if decide (a = 1) then (1 : F) else 0) = a := by
  rcases binary_eq_zero_or_one a with h0 | h1
  · simp [h0]
  · simp [h1]

private theorem decodeTarget_h6Wire (q : ℕ) (T : List (Fin q × Fin q × Fin q))
    (hvalid : equationValid (h6Wire q T)) :
    decodeTarget (h6Wire q T) hvalid = rhs q T.length := by
  funext i
  have hi : i.val < (h6Wire q T).2.2.1.length := by
    simpa [h6Wire] using i.isLt
  change (if (h6Wire q T).2.2.1.getD i.val false then (1 : F) else 0) = rhs q T.length i
  rw [← List.getElem_eq_getD false (h := hi)]
  simp only [h6Wire, List.getElem_ofFn]
  exact decodeEquationBit (rhs q T.length i)

private theorem rejectedWire_valid (q : ℕ) : equationValid (rejectedWire q) := by
  change (((List.replicate (q + 1) true).length == q + 1) &&
    ([] : List (List ℕ)).all (fun col => col.all fun row => row < q + 1)) = true
  simp

private theorem rejected_residual_weight (q : ℕ)
    (hvalid : equationValid (rejectedWire q)) (x : Fin 0 → F) :
    wt (decodeTarget (rejectedWire q) hvalid +
      Patch.mat (decodePorts (rejectedWire q) hvalid) *ᵥ x) = q + 1 := by
  have hp : decodePorts (rejectedWire q) hvalid = ⟨fun _ => []⟩ := by
    apply congrArg Patch.Ports.mk
    funext j
    exact Fin.elim0 j
  have hb : decodeTarget (rejectedWire q) hvalid = fun _ => (1 : F) := by
    funext i
    have hi : i.val < (rejectedWire q).2.2.1.length := by
      simpa [rejectedWire] using i.isLt
    change (if (rejectedWire q).2.2.1.getD i.val false then (1 : F) else 0) = 1
    rw [← List.getElem_eq_getD false (h := hi)]
    simp [rejectedWire, List.getElem_replicate]
  have hx : x = 0 := by
    funext i
    exact Fin.elim0 i
  rw [hb, hx]
  have hzero : Patch.mat (decodePorts (rejectedWire q) hvalid) *ᵥ
      (0 : Fin 0 → F) = 0 := by
    exact Matrix.mulVec_zero _
  rw [hzero]
  change hammingNorm (fun _ : Fin (q + 1) => (1 : F)) = q + 1
  change (Finset.univ.filter fun _ : Fin (q + 1) => (1 : F) ≠ 0).card = q + 1
  have hset :
      (Finset.univ.filter fun _ : Fin (q + 1) => (1 : F) ≠ 0) = Finset.univ := by
    ext i
    simp
  rw [hset]
  simp

private theorem h6Wire_yes_iff_residual (q : ℕ)
    (T : List (Fin q × Fin q × Fin q)) :
    h6Wire q T ∈ equationYes ↔ residualLE (system q T) (rhs q T.length) q := by
  have hv := h6Wire_valid q T
  have hc : (h6Wire q T).2.1.length = T.length := by simp [h6Wire]
  have hrows := decodePorts_h6Wire_row q T hv hc
  have htransport := residualLE_cast hc hrows (rhs q T.length) q
  constructor
  · rintro ⟨hv', hr⟩
    have hp : hv' = hv := Subsingleton.elim _ _
    rw [hp, decodeTarget_h6Wire q T hv] at hr
    exact htransport.mp hr
  · intro hr
    refine ⟨hv, ?_⟩
    have hres := htransport.mpr hr
    have hthr : (h6Wire q T).2.2.2 = q := rfl
    rw [decodeTarget_h6Wire q T hv, hthr]
    exact hres

private theorem h6Wire_yes_iff_perfect (q : ℕ)
    (T : List (Fin q × Fin q × Fin q)) :
    h6Wire q T ∈ equationYes ↔ Perfect q T := by
  exact (h6Wire_yes_iff_residual q T).trans
    ((threshold_iff (system q T) (rhs q T.length) q).symm.trans
      (perfect_iff q T).symm)

private theorem rejected_not_equationYes (q : ℕ) :
    rejectedWire q ∉ equationYes := by
  have hv := rejectedWire_valid q
  intro hs
  rcases hs with ⟨hv', hres⟩
  have : hv' = hv := Subsingleton.elim _ _
  rw [this] at hres
  rcases hres with ⟨x, hx⟩
  rw [rejected_residual_weight q hv x] at hx
  have hle : q + 1 ≤ q := hx
  omega

private theorem selected_coordinate_perm {q m : ℕ} (S : Finset (Fin m))
    (f : Fin m → Fin q)
    (hcard : ∀ a : Fin q, (S.filter fun i => f i = a).card = 1) :
    (S.toList.map fun i => (f i).val).Perm (List.range q) := by
  classical
  apply List.perm_iff_count.mpr
  intro n
  by_cases hn : n < q
  · let a : Fin q := ⟨n, hn⟩
    have hfin : (S.toList.map f).count a = 1 := by
      rw [count_map_eq_card_filter_toFinset S.nodup_toList]
      simpa using hcard a
    have hnat : (S.toList.map fun i => (f i).val).count n = 1 := by
      have hmap : (S.toList.map f).map Fin.val =
          S.toList.map (fun i => (f i).val) := by
        rw [List.map_map]
        rfl
      calc
        _ = ((S.toList.map f).map Fin.val).count a.val := by
          rw [← hmap]
        _ = 1 := by
          rw [List.count_map_of_injective (S.toList.map f) Fin.val Fin.val_injective a]
          exact hfin
    simpa [List.count_range, hn] using hnat
  · have hq : q ≤ n := Nat.le_of_not_gt hn
    have hzero : (S.toList.map fun i => (f i).val).count n = 0 := by
      apply List.count_eq_zero.mpr
      intro hnmem
      rcases List.mem_map.mp hnmem with ⟨i, hi, hval⟩
      have hlt := (f i).isLt
      omega
    simpa [List.count_range, Nat.not_lt_of_ge hq] using hzero

private noncomputable def occurrenceIndex (inst : ThreeDMInstance)
    (t : {t // t ∈ inst.triples}) : Fin inst.triples.length :=
  Classical.choose (exists_fin_get t.property)

private theorem occurrenceIndex_get (inst : ThreeDMInstance)
    (t : {t // t ∈ inst.triples}) : inst.triples.get (occurrenceIndex inst t) = t.1 :=
  Classical.choose_spec (exists_fin_get t.property)

private theorem occurrenceIndex_injective (inst : ThreeDMInstance) :
    Function.Injective (occurrenceIndex inst) := by
  intro t u h
  apply Subtype.ext
  calc
    t.1 = inst.triples.get (occurrenceIndex inst t) := (occurrenceIndex_get inst t).symm
    _ = inst.triples.get (occurrenceIndex inst u) := congrArg _ h
    _ = u.1 := occurrenceIndex_get inst u

private theorem perfect_iff_matching (inst : ThreeDMInstance)
    (hbound : ∀ t ∈ inst.triples,
      t.w < inst.size ∧ t.x < inst.size ∧ t.y < inst.size) :
    Perfect inst.size (finiteTriples inst hbound) ↔ ∃ M, IsThreeDM inst M := by
  classical
  constructor
  · rintro ⟨S, hw, hx, hy⟩
    let M := S.toList.map fun i =>
      inst.triples.get (toSourceIndex inst hbound i)
    have hpermW : (M.map ThreeDMTriple.w).Perm (List.range inst.size) := by
      have hperm := selected_coordinate_perm S
        (fun i => ((finiteTriples inst hbound).get i).1) hw
      have hmap : M.map ThreeDMTriple.w =
          S.toList.map fun i => ((finiteTriples inst hbound).get i).1.val := by
        dsimp [M]
        rw [List.map_map]
        apply List.map_congr_left
        intro i hi
        symm
        exact finiteTriples_w_val inst hbound i
      exact hmap ▸ hperm
    have hpermX : (M.map ThreeDMTriple.x).Perm (List.range inst.size) := by
      have hperm := selected_coordinate_perm S
        (fun i => ((finiteTriples inst hbound).get i).2.1) hx
      have hmap : M.map ThreeDMTriple.x =
          S.toList.map fun i => ((finiteTriples inst hbound).get i).2.1.val := by
        dsimp [M]
        rw [List.map_map]
        apply List.map_congr_left
        intro i hi
        symm
        exact finiteTriples_x_val inst hbound i
      exact hmap ▸ hperm
    have hpermY : (M.map ThreeDMTriple.y).Perm (List.range inst.size) := by
      have hperm := selected_coordinate_perm S
        (fun i => ((finiteTriples inst hbound).get i).2.2) hy
      have hmap : M.map ThreeDMTriple.y =
          S.toList.map fun i => ((finiteTriples inst hbound).get i).2.2.val := by
        dsimp [M]
        rw [List.map_map]
        apply List.map_congr_left
        intro i hi
        symm
        exact finiteTriples_y_val inst hbound i
      exact hmap ▸ hperm
    refine ⟨M, ?_, hpermW, hpermX, hpermY⟩
    intro t ht
    rcases List.mem_map.mp ht with ⟨i, hi, rfl⟩
    exact List.get_mem ..
  · rintro ⟨M, hM⟩
    let occ : {t // t ∈ M} → Fin inst.triples.length := fun t =>
      occurrenceIndex inst ⟨t.1, hM.subset_triples t.1 t.2⟩
    let occFin : {t // t ∈ M} → Fin (finiteTriples inst hbound).length :=
      fun t => toFiniteIndex inst hbound (occ t)
    let I := M.attach.map occFin
    have hinj : Function.Injective occ := by
      intro t u h
      apply Subtype.ext
      have hsource :
          (⟨t.1, hM.subset_triples t.1 t.2⟩ : {t // t ∈ inst.triples}) =
            ⟨u.1, hM.subset_triples u.1 u.2⟩ := occurrenceIndex_injective inst h
      exact congrArg (fun v : {t // t ∈ inst.triples} => v.1) hsource
    have hinjFin : Function.Injective occFin := by
      intro t u h
      apply Subtype.ext
      have hval : (occ t).val = (occ u).val := by
        simpa [occFin, toFiniteIndex] using congrArg Fin.val h
      exact congrArg Subtype.val (hinj (Fin.ext hval))
    have hI : I.Nodup := by
      exact (List.nodup_attach.mpr hM.nodup).map hinjFin
    let S := I.toFinset
    have hmapW : (I.map fun i => ((finiteTriples inst hbound).get i).1.val) =
        M.map ThreeDMTriple.w := by
      dsimp [I]
      rw [List.map_map]
      calc
        M.attach.map (fun t => ((finiteTriples inst hbound).get (occFin t)).1.val) =
            M.attach.map (fun t => t.1.w) := by
              apply List.map_congr_left
              intro t ht
              have hsource :
                  inst.triples.get (occ t) = t.1 :=
                occurrenceIndex_get inst ⟨t.1, hM.subset_triples t.1 t.2⟩
              rw [finiteTriples_get]
              have hindex : toSourceIndex inst hbound (occFin t) = occ t := by
                dsimp [occFin]
                exact toSourceIndex_toFiniteIndex inst hbound (occ t)
              rw [hindex]
              exact congrArg ThreeDMTriple.w hsource
        _ = M.map ThreeDMTriple.w := by
          calc
            M.attach.map (fun t => t.1.w) =
                (M.attach.map Subtype.val).map ThreeDMTriple.w := by
              rw [List.map_map]
              rfl
            _ = M.map ThreeDMTriple.w := by rw [List.attach_map_subtype_val]
    have hmapX : (I.map fun i => ((finiteTriples inst hbound).get i).2.1.val) =
        M.map ThreeDMTriple.x := by
      dsimp [I]
      rw [List.map_map]
      calc
        M.attach.map (fun t => ((finiteTriples inst hbound).get (occFin t)).2.1.val) =
            M.attach.map (fun t => t.1.x) := by
              apply List.map_congr_left
              intro t ht
              have hsource :
                  inst.triples.get (occ t) = t.1 :=
                occurrenceIndex_get inst ⟨t.1, hM.subset_triples t.1 t.2⟩
              rw [finiteTriples_get]
              have hindex : toSourceIndex inst hbound (occFin t) = occ t := by
                dsimp [occFin]
                exact toSourceIndex_toFiniteIndex inst hbound (occ t)
              rw [hindex]
              exact congrArg ThreeDMTriple.x hsource
        _ = M.map ThreeDMTriple.x := by
          calc
            M.attach.map (fun t => t.1.x) =
                (M.attach.map Subtype.val).map ThreeDMTriple.x := by
              rw [List.map_map]
              rfl
            _ = M.map ThreeDMTriple.x := by rw [List.attach_map_subtype_val]
    have hmapY : (I.map fun i => ((finiteTriples inst hbound).get i).2.2.val) =
        M.map ThreeDMTriple.y := by
      dsimp [I]
      rw [List.map_map]
      calc
        M.attach.map (fun t => ((finiteTriples inst hbound).get (occFin t)).2.2.val) =
            M.attach.map (fun t => t.1.y) := by
              apply List.map_congr_left
              intro t ht
              have hsource :
                  inst.triples.get (occ t) = t.1 :=
                occurrenceIndex_get inst ⟨t.1, hM.subset_triples t.1 t.2⟩
              rw [finiteTriples_get]
              have hindex : toSourceIndex inst hbound (occFin t) = occ t := by
                dsimp [occFin]
                exact toSourceIndex_toFiniteIndex inst hbound (occ t)
              rw [hindex]
              exact congrArg ThreeDMTriple.y hsource
        _ = M.map ThreeDMTriple.y := by
          calc
            M.attach.map (fun t => t.1.y) =
                (M.attach.map Subtype.val).map ThreeDMTriple.y := by
              rw [List.map_map]
              rfl
            _ = M.map ThreeDMTriple.y := by rw [List.attach_map_subtype_val]
    refine ⟨S, ?_, ?_, ?_⟩
    · intro a
      calc
        (S.filter fun i => ((finiteTriples inst hbound).get i).1 = a).card =
            (I.map fun i => ((finiteTriples inst hbound).get i).1).count a := by
              symm
              exact count_map_eq_card_filter_toFinset hI _ a
        _ = (M.map ThreeDMTriple.w).count a.val := by
              calc
                _ = ((I.map fun i => ((finiteTriples inst hbound).get i).1).map Fin.val).count a.val :=
                  (List.count_map_of_injective _ Fin.val Fin.val_injective a).symm
                _ = (M.map ThreeDMTriple.w).count a.val := by
                  apply congrArg (fun xs : List ℕ => xs.count a.val)
                  calc
                    (I.map fun i => ((finiteTriples inst hbound).get i).1).map Fin.val =
                        I.map fun i => ((finiteTriples inst hbound).get i).1.val := by
                          rw [List.map_map]
                          rfl
                    _ = M.map ThreeDMTriple.w := hmapW
        _ = 1 := by
              have hc := (List.perm_iff_count.mp hM.perm_w) a.val
              simpa [List.count_range, a.isLt] using hc
    · intro a
      calc
        (S.filter fun i => ((finiteTriples inst hbound).get i).2.1 = a).card =
            (I.map fun i => ((finiteTriples inst hbound).get i).2.1).count a := by
              symm
              exact count_map_eq_card_filter_toFinset hI _ a
        _ = (M.map ThreeDMTriple.x).count a.val := by
              calc
                _ = ((I.map fun i => ((finiteTriples inst hbound).get i).2.1).map Fin.val).count a.val :=
                  (List.count_map_of_injective _ Fin.val Fin.val_injective a).symm
                _ = (M.map ThreeDMTriple.x).count a.val := by
                  apply congrArg (fun xs : List ℕ => xs.count a.val)
                  calc
                    (I.map fun i => ((finiteTriples inst hbound).get i).2.1).map Fin.val =
                        I.map fun i => ((finiteTriples inst hbound).get i).2.1.val := by
                          rw [List.map_map]
                          rfl
                    _ = M.map ThreeDMTriple.x := hmapX
        _ = 1 := by
              have hc := (List.perm_iff_count.mp hM.perm_x) a.val
              simpa [List.count_range, a.isLt] using hc
    · intro a
      calc
        (S.filter fun i => ((finiteTriples inst hbound).get i).2.2 = a).card =
            (I.map fun i => ((finiteTriples inst hbound).get i).2.2).count a := by
              symm
              exact count_map_eq_card_filter_toFinset hI _ a
        _ = (M.map ThreeDMTriple.y).count a.val := by
              calc
                _ = ((I.map fun i => ((finiteTriples inst hbound).get i).2.2).map Fin.val).count a.val :=
                  (List.count_map_of_injective _ Fin.val Fin.val_injective a).symm
                _ = (M.map ThreeDMTriple.y).count a.val := by
                  apply congrArg (fun xs : List ℕ => xs.count a.val)
                  calc
                    (I.map fun i => ((finiteTriples inst hbound).get i).2.2).map Fin.val =
                        I.map fun i => ((finiteTriples inst hbound).get i).2.2.val := by
                          rw [List.map_map]
                          rfl
                    _ = M.map ThreeDMTriple.y := hmapY
        _ = 1 := by
              have hc := (List.perm_iff_count.mp hM.perm_y) a.val
              simpa [List.count_range, a.isLt] using hc

/-- A 3DM instance is YES exactly when its serialized equation system is feasible. -/
theorem systemOfDM_iff (inst : ThreeDMInstance) :
    inst ∈ ThreeDM ↔ systemOfDM inst ∈ equationYes := by
  classical
  change (∀ t ∈ inst.triples,
      t.w < inst.size ∧ t.x < inst.size ∧ t.y < inst.size) ∧
    (∃ M, IsThreeDM inst M) ↔ systemOfDM inst ∈ equationYes
  by_cases h : candidatesInRange inst = true
  · let hb := (candidatesInRange_iff inst).mp h
    have hwire : systemOfDM inst = h6Wire inst.size (finiteTriples inst hb) := by
      simp [systemOfDM, h]
    rw [hwire]
    constructor
    · rintro ⟨_, hmatching⟩
      have hperfect := (perfect_iff_matching inst hb).2 hmatching
      exact (h6Wire_yes_iff_perfect _ _).2 hperfect
    · intro heq
      have hperfect := (h6Wire_yes_iff_perfect _ _).1 heq
      exact ⟨hb, (perfect_iff_matching inst hb).1 hperfect⟩
  · have hnot : ¬ (∀ t ∈ inst.triples,
        t.w < inst.size ∧ t.x < inst.size ∧ t.y < inst.size) := by
      intro hb
      exact h ((candidatesInRange_iff inst).2 hb)
    have hwire : systemOfDM inst = rejectedWire inst.size := by
      simp [systemOfDM, h]
    rw [hwire]
    constructor
    · rintro ⟨hb, _⟩
      exact (hnot hb).elim
    · intro heq
      exact (rejected_not_equationYes inst.size heq).elim

/-- The exact source-to-equation reduction is polynomial time under the pinned encodings. -/
theorem dm_poly : ComputableInPolyTime systemOfDM encThreeDM encEq := by
  have hraw : ComputableInPolyTime rawSystemOfDM encThreeDM encEq := by
    polytime [rawSystemOfDM, rawValidWire, rawColumn, coordinateRows, rejectedWire,
      candidatesInRange, tripleInRange]
  exact hraw.of_enc_eq fun inst => congrArg encEq (systemOfDM_eq_raw inst)

end TDA.Simplicial.Localization
