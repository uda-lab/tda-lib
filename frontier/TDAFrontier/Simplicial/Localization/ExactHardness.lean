import TDA.Simplicial.Localization.Wire
import TDA.Simplicial.Localization.ExactSource
import TDAFrontier.Basic.ListCounts
import TDAFrontier.Basic.ListPrefixes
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

open private equationValidBits sparseColumns wireRecords packRecords wireRecords_faces
  wireRecords_bits equationRowLt edgeRecords edgeRecords_asLists triangleRecords baseFaces
  baseFaces_nodup recordVertices recordVertices_image vertexCount rowTags findRow findRow_matches
  wirePlan blockPrefix pathWidth pathsEnd wireVertexID wireEdgeLabels wireTriLabels faceRecord
  collarEdgeLabels collarTriLabels segmentBit wirePerimeter wireCollarSize wirePositions
  wirePositions_eq wireSide wirePathTag wireRingTag wirePathTag_eq wirePerimeter_eq
  wireCollarSize_eq wireRingTag_eq edgeTagList triTagList sortedTagList pathBits collarEdgeCount
  orderedVertex wireSide_eq edgeRecord_tagList triRecord_tagList cachedVertexID_eq vertexCount_eq
  mem_baseFaces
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

private theorem wireOfSparse_poly :
    ComputableInPolyTime wireOfSparse encSparse encSparseWire := by
  apply ComputableInPolyTime.of_eq
  intro s
  cases s with
  | mk r cols =>
    rw [encSparse_apply]
    simp only [wireOfSparse, encSparseWire, encProd_apply, encSparseFields,
      encSparseCols, encBits_apply]
    rw [encFinColsVals]

private def rawPortSizeWire (s : SparseWire) : ℕ :=
  3 * s.1 + 4 * (s.2.map List.length).sum + 5 * s.2.length + 3

private theorem rawPortSizeWire_poly :
    ComputableInPolyTime rawPortSizeWire encSparseWire encUnary := by
  polytime [rawPortSizeWire]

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
  change ComputableInPolyTime (erasedB7SkeletonWire ∘ wireOfSparse) encSparse
    (encList (encList encUnary))
  exact patchEmitWire_poly.comp wireOfSparse_poly

attribute [local fun_prop] patchEmit_poly

private def baseFaceKeys (P : Patch.Sparse) (d : ℕ) : List (List ℕ) :=
  (baseFaces P d).map fun f => (f.1.image Fin.val).sort (· ≤ ·)

private theorem recordVertices_key_eq (P : Patch.Sparse) (q : Patch.Record)
    (hq : q ∈ Patch.emit P) :
    ((recordVertices P q hq).image Fin.val).sort (· ≤ ·) = q.ids := by
  have hset : (recordVertices P q hq).image Fin.val = q.ids.toFinset :=
    recordVertices_image P q hq
  have hperm : q.ids.Perm (((recordVertices P q hq).image Fin.val).sort (· ≤ ·)) := by
    apply List.perm_of_nodup_nodup_toFinset_eq (Patch.emit_ids P hq).1.nodup
      (Finset.sort_nodup _ _)
    rw [Finset.sort_toFinset, hset]
  exact hperm.symm.eq_of_pairwise' (Finset.pairwise_sort _ _)
    ((Patch.emit_ids P hq).1.imp fun h => Nat.le_of_lt h)

private theorem filterMap_ids_by_length (xs : List (List ℕ)) (d : ℕ) :
    xs.filterMap (fun ids => if ids.length = d + 1 then some ids else none) =
      xs.filter (fun ids => ids.length == d + 1) := by
  induction xs with
  | nil => rfl
  | cons ids xs ih => by_cases h : ids.length = d + 1 <;> simp [h, ih]

private theorem baseFaceKeys_eq_filter (P : Patch.Sparse) (d : ℕ) :
    baseFaceKeys P d = ((Patch.emit P).map Patch.Record.ids).filter
      (fun ids => ids.length == d + 1) := by
  unfold baseFaceKeys baseFaces
  rw [List.map_filterMap]
  simpa [recordVertices_key_eq] using filterMap_ids_by_length
    ((Patch.emit P).map Patch.Record.ids) d

private def rawBaseEdges (P : Patch.Sparse) : List (List ℕ) :=
  (erasedB7Skeleton P).filter fun ids => ids.length == 2

private def rawBaseTriangles (P : Patch.Sparse) : List (List ℕ) :=
  (erasedB7Skeleton P).filter fun ids => ids.length == 3

private theorem rawBaseEdges_eq (P : Patch.Sparse) :
    rawBaseEdges P = baseFaceKeys P 1 := by
  rw [rawBaseEdges, erasedB7Skeleton_eq, baseFaceKeys_eq_filter]

private theorem rawBaseTriangles_eq (P : Patch.Sparse) :
    rawBaseTriangles P = baseFaceKeys P 2 := by
  rw [rawBaseTriangles, erasedB7Skeleton_eq, baseFaceKeys_eq_filter]

private def baseEdgeKey (P : Patch.Sparse) (e : EdgeOf (wirePlan P).base) : List ℕ :=
  (e.1.image Fin.val).sort (· ≤ ·)

private def baseTriangleKey (P : Patch.Sparse)
    (t : Face (wirePlan P).base.toPre 2) : List ℕ :=
  (t.1.image Fin.val).sort (· ≤ ·)

private theorem baseEdgeKey_injective (P : Patch.Sparse) :
    Function.Injective (baseEdgeKey P) := by
  intro e f h
  apply Subtype.ext
  apply Finset.image_injective Fin.val_injective
  have h' : e.1.image Fin.val = f.1.image Fin.val := by
    simpa [baseEdgeKey] using congrArg List.toFinset h
  exact h'

private theorem baseTriangleKey_injective (P : Patch.Sparse) :
    Function.Injective (baseTriangleKey P) := by
  intro t u h
  apply Subtype.ext
  apply Finset.image_injective Fin.val_injective
  have h' : t.1.image Fin.val = u.1.image Fin.val := by
    simpa [baseTriangleKey] using congrArg List.toFinset h
  exact h'

private theorem rawBaseEdges_baseEdgeKey (P : Patch.Sparse) :
    rawBaseEdges P = (baseFaces P 1).map (baseEdgeKey P) := by
  rw [rawBaseEdges_eq]
  rfl

private theorem rawBaseTriangles_baseTriangleKey (P : Patch.Sparse) :
    rawBaseTriangles P = (baseFaces P 2).map (baseTriangleKey P) := by
  rw [rawBaseTriangles_eq]
  rfl

private theorem finset_pair_sort (a b : ℕ) (hne : a ≠ b) :
    ({a, b} : Finset ℕ).sort (· ≤ ·) = if a ≤ b then [a, b] else [b, a] := by
  by_cases hab : a ≤ b
  · have hnd : ([a, b] : List ℕ).Nodup := by simp [hne]
    have hpair : ([a, b] : List ℕ).Pairwise (· ≤ ·) := by simp [hab]
    have hset : ({a, b} : Finset ℕ) = ([a, b] : List ℕ).toFinset := by
      ext x
      simp
    calc
      ({a, b} : Finset ℕ).sort (· ≤ ·) = ([a, b] : List ℕ) := by
        rw [hset]
        exact (List.toFinset_sort (· ≤ ·) hnd).2 hpair
      _ = if a ≤ b then [a, b] else [b, a] := by simp [hab]
  · have hba : b ≤ a := by omega
    have hnd : ([b, a] : List ℕ).Nodup := by simp [hne.symm]
    have hpair : ([b, a] : List ℕ).Pairwise (· ≤ ·) := by simp [hba]
    have hset : ({a, b} : Finset ℕ) = ([b, a] : List ℕ).toFinset := by
      ext x
      simp [or_comm]
    calc
      ({a, b} : Finset ℕ).sort (· ≤ ·) = ([b, a] : List ℕ) := by
        rw [hset]
        exact (List.toFinset_sort (· ≤ ·) hnd).2 hpair
      _ = if a ≤ b then [a, b] else [b, a] := by simp [hab]

private theorem baseEdgeKey_endpoints (P : Patch.Sparse) (e : EdgeOf (wirePlan P).base) :
    baseEdgeKey P e = [(edgeLo e).val, (edgeHi e).val] := by
  have hpair : e.1 = {edgeLo e, edgeHi e} := by
    have hsubset : ({edgeLo e, edgeHi e} : Finset (Fin (Patch.size P.ports))) ⊆ e.1 := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with h | h
      · subst x
        exact edgeLo_mem e
      · subst x
        exact edgeHi_mem e
    have hcard : e.1.card ≤ ({edgeLo e, edgeHi e} : Finset (Fin (Patch.size P.ports))).card := by
      rw [e.2.2]
      simp [ne_of_lt (edgeLo_lt_edgeHi e)]
    exact (Finset.eq_of_subset_of_card_le hsubset hcard).symm
  unfold baseEdgeKey
  rw [hpair, Finset.image_insert, Finset.image_singleton]
  rw [finset_pair_sort _ _ (ne_of_lt (edgeLo_lt_edgeHi e))]
  simp [Nat.le_of_lt (edgeLo_lt_edgeHi e)]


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

private def checkedUnitWire (s : EquationWire) :
    Unit ⊕ (Patch.Sparse × (List Bool × ℕ)) :=
  if equationValidBits s then
    Sum.inr (sparseOfEquation s, (s.2.2.1, s.2.2.2))
  else Sum.inl ()

private def emitValidParams (p : Patch.Sparse × (List Bool × ℕ)) : CycleWire :=
  wireRecords p.1 p.2.1 p.2.2

private def emitCheckedUnit : Unit ⊕ (Patch.Sparse × (List Bool × ℕ)) → CycleWire :=
  Sum.elim (fun _ : Unit => ([[]], [], 0)) emitValidParams

private theorem emitUnit_eq_checked (s : EquationWire) :
    emitUnit s = emitCheckedUnit (checkedUnitWire s) := by
  by_cases h : equationValid s
  · have hb : equationValidBits s = true := by simpa [equationValid] using h
    simp [emitUnit, equationValid, checkedUnitWire, hb, emitCheckedUnit,
      emitValidParams, sparseOfEquation_eq s h]
  · have hb : equationValidBits s ≠ true := by simpa [equationValid] using h
    simp [emitUnit, h, checkedUnitWire, hb, emitCheckedUnit]

private def rawEdgeRecord (a b : ℕ) : List ℕ :=
  if a ≤ b then [a, b] else [b, a]

private theorem rawEdgeRecord_eq_insertionSort (a b : ℕ) :
    rawEdgeRecord a b = ([a, b].insertionSort (· ≤ ·)) := by
  by_cases hab : a ≤ b
  · simp [rawEdgeRecord, hab, List.insertionSort_cons, List.orderedInsert_cons]
  · have hba : b ≤ a := by omega
    simp [rawEdgeRecord, hab, List.insertionSort_cons, List.orderedInsert_cons]

private theorem rawEdgeRecord_poly :
    ComputableInPolyTime (fun p : ℕ × ℕ => rawEdgeRecord p.1 p.2)
      (encProd encUnary encUnary) (encList encUnary) := by
  polytime [rawEdgeRecord]

private theorem baseEdgeKey_row (P : Patch.Sparse) (i : Fin P.r) (j : Fin 3) :
    baseEdgeKey P (Patch.edgeEquiv P.ports (.inl (i, j))) =
      rawEdgeRecord (3 * i.val + j.val) (3 * i.val + (j.val + 1) % 3) := by
  change ((Patch.edgeEquiv P.ports (.inl (i, j))).1.image Fin.val).sort (· ≤ ·) = _
  rw [Patch.edgeEquiv_val, Patch.edge_row, Patch.rowEdge_eq_pair]
  have h₀ : (Patch.rowRing P.ports i j).val = 3 * i.val + j.val := by
    simpa [Patch.rowRing] using Patch.code_row P.ports i j
  have h₁ : (Patch.rowRing P.ports i (Patch.cycNext j)).val =
      3 * i.val + (j.val + 1) % 3 := by
    change (Patch.code P.ports (Sum.inl (i, Patch.cycNext j))).val = _
    rw [Patch.code_row, Patch.cycNext_val]
  have hne : 3 * i.val + j.val ≠ 3 * i.val + (j.val + 1) % 3 := by
    fin_cases j <;> simp
  have himage :
      ({Patch.rowRing P.ports i j, Patch.rowRing P.ports i (Patch.cycNext j)} :
        Finset (Fin (Patch.size P.ports))).image Fin.val =
        {3 * i.val + j.val, 3 * i.val + (j.val + 1) % 3} := by
    ext x
    simp [h₀, h₁]
  rw [himage, finset_pair_sort _ _ hne]
  by_cases h : 3 * i.val + j.val ≤ 3 * i.val + (j.val + 1) % 3 <;>
    simp [rawEdgeRecord, h]

private def rawTriangleRecord (a b c : ℕ) : List ℕ :=
  if a ≤ b then
    if b ≤ c then [a, b, c] else if a ≤ c then [a, c, b] else [c, a, b]
  else
    if a ≤ c then [b, a, c] else if b ≤ c then [b, c, a] else [c, b, a]

private theorem rawTriangleRecord_eq_insertionSort (a b c : ℕ) :
    rawTriangleRecord a b c = ([a, b, c].insertionSort (· ≤ ·)) := by
  by_cases hab : a ≤ b <;> by_cases hbc : b ≤ c <;> by_cases hac : a ≤ c
    <;> simp [rawTriangleRecord, hab, hbc, hac,
      List.insertionSort_cons, List.orderedInsert_cons]
  omega

private theorem baseTriangleKey_ordered (P : Patch.Sparse)
    (t : Face (wirePlan P).base.toPre 2) :
    baseTriangleKey P t =
      [(triVertex t 0).val, (triVertex t 1).val, (triVertex t 2).val] := by
  let xs := [(triVertex t 0).val, (triVertex t 1).val, (triVertex t 2).val]
  have h01 : (triVertex t 0).val < (triVertex t 1).val :=
    (triVertex t).strictMono (by decide)
  have h12 : (triVertex t 1).val < (triVertex t 2).val :=
    (triVertex t).strictMono (by decide)
  have h02 : (triVertex t 0).val < (triVertex t 2).val :=
    (triVertex t).strictMono (by decide)
  have hnd : xs.Nodup := by
    simp [xs, h01.ne, h12.ne, h02.ne]
  have hpair : xs.Pairwise (· ≤ ·) := by
    simp [xs, Nat.le_of_lt h01, Nat.le_of_lt h12, Nat.le_of_lt h02]
  have hsubset : xs.toFinset ⊆ t.1.image Fin.val := by
    intro x hx
    simp [xs] at hx
    rcases hx with hx | hx | hx
    · subst x
      exact Finset.mem_image.mpr ⟨triVertex t 0,
        Finset.orderEmbOfFin_mem t.1 t.2.2 0, rfl⟩
    · subst x
      exact Finset.mem_image.mpr ⟨triVertex t 1,
        Finset.orderEmbOfFin_mem t.1 t.2.2 1, rfl⟩
    · subst x
      exact Finset.mem_image.mpr ⟨triVertex t 2,
        Finset.orderEmbOfFin_mem t.1 t.2.2 2, rfl⟩
  have htarget : (t.1.image Fin.val).card = 3 := by
    rw [Finset.card_image_of_injective _ Fin.val_injective, t.2.2]
  have hsource : xs.toFinset.card = 3 := by
    rw [List.toFinset_card_of_nodup hnd]
    simp [xs]
  unfold baseTriangleKey
  rw [← Finset.eq_of_subset_of_card_le hsubset (by omega :
    (t.1.image Fin.val).card ≤ xs.toFinset.card)]
  rw [(List.toFinset_sort (· ≤ ·) hnd).2 hpair]

private theorem baseEdgeKey_side_zero (P : Patch.Sparse)
    (t : Face (wirePlan P).base.toPre 2) :
    baseEdgeKey P (wireSide (wirePlan P) t 0) =
      rawEdgeRecord (triVertex t 0).val (triVertex t 1).val := by
  have h01 : (triVertex t 0).val < (triVertex t 1).val :=
    (triVertex t).strictMono (by decide)
  have hne : (triVertex t 0).val ≠ (triVertex t 1).val := Nat.ne_of_lt h01
  change ((wireSide (wirePlan P) t 0).1.image Fin.val).sort (· ≤ ·) = _
  rw [wireSide_eq, side_zero_val]
  simp only [Finset.image_insert, Finset.image_singleton]
  rw [finset_pair_sort _ _ hne]
  simp [rawEdgeRecord, Nat.le_of_lt h01]

private theorem baseEdgeKey_side_one (P : Patch.Sparse)
    (t : Face (wirePlan P).base.toPre 2) :
    baseEdgeKey P (wireSide (wirePlan P) t 1) =
      rawEdgeRecord (triVertex t 1).val (triVertex t 2).val := by
  have h12 : (triVertex t 1).val < (triVertex t 2).val :=
    (triVertex t).strictMono (by decide)
  have hne : (triVertex t 1).val ≠ (triVertex t 2).val := Nat.ne_of_lt h12
  change ((wireSide (wirePlan P) t 1).1.image Fin.val).sort (· ≤ ·) = _
  rw [wireSide_eq, side_one_val]
  simp only [Finset.image_insert, Finset.image_singleton]
  rw [finset_pair_sort _ _ hne]
  simp [rawEdgeRecord, Nat.le_of_lt h12]

private theorem baseEdgeKey_side_two (P : Patch.Sparse)
    (t : Face (wirePlan P).base.toPre 2) :
    baseEdgeKey P (wireSide (wirePlan P) t 2) =
      rawEdgeRecord (triVertex t 0).val (triVertex t 2).val := by
  have h02 : (triVertex t 0).val < (triVertex t 2).val :=
    (triVertex t).strictMono (by decide)
  have hne : (triVertex t 0).val ≠ (triVertex t 2).val := Nat.ne_of_lt h02
  change ((wireSide (wirePlan P) t 2).1.image Fin.val).sort (· ≤ ·) = _
  rw [wireSide_eq, side_two_val]
  simp only [Finset.image_insert, Finset.image_singleton]
  rw [finset_pair_sort _ _ hne]
  simp [rawEdgeRecord, Nat.le_of_lt h02]

private theorem rawTriangleRecord_poly :
    ComputableInPolyTime
      (fun p : ℕ × (ℕ × ℕ) => rawTriangleRecord p.1 p.2.1 p.2.2)
      (encProd encUnary (encProd encUnary encUnary)) (encList encUnary) := by
  polytime [rawTriangleRecord]

private def rawRowEdgeKeys (r : ℕ) : List (List ℕ) :=
  (List.range r).flatMap fun i =>
    [rawEdgeRecord (3 * i) (3 * i + 1), rawEdgeRecord (3 * i + 1) (3 * i + 2),
      rawEdgeRecord (3 * i) (3 * i + 2)]

private theorem rawRowEdgeKeys_eq_rowTags (P : Patch.Sparse) :
    rawRowEdgeKeys P.r =
      (rowTags P.r).map fun q => baseEdgeKey P (Patch.edgeEquiv P.ports (.inl q)) := by
  unfold rawRowEdgeKeys rowTags
  rw [← List.map_coe_finRange_eq_range, List.flatMap_map, List.map_flatMap]
  apply List.flatMap_congr
  intro i hi
  have hfin : List.finRange 3 = [0, 1, 2] := by decide
  rw [hfin]
  simp [baseEdgeKey_row, rawEdgeRecord]

private theorem rowTags_nodup (r : ℕ) : (rowTags r).Nodup := by
  change (List.finRange r ×ˢ List.finRange 3).Nodup
  exact (List.nodup_finRange r).product (List.nodup_finRange 3)

private theorem rowTags_length (r : ℕ) : (rowTags r).length = r * 3 := by
  change (List.finRange r ×ˢ List.finRange 3).length = r * 3
  rw [List.length_product]
  simp

private theorem rowTags_getD (r : ℕ) (i : Fin r) (j : Fin 3) :
    (rowTags r).getD (i.val * 3 + j.val) (i, j) = (i, j) := by
  unfold rowTags
  simpa only [List.ofFn_eq_map] using
    List.getD_flatMap_ofFn (fun i j => (i, j)) (i, j) i j

private theorem rowTags_idxOf (r : ℕ) (i : Fin r) (j : Fin 3) :
    (rowTags r).idxOf (i, j) = i.val * 3 + j.val := by
  have hlen := rowTags_length r
  have hlt : i.val * 3 + j.val < (rowTags r).length := by
    rw [hlen]
    omega
  have hget : (rowTags r)[i.val * 3 + j.val]'hlt = (i, j) := by
    rw [← List.getD_eq_getElem (rowTags r) (i, j) hlt]
    exact rowTags_getD r i j
  have hidx := (rowTags_nodup r).idxOf_getElem (i.val * 3 + j.val) hlt
  simpa [hget] using hidx

private def rawRowIndex (r : ℕ) (e : List ℕ) : ℕ :=
  @List.idxOf (List ℕ) instBEqOfDecidableEq e (rawRowEdgeKeys r)

private theorem rawRowEdgeKeys_nodup (P : Patch.Sparse) :
    (rawRowEdgeKeys P.r).Nodup := by
  rw [rawRowEdgeKeys_eq_rowTags]
  apply (rowTags_nodup P.r).map
  intro a b hab
  exact Sum.inl.inj ((Patch.edgeEquiv P.ports).injective (baseEdgeKey_injective P hab))

private theorem rawRowIndex_baseEdgeKey (P : Patch.Sparse) (e : EdgeOf (wirePlan P).base) :
    rawRowIndex P.r (baseEdgeKey P e) =
      match findRow P e with
      | some (i, j) => 3 * i.val + j.val
      | none => 3 * P.r := by
  classical
  let : BEq (List ℕ) := instBEqOfDecidableEq
  let : LawfulBEq (List ℕ) := by infer_instance
  obtain ⟨label, rfl⟩ := (Patch.edgeEquiv P.ports).surjective e
  cases label with
  | inl q =>
    rcases q with ⟨i, j⟩
    rw [findRow_matches]
    let n := i.val * 3 + j.val
    have hrowLt : n < (rowTags P.r).length := by
      rw [rowTags_length]
      dsimp [n]
      omega
    have hrowGet : (rowTags P.r)[n]'hrowLt = (i, j) := by
      rw [← List.getD_eq_getElem (rowTags P.r) (i, j) hrowLt]
      exact rowTags_getD P.r i j
    let f : Fin P.r × Fin 3 → List ℕ :=
      fun q => baseEdgeKey P (Patch.edgeEquiv P.ports (.inl q))
    have hmapLt : n < ((rowTags P.r).map f).length := by
      rw [List.length_map]
      exact hrowLt
    have hgetD : (rawRowEdgeKeys P.r).getD n (f (i, j)) = f (i, j) := by
      rw [rawRowEdgeKeys_eq_rowTags]
      rw [List.getD_eq_getElem _ _ hmapLt, List.getElem_map, hrowGet]
    have hlen : (rawRowEdgeKeys P.r).length = 3 * P.r := by
      rw [rawRowEdgeKeys_eq_rowTags, List.length_map, rowTags_length]
      omega
    have hlt : n < (rawRowEdgeKeys P.r).length := by
      rw [hlen]
      dsimp [n]
      omega
    have hget : (rawRowEdgeKeys P.r)[n]'hlt =
        baseEdgeKey P (Patch.edgeEquiv P.ports (.inl (i, j))) := by
      rw [← List.getD_eq_getElem _ _ hlt]
      exact hgetD
    have hidx := (rawRowEdgeKeys_nodup P).idxOf_getElem n hlt
    change (rawRowEdgeKeys P.r).idxOf
      (baseEdgeKey P (Patch.edgeEquiv P.ports (.inl (i, j)))) = 3 * i.val + j.val
    rw [hget] at hidx
    simpa [n, Nat.mul_comm] using hidx
  | inr t =>
    rw [findRow_matches]
    change (rawRowEdgeKeys P.r).idxOf
      (baseEdgeKey P (Patch.edgeEquiv P.ports (.inr t))) = 3 * P.r
    have hnot : baseEdgeKey P (Patch.edgeEquiv P.ports (.inr t)) ∉
        rawRowEdgeKeys P.r := by
      rw [rawRowEdgeKeys_eq_rowTags]
      intro hm
      obtain ⟨q, hq, hkey⟩ := List.mem_map.mp hm
      have heq : Patch.edgeEquiv P.ports (.inl q) =
          Patch.edgeEquiv P.ports (.inr t) := baseEdgeKey_injective P hkey
      cases (Patch.edgeEquiv P.ports).injective heq
    rw [List.idxOf_of_notMem hnot]
    rw [rawRowEdgeKeys_eq_rowTags, List.length_map, rowTags_length]
    omega

private def rawWireWeight (P : Patch.Sparse) (e : List ℕ) : ℕ :=
  if rawRowIndex P.r e < 3 * P.r then 1 else 3 * P.r + 1

private def rawWireBit (P : Patch.Sparse) (target : List Bool) (e : List ℕ) : Bool :=
  if rawRowIndex P.r e < 3 * P.r then target.getD (rawRowIndex P.r e / 3) false else false

private theorem rawWireWeight_baseEdgeKey (P : Patch.Sparse) (e : EdgeOf (wirePlan P).base) :
    rawWireWeight P (baseEdgeKey P e) = (wirePlan P).weight e := by
  unfold rawWireWeight
  rw [rawRowIndex_baseEdgeKey]
  cases h : findRow P e <;> simp [h]
  omega

private theorem rawWireBit_baseEdgeKey (P : Patch.Sparse) (target : List Bool)
    (e : EdgeOf (wirePlan P).base) (j : Fin ((wirePlan P).weight e)) :
    rawWireBit P target (baseEdgeKey P e) = segmentBit P target (.inl ⟨e, j⟩) := by
  unfold rawWireBit segmentBit
  rw [rawRowIndex_baseEdgeKey]
  cases h : findRow P e with
  | none => simp [h]
  | some q =>
    rcases q with ⟨i, s⟩
    have hlt : 3 * i.val + s.val < 3 * P.r := by omega
    have hdiv : (3 * i.val + s.val) / 3 = i.val := by omega
    simp [h, hlt, hdiv]

private def rawPathWidths (P : Patch.Sparse) : List ℕ :=
  (rawBaseEdges P).map fun e => rawWireWeight P e - 1

private def rawPathOffsets (P : Patch.Sparse) : List ℕ :=
  (rawPathWidths P).partialSums.dropLast

private theorem rawPathWidths_baseEdgeKey (P : Patch.Sparse) :
    rawPathWidths P = (baseFaces P 1).map (pathWidth P) := by
  unfold rawPathWidths
  rw [rawBaseEdges_baseEdgeKey, List.map_map]
  apply List.map_congr_left
  intro e he
  change rawWireWeight P (baseEdgeKey P e) - 1 = (wirePlan P).weight e - 1
  rw [rawWireWeight_baseEdgeKey]

private def rawPortSize (P : Patch.Sparse) : ℕ :=
  rawPortSizeWire (wireOfSparse P)

private theorem rawPortSize_poly :
    ComputableInPolyTime rawPortSize encSparse encUnary :=
  rawPortSizeWire_poly.comp wireOfSparse_poly

private theorem rawPortSize_eq (P : Patch.Sparse) :
    rawPortSize P = Patch.size P.ports := by
  rcases P with ⟨r, cols⟩
  have hsum (xs : List (List (Fin r))) :
      (xs.map List.length).sum = ∑ j : Fin xs.length, (xs.get j).length := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      simp only [List.length_cons, List.map_cons, List.sum_cons, Fin.sum_univ_succ]
      simp only [List.get_cons_zero]
      exact congrArg (fun n => x.length + n) ih
  simp only [rawPortSize, rawPortSizeWire, wireOfSparse, List.map_map,
    Function.comp_def, List.length_map]
  rw [hsum]
  simp [Patch.size, Patch.mass, Patch.Sparse.ports]

private def rawEdgeOffset (P : Patch.Sparse) (e : List ℕ) : ℕ :=
  letI : BEq (List ℕ) := instBEqOfDecidableEq
  (rawPathOffsets P).getD (@List.idxOf (List ℕ) instBEqOfDecidableEq e (rawBaseEdges P)) 0

private theorem rawEdgeOffset_baseEdgeKey (P : Patch.Sparse)
    (e : EdgeOf (wirePlan P).base) :
    rawEdgeOffset P (baseEdgeKey P e) = blockPrefix (baseFaces P 1) (pathWidth P) e := by
  classical
  let : BEq (List ℕ) := instBEqOfDecidableEq
  let : BEq (EdgeOf (wirePlan P).base) := instBEqOfDecidableEq
  have he : e ∈ baseFaces P 1 := mem_baseFaces P 1 e
  have hidx : (rawBaseEdges P).idxOf (baseEdgeKey P e) = (baseFaces P 1).idxOf e := by
    rw [rawBaseEdges_baseEdgeKey]
    exact List.idxOf_map_injOn (baseFaces P 1) (baseEdgeKey P)
      (fun _ _ _ _ h => baseEdgeKey_injective P h) he
  have hlt : (baseFaces P 1).idxOf e < (rawPathWidths P).length := by
    rw [rawPathWidths_baseEdgeKey, List.length_map]
    exact List.idxOf_lt_length_iff.mpr he
  rw [rawEdgeOffset, rawPathOffsets, hidx]
  rw [TDAFrontier.Basic.partialSums_dropLast_getD (rawPathWidths P) hlt]
  rw [rawPathWidths_baseEdgeKey, ← List.map_take]
  rfl

private def rawPathNode (P : Patch.Sparse) (e : List ℕ) (base i : ℕ) : ℕ :=
  let a := e.getD 0 0
  let b := e.getD 1 0
  let w := rawWireWeight P e
  if i == 0 then a
  else if i < w then rawPortSize P + base + (i - 1)
  else b

private theorem rawPathNode_baseEdgeKey (P : Patch.Sparse)
    (e : EdgeOf (wirePlan P).base) (i : ℕ) :
    rawPathNode P (baseEdgeKey P e) (blockPrefix (baseFaces P 1) (pathWidth P) e) i =
      wireVertexID P (wirePathTag (wirePlan P) e i) := by
  rw [wirePathTag_eq]
  simp only [rawPathNode]
  rw [rawWireWeight_baseEdgeKey P e, rawPortSize_eq P, baseEdgeKey_endpoints P e]
  by_cases hzero : i = 0
  · subst i
    simp [pathTag, wireVertexID]
  · by_cases hlt : i < (wirePlan P).weight e
    · simp [pathTag, wireVertexID, hzero, hlt]
    · simp [pathTag, wireVertexID, hzero, hlt]

private def rawPathBlock (P : Patch.Sparse) (target : List Bool)
    (p : List ℕ × ℕ) : List (List ℕ × Bool) :=
    (List.range (rawWireWeight P p.1)).map fun j =>
      (rawEdgeRecord (rawPathNode P p.1 p.2 j) (rawPathNode P p.1 p.2 (j + 1)),
        rawWireBit P target p.1)

private theorem rawPathBlock_baseEdgeKey (P : Patch.Sparse) (target : List Bool)
    (e : EdgeOf (wirePlan P).base) :
    rawPathBlock P target
        (baseEdgeKey P e, blockPrefix (baseFaces P 1) (pathWidth P) e) =
      (List.finRange ((wirePlan P).weight e)).map fun j =>
        (faceRecord P (edgeTags (wirePlan P) (.inl ⟨e, j⟩)),
          segmentBit P target (.inl ⟨e, j⟩)) := by
  simp only [rawPathBlock]
  rw [rawWireWeight_baseEdgeKey]
  rw [← List.map_coe_finRange_eq_range, List.map_map]
  apply List.map_congr_left
  intro j hj
  change (rawEdgeRecord
      (rawPathNode P (baseEdgeKey P e) (blockPrefix (baseFaces P 1) (pathWidth P) e) j.val)
      (rawPathNode P (baseEdgeKey P e) (blockPrefix (baseFaces P 1) (pathWidth P) e) (j.val + 1)),
    rawWireBit P target (baseEdgeKey P e)) =
      (faceRecord P (edgeTags (wirePlan P) (.inl ⟨e, j⟩)),
        segmentBit P target (.inl ⟨e, j⟩))
  rw [rawPathNode_baseEdgeKey P e j.val,
    rawPathNode_baseEdgeKey P e (j.val + 1),
    rawWireBit_baseEdgeKey P target e j,
    edgeRecord_tagList]
  simp [edgeTagList, rawEdgeRecord_eq_insertionSort, sortedTagList]

private def rawPathPairs (P : Patch.Sparse) (target : List Bool) :
    List (List ℕ × Bool) :=
  ((rawBaseEdges P).zip (rawPathOffsets P)).flatMap (rawPathBlock P target)

private theorem rawPathPairs_baseFaces (P : Patch.Sparse) (target : List Bool) :
    rawPathPairs P target =
      (baseFaces P 1).flatMap fun e =>
        (List.finRange ((wirePlan P).weight e)).map fun j =>
          (faceRecord P (edgeTags (wirePlan P) (.inl ⟨e, j⟩)),
            segmentBit P target (.inl ⟨e, j⟩)) := by
  classical
  let : BEq (EdgeOf (wirePlan P).base) := instBEqOfDecidableEq
  have hzip : (rawBaseEdges P).zip (rawPathOffsets P) =
      (baseFaces P 1).map fun e =>
        (baseEdgeKey P e, blockPrefix (baseFaces P 1) (pathWidth P) e) := by
    rw [rawBaseEdges_baseEdgeKey, rawPathOffsets, rawPathWidths_baseEdgeKey]
    simpa [blockPrefix] using
      (TDAFrontier.Basic.zip_map_partialSums_dropLast_eq_prefix
        (baseFaces P 1) (baseEdgeKey P) (pathWidth P) (baseFaces_nodup P 1))
  rw [rawPathPairs, hzip]
  have hflat (xs : List (EdgeOf (wirePlan P).base)) :
      (xs.map (fun e => (baseEdgeKey P e,
        blockPrefix (baseFaces P 1) (pathWidth P) e))).flatMap (rawPathBlock P target) =
      xs.flatMap (fun e =>
        (List.finRange ((wirePlan P).weight e)).map fun j =>
          (faceRecord P (edgeTags (wirePlan P) (.inl ⟨e, j⟩)),
            segmentBit P target (.inl ⟨e, j⟩))) := by
    induction xs with
    | nil => rfl
    | cons e xs ih =>
      simp only [List.map_cons, List.flatMap_cons]
      rw [rawPathBlock_baseEdgeKey, ih]
  exact hflat (baseFaces P 1)

private def rawPathRecords (P : Patch.Sparse) (target : List Bool) : List (List ℕ) :=
  (rawPathPairs P target).map Prod.fst

private def rawPathBits (P : Patch.Sparse) (target : List Bool) : List Bool :=
  (rawPathPairs P target).map Prod.snd

private def rawPathsEnd (P : Patch.Sparse) : ℕ :=
  rawPortSize P + (rawPathWidths P).sum

private theorem rawPathsEnd_eq (P : Patch.Sparse) : rawPathsEnd P = pathsEnd P := by
  simp [rawPathsEnd, rawPortSize_eq, rawPathWidths_baseEdgeKey, pathsEnd]

private def rawTriangleSides (q : List ℕ) : List (List ℕ) :=
  [rawEdgeRecord (q.getD 0 0) (q.getD 1 0),
    rawEdgeRecord (q.getD 1 0) (q.getD 2 0),
    rawEdgeRecord (q.getD 0 0) (q.getD 2 0)]

private theorem rawTriangleSides_baseTriangleKey (P : Patch.Sparse)
    (t : Face (wirePlan P).base.toPre 2) :
    rawTriangleSides (baseTriangleKey P t) =
      [baseEdgeKey P (wireSide (wirePlan P) t 0),
        baseEdgeKey P (wireSide (wirePlan P) t 1),
        baseEdgeKey P (wireSide (wirePlan P) t 2)] := by
  rw [baseTriangleKey_ordered]
  simp [rawTriangleSides, baseEdgeKey_side_zero, baseEdgeKey_side_one, baseEdgeKey_side_two]

private def rawTrianglePerimeter (P : Patch.Sparse) (q : List ℕ) : ℕ :=
  (rawTriangleSides q).map (rawWireWeight P) |>.sum

private theorem rawTrianglePerimeter_baseTriangleKey (P : Patch.Sparse)
    (t : Face (wirePlan P).base.toPre 2) :
    rawTrianglePerimeter P (baseTriangleKey P t) = wirePerimeter (wirePlan P) t := by
  simp [rawTrianglePerimeter, rawTriangleSides_baseTriangleKey, rawWireWeight_baseEdgeKey,
    wirePerimeter]
  ring

private theorem rawTriangleSides_poly :
    ComputableInPolyTime rawTriangleSides (encList encUnary) (encList (encList encUnary)) := by
  polytime [rawTriangleSides, rawEdgeRecord]

private def rawCollarWidths (P : Patch.Sparse) : List ℕ :=
  (rawBaseTriangles P).map fun q => (3 * P.r + 1) * rawTrianglePerimeter P q + 1

private theorem rawCollarWidths_baseTriangleKey (P : Patch.Sparse) :
    rawCollarWidths P =
      (baseFaces P 2).map (wireCollarSize (wirePlan P)) := by
  unfold rawCollarWidths
  rw [rawBaseTriangles_baseTriangleKey, List.map_map]
  apply List.map_congr_left
  intro t ht
  change (3 * P.r + 1) * rawTrianglePerimeter P (baseTriangleKey P t) + 1 =
    (3 * P.r + 1) * wirePerimeter (wirePlan P) t + 1
  rw [rawTrianglePerimeter_baseTriangleKey]

private def rawCollarOffsets (P : Patch.Sparse) : List ℕ :=
  (rawCollarWidths P).partialSums.dropLast

private def rawTriangleOffset (P : Patch.Sparse) (q : List ℕ) : ℕ :=
  letI : BEq (List ℕ) := instBEqOfDecidableEq
  (rawCollarOffsets P).getD
    (@List.idxOf (List ℕ) instBEqOfDecidableEq q (rawBaseTriangles P)) 0

private theorem rawTriangleOffset_baseTriangleKey (P : Patch.Sparse)
    (t : Face (wirePlan P).base.toPre 2) :
    rawTriangleOffset P (baseTriangleKey P t) =
      blockPrefix (baseFaces P 2) (wireCollarSize (wirePlan P)) t := by
  classical
  let : BEq (List ℕ) := instBEqOfDecidableEq
  let : BEq (Face (wirePlan P).base.toPre 2) := instBEqOfDecidableEq
  have ht : t ∈ baseFaces P 2 := mem_baseFaces P 2 t
  have hidx : (rawBaseTriangles P).idxOf (baseTriangleKey P t) =
      (baseFaces P 2).idxOf t := by
    rw [rawBaseTriangles_baseTriangleKey]
    exact List.idxOf_map_injOn (baseFaces P 2) (baseTriangleKey P)
      (fun _ _ _ _ h => baseTriangleKey_injective P h) ht
  have hlt : (baseFaces P 2).idxOf t < (rawCollarWidths P).length := by
    rw [rawCollarWidths_baseTriangleKey, List.length_map]
    exact List.idxOf_lt_length_iff.mpr ht
  rw [rawTriangleOffset, rawCollarOffsets, hidx]
  rw [TDAFrontier.Basic.partialSums_dropLast_getD (rawCollarWidths P) hlt]
  rw [rawCollarWidths_baseTriangleKey, ← List.map_take]
  rfl

private def rawRingNode (P : Patch.Sparse) (q : List ℕ) (base layer i : ℕ) : ℕ :=
  let sides := rawTriangleSides q
  let e₀ := sides.getD 0 []
  let e₁ := sides.getD 1 []
  let e₂ := sides.getD 2 []
  let w₀ := rawWireWeight P e₀
  let w₁ := rawWireWeight P e₁
  let w₂ := rawWireWeight P e₂
  let perimeter := w₀ + w₁ + w₂
  if layer == 0 then
    if i < w₀ then rawPathNode P e₀ (rawEdgeOffset P e₀) i
    else if i < w₀ + w₁ then rawPathNode P e₁ (rawEdgeOffset P e₁) (i - w₀)
    else rawPathNode P e₂ (rawEdgeOffset P e₂) (perimeter - i)
  else rawPathsEnd P + base + (layer - 1) * perimeter + i

private def rawTriangleCenter (P : Patch.Sparse) (q : List ℕ) (base : ℕ) : ℕ :=
  rawPathsEnd P + base + (3 * P.r + 1) * rawTrianglePerimeter P q

private theorem rawTriangleCenter_baseTriangleKey (P : Patch.Sparse)
    (t : Face (wirePlan P).base.toPre 2) :
    rawTriangleCenter P (baseTriangleKey P t) (rawTriangleOffset P (baseTriangleKey P t)) =
      wireVertexID P (.center t) := by
  rw [rawTriangleOffset_baseTriangleKey]
  unfold rawTriangleCenter
  rw [rawPathsEnd_eq, rawTrianglePerimeter_baseTriangleKey, wireCollarSize_eq,
    wirePerimeter_eq]
  simp [wireVertexID]

private theorem rawRingNode_baseTriangleKey (P : Patch.Sparse)
    (t : Face (wirePlan P).base.toPre 2) (k : Fin ((wirePlan P).depth + 1))
    (i : Fin (perimeter (wirePlan P) t)) :
    rawRingNode P (baseTriangleKey P t) (rawTriangleOffset P (baseTriangleKey P t))
        k.val i.val =
      wireVertexID P (wireRingTag (wirePlan P) t k i) := by
  rw [rawTriangleOffset_baseTriangleKey]
  simp only [wireCollarSize_eq]
  by_cases hk : k.val = 0
  · have hpos0 : 0 < (wirePlan P).weight (wireSide (wirePlan P) t 0) :=
      (wirePlan P).positive _
    have hw0 : (wirePlan P).weight (wireSide (wirePlan P) t 0) =
        (if (findRow P (side (wirePlan P) t 0)).isSome = true then 1 else 3 * P.r + 1) := by
      change (if (findRow P (wireSide (wirePlan P) t 0)).isSome = true then 1 else
        3 * P.r + 1) = _
      rw [wireSide_eq]
    have hw1 : (wirePlan P).weight (wireSide (wirePlan P) t 1) =
        (if (findRow P (side (wirePlan P) t 1)).isSome = true then 1 else 3 * P.r + 1) := by
      change (if (findRow P (wireSide (wirePlan P) t 1)).isSome = true then 1 else
        3 * P.r + 1) = _
      rw [wireSide_eq]
    have hw2 : (wirePlan P).weight (wireSide (wirePlan P) t 2) =
        (if (findRow P (side (wirePlan P) t 2)).isSome = true then 1 else 3 * P.r + 1) := by
      change (if (findRow P (wireSide (wirePlan P) t 2)).isSome = true then 1 else
        3 * P.r + 1) = _
      rw [wireSide_eq]
    by_cases hi : i.val = 0
    · have hpos0' : 0 < (if (findRow P (side (wirePlan P) t 0)).isSome = true then
          1 else 3 * P.r + 1) := by
        rw [← hw0]
        exact hpos0
      simp [rawRingNode, wireRingTag, wireVertexID, perimeter,
        wireSide_eq, hk, hi, hpos0', rawTriangleSides_baseTriangleKey,
        rawWireWeight_baseEdgeKey, rawEdgeOffset_baseEdgeKey, rawPathNode_baseEdgeKey]
    · by_cases h0 : i.val < (wirePlan P).weight (wireSide (wirePlan P) t 0)
      · have h0' : i.val < (if (findRow P (side (wirePlan P) t 0)).isSome = true then
            1 else 3 * P.r + 1) := by
          rw [← hw0]
          exact h0
        simp [rawRingNode, wireRingTag, wireVertexID, perimeter,
          wireSide_eq, hk, h0', rawTriangleSides_baseTriangleKey,
          rawWireWeight_baseEdgeKey, rawEdgeOffset_baseEdgeKey, rawPathNode_baseEdgeKey]
      · have h0' : ¬ i.val < (if (findRow P (side (wirePlan P) t 0)).isSome = true then
            1 else 3 * P.r + 1) := by
          intro hlt
          apply h0
          rw [hw0]
          exact hlt
        by_cases h1 : i.val < (wirePlan P).weight (wireSide (wirePlan P) t 0) +
            (wirePlan P).weight (wireSide (wirePlan P) t 1)
        · have h1' : i.val <
              (if (findRow P (side (wirePlan P) t 0)).isSome = true then 1 else 3 * P.r + 1) +
                (if (findRow P (side (wirePlan P) t 1)).isSome = true then 1 else 3 * P.r + 1) :=
              by
                rw [← hw0, ← hw1]
                exact h1
          simp [rawRingNode, wireRingTag, wireVertexID, perimeter,
            wireSide_eq, hk, h0', h1', rawTriangleSides_baseTriangleKey,
            rawWireWeight_baseEdgeKey, rawEdgeOffset_baseEdgeKey, rawPathNode_baseEdgeKey]
        · have h1' : ¬ i.val <
              (if (findRow P (side (wirePlan P) t 0)).isSome = true then 1 else 3 * P.r + 1) +
                (if (findRow P (side (wirePlan P) t 1)).isSome = true then 1 else 3 * P.r + 1) := by
            intro hlt
            apply h1
            rw [hw0, hw1]
            exact hlt
          simp [rawRingNode, wireRingTag, wireVertexID, wirePerimeter, perimeter,
            wireSide_eq, hk, h0', h1', rawTriangleSides_baseTriangleKey,
            rawWireWeight_baseEdgeKey, rawEdgeOffset_baseEdgeKey, rawPathNode_baseEdgeKey]
  · simp [rawRingNode, rawPathsEnd_eq, wireRingTag, wireVertexID, perimeter,
      wireSide_eq, hk,
      rawTriangleSides_baseTriangleKey,
      rawWireWeight_baseEdgeKey,
      Nat.add_assoc]

private def rawNextPosition (m i : ℕ) : ℕ :=
  if i + 1 < m then i + 1 else 0

private theorem rawNextPosition_fin (m : ℕ) (i : Fin m) :
    rawNextPosition m i.val = (Patch.cycNext i).val := by
  rw [Patch.cycNext_val]
  by_cases h : i.val + 1 < m
  · simp [rawNextPosition, h, Nat.mod_eq_of_lt h]
  · have hm : i.val + 1 = m := by omega
    simp [rawNextPosition, hm]

private def rawCollarEdgeLabel (P : Patch.Sparse) (qkey : List ℕ) (base : ℕ)
    {D m : ℕ} (q : CollarEdge D m) : List ℕ :=
  match q with
  | .ring j i => rawEdgeRecord
      (rawRingNode P qkey base (j.val + 1) i.val)
      (rawRingNode P qkey base (j.val + 1) (rawNextPosition m i.val))
  | .radial j i => rawEdgeRecord
      (rawRingNode P qkey base j.val i.val)
      (rawRingNode P qkey base (j.val + 1) i.val)
  | .diagonal j i => rawEdgeRecord
      (rawRingNode P qkey base j.val i.val)
      (rawRingNode P qkey base (j.val + 1) (rawNextPosition m i.val))
  | .spoke i => rawEdgeRecord
      (rawRingNode P qkey base D i.val) (rawTriangleCenter P qkey base)

private theorem rawCollarEdgeLabel_baseTriangleKey (P : Patch.Sparse)
    (t : Face (wirePlan P).base.toPre 2)
    (q : CollarEdge ((wirePlan P).depth) (perimeter (wirePlan P) t)) :
    rawCollarEdgeLabel P (baseTriangleKey P t)
        (rawTriangleOffset P (baseTriangleKey P t)) q =
      faceRecord P (edgeTags (wirePlan P) (.inr ⟨t, q⟩)) := by
  have hnode (k : Fin ((wirePlan P).depth + 1)) (i : Fin (perimeter (wirePlan P) t)) :
      rawRingNode P (baseTriangleKey P t)
          (rawTriangleOffset P (baseTriangleKey P t)) k.val i.val =
        wireVertexID P (wireRingTag (wirePlan P) t k i) :=
    rawRingNode_baseTriangleKey P t k i
  have hinner (j : Fin (wirePlan P).depth) (i : Fin (perimeter (wirePlan P) t)) :
      rawRingNode P (baseTriangleKey P t) (rawTriangleOffset P (baseTriangleKey P t))
          j.val i.val = wireVertexID P (wireRingTag (wirePlan P) t j.castSucc i) := by
    simpa using hnode j.castSucc i
  have houter (j : Fin (wirePlan P).depth) (i : Fin (perimeter (wirePlan P) t)) :
      rawRingNode P (baseTriangleKey P t) (rawTriangleOffset P (baseTriangleKey P t))
          (j.val + 1) i.val = wireVertexID P (wireRingTag (wirePlan P) t j.succ i) := by
    simpa using hnode j.succ i
  have hlast (i : Fin (perimeter (wirePlan P) t)) :
      rawRingNode P (baseTriangleKey P t) (rawTriangleOffset P (baseTriangleKey P t))
          (wirePlan P).depth i.val = wireVertexID P
            (wireRingTag (wirePlan P) t (Fin.last (wirePlan P).depth) i) := by
    have hdepth := (wirePlan P).depth_pos
    simpa [wireRingTag, lastBand, hdepth] using hnode (Fin.last _) i
  have hcenter := rawTriangleCenter_baseTriangleKey P t
  cases q with
  | ring j i =>
      simp only [rawCollarEdgeLabel]
      rw [rawNextPosition_fin, houter j i, houter j (Patch.cycNext i), edgeRecord_tagList]
      simp [edgeTagList, sortedTagList, rawEdgeRecord_eq_insertionSort, wireRingTag]
  | radial j i =>
      simp only [rawCollarEdgeLabel]
      rw [hinner j i, houter j i, edgeRecord_tagList]
      simp [edgeTagList, sortedTagList, rawEdgeRecord_eq_insertionSort, wireRingTag]
  | diagonal j i =>
      simp only [rawCollarEdgeLabel]
      rw [rawNextPosition_fin, hinner j i, houter j (Patch.cycNext i), edgeRecord_tagList]
      simp [edgeTagList, sortedTagList, rawEdgeRecord_eq_insertionSort, wireRingTag]
  | spoke i =>
      simp only [rawCollarEdgeLabel]
      change rawEdgeRecord
          (rawRingNode P (baseTriangleKey P t) (rawTriangleOffset P (baseTriangleKey P t))
            (wirePlan P).depth i.val)
          (rawTriangleCenter P (baseTriangleKey P t) (rawTriangleOffset P (baseTriangleKey P t))) =
        faceRecord P (edgeTags (wirePlan P) (.inr ⟨t, .spoke i⟩))
      rw [hlast i, hcenter, edgeRecord_tagList]
      simp [edgeTagList, sortedTagList, rawEdgeRecord_eq_insertionSort, wireRingTag,
        lastBand, wirePlan]

private def rawCollarTriangleLabel (P : Patch.Sparse) (qkey : List ℕ) (base : ℕ)
    {D m : ℕ} (q : CollarTri D m) : List ℕ :=
  match q with
  | .band j false i => rawTriangleRecord
      (rawRingNode P qkey base j.val i.val)
      (rawRingNode P qkey base j.val (rawNextPosition m i.val))
      (rawRingNode P qkey base (j.val + 1) (rawNextPosition m i.val))
  | .band j true i => rawTriangleRecord
      (rawRingNode P qkey base j.val i.val)
      (rawRingNode P qkey base (j.val + 1) i.val)
      (rawRingNode P qkey base (j.val + 1) (rawNextPosition m i.val))
  | .cap i => rawTriangleRecord
      (rawTriangleCenter P qkey base)
      (rawRingNode P qkey base D i.val)
      (rawRingNode P qkey base D (rawNextPosition m i.val))

private theorem rawCollarTriangleLabel_baseTriangleKey (P : Patch.Sparse)
    (t : Face (wirePlan P).base.toPre 2)
    (q : CollarTri ((wirePlan P).depth) (perimeter (wirePlan P) t)) :
    rawCollarTriangleLabel P (baseTriangleKey P t)
        (rawTriangleOffset P (baseTriangleKey P t)) q =
      faceRecord P (triTags (wirePlan P) ⟨t, q⟩) := by
  have hnode (k : Fin ((wirePlan P).depth + 1)) (i : Fin (perimeter (wirePlan P) t)) :
      rawRingNode P (baseTriangleKey P t)
          (rawTriangleOffset P (baseTriangleKey P t)) k.val i.val =
        wireVertexID P (wireRingTag (wirePlan P) t k i) :=
    rawRingNode_baseTriangleKey P t k i
  have hinner (j : Fin (wirePlan P).depth) (i : Fin (perimeter (wirePlan P) t)) :
      rawRingNode P (baseTriangleKey P t) (rawTriangleOffset P (baseTriangleKey P t))
          j.val i.val = wireVertexID P (wireRingTag (wirePlan P) t j.castSucc i) := by
    simpa using hnode j.castSucc i
  have houter (j : Fin (wirePlan P).depth) (i : Fin (perimeter (wirePlan P) t)) :
      rawRingNode P (baseTriangleKey P t) (rawTriangleOffset P (baseTriangleKey P t))
          (j.val + 1) i.val = wireVertexID P (wireRingTag (wirePlan P) t j.succ i) := by
    simpa using hnode j.succ i
  have hlast (i : Fin (perimeter (wirePlan P) t)) :
      rawRingNode P (baseTriangleKey P t) (rawTriangleOffset P (baseTriangleKey P t))
          (wirePlan P).depth i.val = wireVertexID P
            (wireRingTag (wirePlan P) t (Fin.last (wirePlan P).depth) i) := by
    have hdepth := (wirePlan P).depth_pos
    simpa [wireRingTag, lastBand, hdepth] using hnode (Fin.last _) i
  have hcenter := rawTriangleCenter_baseTriangleKey P t
  cases q with
  | band j s i =>
      cases s with
      | false =>
          simp only [rawCollarTriangleLabel, rawNextPosition_fin]
          rw [hinner j i, hinner j (Patch.cycNext i), houter j (Patch.cycNext i),
            triRecord_tagList]
          simp [triTagList, sortedTagList, rawTriangleRecord_eq_insertionSort, wireRingTag]
      | true =>
          simp only [rawCollarTriangleLabel, rawNextPosition_fin]
          rw [hinner j i, houter j i, houter j (Patch.cycNext i), triRecord_tagList]
          simp [triTagList, sortedTagList, rawTriangleRecord_eq_insertionSort, wireRingTag]
  | cap i =>
      simp only [rawCollarTriangleLabel]
      change rawTriangleRecord
          (rawTriangleCenter P (baseTriangleKey P t) (rawTriangleOffset P (baseTriangleKey P t)))
          (rawRingNode P (baseTriangleKey P t) (rawTriangleOffset P (baseTriangleKey P t))
            (wirePlan P).depth i.val)
          (rawRingNode P (baseTriangleKey P t) (rawTriangleOffset P (baseTriangleKey P t))
            (wirePlan P).depth (rawNextPosition (perimeter (wirePlan P) t) i.val)) =
        faceRecord P (triTags (wirePlan P) ⟨t, .cap i⟩)
      rw [hcenter, hlast i, rawNextPosition_fin, hlast (Patch.cycNext i), triRecord_tagList]
      simp [triTagList, sortedTagList, rawTriangleRecord_eq_insertionSort, wireRingTag,
        lastBand, wirePlan]

private def rawCollarEdgesFor (P : Patch.Sparse) (q : List ℕ) (base : ℕ) : List (List ℕ) :=
  let depth := 3 * P.r + 1
  let perimeter := rawTrianglePerimeter P q
  (List.range depth).flatMap (fun j =>
    ((List.range perimeter).map fun i =>
        rawEdgeRecord (rawRingNode P q base (j + 1) i)
          (rawRingNode P q base (j + 1) (rawNextPosition perimeter i))) ++
      ((List.range perimeter).map fun i =>
        rawEdgeRecord (rawRingNode P q base j i) (rawRingNode P q base (j + 1) i)) ++
      ((List.range perimeter).map fun i =>
        rawEdgeRecord (rawRingNode P q base j i)
          (rawRingNode P q base (j + 1) (rawNextPosition perimeter i)))) ++
    (List.range perimeter).map fun i =>
      rawEdgeRecord (rawRingNode P q base depth i) (rawTriangleCenter P q base)

private def rawCollarEdgesForLabels (P : Patch.Sparse) (q : List ℕ) (base : ℕ) :
    List (List ℕ) :=
  (collarEdgeLabels (3 * P.r + 1) (rawTrianglePerimeter P q)
    (List.finRange (rawTrianglePerimeter P q))).map (rawCollarEdgeLabel P q base)

private theorem rawCollarEdgesFor_eq_labels (P : Patch.Sparse) (q : List ℕ) (base : ℕ) :
    rawCollarEdgesFor P q base = rawCollarEdgesForLabels P q base := by
  simp only [rawCollarEdgesFor, rawCollarEdgesForLabels, collarEdgeLabels]
  rw [← List.map_coe_finRange_eq_range]
  rw [← List.map_coe_finRange_eq_range (n := 3 * P.r + 1)]
  simp only [List.flatMap_map, List.map_flatMap, List.map_append, List.map_map]
  congr 1

private theorem rawCollarEdgesFor_baseTriangleKey (P : Patch.Sparse)
    (t : Face (wirePlan P).base.toPre 2) :
    rawCollarEdgesFor P (baseTriangleKey P t)
        (rawTriangleOffset P (baseTriangleKey P t)) =
      (collarEdgeLabels (wirePlan P).depth (perimeter (wirePlan P) t)
        (wirePositions (wirePlan P) t)).map fun q =>
          faceRecord P (edgeTags (wirePlan P) (.inr ⟨t, q⟩)) := by
  rw [rawCollarEdgesFor_eq_labels]
  unfold rawCollarEdgesForLabels
  rw [rawTrianglePerimeter_baseTriangleKey, wirePerimeter_eq, wirePositions_eq]
  apply List.map_congr_left
  intro q hq
  exact rawCollarEdgeLabel_baseTriangleKey P t q

private def rawCollarEdgeRecords (P : Patch.Sparse) : List (List ℕ) :=
  ((rawBaseTriangles P).zip (rawCollarOffsets P)).flatMap fun p =>
    rawCollarEdgesFor P p.1 p.2

private def rawCollarTrianglesFor (P : Patch.Sparse) (q : List ℕ) (base : ℕ) :
    List (List ℕ) :=
  let depth := 3 * P.r + 1
  let perimeter := rawTrianglePerimeter P q
  ((List.range depth).flatMap fun j =>
    (List.range perimeter).flatMap fun i =>
      [rawTriangleRecord (rawRingNode P q base j i)
        (rawRingNode P q base j (rawNextPosition perimeter i))
        (rawRingNode P q base (j + 1) (rawNextPosition perimeter i)),
       rawTriangleRecord (rawRingNode P q base j i)
        (rawRingNode P q base (j + 1) i)
        (rawRingNode P q base (j + 1) (rawNextPosition perimeter i))]) ++
    (List.range perimeter).map fun i =>
      rawTriangleRecord (rawTriangleCenter P q base) (rawRingNode P q base depth i)
        (rawRingNode P q base depth (rawNextPosition perimeter i))

private def rawCollarTrianglesForLabels (P : Patch.Sparse) (q : List ℕ) (base : ℕ) :
    List (List ℕ) :=
  (collarTriLabels (3 * P.r + 1) (rawTrianglePerimeter P q)
    (List.finRange (rawTrianglePerimeter P q))).map (rawCollarTriangleLabel P q base)

private theorem rawCollarTrianglesFor_eq_labels (P : Patch.Sparse) (q : List ℕ) (base : ℕ) :
    rawCollarTrianglesFor P q base = rawCollarTrianglesForLabels P q base := by
  simp only [rawCollarTrianglesFor, rawCollarTrianglesForLabels, collarTriLabels]
  rw [← List.map_coe_finRange_eq_range]
  rw [← List.map_coe_finRange_eq_range (n := 3 * P.r + 1)]
  simp only [List.flatMap_map, List.map_flatMap, List.map_append, List.map_map]
  congr 1

private theorem rawCollarTrianglesFor_baseTriangleKey (P : Patch.Sparse)
    (t : Face (wirePlan P).base.toPre 2) :
    rawCollarTrianglesFor P (baseTriangleKey P t)
        (rawTriangleOffset P (baseTriangleKey P t)) =
      (collarTriLabels (wirePlan P).depth (perimeter (wirePlan P) t)
        (wirePositions (wirePlan P) t)).map fun q =>
          faceRecord P (triTags (wirePlan P) ⟨t, q⟩) := by
  rw [rawCollarTrianglesFor_eq_labels]
  unfold rawCollarTrianglesForLabels
  rw [rawTrianglePerimeter_baseTriangleKey, wirePerimeter_eq, wirePositions_eq]
  apply List.map_congr_left
  intro q hq
  exact rawCollarTriangleLabel_baseTriangleKey P t q

private def rawCollarTriangleRecords (P : Patch.Sparse) : List (List ℕ) :=
  ((rawBaseTriangles P).zip (rawCollarOffsets P)).flatMap fun p =>
    rawCollarTrianglesFor P p.1 p.2

private def rawVertexCount (P : Patch.Sparse) : ℕ :=
  rawPathsEnd P + (rawCollarWidths P).sum

private def rawVertexRecords (P : Patch.Sparse) : List (List ℕ) :=
  (List.range (rawVertexCount P)).map fun i => [i]

private def rawCollarEdgeCount (P : Patch.Sparse) : ℕ :=
  ((rawBaseTriangles P).map fun q =>
    (3 * (3 * P.r + 1) + 1) * rawTrianglePerimeter P q).sum

private def rawCollarEdgeZeros (P : Patch.Sparse) : List Bool :=
  List.replicate (rawCollarEdgeCount P) false

private def rawValidCycle (P : Patch.Sparse) (target : List Bool) (k : ℕ) : CycleWire :=
  (rawVertexRecords P ++ rawPathRecords P target ++
      rawCollarEdgeRecords P ++ rawCollarTriangleRecords P,
    rawPathBits P target ++ rawCollarEdgeZeros P,
    3 * k)

private theorem rawCollarEdgeRecords_baseFaces (P : Patch.Sparse) :
    rawCollarEdgeRecords P =
      (baseFaces P 2).flatMap fun t =>
        (collarEdgeLabels (wirePlan P).depth (perimeter (wirePlan P) t)
          (wirePositions (wirePlan P) t)).map fun q =>
            faceRecord P (edgeTags (wirePlan P) (.inr ⟨t, q⟩)) := by
  classical
  let : BEq (Face (wirePlan P).base.toPre 2) := instBEqOfDecidableEq
  have hzip : (rawBaseTriangles P).zip (rawCollarOffsets P) =
      (baseFaces P 2).map fun t =>
        (baseTriangleKey P t,
          blockPrefix (baseFaces P 2) (wireCollarSize (wirePlan P)) t) := by
    rw [rawBaseTriangles_baseTriangleKey, rawCollarOffsets,
      rawCollarWidths_baseTriangleKey]
    simpa [blockPrefix] using
      (TDAFrontier.Basic.zip_map_partialSums_dropLast_eq_prefix
        (baseFaces P 2) (baseTriangleKey P) (wireCollarSize (wirePlan P))
        (baseFaces_nodup P 2))
  rw [rawCollarEdgeRecords, hzip]
  have hflat (xs : List (Face (wirePlan P).base.toPre 2)) :
      (xs.map (fun t => (baseTriangleKey P t,
        blockPrefix (baseFaces P 2) (wireCollarSize (wirePlan P)) t))).flatMap
          (fun p => rawCollarEdgesFor P p.1 p.2) =
        xs.flatMap (fun t => rawCollarEdgesFor P (baseTriangleKey P t)
          (blockPrefix (baseFaces P 2) (wireCollarSize (wirePlan P)) t)) := by
    induction xs with
    | nil => rfl
    | cons t xs ih =>
        simp only [List.map_cons, List.flatMap_cons]
        rw [ih]
  rw [hflat]
  apply List.flatMap_congr
  intro t _
  rw [← rawTriangleOffset_baseTriangleKey, rawCollarEdgesFor_baseTriangleKey]

private theorem rawCollarTriangleRecords_baseFaces (P : Patch.Sparse) :
    rawCollarTriangleRecords P =
      (baseFaces P 2).flatMap fun t =>
        (collarTriLabels (wirePlan P).depth (perimeter (wirePlan P) t)
          (wirePositions (wirePlan P) t)).map fun q =>
            faceRecord P (triTags (wirePlan P) ⟨t, q⟩) := by
  classical
  let : BEq (Face (wirePlan P).base.toPre 2) := instBEqOfDecidableEq
  have hzip : (rawBaseTriangles P).zip (rawCollarOffsets P) =
      (baseFaces P 2).map fun t =>
        (baseTriangleKey P t,
          blockPrefix (baseFaces P 2) (wireCollarSize (wirePlan P)) t) := by
    rw [rawBaseTriangles_baseTriangleKey, rawCollarOffsets,
      rawCollarWidths_baseTriangleKey]
    simpa [blockPrefix] using
      (TDAFrontier.Basic.zip_map_partialSums_dropLast_eq_prefix
        (baseFaces P 2) (baseTriangleKey P) (wireCollarSize (wirePlan P))
        (baseFaces_nodup P 2))
  rw [rawCollarTriangleRecords, hzip]
  have hflat (xs : List (Face (wirePlan P).base.toPre 2)) :
      (xs.map (fun t => (baseTriangleKey P t,
        blockPrefix (baseFaces P 2) (wireCollarSize (wirePlan P)) t))).flatMap
          (fun p => rawCollarTrianglesFor P p.1 p.2) =
        xs.flatMap (fun t => rawCollarTrianglesFor P (baseTriangleKey P t)
          (blockPrefix (baseFaces P 2) (wireCollarSize (wirePlan P)) t)) := by
    induction xs with
    | nil => rfl
    | cons t xs ih =>
        simp only [List.map_cons, List.flatMap_cons]
        rw [ih]
  rw [hflat]
  apply List.flatMap_congr
  intro t _
  rw [← rawTriangleOffset_baseTriangleKey, rawCollarTrianglesFor_baseTriangleKey]

private theorem rawVertexCount_eq (P : Patch.Sparse) :
    rawVertexCount P = vertexCount P := by
  simp [rawVertexCount, rawPathsEnd_eq, rawCollarWidths_baseTriangleKey, vertexCount]

private theorem rawVertexRecords_eq (P : Patch.Sparse) :
    rawVertexRecords P = (List.range (vertexCount P)).map fun i => [i] := by
  rw [rawVertexRecords, rawVertexCount_eq]

private theorem rawCollarEdgeCount_eq (P : Patch.Sparse) :
    rawCollarEdgeCount P = collarEdgeCount P := by
  unfold rawCollarEdgeCount collarEdgeCount
  rw [rawBaseTriangles_baseTriangleKey, List.map_map]
  congr 1
  apply List.map_congr_left
  intro t _
  change (3 * (3 * P.r + 1) + 1) * rawTrianglePerimeter P (baseTriangleKey P t) =
    (3 * (wirePlan P).depth + 1) * wirePerimeter (wirePlan P) t
  rw [rawTrianglePerimeter_baseTriangleKey]

private theorem rawCollarEdgeZeros_eq (P : Patch.Sparse) :
    rawCollarEdgeZeros P = List.replicate (collarEdgeCount P) false := by
  simp [rawCollarEdgeZeros, rawCollarEdgeCount_eq]

private theorem rawPathRecords_eq (P : Patch.Sparse) (target : List Bool) :
    rawPathRecords P target =
      (baseFaces P 1).flatMap fun e =>
        (List.finRange ((wirePlan P).weight e)).map fun j =>
          faceRecord P (edgeTags (wirePlan P) (.inl ⟨e, j⟩)) := by
  rw [rawPathRecords, rawPathPairs_baseFaces]
  simp only [List.map_flatMap, List.map_map, Function.comp_def]

private theorem rawPathBits_eq_pathBits (P : Patch.Sparse) (target : List Bool) :
    rawPathBits P target = pathBits P target := by
  rw [rawPathBits, rawPathPairs_baseFaces]
  unfold pathBits
  simp only [List.map_flatMap, List.map_map, Function.comp_def]
  apply List.flatMap_congr
  intro e he
  simp [segmentBit, List.map_const', List.length_finRange]

private theorem rawCollarEdgeRecords_eq (P : Patch.Sparse) :
    rawCollarEdgeRecords P =
      (baseFaces P 2).flatMap fun t =>
        (collarEdgeLabels (wirePlan P).depth (perimeter (wirePlan P) t)
          (wirePositions (wirePlan P) t)).map fun q =>
            faceRecord P (edgeTags (wirePlan P) (.inr ⟨t, q⟩)) :=
  rawCollarEdgeRecords_baseFaces P

private theorem rawCollarTriangleRecords_eq (P : Patch.Sparse) :
    rawCollarTriangleRecords P =
      (baseFaces P 2).flatMap fun t =>
        (collarTriLabels (wirePlan P).depth (perimeter (wirePlan P) t)
          (wirePositions (wirePlan P) t)).map fun q =>
            faceRecord P (triTags (wirePlan P) ⟨t, q⟩) :=
  rawCollarTriangleRecords_baseFaces P

private theorem rawEdgeRecords_eq (P : Patch.Sparse) (target : List Bool) :
    rawPathRecords P target ++ rawCollarEdgeRecords P = edgeRecords P := by
  rw [rawPathRecords_eq, rawCollarEdgeRecords_eq]
  simp [edgeRecords, wireEdgeLabels, List.map_append, List.map_flatMap,
    List.map_map, Function.comp_def]

private theorem rawTriangleRecords_eq (P : Patch.Sparse) :
    rawCollarTriangleRecords P = triangleRecords P := by
  rw [rawCollarTriangleRecords_eq]
  simp [triangleRecords, wireTriLabels, List.map_flatMap, List.map_map, Function.comp_def]

private theorem rawValidCycle_eq_wireRecords (P : Patch.Sparse) (target : List Bool) (k : ℕ) :
    rawValidCycle P target k = wireRecords P target k := by
  unfold rawValidCycle
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · dsimp only
    rw [wireRecords_faces, rawVertexRecords_eq, ← rawEdgeRecords_eq P target,
      rawTriangleRecords_eq]
    simp only [List.append_assoc]
  · dsimp only
    rw [wireRecords_bits, rawPathBits_eq_pathBits, rawCollarEdgeZeros_eq]
  · rfl

private theorem rawBaseEdges_poly :
    ComputableInPolyTime rawBaseEdges encSparse (encList (encList encUnary)) := by
  have hskel : ComputableInPolyTime erasedB7Skeleton encSparse
      (encList (encList encUnary)) := patchEmit_poly
  have htest : ComputableInPolyTime
      (fun p : Patch.Sparse × List ℕ => p.2.length == 2)
      (encProd encSparse (encList encUnary)) encBool := by
    polytime
  exact ComputableInPolyTime.filterWithInput hskel htest

private theorem rawBaseTriangles_poly :
    ComputableInPolyTime rawBaseTriangles encSparse (encList (encList encUnary)) := by
  have hskel : ComputableInPolyTime erasedB7Skeleton encSparse
      (encList (encList encUnary)) := patchEmit_poly
  have htest : ComputableInPolyTime
      (fun p : Patch.Sparse × List ℕ => p.2.length == 3)
      (encProd encSparse (encList encUnary)) encBool := by
    polytime
  exact ComputableInPolyTime.filterWithInput hskel htest

private theorem rawRowEdgeKeys_poly :
    ComputableInPolyTime rawRowEdgeKeys encUnary (encList (encList encUnary)) := by
  polytime [rawRowEdgeKeys, rawEdgeRecord]

private theorem rawRowIndex_poly₂ :
    ComputableInPolyTime (fun p : ℕ × List ℕ => rawRowIndex p.1 p.2)
      (encProd encUnary (encList encUnary)) encUnary := by
  change ComputableInPolyTime
    (fun p : ℕ × List ℕ =>
      @List.idxOf (List ℕ) instBEqOfDecidableEq p.2 (rawRowEdgeKeys p.1))
    (encProd encUnary (encList encUnary)) encUnary
  have hlist : ComputableInPolyTime
      (fun p : ℕ × List ℕ => rawRowEdgeKeys p.1)
      (encProd encUnary (encList encUnary)) (encList (encList encUnary)) :=
    rawRowEdgeKeys_poly.comp (fst encUnary (encList encUnary))
  exact ComputableInPolyTime.idxOfWithInput hlist
    (snd encUnary (encList encUnary))

private def rawWeightAtIndex (r index : ℕ) : ℕ :=
  if index < 3 * r then 1 else 3 * r + 1

private theorem rawWeightAtIndex_poly :
    ComputableInPolyTime (fun p : ℕ × ℕ => rawWeightAtIndex p.1 p.2)
      (encProd encUnary encUnary) encUnary := by
  polytime [rawWeightAtIndex]

private theorem sparseRows_poly :
    ComputableInPolyTime (fun p : Patch.Sparse × List ℕ => p.1.r)
      (encProd encSparse (encList encUnary)) encUnary := by
  polytime

private theorem rawWireWeight_poly :
    ComputableInPolyTime (fun p : Patch.Sparse × List ℕ => rawWireWeight p.1 p.2)
      (encProd encSparse (encList encUnary)) encUnary := by
  have hr := sparseRows_poly
  have hi : ComputableInPolyTime
      (fun p : Patch.Sparse × List ℕ => rawRowIndex p.1.r p.2)
      (encProd encSparse (encList encUnary)) encUnary := by
    exact rawRowIndex_poly₂.comp (hr.prod (snd encSparse (encList encUnary)))
  have h := rawWeightAtIndex_poly.comp (hr.prod hi)
  exact h.of_enc_eq fun p => rfl

private def rawBitAtIndex (r : ℕ) (target : List Bool) (index : ℕ) : Bool :=
  if index < 3 * r then target.getD (index / 3) false else false

private theorem rawBitAtIndex_poly :
    ComputableInPolyTime
      (fun p : ℕ × (List Bool × ℕ) => rawBitAtIndex p.1 p.2.1 p.2.2)
      (encProd encUnary (encProd encBits encUnary)) encBool := by
  polytime [rawBitAtIndex]

private theorem rawWireBit_poly :
    ComputableInPolyTime
      (fun p : Patch.Sparse × (List Bool × List ℕ) => rawWireBit p.1 p.2.1 p.2.2)
      (encProd encSparse (encProd encBits (encList encUnary))) encBool := by
  have hr : ComputableInPolyTime
      (fun p : Patch.Sparse × (List Bool × List ℕ) => p.1.r)
      (encProd encSparse (encProd encBits (encList encUnary))) encUnary := by
    polytime
  have ht : ComputableInPolyTime
      (fun p : Patch.Sparse × (List Bool × List ℕ) => p.2.1)
      (encProd encSparse (encProd encBits (encList encUnary))) encBits := by
    exact (fst encBits (encList encUnary)).comp
      (snd encSparse (encProd encBits (encList encUnary)))
  have hparams := snd encSparse (encProd encBits (encList encUnary))
  have he : ComputableInPolyTime
      (fun p : Patch.Sparse × (List Bool × List ℕ) => p.2.2)
      (encProd encSparse (encProd encBits (encList encUnary))) (encList encUnary) := by
    exact (snd encBits (encList encUnary)).comp hparams
  have hi : ComputableInPolyTime
      (fun p : Patch.Sparse × (List Bool × List ℕ) => rawRowIndex p.1.r p.2.2)
      (encProd encSparse (encProd encBits (encList encUnary))) encUnary :=
    rawRowIndex_poly₂.comp (hr.prod he)
  exact (rawBitAtIndex_poly.comp (hr.prod (ht.prod hi))).of_enc_eq fun _ => rfl

attribute [local fun_prop] rawEdgeRecord_poly rawTriangleRecord_poly
  rawWireWeight_poly rawWireBit_poly rawPortSize_poly

private theorem rawPathWidths_poly :
    ComputableInPolyTime rawPathWidths encSparse (encList encUnary) := by
  change ComputableInPolyTime
    (fun P => (rawBaseEdges P).map fun e => rawWireWeight P e - 1)
    encSparse (encList encUnary)
  have hsub : ComputableInPolyTime (fun n : ℕ => n - 1) encUnary encUnary := by
    polytime
  exact ComputableInPolyTime.mapWithInput rawBaseEdges_poly
    (hsub.comp rawWireWeight_poly)

private theorem rawPathOffsets_poly :
    ComputableInPolyTime rawPathOffsets encSparse (encList encUnary) := by
  change ComputableInPolyTime (fun P => (rawPathWidths P).partialSums.dropLast)
    encSparse (encList encUnary)
  exact ComputableInPolyTime.listDropLast (ComputableInPolyTime.partialSums rawPathWidths_poly)

private theorem rawPathBlock_poly :
    ComputableInPolyTime
      (fun p : (Patch.Sparse × List Bool) × (List ℕ × ℕ) =>
        rawPathBlock p.1.1 p.1.2 p.2)
      (encProd (encProd encSparse encBits) (encProd (encList encUnary) encUnary))
      (encList (encProd (encList encUnary) encBool)) := by
  polytime [rawPathBlock, rawEdgeRecord, rawPathNode]

private theorem rawPathPairs_poly :
    ComputableInPolyTime
      (fun p : Patch.Sparse × List Bool => rawPathPairs p.1 p.2)
      (encProd encSparse encBits) (encList (encProd (encList encUnary) encBool)) := by
  have hedges : ComputableInPolyTime
      (fun p : Patch.Sparse × List Bool => rawBaseEdges p.1)
      (encProd encSparse encBits) (encList (encList encUnary)) :=
    rawBaseEdges_poly.comp (fst encSparse encBits)
  have hoffsets : ComputableInPolyTime
      (fun p : Patch.Sparse × List Bool => rawPathOffsets p.1)
      (encProd encSparse encBits) (encList encUnary) :=
    rawPathOffsets_poly.comp (fst encSparse encBits)
  have hzip := (ComputableInPolyTime.zip (encList encUnary) encUnary).comp
    (hedges.prod hoffsets)
  exact ComputableInPolyTime.flatMapWithInput hzip rawPathBlock_poly

private theorem rawPathRecords_poly :
    ComputableInPolyTime
      (fun p : Patch.Sparse × List Bool => rawPathRecords p.1 p.2)
      (encProd encSparse encBits) (encList (encList encUnary)) := by
  have hfst : ComputableInPolyTime
      (fun p : (Patch.Sparse × List Bool) × (List ℕ × Bool) => p.2.1)
      (encProd (encProd encSparse encBits) (encProd (encList encUnary) encBool))
      (encList encUnary) := by
    polytime
  exact ComputableInPolyTime.mapWithInput (f := fun _ p => p.1) rawPathPairs_poly hfst

private theorem rawPathBits_poly :
    ComputableInPolyTime
      (fun p : Patch.Sparse × List Bool => rawPathBits p.1 p.2)
      (encProd encSparse encBits) encBits := by
  have hsnd : ComputableInPolyTime
      (fun p : (Patch.Sparse × List Bool) × (List ℕ × Bool) => p.2.2)
      (encProd (encProd encSparse encBits) (encProd (encList encUnary) encBool)) encBool := by
    polytime
  exact (bits_encList_polyTime encBool).2.comp
    (ComputableInPolyTime.mapWithInput (f := fun _ p => p.2) rawPathPairs_poly hsnd)

private theorem rawTrianglePerimeter_poly :
    ComputableInPolyTime
      (fun p : Patch.Sparse × List ℕ => rawTrianglePerimeter p.1 p.2)
      (encProd encSparse (encList encUnary)) encUnary := by
  polytime [rawTrianglePerimeter, rawTriangleSides, rawEdgeRecord]

attribute [local fun_prop] rawTrianglePerimeter_poly

private theorem rawCollarWidths_poly :
    ComputableInPolyTime rawCollarWidths encSparse (encList encUnary) := by
  have hbody : ComputableInPolyTime
      (fun p : Patch.Sparse × List ℕ =>
        (3 * p.1.r + 1) * rawTrianglePerimeter p.1 p.2 + 1)
      (encProd encSparse (encList encUnary)) encUnary := by
    polytime
  exact ComputableInPolyTime.mapWithInput rawBaseTriangles_poly hbody

private theorem rawCollarOffsets_poly :
    ComputableInPolyTime rawCollarOffsets encSparse (encList encUnary) := by
  change ComputableInPolyTime (fun P => (rawCollarWidths P).partialSums.dropLast)
    encSparse (encList encUnary)
  exact ComputableInPolyTime.listDropLast (ComputableInPolyTime.partialSums rawCollarWidths_poly)

private theorem rawEdgeOffset_poly :
    ComputableInPolyTime (fun p : Patch.Sparse × List ℕ => rawEdgeOffset p.1 p.2)
      (encProd encSparse (encList encUnary)) encUnary := by
  let : BEq (List ℕ) := instBEqOfDecidableEq
  let : LawfulBEq (List ℕ) := by infer_instance
  have hindex : ComputableInPolyTime
      (fun p : Patch.Sparse × List ℕ =>
        (rawBaseEdges p.1).idxOf p.2)
      (encProd encSparse (encList encUnary)) encUnary := by
    exact ComputableInPolyTime.idxOfWithInput
      (rawBaseEdges_poly.comp (fst encSparse (encList encUnary)))
      (snd encSparse (encList encUnary))
  have hprefix : ComputableInPolyTime
      (fun p : Patch.Sparse × List ℕ => rawPathOffsets p.1)
      (encProd encSparse (encList encUnary)) (encList encUnary) :=
    rawPathOffsets_poly.comp (fst encSparse (encList encUnary))
  exact ComputableInPolyTime.listGetDWithInput hprefix hindex 0

private theorem rawPathsEnd_poly :
    ComputableInPolyTime rawPathsEnd encSparse encUnary := by
  have hsum := ComputableInPolyTime.unary_sum.comp rawPathWidths_poly
  have hadd : ComputableInPolyTime (fun p : ℕ × ℕ => p.1 + p.2)
      (encProd encUnary encUnary) encUnary := by
    polytime
  exact hadd.comp (rawPortSize_poly.prod hsum)

private theorem rawPathNode_poly :
    ComputableInPolyTime
      (fun p : Patch.Sparse × (List ℕ × (ℕ × ℕ)) =>
        rawPathNode p.1 p.2.1 p.2.2.1 p.2.2.2)
      (encProd encSparse (encProd (encList encUnary) (encProd encUnary encUnary))) encUnary := by
  polytime [rawPathNode]

attribute [local fun_prop] rawEdgeOffset_poly rawPathsEnd_poly rawPathNode_poly
  rawTrianglePerimeter_poly rawTriangleSides_poly rawCollarWidths_poly rawCollarOffsets_poly

private theorem rawTriangleCenter_poly :
    ComputableInPolyTime
      (fun p : Patch.Sparse × (List ℕ × ℕ) => rawTriangleCenter p.1 p.2.1 p.2.2)
      (encProd encSparse (encProd (encList encUnary) encUnary)) encUnary := by
  polytime [rawTriangleCenter]

attribute [local fun_prop] rawTriangleCenter_poly

private theorem rawRingNode_poly :
    ComputableInPolyTime
      (fun p : Patch.Sparse × (List ℕ × (ℕ × ℕ × ℕ)) =>
        rawRingNode p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
      (encProd encSparse
        (encProd (encList encUnary) (encProd encUnary (encProd encUnary encUnary)))) encUnary := by
  polytime [rawRingNode]

private theorem rawNextPosition_poly :
    ComputableInPolyTime (fun p : ℕ × ℕ => rawNextPosition p.1 p.2)
      (encProd encUnary encUnary) encUnary := by
  polytime [rawNextPosition]

attribute [local fun_prop] rawEdgeOffset_poly rawPathsEnd_poly rawPathNode_poly
  rawTriangleCenter_poly rawRingNode_poly rawNextPosition_poly rawCollarWidths_poly
  rawCollarOffsets_poly rawTrianglePerimeter_poly

private theorem rawCollarEdgesFor_poly :
    ComputableInPolyTime
      (fun p : Patch.Sparse × (List ℕ × ℕ) => rawCollarEdgesFor p.1 p.2.1 p.2.2)
      (encProd encSparse (encProd (encList encUnary) encUnary))
      (encList (encList encUnary)) := by
  polytime [rawCollarEdgesFor]

private theorem rawCollarTrianglesFor_poly :
    ComputableInPolyTime
      (fun p : Patch.Sparse × (List ℕ × ℕ) => rawCollarTrianglesFor p.1 p.2.1 p.2.2)
      (encProd encSparse (encProd (encList encUnary) encUnary))
      (encList (encList encUnary)) := by
  polytime [rawCollarTrianglesFor]

attribute [local fun_prop] rawCollarEdgesFor_poly rawCollarTrianglesFor_poly

private theorem rawCollarEdgeRecords_poly :
    ComputableInPolyTime rawCollarEdgeRecords encSparse (encList (encList encUnary)) := by
  have hlist := (ComputableInPolyTime.zip (encList encUnary) encUnary).comp
    (rawBaseTriangles_poly.prod rawCollarOffsets_poly)
  exact ComputableInPolyTime.flatMapWithInput hlist rawCollarEdgesFor_poly

private theorem rawCollarTriangleRecords_poly :
    ComputableInPolyTime rawCollarTriangleRecords encSparse
      (encList (encList encUnary)) := by
  have hlist := (ComputableInPolyTime.zip (encList encUnary) encUnary).comp
    (rawBaseTriangles_poly.prod rawCollarOffsets_poly)
  exact ComputableInPolyTime.flatMapWithInput hlist rawCollarTrianglesFor_poly

private theorem rawVertexCount_poly :
    ComputableInPolyTime rawVertexCount encSparse encUnary := by
  have hsum := ComputableInPolyTime.unary_sum.comp rawCollarWidths_poly
  have hadd : ComputableInPolyTime (fun p : ℕ × ℕ => p.1 + p.2)
      (encProd encUnary encUnary) encUnary := by
    polytime
  exact hadd.comp (rawPathsEnd_poly.prod hsum)

private theorem rawVertexRecords_poly :
    ComputableInPolyTime rawVertexRecords encSparse (encList (encList encUnary)) := by
  have hrange := ComputableInPolyTime.unary_range' rawVertexCount_poly
  have hsingleton : ComputableInPolyTime
      (fun p : Patch.Sparse × ℕ => [p.2])
      (encProd encSparse encUnary) (encList encUnary) := by
    polytime
  exact ComputableInPolyTime.mapWithInput hrange hsingleton

private theorem rawCollarEdgeCount_poly :
    ComputableInPolyTime rawCollarEdgeCount encSparse encUnary := by
  have hblock : ComputableInPolyTime
      (fun p : Patch.Sparse × List ℕ =>
        (3 * (3 * p.1.r + 1) + 1) * rawTrianglePerimeter p.1 p.2)
      (encProd encSparse (encList encUnary)) encUnary := by
    polytime
  have hblocks : ComputableInPolyTime
      (fun P => (rawBaseTriangles P).map fun q =>
        (3 * (3 * P.r + 1) + 1) * rawTrianglePerimeter P q)
      encSparse (encList encUnary) := ComputableInPolyTime.mapWithInput
    (f := fun P q => (3 * (3 * P.r + 1) + 1) * rawTrianglePerimeter P q)
    rawBaseTriangles_poly hblock
  exact ComputableInPolyTime.unary_sum.comp hblocks

private theorem rawCollarEdgeZeros_poly :
    ComputableInPolyTime rawCollarEdgeZeros encSparse encBits := by
  have hfalse : ComputableInPolyTime (fun _ : Patch.Sparse => false) encSparse encBool := by
    exact ComputableInPolyTime.const false
  exact (bits_encList_polyTime encBool).2.comp
    (ComputableInPolyTime.replicate rawCollarEdgeCount_poly hfalse)

private theorem rawValidCycle_poly :
    ComputableInPolyTime
      (fun p : Patch.Sparse × (List Bool × ℕ) => rawValidCycle p.1 p.2.1 p.2.2)
      (encProd encSparse (encProd encBits encNat)) encCycle := by
  let encFace := encList encUnary
  have hsrc : ComputableInPolyTime
      (fun p : Patch.Sparse × (List Bool × ℕ) => (p.1, p.2.1))
      (encProd encSparse (encProd encBits encNat)) (encProd encSparse encBits) := by
    exact (fst encSparse (encProd encBits encNat)).prod
      ((fst encBits encNat).comp (snd encSparse (encProd encBits encNat)))
  have hvertices := rawVertexRecords_poly.comp
    (fst encSparse (encProd encBits encNat))
  have hpaths := rawPathRecords_poly.comp hsrc
  have hcollarEdges := rawCollarEdgeRecords_poly.comp
    (fst encSparse (encProd encBits encNat))
  have htriangles := rawCollarTriangleRecords_poly.comp
    (fst encSparse (encProd encBits encNat))
  have happend := ComputableInPolyTime.listAppend encFace
  have hfaces₁ := happend.comp (hvertices.prod hpaths)
  have hfaces₂ := happend.comp (hfaces₁.prod hcollarEdges)
  have hfaces := happend.comp (hfaces₂.prod htriangles)
  have hbits₁ := rawPathBits_poly.comp hsrc
  have hbits₂ := rawCollarEdgeZeros_poly.comp
    (fst encSparse (encProd encBits encNat))
  have hbits := ComputableInPolyTime.bitsAppend hbits₁ hbits₂
  have hbitsFramed := (bits_encList_polyTime encBool).1.comp hbits
  have hthreshold : ComputableInPolyTime
      (fun p : Patch.Sparse × (List Bool × ℕ) => 3 * p.2.2)
      (encProd encSparse (encProd encBits encNat)) encNat := by
    polytime
  simpa [rawValidCycle, encCycle] using (hfaces.prod (hbitsFramed.prod hthreshold))

attribute [local fun_prop] rawBaseEdges_poly rawBaseTriangles_poly rawRowIndex_poly₂
  rawWireWeight_poly rawWireBit_poly rawPathWidths_poly rawPathOffsets_poly rawPortSize_poly
  rawEdgeOffset_poly rawPathsEnd_poly rawPathBlock_poly rawPathPairs_poly rawPathRecords_poly
  rawPathBits_poly

private def checkedUnitParams (s : EquationWire) : Patch.Sparse × (List Bool × ℕ) :=
  (sparseOfEquation s, (s.2.2.1, s.2.2.2))

attribute [local fun_prop] equationValidBits_poly sparseOfEquation_poly

private theorem checkedUnitWire_poly :
    ComputableInPolyTime checkedUnitWire encEq
      (encSum encUnit (encProd encSparse (encProd encBits encNat))) := by
  have hyes : ComputableInPolyTime (fun s => Sum.inr (checkedUnitParams s)) encEq
      (encSum encUnit (encProd encSparse (encProd encBits encNat))) := by
    polytime [checkedUnitParams]
  have hno : ComputableInPolyTime (fun _ : EquationWire => Sum.inl ()) encEq
      (encSum encUnit (encProd encSparse (encProd encBits encNat))) := by
    polytime
  exact equationValidBits_poly.ite hyes hno

private theorem emitValidParams_poly :
    ComputableInPolyTime emitValidParams
      (encProd encSparse (encProd encBits encNat)) encCycle := by
  exact rawValidCycle_poly.of_enc_eq fun p =>
    congrArg encCycle (rawValidCycle_eq_wireRecords p.1 p.2.1 p.2.2).symm

private theorem emitCheckedUnit_poly :
    ComputableInPolyTime emitCheckedUnit
      (encSum encUnit (encProd encSparse (encProd encBits encNat))) encCycle := by
  have hleft : ComputableInPolyTime (fun _ : Unit => ([[]], [], 0)) encUnit encCycle := by
    polytime
  change ComputableInPolyTime
    (Sum.elim (fun _ : Unit => ([[]], [], 0)) emitValidParams)
    (encSum encUnit (encProd encSparse (encProd encBits encNat))) encCycle
  exact ComputableInPolyTime.sumElim hleft emitValidParams_poly

/-- The exact H7 emitter runs in polynomial time under the equation and cycle encodings. -/
theorem unit_poly : ComputableInPolyTime emitUnit encEq encCycle := by
  have h := emitCheckedUnit_poly.comp checkedUnitWire_poly
  exact h.of_enc_eq fun s => congrArg encCycle (emitUnit_eq_checked s)

private theorem systemOfDM_valid (inst : ThreeDMInstance) :
    equationValid (systemOfDM inst) := by
  unfold systemOfDM
  split
  · exact h6Wire_valid _ _
  · exact rejectedWire_valid _

private theorem systemOfDM_threshold (inst : ThreeDMInstance) :
    (systemOfDM inst).2.2.2 = inst.size := by
  unfold systemOfDM
  split <;> rfl

private theorem unitLE_cast
    {r c c' : ℕ} {P : Patch.Ports r c} {Q : Patch.Ports r c'}
    (hcols : c' = c)
    (hrows : ∀ j : Fin c', Q.rows j = P.rows (Fin.cast hcols j))
    (b : Fin r → F) (k : ℕ) :
    unitLE Q b k ↔ unitLE P b k := by
  cases hcols
  cases P with
  | mk pRows =>
    cases Q with
    | mk qRows =>
      have hPQ : qRows = pRows := funext hrows
      subst qRows
      rfl

private theorem h6Wire_strict_no (q : ℕ) (T : List (Fin q × Fin q × Fin q))
    (hv : equationValid (h6Wire q T)) (h : ¬ Perfect q T) :
    ¬ unitLE (decodePorts (h6Wire q T) hv) (decodeTarget (h6Wire q T) hv) (3 * q + 2) := by
  have hc : (h6Wire q T).2.1.length = T.length := by simp [h6Wire]
  rw [decodeTarget_h6Wire q T hv]
  intro hu
  exact strict_no q T h
    ((unitLE_cast hc (decodePorts_h6Wire_row q T hv hc) (rhs q T.length) (3 * q + 2)).mp hu)

private theorem rejected_strict_no (q : ℕ) (hv : equationValid (rejectedWire q)) :
    ¬ unitLE (decodePorts (rejectedWire q) hv) (decodeTarget (rejectedWire q) hv)
      (3 * q + 2) := by
  intro hu
  obtain ⟨x, hx⟩ := (unit_iff _ _ _).mp hu
  rw [rejected_residual_weight q hv x] at hx
  omega

/-- A NO instance of 3DM emits a cycle wire that fails the replacement threshold `3q+2`. -/
private theorem emitted_strict_no (inst : ThreeDMInstance) (h : inst ∉ ThreeDM) :
    ((emitUnit (systemOfDM inst)).1, (emitUnit (systemOfDM inst)).2.1,
      3 * inst.size + 2) ∉ cycleYes := by
  have key : ∀ s : EquationWire, s = systemOfDM inst → ∀ hs : equationValid s,
      ¬ unitLE (decodePorts s hs) (decodeTarget s hs) (3 * inst.size + 2) := by
    intro s hseq hs
    by_cases hr : candidatesInRange inst = true
    · rw [systemOfDM, dite_eq_left hr] at hseq
      subst hseq
      apply h6Wire_strict_no
      intro hp
      apply h
      apply (systemOfDM_iff inst).mpr
      rw [systemOfDM, dite_eq_left hr]
      exact (h6Wire_yes_iff_perfect _ _).mpr hp
    · rw [systemOfDM, dite_eq_right hr] at hseq
      subst hseq
      exact rejected_strict_no _ hs
  have hs := systemOfDM_valid inst
  intro hmem
  exact key _ rfl hs
    (((emitUnit_decode (systemOfDM inst) hs).2.2 (3 * inst.size + 2)).mp hmem)

/-- Every 3DM instance emits a valid cycle wire whose threshold is `3q`. -/
private theorem emitted_valid (inst : ThreeDMInstance) :
    cycleValid (emitUnit (systemOfDM inst)) ∧
      (emitUnit (systemOfDM inst)).2.2 = 3 * inst.size := by
  have h := emitUnit_decode (systemOfDM inst) (systemOfDM_valid inst)
  refine ⟨h.1, ?_⟩
  rw [h.2.1, systemOfDM_threshold]

/-- A YES instance of 3DM emits a cycle wire in `cycleYes` at its emitted threshold `3q`. -/
private theorem emitted_yes (inst : ThreeDMInstance) (h : inst ∈ ThreeDM) :
    ((emitUnit (systemOfDM inst)).1, (emitUnit (systemOfDM inst)).2.1,
      3 * inst.size) ∈ cycleYes := by
  rw [← (emitted_valid inst).2]
  exact (emitUnit_iff (systemOfDM inst)).mp ((systemOfDM_iff inst).mp h)

/-- The exact unit-weight cycle language is NP-hard under `encCycle`, by the polynomial-time
reductions from three-dimensional matching through `systemOfDM` and `emitUnit`. -/
theorem unit_hard : NPHard encCycle cycleYes :=
  NPHard.trans ThreeDM_npHard
    (PolyTimeReducible.trans ⟨systemOfDM, dm_poly, systemOfDM_iff⟩
      ⟨emitUnit, unit_poly, emitUnit_iff⟩)

end TDA.Simplicial.Localization
