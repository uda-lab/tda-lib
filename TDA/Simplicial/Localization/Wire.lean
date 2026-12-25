import TDA.Simplicial.Localization.Transfer
import TDA.Simplicial.Patch.Emit

set_option autoImplicit false

open TDA.Simplicial.Localization
open scoped Matrix

namespace TDA.Simplicial.Localization

/-- A finite system of binary equations, its target vector, and a residual threshold. -/
abbrev EquationWire := ℕ × List (List ℕ) × List Bool × ℕ

/-- A list encoded finite simplicial complex, an edge cycle, and a support threshold. -/
abbrev CycleWire := List (List ℕ) × List Bool × ℕ

/-- An equation wire is valid when its target has one bit per row and each column occurrence
names a row in range. -/
private def equationValidBits (s : EquationWire) : Bool :=
  (s.2.2.1.length == s.1) &&
    (s.2.1.all fun col => col.all fun row => row < s.1)

def equationValid (s : EquationWire) : Prop :=
  ((s.2.2.1.length == s.1) &&
    (s.2.1.all fun col => col.all fun row => row < s.1)) = true

private theorem equationRowLt (s : EquationWire) (hs : equationValid s)
    (col : List ℕ) (hcol : col ∈ s.2.1) (row : ℕ) (hrow : row ∈ col) : row < s.1 := by
  have hbits : (s.2.2.1.length == s.1) = true ∧
      (s.2.1.all fun col => col.all fun row => row < s.1) = true := by
    simpa [equationValid, Bool.and_eq_true] using hs
  have hcols := List.all_eq_true.mp hbits.2
  have hrows := List.all_eq_true.mp (hcols col hcol)
  exact of_decide_eq_true (hrows row hrow)

/-- Decode every column occurrence to its corresponding row in `Fin r`. -/
def decodePorts (s : EquationWire) (hs : equationValid s) :
    Patch.Ports s.1 s.2.1.length := by
  refine ⟨fun j => ?_⟩
  let col := s.2.1.get j
  have hcol : col ∈ s.2.1 := by
    dsimp [col]
    exact List.get_mem s.2.1 j
  exact col.attach.map fun row => ⟨row.1, equationRowLt s hs col hcol row.1 row.2⟩

/-- Decode the target bits as a binary vector, with `false` represented by zero. -/
def decodeTarget (s : EquationWire) (_hs : equationValid s) :
    Fin s.1 → ZMod 2 := fun i => if s.2.2.1.getD i.val false then 1 else 0

/-- A valid source belongs to `equationYes` when its decoded residual has the stated weight. -/
def equationYes : Set EquationWire :=
  {s | ∃ hs : equationValid s,
    residualLE (decodePorts s hs) (decodeTarget s hs) s.2.2.2}

private def asSparse (s : EquationWire) : Patch.Sparse := by
  cases hr : s.1 with
  | zero => exact ⟨0, s.2.1.map fun _ => []⟩
  | succ r =>
    exact ⟨r + 1, s.2.1.map fun col =>
      col.map fun row => ⟨row % (r + 1), Nat.mod_lt _ (by omega)⟩⟩

private def baseEdges (P : Patch.Sparse) : List (List ℕ) :=
  (Patch.emit P).map Patch.Record.ids |>.filter fun q => q.length == 2

private def baseTriangles (P : Patch.Sparse) : List (List ℕ) :=
  (Patch.emit P).map Patch.Record.ids |>.filter fun q => q.length == 3

private def rowEdges (r : ℕ) : List (List ℕ) :=
  (Patch.emitRows r).map Patch.Record.ids |>.filter fun q => q.length == 2

private def sourceSize (s : EquationWire) : ℕ :=
  3 * s.1 + 4 * s.2.1.foldl (fun total col => total + col.length) 0 +
    5 * s.2.1.length + 3

private def edgeWeight (r : ℕ) (rows : List (List ℕ)) (e : List ℕ) : ℕ :=
  if e ∈ rows then 1 else 3 * r + 1

private def edgeInteriorCount (r : ℕ) (rows edges : List (List ℕ)) : ℕ :=
  edges.foldl (fun total e => total + edgeWeight r rows e - 1) 0

private def edgePrefix (r : ℕ) (rows edges : List (List ℕ)) (p : ℕ) : ℕ :=
  (edges.take p).foldl (fun total e => total + (edgeWeight r rows e - 1)) 0

private def pathVertices (n r : ℕ) (rows edges : List (List ℕ)) (p : ℕ) :
    List ℕ := Id.run do
  let e := edges.getD p []
  let start := n + edgePrefix r rows edges p
  match e with
  | [a, b] => return [a] ++ (List.range (edgeWeight r rows e - 1)).map (fun j => start + j) ++ [b]
  | _ => return []

private def edgeAtPath (n r : ℕ) (rows edges : List (List ℕ)) (p : ℕ) :
    List (List ℕ) := Id.run do
  let vs := pathVertices n r rows edges p
  return (List.range (vs.length - 1)).map fun j => [vs.getD j 0, vs.getD (j + 1) 0]

private def allPathEdges (n r : ℕ) (rows edges : List (List ℕ)) : List (List ℕ) :=
  go 0 edges
where
  go (p : ℕ) : List (List ℕ) → List (List ℕ)
    | [] => []
    | _ :: rest => edgeAtPath n r rows edges p ++ go (p + 1) rest

private def pathBit (rows : List (List ℕ)) (target : List Bool)
    (e : List ℕ) : Bool :=
  if e ∈ rows then target.getD ((e.getD 0 0) / 3) false else false

private def allPathBits (r : ℕ) (rows edges : List (List ℕ)) (target : List Bool) : List Bool :=
  edges.flatMap fun e => List.replicate (edgeWeight r rows e) (pathBit rows target e)

private def normalEdge (a b : ℕ) : List ℕ := if a ≤ b then [a, b] else [b, a]

private def pathBetween (n r : ℕ) (rows edges : List (List ℕ)) (a b : ℕ) : List ℕ :=
  let q := normalEdge a b
  let p := edges.idxOf q
  let vs := pathVertices n r rows edges p
  if a ≤ b then vs else vs.reverse

private def perimeterPath (n r : ℕ) (rows edges : List (List ℕ)) (tri : List ℕ) : List ℕ :=
  match tri with
  | [a, b, c] =>
      (pathBetween n r rows edges a b).dropLast ++
        (pathBetween n r rows edges b c).dropLast ++
        (pathBetween n r rows edges c a).dropLast
  | _ => []

private def collarDepth (r : ℕ) : ℕ := 3 * r + 1

private def collarPrefix (n r : ℕ) (rows edges triangles : List (List ℕ)) (p : ℕ) : ℕ :=
  (triangles.take p).foldl
    (fun total tri => total + collarDepth r * (perimeterPath n r rows edges tri).length + 1) 0

private def collarBase (n r : ℕ) (rows edges triangles : List (List ℕ)) (p : ℕ) : ℕ :=
  n + edgeInteriorCount r rows edges + collarPrefix n r rows edges triangles p

private def collarRings (n r : ℕ) (rows edges triangles : List (List ℕ)) (p : ℕ) :
    List (List ℕ) :=
  let perimeter := perimeterPath n r rows edges (triangles.getD p [])
  let m := perimeter.length
  let start := collarBase n r rows edges triangles p
  perimeter :: (List.range (collarDepth r)).map fun k =>
    (List.range m).map fun i => start + k * m + i

private def ringNext (m i : ℕ) : ℕ := if i + 1 < m then i + 1 else 0

private def collarEdgesAt (n r : ℕ) (rows edges triangles : List (List ℕ)) (p : ℕ) :
    List (List ℕ) := Id.run do
  let rings := collarRings n r rows edges triangles p
  let m := (rings.getD 0 []).length
  let bands := (List.range (collarDepth r)).flatMap fun j =>
    let outer := rings.getD j []
    let inner := rings.getD (j + 1) []
    let ring := (List.range m).map fun i =>
      normalEdge (inner.getD i 0) (inner.getD (ringNext m i) 0)
    let radial := (List.range m).map fun i =>
      normalEdge (outer.getD i 0) (inner.getD i 0)
    let diagonal := (List.range m).map fun i =>
      normalEdge (outer.getD i 0) (inner.getD (ringNext m i) 0)
    ring ++ radial ++ diagonal
  let last := rings.getD (collarDepth r) []
  let center := collarBase n r rows edges triangles p + collarDepth r * m
  let spokes := (List.range m).map fun i => normalEdge (last.getD i 0) center
  return bands ++ spokes

private def sortedFace (q : List ℕ) : List ℕ := q.mergeSort (fun a b => a ≤ b)

private def collarTrianglesAt (n r : ℕ) (rows edges triangles : List (List ℕ)) (p : ℕ) :
    List (List ℕ) := Id.run do
  let rings := collarRings n r rows edges triangles p
  let m := (rings.getD 0 []).length
  let bands := (List.range (collarDepth r)).flatMap fun j =>
    let outer := rings.getD j []
    let inner := rings.getD (j + 1) []
    (List.range m).flatMap fun i =>
      let next := ringNext m i
      [ sortedFace [outer.getD i 0, outer.getD next 0, inner.getD next 0]
      , sortedFace [outer.getD i 0, inner.getD i 0, inner.getD next 0] ]
  let last := rings.getD (collarDepth r) []
  let center := collarBase n r rows edges triangles p + collarDepth r * m
  let cap := (List.range m).map fun i =>
    sortedFace [center, last.getD i 0, last.getD (ringNext m i) 0]
  return bands ++ cap

private def allCollarEdges (n r : ℕ) (rows edges triangles : List (List ℕ)) :
    List (List ℕ) :=
  go 0 triangles
where
  go (p : ℕ) : List (List ℕ) → List (List ℕ)
    | [] => []
    | _ :: rest => collarEdgesAt n r rows edges triangles p ++ go (p + 1) rest

private def allCollarTriangles (n r : ℕ) (rows edges triangles : List (List ℕ)) :
    List (List ℕ) :=
  go 0 triangles
where
  go (p : ℕ) : List (List ℕ) → List (List ℕ)
    | [] => []
    | _ :: rest => collarTrianglesAt n r rows edges triangles p ++ go (p + 1) rest

/-- Serialize the subdivision of a valid binary equation system to its explicit simplex stream.
Invalid dimensions or row indices produce the empty-face sentinel. -/
def emitUnit (s : EquationWire) : CycleWire := by
  by_cases hs : equationValidBits s = true
  ·
    let P := asSparse s
    let edges := baseEdges P
    let triangles := baseTriangles P
    let rows := rowEdges s.1
    let n := sourceSize s
    let collarEdges := allCollarEdges n s.1 rows edges triangles
    let edgeList := allPathEdges n s.1 rows edges ++ collarEdges
    let edgeBits := allPathBits s.1 rows edges s.2.2.1 ++ List.replicate collarEdges.length false
    let triangleList := allCollarTriangles n s.1 rows edges triangles
    let vertexList := (List.range
      (n + edgeInteriorCount s.1 rows edges +
        triangles.foldl (fun total tri =>
          total + collarDepth s.1 * (perimeterPath n s.1 rows edges tri).length + 1) 0)).map
        fun v => [v]
    exact (vertexList ++ edgeList ++ triangleList, edgeBits, 3 * s.2.2.2)
  · exact ([[]], [], 0)

private def wireSize (faces : List (List ℕ)) : ℕ :=
  if faces.flatten = [] then 0 else faces.flatten.foldr max 0 + 1

private theorem mem_foldr_max_le {xs : List ℕ} {x : ℕ} (hx : x ∈ xs) :
    x ≤ xs.foldr max 0 := by
  induction xs with
  | nil => simp at hx
  | cons a xs ih =>
    simp only [List.mem_cons] at hx
    rw [List.foldr]
    rcases hx with rfl | hx
    · exact Nat.le_max_left _ _
    · exact le_trans (ih hx) (Nat.le_max_right _ _)

private def wireFin (w : CycleWire) (i : ℕ) (hi : i ∈ w.1.flatten) :
    Fin (wireSize w.1) := by
  have hne : w.1.flatten ≠ [] := by
    intro h
    simp [h] at hi
  refine ⟨i, ?_⟩
  unfold wireSize
  split_ifs with hempty
  · exact False.elim (hne hempty)
  · exact Nat.lt_succ_of_le (mem_foldr_max_le hi)

private noncomputable def wireGenerators (w : CycleWire) :
    List (Finset (Fin (wireSize w.1))) :=
  w.1.attach.map fun q =>
    (q.1.attach.map fun x =>
      wireFin w x.1 (List.mem_flatten.mpr ⟨q.1, q.2, x.2⟩)).toFinset

private noncomputable def wireComplex (w : CycleWire) : FiniteComplex (wireSize w.1) where
  faces := (wireGenerators w).toFinset.biUnion fun f => f.powerset.erase ∅
  nonempty := by
    intro f hf
    rcases Finset.mem_biUnion.mp hf with ⟨base, hbase, hface⟩
    exact (Finset.nonempty_iff_ne_empty).2 (Finset.mem_erase.mp hface).1
  downClosed := by
    intro f g hf hg hgf
    rcases Finset.mem_biUnion.mp hf with ⟨base, hbase, hface⟩
    have hne : g ≠ ∅ := (Finset.nonempty_iff_ne_empty).1 hg
    have hsub : g ⊆ base := hgf.trans (Finset.mem_powerset.mp
      (Finset.mem_erase.mp hface).2)
    exact Finset.mem_biUnion.mpr ⟨base, hbase,
      Finset.mem_erase.mpr ⟨hne, Finset.mem_powerset.mpr hsub⟩⟩

private def wireEdges (w : CycleWire) : List (List ℕ) :=
  w.1.filter fun q => q.length == 2

private def wireSelectedDegree (w : CycleWire) (v : ℕ) : ℕ :=
  ((wireEdges w).zip w.2.1).foldl
    (fun total edgeBit =>
      if edgeBit.2 && v ∈ edgeBit.1 then total + 1 else total) 0

private noncomputable def wireChain (w : CycleWire) :
    EdgeOf (wireComplex w) → F := fun e =>
  if w.2.1.getD ((wireEdges w).idxOf (e.1.image Fin.val).toList) false then 1 else 0

private def wireCycle (w : CycleWire) : Prop :=
  wireChain w ∈ coordinateCycles (wireComplex w).toPre F 1

/-- A cycle wire has sorted nonempty faces of dimensions zero through two, includes every
nonempty subface, assigns one bit to each edge in encounter order, and has even selected-edge
incidence at every listed vertex. -/
def cycleValid (w : CycleWire) : Prop :=
  (∀ q ∈ w.1, (q.length = 1 ∨ q.length = 2 ∨ q.length = 3) ∧ q.Pairwise (· < ·)) ∧
    w.1.Nodup ∧
    (∀ q ∈ w.1, ∀ u ∈ q.toFinset.powerset.erase ∅,
      ∃ q' ∈ w.1, q'.toFinset = u) ∧
    w.2.1.length = (wireEdges w).length ∧
    (∀ v ∈ w.1.flatten, wireSelectedDegree w v % 2 = 0) ∧
    wireCycle w

/-- A valid cycle wire belongs to `cycleYes` when its unit-weight homology class has a
representative with support at most its stored threshold. -/
def cycleYes : Set CycleWire :=
  {w | ∃ hw : cycleValid w,
    attainable (wireComplex w) (fun _ => 1)
      ⟨wireChain w, hw.2.2.2.2.2⟩ w.2.2}

end TDA.Simplicial.Localization
