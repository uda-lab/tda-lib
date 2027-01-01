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

Row emission, column emission, column recursion, serialization and the top-level evaluator work
are evaluated from counted primitives. The `value` and `work` accesses to a `Counted` wrapper
inside `bind` belong to that one-unit bind primitive and are not separate metered field reads.
Proof-only helper evaluations and the β₂ oracle's computation are outside the evaluator.
-/

/-- The declared input size: two headers, one slot per column, and one per row occurrence. -/
def inputWords (s : Sparse) : ℕ := 2 + s.cols.length + mass s.ports

/-- The input size including all declared rows, even those with no occurrences. -/
def scale (s : Sparse) : ℕ := inputWords s + s.r

/-- Result of the counted list emitter, its serialization pass, and envelope construction. -/
structure RunResult where
  /-- The emitted record stream, in the order of `emit`. -/
  stream : List Record
  /-- The fixed tag and vertex-word encoding of `stream`. -/
  wire : List ℕ
  /-- The word-operation charge for counted emission, serialization, and envelope evaluation. -/
  work : ℕ
  /-- The column count retained from the outer traversal of `Sparse.cols`. -/
  columnCount : ℕ
  /-- A verified input-derived envelope for non-work values, indices, offsets and wire positions. -/
  wordBound : ℕ

private structure RunPayload where
  stream : List Record
  wire : List ℕ
  columnCount : ℕ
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

/-- A value paired with the number of counted word operations used to construct it. -/
structure Counted (α : Type) where
  /-- The emitted value. -/
  value : α
  /-- Source-equation operation charge accumulated by counted binds. -/
  work : ℕ

private def Counted.pure {α : Type} (value : α) : Counted α := ⟨value, 0⟩

private def Counted.bind {α β : Type} (run : Counted α)
    (next : α → Counted β) : Counted β :=
  let tail := next run.value
  ⟨tail.value, run.work + tail.work + 1⟩

@[simp] private theorem Counted.bind_value {α β : Type} (run : Counted α)
    (next : α → Counted β) : (run.bind next).value = (next run.value).value := rfl

@[simp] private theorem Counted.bind_work {α β : Type} (run : Counted α)
    (next : α → Counted β) :
    (run.bind next).work = run.work + (next run.value).work + 1 := rfl

private def Counted.charge (work : ℕ) : Counted Unit := ⟨(), work⟩

private def Counted.tick : Counted Unit := Counted.charge 1

@[simp] private theorem Counted.pure_value {α : Type} (value : α) :
    (Counted.pure value).value = value := rfl

@[simp] private theorem Counted.pure_work {α : Type} (value : α) :
    (Counted.pure value).work = 0 := rfl

private def Counted.append {α : Type} (xs ys : List α) : Counted (List α) :=
  match xs with
  | [] => Counted.tick.bind fun _ => Counted.pure ys
  | x :: xs =>
      Counted.tick.bind fun _ =>
        Counted.tick.bind fun _ =>
          (Counted.append xs ys).bind fun tail =>
            Counted.tick.bind fun _ => Counted.pure (x :: tail)

@[simp] private theorem Counted.append_value {α : Type} (xs ys : List α) :
    (Counted.append xs ys).value = xs ++ ys := by
  induction xs with
  | nil => simp [Counted.append, Counted.bind_value, Counted.tick, Counted.charge,
      Counted.pure]
  | cons x xs ih => simp [Counted.append, Counted.bind_value, Counted.tick,
      Counted.charge, Counted.pure, ih]

@[simp] private theorem Counted.append_work {α : Type} (xs ys : List α) :
    (Counted.append xs ys).work = 7 * xs.length + 2 := by
  induction xs with
  | nil => simp [Counted.append, Counted.bind_work, Counted.tick, Counted.charge,
      Counted.pure]
  | cons x xs ih =>
      simp [Counted.append, Counted.bind_work, Counted.tick, Counted.charge,
        Counted.pure, ih]
      omega

private def Counted.listCons {α : Type} (head : Counted α)
    (tail : Counted (List α)) : Counted (List α) :=
  head.bind fun x =>
    tail.bind fun xs =>
      Counted.tick.bind fun _ => Counted.pure (x :: xs)

@[simp] private theorem Counted.listCons_value {α : Type} (head : Counted α)
    (tail : Counted (List α)) :
    (Counted.listCons head tail).value = head.value :: tail.value := by
  simp [Counted.listCons, Counted.bind_value, Counted.tick, Counted.charge,
    Counted.pure]

@[simp] private theorem Counted.listCons_work {α : Type} (head : Counted α)
    (tail : Counted (List α)) :
    (Counted.listCons head tail).work = head.work + tail.work + 4 := by
  simp [Counted.listCons, Counted.bind_work, Counted.tick, Counted.charge,
    Counted.pure]
  omega

private def Counted.readField {α β : Type} (value : α) (next : α → Counted β) :
    Counted β :=
  Counted.tick.bind fun _ => next value

@[simp] private theorem Counted.readField_value {α β : Type} (value : α)
    (next : α → Counted β) :
    (Counted.readField value next).value = (next value).value := by
  simp [Counted.readField, Counted.bind_value, Counted.tick, Counted.charge,
    Counted.pure]

@[simp] private theorem Counted.readField_work {α β : Type} (value : α)
    (next : α → Counted β) :
    (Counted.readField value next).work = (next value).work + 2 := by
  simp [Counted.readField, Counted.bind_work, Counted.tick, Counted.charge,
    Counted.pure]
  omega

private def Counted.rangeFrom (n : ℕ) (acc : List ℕ) : Counted (List ℕ) :=
  match n with
  | 0 => Counted.tick.bind fun _ => Counted.pure acc
  | n + 1 =>
      Counted.tick.bind fun _ =>
        Counted.tick.bind fun _ =>
          Counted.tick.bind fun _ => Counted.rangeFrom n (n :: acc)

private def Counted.map {α β : Type} (f : α → Counted β) :
    List α → Counted (List β)
  | [] => Counted.tick.bind fun _ => Counted.pure []
  | x :: xs =>
      Counted.tick.bind fun _ =>
        Counted.tick.bind fun _ =>
          (f x).bind fun y =>
            (Counted.map f xs).bind fun ys =>
              Counted.tick.bind fun _ => Counted.pure (y :: ys)

private def Counted.flatMap {α β : Type} (f : α → Counted (List β)) :
    List α → Counted (List β)
  | [] => Counted.tick.bind fun _ => Counted.pure []
  | x :: xs =>
      Counted.tick.bind fun _ =>
        Counted.tick.bind fun _ =>
          (f x).bind fun head =>
            (Counted.flatMap f xs).bind fun tail => Counted.append head tail

private def Counted.rangeMap {α : Type} (n : ℕ) (f : ℕ → Counted α) :
    Counted (List α) :=
  (Counted.rangeFrom n []).bind fun indices => Counted.map f indices

private def Counted.rangeFlatMap {α : Type} (n : ℕ) (f : ℕ → Counted (List α)) :
    Counted (List α) :=
  (Counted.rangeFrom n []).bind fun indices => Counted.flatMap f indices

private def Counted.choose {α : Type} (p : Prop) [Decidable p]
    (yes no : Unit → Counted α) : Counted α :=
  Counted.tick.bind fun _ =>
    Counted.tick.bind fun _ => if p then yes () else no ()

@[simp] private theorem Counted.choose_value {α : Type} (p : Prop) [Decidable p]
    (yes no : Unit → Counted α) :
    (Counted.choose p yes no).value = if p then (yes ()).value else (no ()).value := by
  by_cases h : p <;>
    simp [Counted.choose, Counted.bind_value, Counted.tick, Counted.charge, h]

private def Counted.natOp (value : ℕ) : Counted ℕ :=
  Counted.tick.bind fun _ => Counted.pure value

private def Counted.rangeMapAddThree {α : Type} (k : ℕ) (f : ℕ → Counted α) :
    Counted (List α) :=
  (Counted.natOp (k + 3)).bind fun n => Counted.rangeMap n f

private def Counted.listLength {α : Type} : List α → Counted ℕ
  | [] => Counted.tick.bind fun _ => Counted.pure 0
  | _ :: xs =>
      Counted.tick.bind fun _ =>
        Counted.tick.bind fun _ =>
          (Counted.listLength xs).bind fun n => Counted.natOp (n + 1)

private def Counted.vertexRecord (a : ℕ) : Counted Record :=
  Counted.tick.bind fun _ => Counted.pure (.v a)

private def Counted.edgeRecord (a b : ℕ) : Counted Record :=
  Counted.choose (a ≤ b)
    (fun _ => Counted.tick.bind fun _ => Counted.pure (.e a b))
    (fun _ => Counted.tick.bind fun _ => Counted.pure (.e b a))

private def Counted.compareSwap (a b : ℕ) : Counted (ℕ × ℕ) :=
  Counted.choose (a ≤ b)
    (fun _ => Counted.tick.bind fun _ => Counted.pure (a, b))
    (fun _ => Counted.tick.bind fun _ => Counted.pure (b, a))

private def Counted.readPair {α β γ : Type} (pair : Counted (α × β))
    (next : α → β → Counted γ) : Counted γ :=
  pair.bind fun value =>
    Counted.tick.bind fun _ =>
      Counted.tick.bind fun _ =>
        next value.1 value.2

@[simp] private theorem Counted.readPair_value {α β γ : Type}
    (pair : Counted (α × β)) (next : α → β → Counted γ) :
    (Counted.readPair pair next).value = (next pair.value.1 pair.value.2).value := by
  simp [Counted.readPair, Counted.bind_value, Counted.tick, Counted.charge,
    Counted.pure]

@[simp] private theorem Counted.readPair_work {α β γ : Type}
    (pair : Counted (α × β)) (next : α → β → Counted γ) :
    (Counted.readPair pair next).work =
      pair.work + (next pair.value.1 pair.value.2).work + 5 := by
  simp [Counted.readPair, Counted.bind_work, Counted.tick, Counted.charge,
    Counted.pure]
  omega

private def Counted.triangleRecord (a b c : ℕ) : Counted Record :=
  Counted.readPair (Counted.compareSwap a b) fun a₁ b₁ =>
    Counted.readPair (Counted.compareSwap b₁ c) fun b₂ c₂ =>
      Counted.readPair (Counted.compareSwap a₁ b₂) fun a₃ b₃ =>
        Counted.tick.bind fun _ => Counted.pure (.t a₃ b₃ c₂)

private def Counted.rowId (i t : ℕ) : Counted ℕ :=
  Counted.tick.bind fun _ =>
    Counted.tick.bind fun _ => Counted.pure (TDA.Simplicial.Patch.rowId i t)

private def Counted.rimId (base i : ℕ) : Counted ℕ :=
  Counted.tick.bind fun _ =>
    Counted.tick.bind fun _ => Counted.pure (TDA.Simplicial.Patch.rimId base i)

private def Counted.collarId (base k s t : ℕ) : Counted ℕ :=
  Counted.tick.bind fun _ =>
    Counted.tick.bind fun _ =>
      Counted.tick.bind fun _ =>
        Counted.tick.bind fun _ =>
          Counted.tick.bind fun _ =>
            Counted.pure (TDA.Simplicial.Patch.collarId base k s t)

private def Counted.gapId (base s t : ℕ) : Counted ℕ :=
  Counted.choose (t = 0) (fun _ => Counted.pure base) (fun _ =>
    Counted.choose (t = 1)
      (fun _ => Counted.tick.bind fun _ =>
        Counted.tick.bind fun _ => Counted.pure (base + 2 + s))
      (fun _ => Counted.tick.bind fun _ =>
        Counted.tick.bind fun _ => Counted.pure (base + 3 + s)))

private def Counted.nextThree (i : ℕ) : Counted ℕ :=
  Counted.choose (i = 2) (fun _ => Counted.pure 0)
    (fun _ => Counted.natOp (i + 1))

private def Counted.rimNext (k i : ℕ) : Counted ℕ :=
  Counted.tick.bind fun _ =>
    Counted.choose (i = k + 2) (fun _ => Counted.pure 0)
      (fun _ => Counted.natOp (i + 1))

private def Counted.finRowId {r : ℕ} (row : Fin r) (t : ℕ) : Counted ℕ :=
  Counted.tick.bind fun _ => Counted.rowId row.val t

private def Counted.portEdgeRecord {r : ℕ} (base k s : ℕ) (row : Fin r)
    (q t : ℕ) : Counted Record :=
  (Counted.nextThree t).bind fun next =>
    Counted.choose (q = 0)
      (fun _ => (Counted.collarId base k s t).bind fun a =>
        (Counted.collarId base k s next).bind fun b => Counted.edgeRecord a b)
      (fun _ => Counted.choose (q = 1)
        (fun _ => (Counted.gapId base s t).bind fun a =>
          (Counted.collarId base k s t).bind fun b => Counted.edgeRecord a b)
        (fun _ => Counted.choose (q = 2)
          (fun _ => (Counted.gapId base s t).bind fun a =>
            (Counted.collarId base k s next).bind fun b => Counted.edgeRecord a b)
          (fun _ => Counted.choose (q = 3)
            (fun _ => (Counted.collarId base k s t).bind fun a =>
              (Counted.finRowId row t).bind fun b => Counted.edgeRecord a b)
            (fun _ => (Counted.collarId base k s t).bind fun a =>
              (Counted.finRowId row next).bind fun b => Counted.edgeRecord a b))))

private def Counted.stripTriangleRecord {r : ℕ} (base k s : ℕ) (row : Fin r)
    (stage shape t : ℕ) : Counted Record :=
  (Counted.nextThree t).bind fun next =>
    Counted.choose (stage = 0)
      (fun _ => (Counted.gapId base s t).bind fun a =>
        (Counted.gapId base s next).bind fun aNext =>
          (Counted.collarId base k s t).bind fun b =>
            (Counted.collarId base k s next).bind fun bNext =>
              Counted.choose (shape = 0)
                (fun _ => Counted.triangleRecord a aNext bNext)
                (fun _ => Counted.triangleRecord a b bNext))
      (fun _ => (Counted.collarId base k s t).bind fun a =>
        (Counted.collarId base k s next).bind fun aNext =>
          (Counted.finRowId row t).bind fun b =>
            (Counted.finRowId row next).bind fun bNext =>
              Counted.choose (shape = 0)
                (fun _ => Counted.triangleRecord a aNext bNext)
                (fun _ => Counted.triangleRecord a b bNext))

private def Counted.portVertices (base k s : ℕ) : Counted (List Record) :=
  Counted.rangeMap 3 fun t =>
    (Counted.collarId base k s t).bind fun id => Counted.vertexRecord id

private def Counted.portEdgeMap {r : ℕ} (base k s : ℕ) (row : Fin r) (q : ℕ) :
    Counted (List Record) :=
  Counted.rangeMap 3 fun t => Counted.portEdgeRecord base k s row q t

private def Counted.portEdges {r : ℕ} (base k s : ℕ) (row : Fin r) :
    Counted (List Record) :=
  Counted.rangeFlatMap 5 fun q => Counted.portEdgeMap base k s row q

private def Counted.stripTriangleMap {r : ℕ} (base k s : ℕ) (row : Fin r)
    (stage shape : ℕ) : Counted (List Record) :=
  Counted.rangeMap 3 fun t => Counted.stripTriangleRecord base k s row stage shape t

private def Counted.stripTrianglesForStage {r : ℕ} (base k s : ℕ) (row : Fin r)
    (stage : ℕ) : Counted (List Record) :=
  Counted.rangeFlatMap 2 fun shape =>
    Counted.stripTriangleMap base k s row stage shape

private def Counted.portTriangles {r : ℕ} (base k s : ℕ) (row : Fin r) :
    Counted (List Record) :=
  Counted.rangeFlatMap 2 fun stage => Counted.stripTrianglesForStage base k s row stage

private def Counted.emitColumnPort {r : ℕ} (base k s : ℕ) (row : Fin r) :
    Counted (List Record) :=
  (Counted.portVertices base k s).bind fun vertices =>
    (Counted.portEdges base k s row).bind fun edges =>
      (Counted.portTriangles base k s row).bind fun triangles =>
        (Counted.append vertices edges).bind fun leftRecords =>
          Counted.append leftRecords triangles

private def Counted.shellVertices (base k : ℕ) : Counted (List Record) :=
  (Counted.vertexRecord base).bind fun lowerPole =>
    (Counted.natOp (base + 1)).bind fun upperId =>
      (Counted.vertexRecord upperId).bind fun upperPole =>
        Counted.tick.bind fun _ =>
          Counted.tick.bind fun _ =>
            (Counted.rangeMapAddThree k (fun i =>
              (Counted.rimId base i).bind fun id => Counted.vertexRecord id)).bind fun rim =>
                Counted.append [lowerPole, upperPole] rim

private def Counted.emitColumnPorts {r : ℕ} (base k s : ℕ) :
    List (Fin r) → Counted (List Record)
  | [] => Counted.tick.bind fun _ => Counted.pure []
  | row :: rows =>
      Counted.tick.bind fun _ =>
        Counted.tick.bind fun _ =>
          (Counted.natOp (s + 1)).bind fun nextS =>
            (Counted.emitColumnPort base k s row).bind fun port =>
              (Counted.emitColumnPorts base k nextS rows).bind fun tail =>
                Counted.append port tail

private def Counted.rimEdges (base k : ℕ) : Counted (List Record) :=
  Counted.rangeMapAddThree k fun i =>
    (Counted.rimId base i).bind fun a =>
      (Counted.rimNext k i).bind fun next =>
        (Counted.rimId base next).bind fun b => Counted.edgeRecord a b

private def Counted.topEdges (base k : ℕ) : Counted (List Record) :=
  Counted.rangeMapAddThree k fun i =>
    (Counted.rimId base i).bind fun b => Counted.edgeRecord base b

private def Counted.bottomEdges (base k : ℕ) : Counted (List Record) :=
  Counted.rangeMapAddThree k fun i =>
    (Counted.rimId base i).bind fun b =>
      (Counted.natOp (base + 1)).bind fun lowerPole =>
        Counted.edgeRecord lowerPole b

private def Counted.shellEdges (base k : ℕ) : Counted (List Record) :=
  (Counted.rimEdges base k).bind fun rimRecords =>
    (Counted.topEdges base k).bind fun topRecords =>
      (Counted.bottomEdges base k).bind fun bottomRecords =>
        (Counted.append rimRecords topRecords).bind fun leftRecords =>
          Counted.append leftRecords bottomRecords

private def Counted.bottomTriangles (base k : ℕ) : Counted (List Record) :=
  Counted.rangeMapAddThree k fun i =>
    (Counted.rimId base i).bind fun rim =>
      (Counted.rimNext k i).bind fun next =>
        (Counted.rimId base next).bind fun rimNext =>
          (Counted.natOp (base + 1)).bind fun lowerPole =>
            Counted.triangleRecord lowerPole rim rimNext

private def Counted.topTriangles (base k : ℕ) : Counted (List Record) :=
  Counted.rangeMap 3 fun i =>
    (Counted.natOp (k + i)).bind fun gap =>
      (Counted.rimId base gap).bind fun rim =>
        (Counted.rimNext k gap).bind fun next =>
          (Counted.rimId base next).bind fun rimNext =>
            Counted.triangleRecord base rim rimNext

private def Counted.shellTriangles (base k : ℕ) : Counted (List Record) :=
  (Counted.bottomTriangles base k).bind fun bottomRecords =>
    (Counted.topTriangles base k).bind fun topRecords =>
      Counted.append bottomRecords topRecords

/-- Count the primitive operations that construct one column's record stream. -/
def emitColumnCounted {r : ℕ} (base k : ℕ) (rows : List (Fin r)) :
    Counted (List Record) :=
  let vertices := Counted.shellVertices base k
  let edges := Counted.shellEdges base k
  let triangles := Counted.shellTriangles base k
  let ports := Counted.emitColumnPorts base k 0 rows
  vertices.bind fun vertexRecords =>
    edges.bind fun edgeRecords =>
      triangles.bind fun triangleRecords =>
        ports.bind fun portRecords =>
          (Counted.append vertexRecords edgeRecords).bind fun first =>
            (Counted.append first triangleRecords).bind fun second =>
              Counted.append second portRecords

private theorem Counted.rangeFrom_value (n : ℕ) (acc : List ℕ) :
    (Counted.rangeFrom n acc).value = List.range n ++ acc := by
  induction n generalizing acc with
  | zero => rfl
  | succ n ih =>
      simp [Counted.rangeFrom, Counted.bind, Counted.tick, Counted.charge,
        Counted.pure, ih, List.range_succ, List.append_assoc]

private theorem Counted.map_value {α β : Type} (f : α → Counted β) (xs : List α) :
    (Counted.map f xs).value = xs.map (fun x => (f x).value) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      simp [Counted.map, Counted.bind, Counted.tick, Counted.charge,
        Counted.pure, ih]

private theorem Counted.flatMap_value {α β : Type}
    (f : α → Counted (List β)) (xs : List α) :
    (Counted.flatMap f xs).value = xs.flatMap (fun x => (f x).value) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      simp [Counted.flatMap, Counted.bind, Counted.tick, Counted.charge,
        Counted.pure, Counted.append, ih, List.flatMap_cons]

private theorem Counted.rangeFrom_work (n : ℕ) (acc : List ℕ) :
    (Counted.rangeFrom n acc).work = 2 + 6 * n := by
  induction n generalizing acc with
  | zero => rfl
  | succ n ih =>
      simp [Counted.rangeFrom, Counted.bind, Counted.tick, Counted.charge,
        Counted.pure, ih]
      omega

private theorem Counted.map_work {α β : Type} (f : α → Counted β) (xs : List α) :
    (Counted.map f xs).work =
      2 + 8 * xs.length + (xs.map fun x => (f x).work).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      simp [Counted.map, Counted.bind, Counted.tick, Counted.charge,
        Counted.pure, ih, List.map_cons, List.length_cons, List.sum_cons]
      omega

private theorem Counted.flatMap_work {α β : Type}
    (f : α → Counted (List β)) (xs : List α) :
    (Counted.flatMap f xs).work =
      2 + 8 * xs.length + (xs.map fun x => (f x).work).sum +
        7 * (xs.map fun x => (f x).value.length).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      simp [Counted.flatMap, Counted.bind, Counted.tick, Counted.charge,
        Counted.pure, Counted.append_work, ih, List.map_cons, List.length_cons,
        List.sum_cons, List.length_append]
      omega

private theorem Counted.rangeMap_value {α : Type} (n : ℕ) (f : ℕ → Counted α) :
    (Counted.rangeMap n f).value =
      (List.range n).map (fun i => (f i).value) := by
  simp [Counted.rangeMap, Counted.bind, Counted.map_value,
    Counted.rangeFrom_value]

private theorem Counted.rangeMap_work {α : Type} (n : ℕ) (f : ℕ → Counted α) :
    (Counted.rangeMap n f).work =
      5 + 14 * n + ((List.range n).map fun i => (f i).work).sum := by
  simp [Counted.rangeMap, Counted.bind, Counted.rangeFrom_work,
    Counted.rangeFrom_value, Counted.map_work, List.length_range]
  omega

private theorem Counted.rangeFlatMap_value {α : Type} (n : ℕ)
    (f : ℕ → Counted (List α)) :
    (Counted.rangeFlatMap n f).value =
      (List.range n).flatMap (fun i => (f i).value) := by
  simp [Counted.rangeFlatMap, Counted.bind, Counted.flatMap_value,
    Counted.rangeFrom_value]

private theorem Counted.rangeFlatMap_work {α : Type} (n : ℕ)
    (f : ℕ → Counted (List α)) :
    (Counted.rangeFlatMap n f).work =
      5 + 14 * n + ((List.range n).map fun i => (f i).work).sum +
        7 * ((List.range n).map fun i => (f i).value.length).sum := by
  simp [Counted.rangeFlatMap, Counted.bind, Counted.rangeFrom_work,
    Counted.rangeFrom_value, Counted.flatMap_work, List.length_range]
  omega

private theorem Counted.work_ite {α : Type} (p : Prop) [Decidable p]
    (yes no : Counted α) :
    (if p then yes else no).work = if p then yes.work else no.work := by
  by_cases h : p <;> simp [h]

@[simp] private theorem Counted.choose_work {α : Type} (p : Prop) [Decidable p]
    (yes no : Unit → Counted α) :
    (Counted.choose p yes no).work =
      4 + (if p then (yes ()).work else (no ()).work) := by
  simp [Counted.choose, Counted.bind_work, Counted.work_ite, Counted.tick,
    Counted.charge]
  omega

private theorem Counted.natOp_work (value : ℕ) :
    (Counted.natOp value).work = 2 := by
  simp [Counted.natOp, Counted.bind_work, Counted.tick, Counted.charge]

private theorem Counted.rangeMapAddThree_work {α : Type} (k : ℕ)
    (f : ℕ → Counted α) :
    (Counted.rangeMapAddThree k f).work = (Counted.rangeMap (k + 3) f).work + 3 := by
  simp only [Counted.rangeMapAddThree, Counted.bind_work]
  have hvalue : (Counted.natOp (k + 3)).value = k + 3 := rfl
  rw [hvalue, Counted.natOp_work]
  omega

private theorem Counted.rangeMapAddThree_value {α : Type} (k : ℕ)
    (f : ℕ → Counted α) :
    (Counted.rangeMapAddThree k f).value = (Counted.rangeMap (k + 3) f).value := by
  simp [Counted.rangeMapAddThree, Counted.bind_value, Counted.natOp]

private theorem Counted.listLength_value {α : Type} (xs : List α) :
    (Counted.listLength xs).value = xs.length := by
  induction xs with
  | nil => simp [Counted.listLength, Counted.bind_value, Counted.tick, Counted.charge,
      Counted.pure]
  | cons x xs ih =>
      simp [Counted.listLength, Counted.bind_value, Counted.natOp, Counted.tick,
        Counted.charge, Counted.pure, ih]

private theorem Counted.listLength_work {α : Type} (xs : List α) :
    (Counted.listLength xs).work = 7 * xs.length + 2 := by
  induction xs with
  | nil => simp [Counted.listLength, Counted.bind_work, Counted.tick, Counted.charge,
      Counted.pure]
  | cons x xs ih =>
      simp [Counted.listLength, Counted.bind_work, Counted.natOp_work,
        Counted.tick, Counted.charge, Counted.pure, ih]
      omega

private theorem Counted.vertexRecord_work (a : ℕ) :
    (Counted.vertexRecord a).work = 2 := by
  simp [Counted.vertexRecord, Counted.bind_work, Counted.tick, Counted.charge]

private theorem Counted.rowId_work (i t : ℕ) : (Counted.rowId i t).work = 4 := by
  simp [Counted.rowId, Counted.bind_work, Counted.tick, Counted.charge]

private theorem Counted.rimId_work (base i : ℕ) :
    (Counted.rimId base i).work = 4 := by
  simp [Counted.rimId, Counted.bind_work, Counted.tick, Counted.charge]

private theorem Counted.collarId_work (base k s t : ℕ) :
    (Counted.collarId base k s t).work = 10 := by
  simp [Counted.collarId, Counted.bind_work, Counted.tick, Counted.charge]

private theorem Counted.gapId_work (base s t : ℕ) :
    (Counted.gapId base s t).work = if t = 0 then 4 else 12 := by
  by_cases h0 : t = 0
  · simp [Counted.gapId, Counted.choose_work, Counted.bind_work,
      Counted.natOp_work, Counted.tick, Counted.charge, h0]
  · simp [Counted.gapId, Counted.choose_work, Counted.bind_work,
      Counted.natOp_work, Counted.tick, Counted.charge, h0]

private theorem Counted.nextThree_work (i : ℕ) :
    (Counted.nextThree i).work = if i = 2 then 4 else 6 := by
  by_cases h : i = 2
  · simp [Counted.nextThree, Counted.choose_work, Counted.natOp_work, h]
  · simp [Counted.nextThree, Counted.choose_work, Counted.natOp_work, h]

private theorem Counted.rimNext_work (k i : ℕ) :
    (Counted.rimNext k i).work = if i = k + 2 then 6 else 8 := by
  by_cases h : i = k + 2
  · simp [Counted.rimNext, Counted.bind_work, Counted.choose_work,
      Counted.natOp_work, Counted.tick, Counted.charge, h]
  · simp [Counted.rimNext, Counted.bind_work, Counted.choose_work,
      Counted.natOp_work, Counted.tick, Counted.charge, h]

private theorem Counted.finRowId_work {r : ℕ} (row : Fin r) (t : ℕ) :
    (Counted.finRowId row t).work = 6 := by
  simp [Counted.finRowId, Counted.bind_work, Counted.rowId_work,
    Counted.tick, Counted.charge]

private theorem Counted.edgeRecord_work (a b : ℕ) :
    (Counted.edgeRecord a b).work = 6 := by
  simp [Counted.edgeRecord, Counted.choose_work, Counted.bind_work,
    Counted.tick, Counted.charge]

private def Counted.emitRowBlock (i : ℕ) : Counted (List Record) :=
  Counted.listCons
      ((Counted.rowId i 0).bind fun a => Counted.vertexRecord a)
    (Counted.listCons
        ((Counted.rowId i 1).bind fun a => Counted.vertexRecord a)
      (Counted.listCons
          ((Counted.rowId i 2).bind fun a => Counted.vertexRecord a)
        (Counted.listCons
            ((Counted.rowId i 0).bind fun a =>
              (Counted.rowId i 1).bind fun b => Counted.edgeRecord a b)
          (Counted.listCons
              ((Counted.rowId i 1).bind fun a =>
                (Counted.rowId i 2).bind fun b => Counted.edgeRecord a b)
            (Counted.listCons
                ((Counted.rowId i 2).bind fun a =>
                  (Counted.rowId i 0).bind fun b => Counted.edgeRecord a b)
              (Counted.pure []))))))

private theorem Counted.emitRowBlock_length (i : ℕ) :
    (Counted.emitRowBlock i).value.length = 6 := by
  simp [Counted.emitRowBlock, Counted.listCons_value, Counted.bind_value,
    Counted.vertexRecord, Counted.rowId]

private theorem Counted.emitRowBlock_work (i : ℕ) :
    (Counted.emitRowBlock i).work = 93 := by
  simp [Counted.emitRowBlock, Counted.listCons_work, Counted.bind_work,
    Counted.rowId_work, Counted.vertexRecord_work, Counted.edgeRecord_work,
    Counted.pure_work]

private def Counted.rowRun (r : ℕ) : Counted (List Record) :=
  Counted.rangeFlatMap r Counted.emitRowBlock

private def rowRun (r : ℕ) : Counted (List Record) := Counted.rowRun r

private theorem Counted.compareSwap_work (a b : ℕ) :
    (Counted.compareSwap a b).work = 6 := by
  simp [Counted.compareSwap, Counted.choose_work, Counted.bind_work,
    Counted.tick, Counted.charge]

private theorem Counted.triangleRecord_work (a b c : ℕ) :
    (Counted.triangleRecord a b c).work = 35 := by
  simp [Counted.triangleRecord, Counted.readPair_work, Counted.compareSwap_work,
    Counted.tick, Counted.charge]

private def Counted.emitPad (base : ℕ) : Counted (List Record) :=
  Counted.listCons (Counted.vertexRecord base)
    (Counted.listCons
      ((Counted.natOp (base + 1)).bind fun id => Counted.vertexRecord id)
      (Counted.listCons
        ((Counted.natOp (base + 2)).bind fun id => Counted.vertexRecord id)
        (Counted.listCons
          ((Counted.natOp (base + 1)).bind fun upper => Counted.edgeRecord base upper)
          (Counted.listCons
            ((Counted.natOp (base + 2)).bind fun upper => Counted.edgeRecord base upper)
            (Counted.listCons
              ((Counted.natOp (base + 1)).bind fun lower =>
                (Counted.natOp (base + 2)).bind fun upper =>
                  Counted.edgeRecord lower upper)
              (Counted.listCons
                ((Counted.natOp (base + 1)).bind fun middle =>
                  (Counted.natOp (base + 2)).bind fun upper =>
                    Counted.triangleRecord base middle upper)
                (Counted.pure [])))))))

private theorem Counted.emitPad_work (base : ℕ) :
    (Counted.emitPad base).work = 111 := by
  simp [Counted.emitPad, Counted.listCons_work, Counted.bind_work,
    Counted.natOp_work, Counted.vertexRecord_work, Counted.edgeRecord_work,
    Counted.triangleRecord_work, Counted.pure_work]

private theorem Counted.portEdgeRecord_work {r : ℕ} (base k s : ℕ)
    (row : Fin r) (q t : ℕ) :
    (Counted.portEdgeRecord base k s row q t).work =
      (Counted.nextThree t).work +
        (if q = 0 then 33 else if q = 1 then (Counted.gapId base s t).work + 27
          else if q = 2 then (Counted.gapId base s t).work + 31 else 41) := by
  by_cases h0 : q = 0
  · subst q
    simp [Counted.portEdgeRecord, Counted.bind_work, Counted.choose_work,
      Counted.collarId_work, Counted.finRowId_work, Counted.edgeRecord_work,
      Counted.nextThree_work]
  · by_cases h1 : q = 1
    · simp [Counted.portEdgeRecord, Counted.bind_work, Counted.choose_work,
        Counted.collarId_work, Counted.finRowId_work, Counted.edgeRecord_work,
        Counted.nextThree_work, h0, h1] <;> omega
    · by_cases h2 : q = 2
      · simp [Counted.portEdgeRecord, Counted.bind_work, Counted.choose_work,
          Counted.collarId_work, Counted.finRowId_work, Counted.edgeRecord_work,
          Counted.nextThree_work, h0, h1, h2] <;> omega
      · by_cases h3 : q = 3
        · simp [Counted.portEdgeRecord, Counted.bind_work, Counted.choose_work,
            Counted.collarId_work, Counted.finRowId_work, Counted.edgeRecord_work,
            Counted.nextThree_work, h0, h1, h2, h3]
        · simp [Counted.portEdgeRecord, Counted.bind_work, Counted.choose_work,
            Counted.collarId_work, Counted.finRowId_work, Counted.edgeRecord_work,
            Counted.nextThree_work, h0, h1, h2, h3]

private theorem Counted.stripTriangleRecord_work {r : ℕ} (base k s : ℕ)
    (row : Fin r) (stage shape t : ℕ) :
    (Counted.stripTriangleRecord base k s row stage shape t).work =
      (Counted.nextThree t).work +
        (if stage = 0 then
          (Counted.gapId base s t).work +
            (Counted.gapId base s (Counted.nextThree t).value).work + 68
        else 80) := by
  by_cases hs : stage = 0
  · simp [Counted.stripTriangleRecord, Counted.bind_work, Counted.choose_work,
      Counted.collarId_work, Counted.finRowId_work, Counted.triangleRecord_work,
      Counted.nextThree_work, hs] <;> omega
  · simp [Counted.stripTriangleRecord, Counted.bind_work, Counted.choose_work,
      Counted.collarId_work, Counted.finRowId_work, Counted.triangleRecord_work,
      Counted.nextThree_work, hs] <;> omega

private theorem Counted.sum_map_eq_mul_of_forall {n : ℕ} (f : ℕ → ℕ) (c : ℕ)
    (h : ∀ i, i < n → f i = c) : ((List.range n).map f).sum = c * n := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [List.range_succ, List.map_append, List.sum_append]
      have hprev : ∀ i, i < n → f i = c := by
        intro i hi
        exact h i (by omega)
      rw [ih hprev]
      have hlast := h n (by omega)
      simp only [List.map_singleton, List.sum_singleton, hlast, Nat.mul_succ]

private theorem Counted.rimNext_range_work (k : ℕ) :
    ((List.range (k + 3)).map fun i => (Counted.rimNext k i).work).sum =
      8 * k + 22 := by
  have hprefix : ∀ i, i < k + 2 → (Counted.rimNext k i).work = 8 := by
    intro i hi
    simp [Counted.rimNext_work]
    omega
  have hsum := Counted.sum_map_eq_mul_of_forall
    (fun i => (Counted.rimNext k i).work) 8 hprefix
  have hsplit : k + 3 = (k + 2) + 1 := by omega
  rw [hsplit, List.range_succ, List.map_append, List.sum_append, hsum]
  simp [Counted.rimNext_work]
  omega

private theorem Counted.rimNext_top_sum (k : ℕ) :
    ((List.range 3).map fun i => (Counted.rimNext k (k + i)).work).sum = 22 := by
  norm_num [List.range_succ, Counted.rimNext_work] <;> omega

private theorem Counted.sum_map_add_const (n c : ℕ) (f : ℕ → ℕ) :
    ((List.range n).map fun i => c + f i).sum =
      c * n + ((List.range n).map f).sum := by
  induction n with
  | zero => simp
  | succ n ih =>
      simp only [List.range_succ, List.map_append, List.sum_append, ih,
        List.map_singleton, List.sum_singleton, Nat.mul_succ]
      omega

@[simp] private theorem Counted.sum_range_const (n c : ℕ) :
    ((List.range n).map fun _ => c).sum = c * n := by
  apply Counted.sum_map_eq_mul_of_forall
  intro i hi
  rfl

private theorem Counted.shellVertices_work (base k : ℕ) :
    (Counted.shellVertices base k).work = 101 + 21 * k := by
  simp [Counted.shellVertices, Counted.bind_work, Counted.rangeMapAddThree_work,
    Counted.rangeMap_work,
    Counted.rimId_work, Counted.vertexRecord_work, Counted.natOp_work,
    Counted.tick, Counted.charge]
  omega

private theorem Counted.edgeRecord_value (a b : ℕ) :
    (Counted.edgeRecord a b).value = TDA.Simplicial.Patch.edgeRecord a b := by
  by_cases h : a ≤ b <;>
    simp [Counted.edgeRecord, Counted.choose, Counted.bind, Counted.tick,
      Counted.charge, Counted.pure, TDA.Simplicial.Patch.edgeRecord, h]

private theorem Counted.emitRowBlock_value (i : ℕ) :
    (Counted.emitRowBlock i).value = TDA.Simplicial.Patch.emitRowBlock i := by
  simp [Counted.emitRowBlock, Counted.listCons_value, Counted.bind_value,
    Counted.vertexRecord, Counted.rowId, Counted.edgeRecord_value,
    TDA.Simplicial.Patch.emitRowBlock]

private def Counted.encodeRecord : Record → Counted (List ℕ)
  | .v a =>
      Counted.tick.bind fun _ =>
        Counted.readField a fun vertex =>
          Counted.listCons (Counted.pure 0)
            (Counted.listCons (Counted.pure vertex) (Counted.pure []))
  | .e a b =>
      Counted.tick.bind fun _ =>
        Counted.readField a fun left =>
          Counted.readField b fun right =>
            Counted.listCons (Counted.pure 1)
              (Counted.listCons (Counted.pure left)
                (Counted.listCons (Counted.pure right) (Counted.pure [])))
  | .t a b c =>
      Counted.tick.bind fun _ =>
        Counted.readField a fun first =>
          Counted.readField b fun second =>
            Counted.readField c fun third =>
              Counted.listCons (Counted.pure 2)
                (Counted.listCons (Counted.pure first)
                  (Counted.listCons (Counted.pure second)
                    (Counted.listCons (Counted.pure third) (Counted.pure []))))

private theorem Counted.encodeRecord_value (q : Record) :
    (Counted.encodeRecord q).value = TDA.Simplicial.Patch.encodeRecord q := by
  cases q <;> simp [Counted.encodeRecord, Counted.bind_value,
    Counted.readField_value, Counted.listCons_value, Counted.pure_value,
    Counted.tick, Counted.charge, TDA.Simplicial.Patch.encodeRecord]

private theorem Counted.encodeRecord_work (q : Record) :
    (Counted.encodeRecord q).work = 6 * (TDA.Simplicial.Patch.encodeRecord q).length := by
  cases q <;> simp [Counted.encodeRecord, Counted.bind_work,
    Counted.readField_work, Counted.listCons_work, Counted.pure_work,
    Counted.tick, Counted.charge, TDA.Simplicial.Patch.encodeRecord]
  <;> omega

private theorem Counted.encodeRecord_length (q : Record) :
    (Counted.encodeRecord q).value.length = (TDA.Simplicial.Patch.encodeRecord q).length := by
  rw [Counted.encodeRecord_value]

private def Counted.serializationRun (records : List Record) : Counted (List ℕ) :=
  Counted.flatMap Counted.encodeRecord records

private theorem Counted.serializationRun_value (records : List Record) :
    (Counted.serializationRun records).value = TDA.Simplicial.Patch.serialize records := by
  induction records with
  | nil => rfl
  | cons q qs ih =>
      have ih' : (Counted.flatMap Counted.encodeRecord qs).value =
          TDA.Simplicial.Patch.serialize qs := by
        simpa only [Counted.serializationRun] using ih
      simp [Counted.serializationRun, Counted.flatMap, Counted.bind_value,
        Counted.append_value, Counted.encodeRecord_value,
        TDA.Simplicial.Patch.serialize, ih']

private theorem encodeRecord_lengths_sum (records : List Record) :
    (records.map fun q => (TDA.Simplicial.Patch.encodeRecord q).length).sum =
      (TDA.Simplicial.Patch.serialize records).length := by
  induction records with
  | nil => rfl
  | cons q qs ih => simp [TDA.Simplicial.Patch.serialize, ih]

private theorem six_times_encodeRecord_lengths_sum (records : List Record) :
    (records.map fun q => 6 * (TDA.Simplicial.Patch.encodeRecord q).length).sum =
      6 * (records.map fun q => (TDA.Simplicial.Patch.encodeRecord q).length).sum := by
  induction records with
  | nil => rfl
  | cons q qs ih => simp [ih, Nat.mul_add]

private theorem Counted.serializationRun_work (records : List Record) :
    (Counted.serializationRun records).work =
      2 + 8 * records.length + 13 * (TDA.Simplicial.Patch.serialize records).length := by
  change (Counted.flatMap Counted.encodeRecord records).work = _
  rw [Counted.flatMap_work]
  simp only [Counted.encodeRecord_work, Counted.encodeRecord_length]
  rw [six_times_encodeRecord_lengths_sum, encodeRecord_lengths_sum]
  omega

private theorem Counted.compareSwap_value (a b : ℕ) :
    (Counted.compareSwap a b).value =
      if a ≤ b then (a, b) else (b, a) := by
  by_cases h : a ≤ b <;>
    simp [Counted.compareSwap, Counted.choose, Counted.bind, Counted.tick,
      Counted.charge, Counted.pure, h]

private theorem Counted.triangleRecord_value (a b c : ℕ) :
    (Counted.triangleRecord a b c).value =
      TDA.Simplicial.Patch.triangleRecord a b c := by
  simp [Counted.triangleRecord, Counted.readPair_value, Counted.bind,
    Counted.tick, Counted.charge,
    Counted.pure, Counted.compareSwap_value, TDA.Simplicial.Patch.triangleRecord]

private theorem Counted.emitPad_value (base : ℕ) :
    (Counted.emitPad base).value = TDA.Simplicial.Patch.emitPad base := by
  simp [Counted.emitPad, Counted.listCons_value, Counted.bind_value,
    Counted.natOp, Counted.vertexRecord, Counted.edgeRecord_value,
    Counted.triangleRecord_value, TDA.Simplicial.Patch.emitPad]

private theorem Counted.emitPad_length (base : ℕ) :
    (Counted.emitPad base).value.length = 7 := by
  rw [Counted.emitPad_value]
  simp [TDA.Simplicial.Patch.emitPad]

private theorem Counted.rowId_value (i t : ℕ) :
    (Counted.rowId i t).value = TDA.Simplicial.Patch.rowId i t := rfl

private theorem Counted.rimId_value (base i : ℕ) :
    (Counted.rimId base i).value = TDA.Simplicial.Patch.rimId base i := rfl

private theorem Counted.collarId_value (base k s t : ℕ) :
    (Counted.collarId base k s t).value =
      TDA.Simplicial.Patch.collarId base k s t := rfl

private theorem Counted.gapId_value (base s t : ℕ) :
    (Counted.gapId base s t).value = TDA.Simplicial.Patch.gapId base s t := by
  by_cases h0 : t = 0
  · subst t
    simp [Counted.gapId, Counted.choose, Counted.bind, Counted.tick,
      Counted.charge, Counted.pure, TDA.Simplicial.Patch.gapId]
  · by_cases h1 : t = 1
    · subst t
      simp [Counted.gapId, Counted.choose, Counted.bind, Counted.tick,
        Counted.charge, Counted.pure, TDA.Simplicial.Patch.gapId]
    · simp [Counted.gapId, Counted.choose, Counted.bind, Counted.tick,
        Counted.charge, Counted.pure, TDA.Simplicial.Patch.gapId, h0, h1]

private theorem Counted.nextThree_value (i : ℕ) :
    (Counted.nextThree i).value = TDA.Simplicial.Patch.nextThree i := by
  by_cases h : i = 2
  · subst i
    simp [Counted.nextThree, Counted.choose, Counted.bind, Counted.tick,
      Counted.charge, Counted.pure, Counted.natOp, TDA.Simplicial.Patch.nextThree]
  · simp [Counted.nextThree, Counted.choose, Counted.bind, Counted.tick,
      Counted.charge, Counted.pure, Counted.natOp, TDA.Simplicial.Patch.nextThree, h]

private theorem Counted.rimNext_value (k i : ℕ) :
    (Counted.rimNext k i).value = TDA.Simplicial.Patch.rimNext k i := by
  by_cases h : i = k + 2
  · subst i
    simp [Counted.rimNext, Counted.choose, Counted.bind, Counted.tick,
      Counted.charge, Counted.pure, Counted.natOp, TDA.Simplicial.Patch.rimNext]
  · simp [Counted.rimNext, Counted.choose, Counted.bind, Counted.tick,
      Counted.charge, Counted.pure, Counted.natOp, TDA.Simplicial.Patch.rimNext, h]

private theorem Counted.finRowId_value {r : ℕ} (row : Fin r) (t : ℕ) :
    (Counted.finRowId row t).value = TDA.Simplicial.Patch.rowId row.val t := rfl

private theorem Counted.portEdgeRecord_value {r : ℕ} (base k s : ℕ)
    (row : Fin r) (q t : ℕ) :
    (Counted.portEdgeRecord base k s row q t).value =
      TDA.Simplicial.Patch.portEdgeRecord base k s row q t := by
  simp [Counted.portEdgeRecord, Counted.bind, Counted.collarId_value, Counted.gapId_value,
    Counted.finRowId_value, Counted.nextThree_value, Counted.edgeRecord_value,
    TDA.Simplicial.Patch.portEdgeRecord]

private theorem Counted.stripTriangleRecord_value {r : ℕ} (base k s : ℕ)
    (row : Fin r) (stage shape t : ℕ) :
    (Counted.stripTriangleRecord base k s row stage shape t).value =
      TDA.Simplicial.Patch.stripTriangleRecord base k s row stage shape t := by
  by_cases hs : stage = 0 <;> by_cases hshape : shape = 0 <;>
    simp [Counted.stripTriangleRecord, Counted.bind_value, Counted.collarId_value,
      Counted.gapId_value, Counted.finRowId_value, Counted.nextThree_value,
      Counted.triangleRecord_value, TDA.Simplicial.Patch.stripTriangleRecord,
      hs, hshape]

private theorem Counted.emitColumnPort_value {r : ℕ} (base k s : ℕ)
    (row : Fin r) :
    (Counted.emitColumnPort base k s row).value =
      TDA.Simplicial.Patch.emitColumnPort base k s row := by
  simp [Counted.emitColumnPort, Counted.bind, Counted.append,
    Counted.rangeMap_value, Counted.rangeFlatMap_value,
    Counted.collarId_value, Counted.vertexRecord, Counted.portEdgeRecord_value,
    Counted.portVertices, Counted.portEdges, Counted.portEdgeMap,
    Counted.portTriangles, Counted.stripTrianglesForStage, Counted.stripTriangleMap,
    Counted.stripTriangleRecord_value, TDA.Simplicial.Patch.emitColumnPort]

private theorem Counted.portVertices_length (base k s : ℕ) :
    (Counted.portVertices base k s).value.length = 3 := by
  simp [Counted.portVertices, Counted.rangeMap_value, Counted.collarId_value,
    Counted.vertexRecord]

private theorem Counted.portVertices_work (base k s : ℕ) :
    (Counted.portVertices base k s).work = 86 := by
  simp [Counted.portVertices, Counted.rangeMap_work, Counted.bind_work,
    Counted.collarId_work, Counted.vertexRecord_work, List.range_succ]

private theorem Counted.portEdgeMap_length {r : ℕ} (base k s : ℕ)
    (row : Fin r) (q : ℕ) :
    (Counted.portEdgeMap base k s row q).value.length = 3 := by
  simp [Counted.portEdgeMap, Counted.rangeMap_value, List.length_map,
    List.length_range]

private theorem Counted.portEdgeMap_work {r : ℕ} (base k s : ℕ)
    (row : Fin r) (q : ℕ) :
    (Counted.portEdgeMap base k s row q).work =
      if q = 0 then 162 else if q = 1 then 172 else if q = 2 then 184 else 186 := by
  simp [Counted.portEdgeMap, Counted.rangeMap_work,
    Counted.portEdgeRecord_work, Counted.nextThree_work, Counted.gapId_work,
    List.range_succ]
  norm_num
  split_ifs <;> omega

private theorem Counted.portEdges_length {r : ℕ} (base k s : ℕ)
    (row : Fin r) : (Counted.portEdges base k s row).value.length = 15 := by
  simp [Counted.portEdges, Counted.rangeFlatMap_value, Counted.portEdgeMap_length,
    List.length_flatMap, List.length_range, List.range_succ]

private theorem Counted.portEdges_work {r : ℕ} (base k s : ℕ)
    (row : Fin r) : (Counted.portEdges base k s row).work = 1070 := by
  simp [Counted.portEdges, Counted.rangeFlatMap_work, Counted.portEdgeMap_work,
    Counted.portEdgeMap_length, List.range_succ]

private theorem Counted.stripTriangleMap_length {r : ℕ} (base k s : ℕ)
    (row : Fin r) (stage shape : ℕ) :
    (Counted.stripTriangleMap base k s row stage shape).value.length = 3 := by
  simp [Counted.stripTriangleMap, Counted.rangeMap_value, List.length_map,
    List.length_range]

private theorem Counted.stripTriangleMap_work {r : ℕ} (base k s : ℕ)
    (row : Fin r) (stage shape : ℕ) :
    (Counted.stripTriangleMap base k s row stage shape).work =
      if stage = 0 then 323 else 303 := by
  by_cases hstage : stage = 0
  · simp [Counted.stripTriangleMap, Counted.rangeMap_work,
      Counted.stripTriangleRecord_work,
      Counted.gapId_work, Counted.nextThree, Counted.choose_value,
      Counted.natOp, Counted.pure_value, Counted.tick, Counted.charge,
      List.range_succ, hstage] <;> omega
  · simp [Counted.stripTriangleMap, Counted.rangeMap_work,
      Counted.stripTriangleRecord_work,
      Counted.gapId_work, Counted.nextThree, Counted.choose_value,
      Counted.natOp, Counted.pure_value, Counted.tick, Counted.charge,
      List.range_succ, hstage] <;> omega

private theorem Counted.stripTrianglesForStage_length {r : ℕ} (base k s : ℕ)
    (row : Fin r) (stage : ℕ) :
    (Counted.stripTrianglesForStage base k s row stage).value.length = 6 := by
  simp [Counted.stripTrianglesForStage, Counted.rangeFlatMap_value,
    Counted.stripTriangleMap_length, List.length_flatMap, List.length_range,
    List.range_succ]

private theorem Counted.stripTrianglesForStage_work {r : ℕ} (base k s : ℕ)
    (row : Fin r) (stage : ℕ) :
    (Counted.stripTrianglesForStage base k s row stage).work =
      if stage = 0 then 721 else 681 := by
  simp [Counted.stripTrianglesForStage, Counted.rangeFlatMap_work,
    Counted.stripTriangleMap_work, Counted.stripTriangleMap_length,
    List.range_succ]
  split_ifs <;> omega

private theorem Counted.portTriangles_length {r : ℕ} (base k s : ℕ)
    (row : Fin r) : (Counted.portTriangles base k s row).value.length = 12 := by
  simp [Counted.portTriangles, Counted.rangeFlatMap_value,
    Counted.stripTrianglesForStage_length, List.length_flatMap, List.length_range,
    List.range_succ]

private theorem Counted.portTriangles_work {r : ℕ} (base k s : ℕ)
    (row : Fin r) : (Counted.portTriangles base k s row).work = 1519 := by
  simp [Counted.portTriangles, Counted.rangeFlatMap_work,
    Counted.stripTrianglesForStage_work, Counted.stripTrianglesForStage_length,
    List.range_succ]

private theorem Counted.emitColumnPort_work {r : ℕ} (base k s : ℕ)
    (row : Fin r) : (Counted.emitColumnPort base k s row).work = 2830 := by
  simp [Counted.emitColumnPort, Counted.bind_work, Counted.append_work,
    Counted.portVertices_work, Counted.portEdges_work, Counted.portTriangles_work,
    Counted.portVertices_length, Counted.portEdges_length, Counted.portTriangles_length]

private theorem Counted.emitColumnPorts_value {r : ℕ} (base k s : ℕ)
    (rows : List (Fin r)) :
    (Counted.emitColumnPorts base k s rows).value =
      TDA.Simplicial.Patch.emitColumnPorts base k s rows := by
  induction rows generalizing s with
  | nil => rfl
  | cons row rows ih =>
      simp [Counted.emitColumnPorts, Counted.bind, Counted.natOp, Counted.append,
        Counted.emitColumnPort_value, ih, TDA.Simplicial.Patch.emitColumnPorts]

private theorem Counted.emitColumnPort_length {r : ℕ} (base k s : ℕ)
    (row : Fin r) : (Counted.emitColumnPort base k s row).value.length = 30 := by
  rw [Counted.emitColumnPort_value]
  simp [TDA.Simplicial.Patch.emitColumnPort, List.length_flatMap,
    TDA.Simplicial.Patch.stripTriangleRecord]

private theorem Counted.emitColumnPorts_length {r : ℕ} (base k s : ℕ)
    (rows : List (Fin r)) :
    (Counted.emitColumnPorts base k s rows).value.length = 30 * rows.length := by
  induction rows generalizing s with
  | nil => rfl
  | cons row rows ih =>
      simp [Counted.emitColumnPorts, Counted.bind_value, Counted.append_value,
        Counted.natOp, Counted.emitColumnPort_length, ih, List.length_append,
        List.length_cons]
      omega

private theorem Counted.emitColumnPorts_work {r : ℕ} (base k s : ℕ)
    (rows : List (Fin r)) :
    (Counted.emitColumnPorts base k s rows).work = 2 + 3051 * rows.length := by
  induction rows generalizing s with
  | nil => rfl
  | cons row rows ih =>
      simp [Counted.emitColumnPorts, Counted.bind_work, Counted.natOp_work,
        Counted.emitColumnPort_work, Counted.emitColumnPort_length,
        Counted.append_work, Counted.tick, Counted.charge, ih, List.length_cons]
      omega

private theorem Counted.shellVertices_value (base k : ℕ) :
    (Counted.shellVertices base k).value = emitColumnShellVertices base k := by
  simp [Counted.shellVertices, Counted.bind, Counted.natOp, Counted.vertexRecord,
    Counted.rangeMapAddThree_value, Counted.rangeMap_value, Counted.rimId_value,
    emitColumnShellVertices]

private theorem Counted.shellEdges_value (base k : ℕ) :
    (Counted.shellEdges base k).value = emitColumnShellEdges base k := by
  simp [Counted.shellEdges, Counted.rimEdges, Counted.topEdges, Counted.bottomEdges,
    Counted.bind, Counted.append, Counted.rangeMapAddThree_value, Counted.rangeMap_value,
    Counted.rimId_value, Counted.rimNext_value, Counted.edgeRecord_value,
    Counted.natOp, emitColumnShellEdges]

private theorem Counted.shellTriangles_value (base k : ℕ) :
    (Counted.shellTriangles base k).value = emitColumnShellTriangles base k := by
  simp [Counted.shellTriangles, Counted.bottomTriangles, Counted.topTriangles,
    Counted.bind, Counted.append, Counted.rangeMapAddThree_value, Counted.rangeMap_value,
    Counted.rimId_value, Counted.rimNext_value, Counted.edgeRecord_value,
    Counted.triangleRecord_value, Counted.natOp, emitColumnShellTriangles]

private theorem Counted.shellVertices_length (base k : ℕ) :
    (Counted.shellVertices base k).value.length = k + 5 := by
  rw [Counted.shellVertices_value]
  simp [emitColumnShellVertices, List.length_map, List.length_range]

private theorem Counted.shellEdges_length (base k : ℕ) :
    (Counted.shellEdges base k).value.length = 3 * k + 9 := by
  rw [Counted.shellEdges_value]
  simp [emitColumnShellEdges, List.length_map, List.length_range,
    List.length_append]
  omega

private theorem Counted.shellTriangles_length (base k : ℕ) :
    (Counted.shellTriangles base k).value.length = k + 6 := by
  rw [Counted.shellTriangles_value]
  simp [emitColumnShellTriangles, List.length_map, List.length_range,
    List.length_append]

private theorem Counted.rimEdges_length (base k : ℕ) :
    (Counted.rimEdges base k).value.length = k + 3 := by
  simp [Counted.rimEdges, Counted.rangeMapAddThree_value, Counted.rangeMap_value,
    Counted.natOp, List.length_map, List.length_range]

private theorem Counted.topEdges_length (base k : ℕ) :
    (Counted.topEdges base k).value.length = k + 3 := by
  simp [Counted.topEdges, Counted.rangeMapAddThree_value, Counted.rangeMap_value,
    Counted.natOp, List.length_map, List.length_range]

private theorem Counted.bottomEdges_length (base k : ℕ) :
    (Counted.bottomEdges base k).value.length = k + 3 := by
  simp [Counted.bottomEdges, Counted.rangeMapAddThree_value, Counted.rangeMap_value,
    Counted.natOp, List.length_map, List.length_range]

private theorem Counted.rimEdges_work (base k : ℕ) :
    (Counted.rimEdges base k).work = 39 * k + 123 := by
  have hbody (i : ℕ) :
      ((Counted.rimId base i).bind fun a =>
        (Counted.rimNext k i).bind fun next =>
          (Counted.rimId base next).bind fun b => Counted.edgeRecord a b).work =
        17 + (Counted.rimNext k i).work := by
    simp [Counted.bind_work, Counted.rimId_work, Counted.edgeRecord_work]
    omega
  rw [Counted.rimEdges, Counted.rangeMapAddThree_work, Counted.rangeMap_work]
  simp_rw [hbody]
  rw [Counted.sum_map_add_const, Counted.rimNext_range_work]
  omega

private theorem Counted.topEdges_work (base k : ℕ) :
    (Counted.topEdges base k).work = 25 * k + 83 := by
  rw [Counted.topEdges, Counted.rangeMapAddThree_work, Counted.rangeMap_work]
  simp [Counted.bind_work, Counted.rimId_work, Counted.edgeRecord_work,
    Counted.sum_range_const]
  omega

private theorem Counted.bottomEdges_work (base k : ℕ) :
    (Counted.bottomEdges base k).work = 28 * k + 92 := by
  rw [Counted.bottomEdges, Counted.rangeMapAddThree_work, Counted.rangeMap_work]
  simp [Counted.bind_work, Counted.rimId_work, Counted.natOp_work,
    Counted.edgeRecord_work, Counted.sum_range_const]
  omega

private theorem Counted.shellEdges_work (base k : ℕ) :
    (Counted.shellEdges base k).work = 113 * k + 369 := by
  simp [Counted.shellEdges, Counted.bind_work, Counted.append_work,
    Counted.rimEdges_work, Counted.topEdges_work, Counted.bottomEdges_work,
    Counted.rimEdges_length, Counted.topEdges_length, Counted.bottomEdges_length]
  omega

private theorem Counted.bottomTriangles_length (base k : ℕ) :
    (Counted.bottomTriangles base k).value.length = k + 3 := by
  simp [Counted.bottomTriangles, Counted.rangeMapAddThree_value, Counted.rangeMap_value,
    Counted.natOp, List.length_map,
    List.length_range]

private theorem Counted.topTriangles_length (base k : ℕ) :
    (Counted.topTriangles base k).value.length = 3 := by
  simp [Counted.topTriangles, Counted.rangeMap_value, List.length_map,
    List.length_range]

private theorem Counted.bottomTriangles_work (base k : ℕ) :
    (Counted.bottomTriangles base k).work = 71 * k + 219 := by
  have hbody (i : ℕ) :
      ((Counted.rimId base i).bind fun rim =>
        (Counted.rimNext k i).bind fun next =>
          (Counted.rimId base next).bind fun rimNext =>
            (Counted.natOp (base + 1)).bind fun lowerPole =>
              Counted.triangleRecord lowerPole rim rimNext).work =
        49 + (Counted.rimNext k i).work := by
    simp [Counted.bind_work, Counted.rimId_work, Counted.natOp_work,
      Counted.triangleRecord_work]
    omega
  rw [Counted.bottomTriangles, Counted.rangeMapAddThree_work, Counted.rangeMap_work]
  simp_rw [hbody]
  rw [Counted.sum_map_add_const, Counted.rimNext_range_work]
  omega

private theorem Counted.topTriangles_work (base k : ℕ) :
    (Counted.topTriangles base k).work = 216 := by
  have hbody (i : ℕ) :
      ((Counted.natOp (k + i)).bind fun gap =>
        (Counted.rimId base gap).bind fun rim =>
          (Counted.rimNext k gap).bind fun next =>
            (Counted.rimId base next).bind fun rimNext =>
              Counted.triangleRecord base rim rimNext).work =
        49 + (Counted.rimNext k (k + i)).work := by
    simp [Counted.bind_work, Counted.natOp, Counted.tick, Counted.charge,
      Counted.rimId_work, Counted.triangleRecord_work]
    omega
  rw [Counted.topTriangles, Counted.rangeMap_work]
  simp_rw [hbody]
  rw [Counted.sum_map_add_const, Counted.rimNext_top_sum]

private theorem Counted.shellTriangles_work (base k : ℕ) :
    (Counted.shellTriangles base k).work = 78 * k + 460 := by
  simp [Counted.shellTriangles, Counted.bind_work, Counted.append_work,
    Counted.bottomTriangles_work, Counted.topTriangles_work,
    Counted.bottomTriangles_length]
  omega

private theorem Counted.emitColumnCounted_work {r : ℕ} (base k : ℕ)
    (rows : List (Fin r)) :
    (emitColumnCounted base k rows).work =
      282 * k + 3051 * rows.length + 1217 := by
  simp [emitColumnCounted, Counted.bind_work, Counted.append_work,
    Counted.shellVertices_work, Counted.shellEdges_work,
    Counted.shellTriangles_work, Counted.emitColumnPorts_work,
    Counted.shellVertices_length, Counted.shellEdges_length,
    Counted.shellTriangles_length, Counted.emitColumnPorts_length]
  omega

/-- Exact source-equation work of one counted column when its row list has length `k`. -/
theorem emitColumnCounted_work {r : ℕ} (base k : ℕ) (rows : List (Fin r))
    (hrows : rows.length = k) :
    (emitColumnCounted base k rows).work = 3333 * k + 1217 := by
  rw [Counted.emitColumnCounted_work, hrows]
  omega

/-- The counted column evaluator produces exactly `emitColumn`'s record list. -/
theorem emitColumnCounted_value {r : ℕ} (base k : ℕ) (rows : List (Fin r))
    (hrows : rows.length = k) :
    (emitColumnCounted base k rows).value = emitColumn base k rows hrows := by
  simp [emitColumnCounted, Counted.bind, Counted.append, Counted.shellVertices_value,
    Counted.shellEdges_value, Counted.shellTriangles_value,
    Counted.rangeMap_value, Counted.rangeFlatMap_value, Counted.emitColumnPorts_value,
    Counted.rimId_value, Counted.rimNext_value, Counted.natOp, Counted.vertexRecord,
    Counted.edgeRecord_value,
    Counted.triangleRecord_value, emitColumnShellVertices, emitColumnShellEdges,
    emitColumnShellTriangles, emitColumn]

private theorem emitColumnCounted_length {r : ℕ} (base k : ℕ) (rows : List (Fin r))
    (hrows : rows.length = k) : (emitColumnCounted base k rows).value.length = 35 * k + 20 := by
  simp [emitColumnCounted, Counted.bind_value, Counted.append_value,
    Counted.shellVertices_length, Counted.shellEdges_length,
    Counted.shellTriangles_length, Counted.emitColumnPorts_length]
  omega

private theorem rowRun_records (r : ℕ) : (rowRun r).value = emitRows r := by
  simp [rowRun, Counted.rowRun, Counted.rangeFlatMap_value,
    Counted.emitRowBlock_value, emitRows]

private theorem rowRun_work (r : ℕ) : (rowRun r).work = 5 + 149 * r := by
  simp [rowRun, Counted.rowRun, Counted.rangeFlatMap_work,
    Counted.emitRowBlock_work, Counted.emitRowBlock_length,
    Counted.sum_range_const]
  omega

private theorem rowRun_counted_work (r : ℕ) :
    (Counted.rowRun r).work = 5 + 149 * r := by
  change (rowRun r).work = 5 + 149 * r
  exact rowRun_work r

private def Counted.columnBase (base k : ℕ) : Counted ℕ :=
  Counted.tick.bind fun _ =>
    Counted.tick.bind fun _ =>
      Counted.tick.bind fun _ => Counted.pure (base + 4 * k + 5)

@[simp] private theorem Counted.columnBase_value (base k : ℕ) :
    (Counted.columnBase base k).value = base + 4 * k + 5 := by
  simp [Counted.columnBase, Counted.bind_value, Counted.tick,
    Counted.charge, Counted.pure]

@[simp] private theorem Counted.columnBase_work (base k : ℕ) :
    (Counted.columnBase base k).work = 6 := by
  simp [Counted.columnBase, Counted.bind_work, Counted.tick, Counted.charge]

private def Counted.readColumnRun {α : Type} (run : ColumnRun)
    (next : List Record → ℕ → ℕ → ℕ → Counted α) : Counted α :=
  Counted.tick.bind fun _ =>
    Counted.tick.bind fun _ =>
      Counted.tick.bind fun _ =>
        Counted.tick.bind fun _ =>
          next run.stream run.nextBase run.columnCount run.occurrenceCount

@[simp] private theorem Counted.readColumnRun_value {α : Type} (run : ColumnRun)
    (next : List Record → ℕ → ℕ → ℕ → Counted α) :
    (Counted.readColumnRun run next).value =
      (next run.stream run.nextBase run.columnCount run.occurrenceCount).value := by
  simp [Counted.readColumnRun, Counted.bind_value, Counted.tick,
    Counted.charge, Counted.pure]

@[simp] private theorem Counted.readColumnRun_work {α : Type} (run : ColumnRun)
    (next : List Record → ℕ → ℕ → ℕ → Counted α) :
    (Counted.readColumnRun run next).work =
      (next run.stream run.nextBase run.columnCount run.occurrenceCount).work + 8 := by
  simp [Counted.readColumnRun, Counted.bind_work, Counted.tick,
    Counted.charge, Counted.pure]
  omega

private def Counted.columnStep (stream : List Record) (base count occurrences k : ℕ) :
    Counted ColumnRun :=
  Counted.tick.bind fun _ =>
    Counted.tick.bind fun _ =>
      Counted.tick.bind fun _ =>
        Counted.pure ⟨stream, base, count + 1, occurrences + k⟩

@[simp] private theorem Counted.columnStep_value (stream : List Record)
    (base count occurrences k : ℕ) :
    (Counted.columnStep stream base count occurrences k).value =
      ⟨stream, base, count + 1, occurrences + k⟩ := by
  simp [Counted.columnStep, Counted.bind_value, Counted.tick,
    Counted.charge, Counted.pure]

@[simp] private theorem Counted.columnStep_work (stream : List Record)
    (base count occurrences k : ℕ) :
    (Counted.columnStep stream base count occurrences k).work = 6 := by
  simp [Counted.columnStep, Counted.bind_work, Counted.tick, Counted.charge]

private def Counted.columnRun {r : ℕ} (base : ℕ) :
    List (List (Fin r)) → Counted ColumnRun
  | [] =>
      Counted.tick.bind fun _ =>
        Counted.tick.bind fun _ => Counted.pure ⟨[], base, 0, 0⟩
  | rows :: cols =>
      Counted.tick.bind fun _ =>
        Counted.tick.bind fun _ =>
          (Counted.listLength rows).bind fun k =>
            (Counted.columnBase base k).bind fun nextBase =>
              (Counted.columnRun nextBase cols).bind fun tail =>
                Counted.readColumnRun tail fun tailStream tailBase tailCount tailOccurrences =>
                  (emitColumnCounted base k rows).bind fun columnRecords =>
                    (Counted.append columnRecords tailStream).bind fun stream =>
                      Counted.columnStep stream tailBase tailCount tailOccurrences k

private def columnRun {r : ℕ} (base : ℕ) (cols : List (List (Fin r))) : ColumnRun :=
  (Counted.columnRun base cols).value

private theorem columnRun_counted_work {r : ℕ} (base : ℕ)
    (cols : List (List (Fin r))) :
    (Counted.columnRun base cols).work =
      4 + 1390 * cols.length + 3585 * (cols.map List.length).sum := by
  induction cols generalizing base with
  | nil => simp [Counted.columnRun, Counted.bind_work, Counted.tick,
      Counted.charge, Counted.pure]
  | cons rows cols ih =>
      simp [Counted.columnRun, Counted.bind_work, Counted.listLength_work,
        Counted.listLength_value, Counted.columnBase_work, Counted.readColumnRun_work,
        Counted.emitColumnCounted_work, emitColumnCounted_length,
        Counted.append_work, Counted.columnStep_work, ih,
        List.map_cons, List.length_cons, List.sum_cons, Counted.tick,
        Counted.charge, Counted.pure]
      omega

private theorem columnRun_tail_work_le {r : ℕ} (base : ℕ)
    (rows : List (Fin r)) (cols : List (List (Fin r))) :
    (Counted.columnRun (base + 4 * rows.length + 5) cols).work ≤
      (Counted.columnRun base (rows :: cols)).work := by
  rw [columnRun_counted_work, columnRun_counted_work]
  simp only [List.length_cons, List.map_cons, List.sum_cons]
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
      simp only [TDA.Simplicial.Patch.columnRun, Counted.columnRun,
        Counted.bind_value, Counted.listLength_value, Counted.columnBase_value,
        Counted.readColumnRun_value, Counted.columnStep_value,
        List.map_cons, List.sum_cons, List.length_cons]
      have ih' : (Counted.columnRun (base + 4 * rows.length + 5) cols).value.nextBase =
          base + 4 * rows.length + 5 + 4 * (cols.map List.length).sum + 5 * cols.length := by
        simpa [columnRun] using ih (base + 4 * rows.length + 5)
      rw [ih']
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
        rw [columnRun_nextBase_formula] at ht ⊢
        simp only [List.map_cons, List.sum_cons, List.length_cons] at ht ⊢
        omega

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
        rw [columnRun_nextBase_formula] at ht ⊢
        simp only [List.map_cons, List.sum_cons, List.length_cons] at ht ⊢
        omega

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

private def Counted.wordBound (r columns occurrences : ℕ) : Counted ℕ :=
  (Counted.natOp (1 + r)).bind fun rowsWithHeader =>
    (Counted.natOp (rowsWithHeader + columns)).bind fun throughColumns =>
      (Counted.natOp (throughColumns + occurrences)).bind fun inputCount =>
        (Counted.natOp (4096 * inputCount)).bind fun scaledCount =>
          Counted.natOp (scaledCount + 4095)

private theorem Counted.wordBound_value (r columns occurrences : ℕ) :
    (Counted.wordBound r columns occurrences).value =
      4096 * (1 + r + columns + occurrences) + 4095 := by
  simp [Counted.wordBound, Counted.bind_value, Counted.natOp]

private theorem Counted.wordBound_work (r columns occurrences : ℕ) :
    (Counted.wordBound r columns occurrences).work = 14 := by
  simp [Counted.wordBound, Counted.bind_work, Counted.natOp_work]

private def Counted.runEval (s : Sparse) : Counted RunPayload :=
  match s with
  | ⟨r, cols⟩ =>
      Counted.tick.bind fun _ =>
        Counted.tick.bind fun _ =>
          (Counted.natOp (3 * r)).bind fun base =>
            (Counted.rowRun r).bind fun rowRecords =>
              (Counted.columnRun base cols).bind fun columns =>
                Counted.readColumnRun columns fun columnRecords nextBase columnCount occurrences =>
                  (Counted.emitPad nextBase).bind fun padding =>
                    (Counted.append rowRecords columnRecords).bind fun rowAndColumns =>
                      (Counted.append rowAndColumns padding).bind fun stream =>
                        (Counted.serializationRun stream).bind fun wire =>
                          (Counted.wordBound r columnCount occurrences).bind fun bound =>
                            Counted.tick.bind fun _ =>
                              Counted.pure ⟨stream, wire, columnCount, bound⟩

private def Counted.finishRunEval (run : Counted RunPayload) : Counted RunResult :=
  run.bind fun payload =>
    Counted.readField payload.stream fun stream =>
      Counted.readField payload.wire fun wire =>
        Counted.readField payload.columnCount fun columnCount =>
          Counted.readField payload.wordBound fun wordBound =>
            Counted.readField run.work fun baseWork =>
              (Counted.natOp (baseWork + 16)).bind fun work =>
                Counted.tick.bind fun _ =>
                  Counted.pure ⟨stream, wire, work, columnCount, wordBound⟩

@[simp] private theorem Counted.finishRunEval_value (run : Counted RunPayload) :
    (Counted.finishRunEval run).value =
      ⟨run.value.stream, run.value.wire, run.work + 16,
        run.value.columnCount, run.value.wordBound⟩ := by
  simp [Counted.finishRunEval, Counted.bind_value, Counted.readField_value,
    Counted.natOp, Counted.tick, Counted.charge, Counted.pure]

private theorem Counted.finishRunEval_work (run : Counted RunPayload) :
    (Counted.finishRunEval run).work = run.work + 16 := by
  simp [Counted.finishRunEval, Counted.bind_work, Counted.readField_work,
    Counted.natOp_work, Counted.tick, Counted.charge, Counted.pure_work]

private def Counted.run (s : Sparse) : Counted (List Record) :=
  let result := Counted.finishRunEval (Counted.runEval s)
  result.bind fun output =>
    Counted.readField output.stream fun stream =>
      Counted.readField result.work fun _ =>
        Counted.tick.bind fun _ => Counted.pure stream

private theorem Counted.run_value (s : Sparse) :
    (Counted.run s).value = (Counted.runEval s).value.stream := by
  simp [Counted.run, Counted.bind_value, Counted.readField_value,
    Counted.tick, Counted.charge, Counted.pure]

private theorem Counted.run_work (s : Sparse) :
    (Counted.run s).work = (Counted.finishRunEval (Counted.runEval s)).work + 7 := by
  simp [Counted.run, Counted.bind_work, Counted.readField_work,
    Counted.tick, Counted.charge, Counted.pure]

/-- Emit and serialize the record stream of `emit`. Its work, including the result fields and
word envelope, is obtained from counted operations under the unit table above. -/
def runEval (s : Sparse) : RunResult :=
  (Counted.finishRunEval (Counted.runEval s)).value

/-- The output stream and its evaluated word-operation charge. -/
def run (s : Sparse) : List Record × ℕ :=
  let counted := Counted.run s
  (counted.value, counted.work)

/-- Decode one ordinary second Betti number from the retained column count. -/
def decodeRank (c ans : ℕ) : ℕ := c - ans

/-- Count reading the retained column count and subtracting one oracle answer. -/
def decodeRankCounted (c ans : ℕ) : Counted ℕ :=
  Counted.readField c fun count => Counted.natOp (count - ans)

/-- The counted decoder returns the rank decoded from the retained column count. -/
theorem decodeRankCounted_value (c ans : ℕ) :
    (decodeRankCounted c ans).value = decodeRank c ans := by
  rfl

/-- The counted decoder charges one read and one subtraction, including their binds. -/
theorem decodeRankCounted_work (c ans : ℕ) :
    (decodeRankCounted c ans).work = 4 := by
  simp [decodeRankCounted, Counted.readField, Counted.natOp, Counted.tick,
    Counted.charge, Counted.bind, Counted.pure]

private theorem columnRun_records {r : ℕ} (base : ℕ)
    (cols : List (List (Fin r))) :
    (columnRun base cols).stream = (emitColumns base cols).1 ∧
      (columnRun base cols).nextBase = (emitColumns base cols).2 ∧
      (columnRun base cols).columnCount = cols.length ∧
      (columnRun base cols).occurrenceCount = (cols.map List.length).sum := by
  induction cols generalizing base with
  | nil =>
      simp [TDA.Simplicial.Patch.columnRun, Counted.columnRun, Counted.bind_value,
        Counted.tick, Counted.charge, Counted.pure_value, emitColumns]
  | cons rows cols ih =>
      obtain ⟨hstream, hbase, hcount, hocc⟩ := ih (base + 4 * rows.length + 5)
      have hcolumn := emitColumnCounted_value base rows.length rows rfl
      have htailStream : (Counted.columnRun (base + 4 * rows.length + 5) cols).value.stream =
          (emitColumns (base + 4 * rows.length + 5) cols).1 := by
        change (TDA.Simplicial.Patch.columnRun (base + 4 * rows.length + 5) cols).stream = _
        exact hstream
      have htailBase : (Counted.columnRun (base + 4 * rows.length + 5) cols).value.nextBase =
          (emitColumns (base + 4 * rows.length + 5) cols).2 := by
        change (TDA.Simplicial.Patch.columnRun (base + 4 * rows.length + 5) cols).nextBase = _
        exact hbase
      have htailCount :
          (Counted.columnRun (base + 4 * rows.length + 5) cols).value.columnCount = cols.length := by
        change (TDA.Simplicial.Patch.columnRun (base + 4 * rows.length + 5) cols).columnCount = _
        exact hcount
      have htailOccurrences :
          (Counted.columnRun (base + 4 * rows.length + 5) cols).value.occurrenceCount =
            (cols.map List.length).sum := by
        change (TDA.Simplicial.Patch.columnRun (base + 4 * rows.length + 5) cols).occurrenceCount = _
        exact hocc
      simp [TDA.Simplicial.Patch.columnRun, Counted.columnRun, Counted.bind_value,
        Counted.listLength_value, Counted.columnBase_value,
        Counted.readColumnRun_value, Counted.columnStep_value,
        Counted.append_value, emitColumns, hcolumn, htailStream, htailBase,
        htailCount, htailOccurrences, List.length_cons, Nat.add_comm]

private theorem columnRun_occurrenceCount {r : ℕ} (base : ℕ)
    (cols : List (List (Fin r))) :
    (columnRun base cols).occurrenceCount = (cols.map List.length).sum :=
  (columnRun_records base cols).2.2.2

private theorem rowRun_length (r : ℕ) : (rowRun r).value.length = 6 * r := by
  rw [rowRun_records]
  simp [emitRows, emitRowBlock, List.length_flatMap]
  omega

private theorem columnRun_length {r : ℕ} (base : ℕ)
    (cols : List (List (Fin r))) :
    (Counted.columnRun base cols).value.stream.length =
      35 * (cols.map List.length).sum + 20 * cols.length := by
  induction cols generalizing base with
  | nil => rfl
  | cons rows cols ih =>
      have hcolumn : (emitColumnCounted base rows.length rows).value.length =
          35 * rows.length + 20 :=
        emitColumnCounted_length base rows.length rows rfl
      simp [Counted.columnRun, Counted.bind_value, Counted.listLength_value,
        Counted.columnBase_value, Counted.readColumnRun_value,
        Counted.columnStep_value, Counted.append_value, hcolumn, ih,
        List.map_cons, List.length_cons, List.sum_cons]
      omega

private theorem columnRun_work {r : ℕ} (base : ℕ)
    (cols : List (List (Fin r))) :
    (Counted.columnRun base cols).work =
      4 + 1390 * cols.length + 3585 * (cols.map List.length).sum :=
  columnRun_counted_work base cols

private def serializationRun (records : List Record) : Counted (List ℕ) :=
  Counted.serializationRun records

private theorem serializationRun_wire (records : List Record) :
    (serializationRun records).value = serialize records :=
  Counted.serializationRun_value records

private theorem serializationRun_work (records : List Record) :
    (serializationRun records).work =
      2 + 8 * records.length + 13 * (serialize records).length :=
  Counted.serializationRun_work records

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

private theorem runEval_stream (s : Sparse) : (runEval s).stream = emit s := by
  cases s with
  | mk r cols =>
      have hrows : (Counted.rowRun r).value = emitRows r := by
        simp [Counted.rowRun, Counted.rangeFlatMap_value,
          Counted.emitRowBlock_value, emitRows]
      have hcols := columnRun_records (3 * r) cols
      have hcolumnStream : (Counted.columnRun (3 * r) cols).value.stream =
          (emitColumns (3 * r) cols).1 := by
        change (TDA.Simplicial.Patch.columnRun (3 * r) cols).stream = _
        exact hcols.1
      have hcolumnBase : (Counted.columnRun (3 * r) cols).value.nextBase =
          (emitColumns (3 * r) cols).2 := by
        change (TDA.Simplicial.Patch.columnRun (3 * r) cols).nextBase = _
        exact hcols.2.1
      simp [runEval, Counted.runEval, Counted.bind_value,
        Counted.readColumnRun_value, Counted.natOp, hrows,
        hcolumnStream, hcolumnBase, Counted.emitPad_value, Counted.append_value,
        emitColumnRun, emit]

/-- The counted row, column, padding and assembly evaluation emits exactly the stream `emit s`. -/
theorem run_fst (s : Sparse) : (run s).1 = emit s := by
  change (Counted.run s).value = emit s
  rw [Counted.run_value]
  change (TDA.Simplicial.Patch.runEval s).stream = emit s
  exact runEval_stream s

private theorem runEval_wire (s : Sparse) :
    (runEval s).wire = serialize (runEval s).stream := by
  cases s with
  | mk r cols =>
      simp [runEval, Counted.runEval, Counted.bind_value,
        Counted.readColumnRun_value, Counted.natOp,
        Counted.serializationRun_value]

/-- The column count retained by the evaluator is the length of the input column list. -/
theorem run_columnCount (s : Sparse) :
    (runEval s).columnCount = s.cols.length := by
  cases s with
  | mk r cols =>
      have hcount : (Counted.columnRun (3 * r) cols).value.columnCount = cols.length := by
        change (TDA.Simplicial.Patch.columnRun (3 * r) cols).columnCount = cols.length
        exact (columnRun_records (3 * r) cols).2.2.1
      simpa [runEval, Counted.runEval, Counted.bind_value,
        Counted.readColumnRun_value, Counted.natOp] using hcount

/-- The serialization pass is a roundtrip for the exact counted stream. -/
theorem run_wire_roundtrip (s : Sparse) :
    parseWire (runEval s).wire = some (run s).1 := by
  rw [runEval_wire, runEval_stream, run_fst]
  exact parseWire_serialize (emit s)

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
  have hw : (runEval s).wire = serialize (runEval s).stream := runEval_wire s
  rw [hw, runEval_stream]
  exact emit_wire_length s

private theorem Counted.runEval_payload_work_exact (s : Sparse) :
    (Counted.runEval s).work =
      476 * s.r + 2483 * s.cols.length + 5592 * mass s.ports + 467 := by
  cases s with
  | mk r cols =>
      have hrows : (Counted.rowRun r).value.length = 6 * r := by
        change (TDA.Simplicial.Patch.rowRun r).value.length = 6 * r
        exact rowRun_length r
      have hcolumns :
          (Counted.columnRun (3 * r) cols).value.stream.length =
            35 * (cols.map List.length).sum + 20 * cols.length :=
        columnRun_length (3 * r) cols
      have hcolumnStream :
          (Counted.columnRun (3 * r) cols).value.stream =
            (emitColumns (3 * r) cols).1 := by
        exact (columnRun_records (3 * r) cols).1
      have hrowRecords : (Counted.rowRun r).value = emitRows r := by
        simp [Counted.rowRun, Counted.rangeFlatMap_value,
          Counted.emitRowBlock_value, emitRows]
      have hsum : (cols.map List.length).sum = mass (Sparse.mk r cols).ports := by
        simp [mass, Sparse.ports]
      have hserialized :
          (serialize (((Counted.rowRun r).value ++
            (Counted.columnRun (3 * r) cols).value.stream) ++
              (Counted.emitPad
                (Counted.columnRun (3 * r) cols).value.nextBase).value)).length =
            15 * r + 114 * mass (Sparse.mk r cols).ports + 61 * cols.length + 19 := by
        rw [serialize_append, serialize_append, List.length_append,
          hrowRecords, hcolumnStream]
        rw [List.length_append]
        rw [Counted.emitPad_value]
        rw [emitRows_words, emitColumns_words, emitPad_words]
        rw [hsum]
        omega
      simp only [Counted.runEval, Counted.bind_work, Counted.readColumnRun_work,
        rowRun_counted_work, columnRun_work, Counted.emitPad_work,
        Counted.append_work, Counted.serializationRun_work,
        Counted.wordBound_work, Counted.natOp_work, Counted.bind_value,
        Counted.natOp, Counted.tick, Counted.charge, Counted.append_value,
        List.length_append,
        Counted.pure_value, Counted.pure_work, Counted.emitPad_length,
        hrows, hcolumns, hserialized]
      omega

private theorem Counted.runEval_work_exact (s : Sparse) :
    (Counted.finishRunEval (Counted.runEval s)).work =
      476 * s.r + 2483 * s.cols.length + 5592 * mass s.ports + 483 := by
  rw [Counted.finishRunEval_work, Counted.runEval_payload_work_exact]

/-- Exact source-equation word-operation count obtained from the counted evaluation. -/
theorem run_work_exact (s : Sparse) :
    (run s).2 =
      476 * s.r + 2483 * s.cols.length + 5592 * mass s.ports + 490 := by
  change (Counted.run s).work = _
  rw [Counted.run_work, Counted.runEval_work_exact]

/-- The returned pair adds seven units to `runEval`'s accumulated work. -/
theorem run_work_eq_runEval_work_add_seven (s : Sparse) :
    (run s).2 = (runEval s).work + 7 := by
  change (Counted.run s).work = _
  rw [Counted.run_work]
  rfl

private theorem runEval_wordBound_eq (s : Sparse) :
    (runEval s).wordBound + 1 = 4096 * scale s := by
  cases s with
  | mk r cols =>
      have hcount : (Counted.columnRun (3 * r) cols).value.columnCount = cols.length := by
        change (TDA.Simplicial.Patch.columnRun (3 * r) cols).columnCount = cols.length
        exact (columnRun_records (3 * r) cols).2.2.1
      have hocc : (Counted.columnRun (3 * r) cols).value.occurrenceCount =
          (cols.map List.length).sum := by
        change (TDA.Simplicial.Patch.columnRun (3 * r) cols).occurrenceCount = _
        exact columnRun_occurrenceCount (3 * r) cols
      have hmass : mass (Sparse.mk r cols).ports = (cols.map List.length).sum := by
        simp [mass, Sparse.ports]
      have hvalue : (runEval (Sparse.mk r cols)).wordBound =
          4096 * (1 + r + (Counted.columnRun (3 * r) cols).value.columnCount +
            (Counted.columnRun (3 * r) cols).value.occurrenceCount) + 4095 := by
        change (Counted.runEval (Sparse.mk r cols)).value.wordBound = _
        simp only [Counted.runEval, Counted.bind_value,
          Counted.readColumnRun_value, Counted.natOp, Counted.pure_value,
          Counted.wordBound_value]
      rw [hvalue, hcount, hocc]
      simp [scale, inputWords, mass, Sparse.ports]
      omega

/-- The emission and serialization charge is linear in declared rows, columns and ports. -/
theorem run_work_bound (s : Sparse) :
    (run s).2 + 1 ≤ 16384 * scale s := by
  rw [run_work_exact]
  simp only [scale, inputWords, mass]
  omega

/-- The input-derived envelope is bounded by the declared linear input size. -/
theorem run_word_bound (s : Sparse) :
    (runEval s).wordBound + 1 ≤ 4096 * scale s := by
  rw [runEval_wordBound_eq]

private theorem run_counter_components_bound (s : Sparse) :
    (rowRun s.r).work ≤ (runEval s).work ∧
      (Counted.columnRun (3 * s.r) s.cols).work ≤ (runEval s).work ∧
      (serializationRun (runEval s).stream).work ≤ (runEval s).work := by
  have htotal := Counted.runEval_work_exact s
  have hrow := rowRun_work s.r
  have hcolumn := columnRun_work (3 * s.r) s.cols
  have hmass : mass s.ports = (s.cols.map List.length).sum := by
    cases s with
    | mk r cols => simp [mass, Sparse.ports]
  have hrecords : (runEval s).stream.length =
      6 * s.r + 35 * mass s.ports + 20 * s.cols.length + 7 := by
    rw [runEval_stream, emit_length]
  have hserialization : (serializationRun (runEval s).stream).work =
      243 * s.r + 953 * s.cols.length + 1762 * mass s.ports + 305 := by
    rw [serializationRun_work, hrecords, ← runEval_wire s, run_wire_length]
    simp only [Nat.mul_add, Nat.add_mul]
    omega
  rw [hmass] at htotal
  constructor
  · change (rowRun s.r).work ≤ (Counted.finishRunEval (Counted.runEval s)).work
    rw [hrow, htotal]
    omega
  constructor
  · change (Counted.columnRun (3 * s.r) s.cols).work ≤
      (Counted.finishRunEval (Counted.runEval s)).work
    rw [hcolumn, htotal]
    omega
  · change (serializationRun (runEval s).stream).work ≤
      (Counted.finishRunEval (Counted.runEval s)).work
    rw [hserialization, htotal]
    omega

/-- Row and column loop indices, shell/occurrence indices, running column bases, emitted IDs,
wire positions and stream positions fit inside `wordBound`. Recursive work totals fit inside
`16384 * scale`. -/
private theorem run_word_intermediates_bound (s : Sparse) :
    s.r ≤ (runEval s).wordBound ∧
      s.cols.length ≤ (runEval s).wordBound ∧
      mass s.ports ≤ (runEval s).wordBound ∧
      (columnRun (3 * s.r) s.cols).occurrenceCount ≤ (runEval s).wordBound ∧
      (∀ rows ∈ s.cols, rows.length + 3 ≤ (runEval s).wordBound) ∧
      (∀ b ∈ columnBases (3 * s.r) s.cols, b ≤ (runEval s).wordBound) ∧
      (rowRun s.r).work ≤ 16384 * scale s ∧
      (Counted.columnRun (3 * s.r) s.cols).work ≤ 16384 * scale s ∧
      (serializationRun (runEval s).stream).work ≤ 16384 * scale s ∧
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
  have hwork : (runEval s).work ≤ 16384 * scale s := by
    have hrun := run_work_bound s
    have hrunEq := run_work_eq_runEval_work_add_seven s
    omega
  have hword : (runEval s).wordBound =
      4096 * (1 + s.r + (columnRun (3 * s.r) s.cols).columnCount +
        (columnRun (3 * s.r) s.cols).occurrenceCount) + 4095 := by
    have hbound := runEval_wordBound_eq s
    have hcount := (columnRun_records (3 * s.r) s.cols).2.2.1
    have hocc := columnRun_occurrenceCount (3 * s.r) s.cols
    have hmass : mass s.ports = (s.cols.map List.length).sum := by
      cases s with
      | mk r cols => simp [mass, Sparse.ports]
    simp only [scale, inputWords] at hbound
    omega
  have hwire : (runEval s).wire.length ≤ (runEval s).wordBound := by
    have hbound := runEval_wordBound_eq s
    have hwire' : (runEval s).wire.length + 1 ≤ 4096 * scale s := by
      rw [run_wire_length]
      simp only [scale, inputWords, mass, Sparse.ports]
      omega
    omega
  have hstream : (runEval s).stream.length ≤ (runEval s).wordBound := by
    have hbound := runEval_wordBound_eq s
    have hstream' : (runEval s).stream.length + 1 ≤ 4096 * scale s := by
      rw [runEval_stream, emit_length]
      simp only [scale, inputWords]
      omega
    omega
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
  · rw [hword]
    omega
  · rw [hword]
    omega
  · rw [hword]
    omega

/-- A uniform linear constant follows from the explicit evaluator bound. -/
theorem linear_work : ∃ C : ℕ, ∀ s : Sparse, (run s).2 + 1 ≤ C * scale s := by
  exact ⟨16384, fun s => run_work_bound s⟩

/-- One ordinary F₂ second Betti answer decodes the rank from the retained column count. -/
theorem oracle_decode (s : Sparse) (ans : ℕ) (h : ans = beta2 s.ports) :
    decodeRank (runEval s).columnCount ans = (mat s.ports).rank := by
  rw [run_columnCount, h]
  exact recover_rank s.ports

end TDA.Simplicial.Patch
