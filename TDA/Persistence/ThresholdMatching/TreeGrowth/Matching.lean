import TDA.Persistence.ThresholdMatching.Graph
import TDA.Persistence.ThresholdMatching.Counting
import Mathlib.Order.WithBot

set_option autoImplicit false

/-!
# Counted threshold-free tree growth for dummy matching graphs

Each executable run returns its result and its operation counter from one
implementation. One tick is charged for each loop iteration, cost comparison,
table read or write, including a direct `CostTable` read. An array access counts
as one operation in the compiled-code model; this model makes no claim about kernel
reduction. All mutable matching, tree, parent and best-edge tables are stored
arrays; no function-valued table is used by the search.
-/

namespace TDA.Persistence.ThresholdMatching

universe u v

/-- The data returned by tree growth: a stored partner map and its largest edge cost. -/
structure TreeGrowthResult (p q : ℕ) (κ : Type u) where
  partner : Array (Option (Fin q ⊕ Fin p))
  value : κ

/-- Reached left and right vertices at a failed threshold growth step. -/
structure HallCertificate (p q : ℕ) where
  leftReached : Array Bool
  rightReached : Array Bool

/-- A perfect-matching result or the Hall certificate found above a threshold. -/
inductive TreeGrowthDecision {p q : ℕ} {κ : Type u} [LinearOrder κ]
    (C : CostTable p q κ) (t : κ) where
  | perfect : TreeGrowthResult p q κ → TreeGrowthDecision C t
  | hall : HallCertificate p q → TreeGrowthDecision C t

/-- Result type for an unbounded run or a run stopped at a threshold. -/
def TreeGrowthOutput {p q : ℕ} {κ : Type u} [LinearOrder κ]
    (C : CostTable p q κ) : Option κ → Type u
  | none => TreeGrowthResult p q κ
  | some t => TreeGrowthDecision C t

/-- Array position assigned to a left vertex in the dummy graph. -/
def leftIndex {p q : ℕ} : Fin p ⊕ Fin q → ℕ
  | .inl i => i.val
  | .inr j => p + j.val

/-- Array position assigned to a right vertex in the dummy graph. -/
def rightIndex {p q : ℕ} : Fin q ⊕ Fin p → ℕ
  | .inl j => j.val
  | .inr i => q + i.val

/-- Left vertex array positions are below `p + q`. -/
theorem leftIndex_lt {p q : ℕ} (l : Fin p ⊕ Fin q) :
    leftIndex l < p + q := by
  cases l <;> simp only [leftIndex] <;> omega

/-- Right vertex array positions are below `p + q`. -/
theorem rightIndex_lt {p q : ℕ} (r : Fin q ⊕ Fin p) :
    rightIndex r < p + q := by
  cases r <;> simp only [rightIndex] <;> omega

/-- Distinct left vertices have distinct positions in the stored left-partner array. -/
theorem leftIndex_injective {p q : ℕ} :
    Function.Injective (@leftIndex p q) := by
  intro x y h
  cases x with
  | inl i =>
      cases y with
      | inl j =>
          simp only [leftIndex] at h
          exact congrArg Sum.inl (Fin.ext h)
      | inr j =>
          simp only [leftIndex] at h
          have hi := i.isLt
          have hj := j.isLt
          omega
  | inr i =>
      cases y with
      | inl j =>
          simp only [leftIndex] at h
          have hi := i.isLt
          have hj := j.isLt
          omega
      | inr j =>
          simp only [leftIndex] at h
          have hij : i.val = j.val := Nat.add_left_cancel h
          exact congrArg Sum.inr (Fin.ext hij)

/-- Distinct right vertices have distinct positions in the stored right-mate array. -/
theorem rightIndex_injective {p q : ℕ} :
    Function.Injective (@rightIndex p q) := by
  intro x y h
  cases x with
  | inl i =>
      cases y with
      | inl j =>
          simp only [rightIndex] at h
          exact congrArg Sum.inl (Fin.ext h)
      | inr j =>
          simp only [rightIndex] at h
          have hi := i.isLt
          have hj := j.isLt
          omega
  | inr i =>
      cases y with
      | inl j =>
          simp only [rightIndex] at h
          have hi := i.isLt
          have hj := j.isLt
          omega
      | inr j =>
          simp only [rightIndex] at h
          have hij : i.val = j.val := Nat.add_left_cancel h
          exact congrArg Sum.inr (Fin.ext hij)

/-- A result paired with the operation count accumulated while producing it. -/
abbrev TickM (_κ : Type u) (α : Type v) := α × ℕ

private instance {_κ : Type u} : Monad (TickM _κ) where
  pure x := (x, 0)
  bind x f :=
    let (y, count) := f x.1
    (y, x.2 + count)

/-- A counted bind returns the first component of the selected computation. -/
theorem tickM_fst_bind {κ : Type u} {α β : Type v}
    (x : TickM κ α) (f : α → TickM κ β) :
    (x >>= f).1 = (f x.1).1 := rfl

/-- A counted pure value preserves its first component. -/
theorem tickM_fst_pure {κ : Type u} {α : Type v} (x : α) :
    (pure x : TickM κ α).1 = x := rfl

/-- Counts from a bind add in execution order. -/
theorem tickM_snd_bind {κ : Type u} {α β : Type v}
    (x : TickM κ α) (f : α → TickM κ β) :
    (x >>= f).2 = x.2 + (f x.1).2 := rfl

/-- A counted pure value adds no operations. -/
theorem tickM_snd_pure {κ : Type u} {α : Type v} (x : α) :
    (pure x : TickM κ α).2 = 0 := rfl

/-- One operation in the explicit counter model. -/
def tick {κ : Type u} : TickM κ (PUnit.{u + 1}) := (PUnit.unit, 1)

/-- All left vertices, ordered by their backing-array positions. -/
def leftVertices (p q : ℕ) : List (Fin p ⊕ Fin q) :=
  (List.finRange p).map Sum.inl ++ (List.finRange q).map Sum.inr

/-- All right vertices, ordered by their backing-array positions. -/
def rightVertices (p q : ℕ) : List (Fin q ⊕ Fin p) :=
  (List.finRange q).map Sum.inl ++ (List.finRange p).map Sum.inr

/-- The right-vertex list contains exactly `p + q` entries. -/
theorem rightVertices_length (p q : ℕ) :
    (rightVertices p q).length = p + q := by
  simp [rightVertices, Nat.add_comm]

/-- The ordered list of all left vertices contains no duplicate. -/
theorem leftVertices_nodup (p q : ℕ) : (leftVertices p q).Nodup := by
  rw [leftVertices]
  apply List.nodup_append.mpr
  refine ⟨(List.nodup_finRange p).map Sum.inl_injective,
    (List.nodup_finRange q).map Sum.inr_injective, ?_⟩
  intro x hx y hy hxy
  cases x with
  | inl a =>
      cases y with
      | inl b => simp at hy
      | inr b => cases hxy
  | inr a => simp at hx

/-- Every left vertex occurs in the ordered left-vertex list. -/
theorem leftVertices_complete {p q : ℕ} (l : Fin p ⊕ Fin q) :
    l ∈ leftVertices p q := by
  cases l <;> simp [leftVertices]

/-- The ordered list of all right vertices contains no duplicate. -/
theorem rightVertices_nodup (p q : ℕ) : (rightVertices p q).Nodup := by
  rw [rightVertices]
  apply List.nodup_append.mpr
  refine ⟨(List.nodup_finRange q).map Sum.inl_injective,
    (List.nodup_finRange p).map Sum.inr_injective, ?_⟩
  intro x hx y hy hxy
  cases x with
  | inl a =>
      cases y with
      | inl b => simp at hy
      | inr b => cases hxy
  | inr a => simp at hx

/-- Every right vertex occurs in the ordered right-vertex list. -/
theorem rightVertices_complete {p q : ℕ} (r : Fin q ⊕ Fin p) :
    r ∈ rightVertices p q := by
  cases r with
  | inl j => simp [rightVertices]
  | inr i => simp [rightVertices]

def readBool {κ : Type u} (a : Array Bool) (i : ℕ) :
    TickM κ (ULift.{u, 0} Bool) := do
  tick
  return ULift.up ((a[i]?).getD false)

def writeBool {κ : Type u} (a : Array Bool) (i : ℕ) (v : Bool) :
    TickM κ (ULift.{u, 0} (Array Bool)) := do
  tick
  return ULift.up (a.set! i v)

def readLeftPartner {p q : ℕ} {κ : Type u}
    (a : Array (Option (Fin q ⊕ Fin p)))
    (i : Fin p ⊕ Fin q) : TickM κ (ULift.{u, 0} (Option (Fin q ⊕ Fin p))) := do
  tick
  return ULift.up ((a[leftIndex i]?).getD none)

/-- One left-partner table read contributes exactly one tick. -/
theorem readLeftPartner_count {p q : ℕ} {κ : Type u}
    (a : Array (Option (Fin q ⊕ Fin p))) (i : Fin p ⊕ Fin q) :
    (readLeftPartner (κ := κ) a i).2 = 1 := by
  simp [readLeftPartner, tickM_snd_bind, tickM_snd_pure, tick]

/-- A left-partner table read returns the stored option. -/
theorem readLeftPartner_value {p q : ℕ} {κ : Type u}
    (a : Array (Option (Fin q ⊕ Fin p))) (i : Fin p ⊕ Fin q) :
    (readLeftPartner (κ := κ) a i).1.down = (a[leftIndex i]?).getD none := by
  simp [readLeftPartner, tickM_fst_bind, tickM_fst_pure, tick]

def writeLeftPartner {p q : ℕ} {κ : Type u}
    (a : Array (Option (Fin q ⊕ Fin p))) (i : Fin p ⊕ Fin q)
    (v : Option (Fin q ⊕ Fin p)) :
    TickM κ (ULift.{u, 0} (Array (Option (Fin q ⊕ Fin p)))) := do
  tick
  return ULift.up (a.set! (leftIndex i) v)

def readRightMate {p q : ℕ} {κ : Type u} (a : Array (Option (Fin p ⊕ Fin q)))
    (i : Fin q ⊕ Fin p) : TickM κ (ULift.{u, 0} (Option (Fin p ⊕ Fin q))) := do
  tick
  return ULift.up ((a[rightIndex i]?).getD none)

def writeRightMate {p q : ℕ} {κ : Type u}
    (a : Array (Option (Fin p ⊕ Fin q))) (i : Fin q ⊕ Fin p)
    (v : Option (Fin p ⊕ Fin q)) :
    TickM κ (ULift.{u, 0} (Array (Option (Fin p ⊕ Fin q)))) := do
  tick
  return ULift.up (a.set! (rightIndex i) v)

def readLeftPath {p q : ℕ} {κ : Type u}
    (a : Array (List ((Fin p ⊕ Fin q) × (Fin q ⊕ Fin p))))
    (i : Fin p ⊕ Fin q) :
    TickM κ (ULift.{u, 0} (List ((Fin p ⊕ Fin q) × (Fin q ⊕ Fin p)))) := do
  tick
  return ULift.up ((a[leftIndex i]?).getD [])

def writeLeftPath {p q : ℕ} {κ : Type u}
    (a : Array (List ((Fin p ⊕ Fin q) × (Fin q ⊕ Fin p))))
    (i : Fin p ⊕ Fin q) (path : List ((Fin p ⊕ Fin q) × (Fin q ⊕ Fin p))) :
    TickM κ (ULift.{u, 0} (Array (List ((Fin p ⊕ Fin q) × (Fin q ⊕ Fin p))))) := do
  tick
  return ULift.up (a.set! (leftIndex i) path)

/-- A Boolean-array write contributes exactly one tick. -/
theorem writeBool_count {κ : Type u} (a : Array Bool) (i : ℕ) (v : Bool) :
    (writeBool (κ := κ) a i v).2 = 1 := by
  simp [writeBool, tickM_snd_bind, tickM_snd_pure, tick]

/-- A right-mate table read contributes exactly one tick. -/
theorem readRightMate_count {p q : ℕ} {κ : Type u}
    (a : Array (Option (Fin p ⊕ Fin q))) (i : Fin q ⊕ Fin p) :
    (readRightMate (κ := κ) a i).2 = 1 := by
  simp [readRightMate, tickM_snd_bind, tickM_snd_pure, tick]

/-- A stored-path table read contributes exactly one tick. -/
theorem readLeftPath_count {p q : ℕ} {κ : Type u}
    (a : Array (List ((Fin p ⊕ Fin q) × (Fin q ⊕ Fin p))))
    (i : Fin p ⊕ Fin q) :
    (readLeftPath (κ := κ) a i).2 = 1 := by
  simp [readLeftPath, tickM_snd_bind, tickM_snd_pure, tick]

/-- A stored-path table write contributes exactly one tick. -/
theorem writeLeftPath_count {p q : ℕ} {κ : Type u}
    (a : Array (List ((Fin p ⊕ Fin q) × (Fin q ⊕ Fin p))))
    (i : Fin p ⊕ Fin q) (path : List ((Fin p ⊕ Fin q) × (Fin q ⊕ Fin p))) :
    (writeLeftPath (κ := κ) a i path).2 = 1 := by
  simp [writeLeftPath, tickM_snd_bind, tickM_snd_pure, tick]

/-- A counted Boolean-array write returns the `Array.set!` result at the requested index. -/
theorem writeBool_value {κ : Type u} (a : Array Bool) (i : ℕ) (v : Bool) :
    (writeBool (κ := κ) a i v).1.down = a.set! i v := by
  simp [writeBool, tickM_fst_bind, tickM_fst_pure, tick]

/-- A counted right-mate read returns the stored option, defaulting out-of-bounds to `none`. -/
theorem readRightMate_value {p q : ℕ} {κ : Type u}
    (a : Array (Option (Fin p ⊕ Fin q))) (i : Fin q ⊕ Fin p) :
    (readRightMate (κ := κ) a i).1.down = (a[rightIndex i]?).getD none := by
  simp [readRightMate, tickM_fst_bind, tickM_fst_pure, tick]

/-- A counted path read returns the stored path, defaulting out-of-bounds to `[]`. -/
theorem readLeftPath_value {p q : ℕ} {κ : Type u}
    (a : Array (List ((Fin p ⊕ Fin q) × (Fin q ⊕ Fin p))))
    (i : Fin p ⊕ Fin q) :
    (readLeftPath (κ := κ) a i).1.down = (a[leftIndex i]?).getD [] := by
  simp [readLeftPath, tickM_fst_bind, tickM_fst_pure, tick]

/-- A counted path write returns the `Array.set!` result at the left vertex's index. -/
theorem writeLeftPath_value {p q : ℕ} {κ : Type u}
    (a : Array (List ((Fin p ⊕ Fin q) × (Fin q ⊕ Fin p))))
    (i : Fin p ⊕ Fin q) (path : List ((Fin p ⊕ Fin q) × (Fin q ⊕ Fin p))) :
    (writeLeftPath (κ := κ) a i path).1.down = a.set! (leftIndex i) path := by
  simp [writeLeftPath, tickM_fst_bind, tickM_fst_pure, tick]

/-- The edge costs of the dummy-completed bipartite graph of a cost table: pair costs between
original vertices, the deletion cost between an original vertex and its own dummy partner, no
edge between an original vertex and another vertex's dummy, and cost `⊥` between two dummies. -/
def edgeCostSpec {p q : ℕ} {κ : Type u} [LinearOrder κ]
    (C : CostTable p q κ) :
    (Fin p ⊕ Fin q) → (Fin q ⊕ Fin p) → Option (WithBot κ)
  | .inl i, .inl j => some (C.pairCost i j)
  | .inl i, .inr i' =>
      if i = i' then some (C.leftDeletionCost i) else none
  | .inr j, .inl j' =>
      if j = j' then some (C.rightDeletionCost j) else none
  | .inr _, .inr _ => some ⊥

def edgeWithin {p q : ℕ} {κ : Type u} [LinearOrder κ]
    (C : CostTable p q κ) (bound : WithBot κ)
    (l : Fin p ⊕ Fin q) (r : Fin q ⊕ Fin p) : Prop :=
  ∃ c, edgeCostSpec C l r = some c ∧ c ≤ bound

/-- Counted read of `edgeCostSpec`: one tick for a pair-cost read or a failed deletion test, two for
a deletion test followed by its cost read, none for two dummies (`readEdgeCost_fst`,
`readEdgeCost_count_le`). Each `CostTable` read is charged as one operation. -/
def readEdgeCost {p q : ℕ} {κ : Type u}
    [LinearOrder κ] (C : CostTable p q κ) (l : Fin p ⊕ Fin q)
    (r : Fin q ⊕ Fin p) :
    TickM κ (Option (WithBot κ)) :=
  match l, r with
  | .inl i, .inl j => (some (C.pairCost i j : WithBot κ), 1)
  | .inl i, .inr i' =>
      if i = i' then (some (C.leftDeletionCost i : WithBot κ), 2) else (none, 1)
  | .inr j, .inl j' =>
      if j = j' then (some (C.rightDeletionCost j : WithBot κ), 2) else (none, 1)
  | .inr _, .inr _ => (some ⊥, 0)

/-- The edge-cost read returns the specification cost, including free dummy pairs. -/
theorem readEdgeCost_fst {p q : ℕ} {κ : Type u} [LinearOrder κ]
    (C : CostTable p q κ) (l : Fin p ⊕ Fin q) (r : Fin q ⊕ Fin p) :
    (readEdgeCost C l r).1 = edgeCostSpec C l r := by
  cases l <;> cases r <;> simp [readEdgeCost, edgeCostSpec] <;> split <;> rfl

/-- Reading any dummy-graph edge cost takes at most two ticks. -/
theorem readEdgeCost_count_le {p q : ℕ} {κ : Type u}
    [LinearOrder κ] (C : CostTable p q κ)
    (l : Fin p ⊕ Fin q) (r : Fin q ⊕ Fin p) :
    (readEdgeCost C l r).2 ≤ 2 := by
  cases l <;> cases r <;> simp [readEdgeCost] <;> split <;> omega

/-- Two mate arrays for the dummy-completed graph, indexed by `leftIndex` and `rightIndex`. The
arrays are not required to be consistent; `MatchingInvariant` states when they form a
matching. -/
structure MatchingState (p q : ℕ) where
  left : Array (Option (Fin q ⊕ Fin p))
  right : Array (Option (Fin p ⊕ Fin q))

/-- An edge is present at `t` exactly when its specified cost is at most `t`. -/
theorem edgeAt_iff_edgeCostSpec {p q : ℕ} {κ : Type u}
    [LinearOrder κ] (C : CostTable p q κ) (t : κ)
    (l : Fin p ⊕ Fin q) (r : Fin q ⊕ Fin p) :
    C.edgeAt t l r ↔
      ∃ c, edgeCostSpec C l r = some c ∧ c ≤ (t : WithBot κ) := by
  cases l <;> cases r <;> simp [edgeCostSpec, CostTable.edgeAt]

def leftMate {p q : ℕ} (M : MatchingState p q)
    (l : Fin p ⊕ Fin q) : Option (Fin q ⊕ Fin p) :=
  (M.left[leftIndex l]?).getD none

def rightMate {p q : ℕ} (M : MatchingState p q)
    (r : Fin q ⊕ Fin p) : Option (Fin p ⊕ Fin q) :=
  (M.right[rightIndex r]?).getD none

inductive TreePath {p q : ℕ} {κ : Type u} [LinearOrder κ]
    (C : CostTable p q κ) (bound : WithBot κ) (M : MatchingState p q)
    (root : Fin p ⊕ Fin q) :
    (Fin p ⊕ Fin q) → List ((Fin p ⊕ Fin q) × (Fin q ⊕ Fin p)) → Prop where
  | start (hfree : leftMate M root = none) : TreePath C bound M root root []
  | step {parent current : Fin p ⊕ Fin q} {r : Fin q ⊕ Fin p}
      {path : List ((Fin p ⊕ Fin q) × (Fin q ⊕ Fin p))}
      (hparent : TreePath C bound M root parent path)
      (hedge : edgeWithin C bound parent r)
      (hright : rightMate M r = some current)
      (hrightFresh : r ∉ path.map Prod.snd)
      (hcurrentFresh : current ∉ parent :: path.map Prod.fst) :
      TreePath C bound M root current ((parent, r) :: path)

/-- The current left vertex of an alternating tree path is absent from its stored prefix. -/
theorem TreePath.current_notin {p q : ℕ} {κ : Type u}
    [LinearOrder κ] {C : CostTable p q κ} {bound : WithBot κ}
    {M : MatchingState p q} {root current : Fin p ⊕ Fin q}
    {path : List ((Fin p ⊕ Fin q) × (Fin q ⊕ Fin p))}
    (hpath : TreePath C bound M root current path) :
    current ∉ path.map Prod.fst := by
  induction hpath with
  | start => simp
  | step _ _ _ _ hfresh _ => exact hfresh

/-- Right vertices along an alternating tree path are distinct. -/
theorem TreePath.rights_nodup {p q : ℕ} {κ : Type u}
    [LinearOrder κ] {C : CostTable p q κ} {bound : WithBot κ}
    {M : MatchingState p q} {root current : Fin p ⊕ Fin q}
    {path : List ((Fin p ⊕ Fin q) × (Fin q ⊕ Fin p))}
    (hpath : TreePath C bound M root current path) :
    (path.map Prod.snd).Nodup := by
  induction hpath with
  | start => simp
  | step hparent _ _ hfresh _ ih =>
      simp only [List.map_cons]
      exact List.nodup_cons.mpr ⟨hfresh, ih⟩

/-- Left vertices in the stored prefix of an alternating tree path are distinct. -/
theorem TreePath.lefts_nodup {p q : ℕ} {κ : Type u}
    [LinearOrder κ] {C : CostTable p q κ} {bound : WithBot κ}
    {M : MatchingState p q} {root current : Fin p ⊕ Fin q}
    {path : List ((Fin p ⊕ Fin q) × (Fin q ⊕ Fin p))}
    (hpath : TreePath C bound M root current path) :
    (path.map Prod.fst).Nodup := by
  induction hpath with
  | start => simp
  | step hparent _ _ _ _ ih =>
      simp only [List.map_cons]
      exact List.nodup_cons.mpr ⟨TreePath.current_notin hparent, ih⟩

def MatchingInvariant {p q : ℕ} {κ : Type u} [LinearOrder κ]
    (C : CostTable p q κ) (bound : WithBot κ) (M : MatchingState p q) : Prop :=
  M.left.size = p + q ∧ M.right.size = p + q ∧
  (∀ l r, leftMate M l = some r ↔ rightMate M r = some l) ∧
  ∀ l r, leftMate M l = some r →
    ∃ c, edgeCostSpec C l r = some c ∧ c ≤ bound

def matchingSetPair {p q : ℕ} (M : MatchingState p q)
    (l : Fin p ⊕ Fin q) (r : Fin q ⊕ Fin p) : MatchingState p q :=
  ⟨M.left.set! (leftIndex l) (some r), M.right.set! (rightIndex r) (some l)⟩

def transferPair {p q : ℕ} (M : MatchingState p q)
    (l nextLeft : Fin p ⊕ Fin q) (r : Fin q ⊕ Fin p) : MatchingState p q :=
  ⟨(M.left.set! (leftIndex l) (some r)).set! (leftIndex nextLeft) none,
    M.right.set! (rightIndex r) (some l)⟩

/-- Adding a pair changes only the selected left vertex's stored mate. -/
theorem leftMate_setPair {p q : ℕ} (M : MatchingState p q)
    (hsize : M.left.size = p + q) (l : Fin p ⊕ Fin q)
    (r : Fin q ⊕ Fin p) (l' : Fin p ⊕ Fin q) :
    leftMate (matchingSetPair M l r) l' =
      if l' = l then some r else leftMate M l' := by
  by_cases h : l' = l
  · subst l'
    simp [leftMate, matchingSetPair, leftIndex_lt, hsize]
  · have hidx : leftIndex l ≠ leftIndex l' :=
      fun heq => h (leftIndex_injective heq.symm)
    simp [leftMate, matchingSetPair, h, hidx, leftIndex_lt, hsize]

/-- Adding a pair changes only the selected right vertex's stored mate. -/
theorem rightMate_setPair {p q : ℕ} (M : MatchingState p q)
    (hsize : M.right.size = p + q) (l : Fin p ⊕ Fin q)
    (r : Fin q ⊕ Fin p) (r' : Fin q ⊕ Fin p) :
    rightMate (matchingSetPair M l r) r' =
      if r' = r then some l else rightMate M r' := by
  by_cases h : r' = r
  · subst r'
    simp [rightMate, matchingSetPair, rightIndex_lt, hsize]
  · have hidx : rightIndex r ≠ rightIndex r' :=
      fun heq => h (rightIndex_injective heq.symm)
    simp [rightMate, matchingSetPair, h, hidx, rightIndex_lt, hsize]

/-- Transferring one right mate clears the previous left vertex and updates the new one. -/
theorem leftMate_transferPair {p q : ℕ} (M : MatchingState p q)
    (hsize : M.left.size = p + q) (l nextLeft : Fin p ⊕ Fin q)
    (hne : l ≠ nextLeft) (r : Fin q ⊕ Fin p) (x : Fin p ⊕ Fin q) :
    leftMate (transferPair M l nextLeft r) x =
      if x = l then some r else if x = nextLeft then none else leftMate M x := by
  by_cases hx : x = l
  · subst x
    have hidx : leftIndex l ≠ leftIndex nextLeft := by
      intro he
      exact hne (leftIndex_injective he)
    simp only [leftMate, transferPair, Array.set!_eq_setIfInBounds]
    rw [Array.getElem?_setIfInBounds_ne hidx.symm]
    rw [Array.getD_getElem?_setIfInBounds]
    simp [leftIndex_lt, hsize]
  · by_cases hx' : x = nextLeft
    · subst x
      simp only [leftMate, transferPair, Array.set!_eq_setIfInBounds]
      rw [Array.getD_getElem?_setIfInBounds]
      simp [leftIndex_lt, hsize]
      exact hx
    · have hidx : leftIndex l ≠ leftIndex x := by
        intro he
        exact hx (leftIndex_injective he).symm
      have hidx' : leftIndex nextLeft ≠ leftIndex x := by
        intro he
        exact hx' (leftIndex_injective he).symm
      simp only [leftMate, transferPair, Array.set!_eq_setIfInBounds]
      rw [Array.getElem?_setIfInBounds_ne hidx']
      rw [Array.getElem?_setIfInBounds_ne hidx]
      simp [hx, hx']

/-- Transferring a pair changes only the selected right vertex's stored mate. -/
theorem rightMate_transferPair {p q : ℕ} (M : MatchingState p q)
    (hsize : M.right.size = p + q) (l nextLeft : Fin p ⊕ Fin q)
    (r : Fin q ⊕ Fin p) (y : Fin q ⊕ Fin p) :
    rightMate (transferPair M l nextLeft r) y =
      if y = r then some l else rightMate M y := by
  by_cases hy : y = r
  · subst y
    simp [rightMate, transferPair, rightIndex_lt, hsize]
  · have hidx : rightIndex r ≠ rightIndex y := by
      intro he
      exact hy (rightIndex_injective he).symm
    simp [rightMate, transferPair, rightIndex_lt, hsize, hy, hidx]

/-- A valid alternating transfer preserves the threshold matching invariant. -/
theorem transferPair_preserves_matching {p q : ℕ} {κ : Type u}
    [LinearOrder κ] {C : CostTable p q κ} {bound : WithBot κ}
    {M : MatchingState p q} (hM : MatchingInvariant C bound M)
    {l nextLeft : Fin p ⊕ Fin q} {r : Fin q ⊕ Fin p}
    (hl : leftMate M l = none) (hr : rightMate M r = some nextLeft)
    (hne : l ≠ nextLeft)
    (hedge : ∃ c, edgeCostSpec C l r = some c ∧ c ≤ bound) :
    MatchingInvariant C bound (transferPair M l nextLeft r) := by
  rcases hM with ⟨hleftSize, hrightSize, hconsistent, hcost⟩
  have hnewL := leftMate_transferPair M hleftSize l nextLeft hne r
  have hnewR := rightMate_transferPair M hrightSize l nextLeft r
  have hrightUnique : ∀ y, rightMate M y = some nextLeft → y = r := by
    intro y hy
    have hly := (hconsistent nextLeft y).mpr hy
    have hlr := (hconsistent nextLeft r).mpr hr
    have heq : some y = some r := hly.symm.trans hlr
    exact Option.some.inj heq
  have hleftUnique : ∀ x, leftMate M x = some r → x = nextLeft := by
    intro x hx
    have hxr := (hconsistent x r).mp hx
    rw [hr] at hxr
    exact (Option.some.inj hxr).symm
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [transferPair]
    exact hleftSize
  · simp [transferPair]
    exact hrightSize
  · intro x y
    rw [hnewL x, hnewR y]
    by_cases hx : x = l
    · subst x
      by_cases hy : y = r
      · subst y
        simp
      · have hnot : rightMate M y ≠ some l := by
          intro h
          have hly := (hconsistent l y).mpr h
          simp [hl] at hly
        have hneq : r ≠ y := fun h => hy h.symm
        simp [hy, hnot, hneq]
    · by_cases hx' : x = nextLeft
      · subst x
        by_cases hy : y = r
        · subst y
          simp [hx, hne]
        · have hnot : rightMate M y ≠ some nextLeft := by
            intro h
            exact hy (hrightUnique y h)
          simp [hy, hnot, hx]
      · by_cases hy : y = r
        · subst y
          have hnot : leftMate M x ≠ some r := by
            intro h
            exact hx' (hleftUnique x h)
          have hneq : l ≠ x := fun h => hx h.symm
          simp [hx, hx', hnot, hneq]
        · simp [hx, hx', hy, hconsistent]
  · intro x y hpair
    rw [hnewL x] at hpair
    by_cases hx : x = l
    · subst x
      simp at hpair
      subst y
      exact hedge
    · by_cases hx' : x = nextLeft
      · subst x
        have hnone : (none : Option (Fin q ⊕ Fin p)) = some y := by
          simpa [hx] using hpair
        cases hnone
      · simp [hx, hx'] at hpair
        exact hcost x y hpair

inductive FlipPrefixSpec {p q : ℕ} {κ : Type u}
    [LinearOrder κ] (C : CostTable p q κ) (bound : WithBot κ)
    (initial : MatchingState p q) (root : Fin p ⊕ Fin q) :
    (Fin p ⊕ Fin q) →
      List ((Fin p ⊕ Fin q) × (Fin q ⊕ Fin p)) →
        MatchingState p q → Prop where
  | start (hmatching : MatchingInvariant C bound initial)
      (hfree : leftMate initial root = none) :
      FlipPrefixSpec C bound initial root root [] initial
  | step {parent current : Fin p ⊕ Fin q} {r : Fin q ⊕ Fin p}
      {path : List ((Fin p ⊕ Fin q) × (Fin q ⊕ Fin p))}
      {prefixMatching : MatchingState p q}
      (hprefix : FlipPrefixSpec C bound initial root parent path prefixMatching)
      (hfree : leftMate prefixMatching parent = none)
      (hright : rightMate prefixMatching r = some current)
      (hedge : edgeWithin C bound parent r) (hne : parent ≠ current)
      (hmatching : MatchingInvariant C bound
        (transferPair prefixMatching parent current r)) :
      FlipPrefixSpec C bound initial root current
        ((parent, r) :: path) (transferPair prefixMatching parent current r)

/-- Every prefix produced by the flip relation preserves the matching invariant. -/
theorem FlipPrefixSpec.matching {p q : ℕ} {κ : Type u}
    [LinearOrder κ] {C : CostTable p q κ} {bound : WithBot κ}
    {initial : MatchingState p q} {root current : Fin p ⊕ Fin q}
    {path : List ((Fin p ⊕ Fin q) × (Fin q ⊕ Fin p))}
    {matching : MatchingState p q}
    (h : FlipPrefixSpec C bound initial root current path matching) :
    MatchingInvariant C bound matching := by
  cases h with
  | start hmatching _ => exact hmatching
  | step _ _ _ _ _ hmatching => exact hmatching

/-- A right vertex outside a flipped prefix keeps its initial mate. -/
theorem FlipPrefixSpec.rightMate_eq_of_fresh {p q : ℕ}
    {κ : Type u} [LinearOrder κ]
    {C : CostTable p q κ} {bound : WithBot κ}
    {initial : MatchingState p q} {root current : Fin p ⊕ Fin q}
    {path : List ((Fin p ⊕ Fin q) × (Fin q ⊕ Fin p))}
    {matching : MatchingState p q}
    (h : FlipPrefixSpec C bound initial root current path matching)
    (r : Fin q ⊕ Fin p) (hfresh : r ∉ path.map Prod.snd) :
    rightMate matching r = rightMate initial r := by
  induction h with
  | start => rfl
  | @step parent current r' path prefixMatching hprefix hfree hright hedge hne hmatching ih =>
      have hrNe : r ≠ r' := by
        intro heq
        apply hfresh
        simp [heq]
      have hfreshTail : r ∉ path.map Prod.snd := by
        intro hmem
        apply hfresh
        exact List.mem_cons_of_mem r' hmem
      rw [rightMate_transferPair prefixMatching
        (FlipPrefixSpec.matching hprefix).2.1 parent current r' r]
      simp [hrNe, ih hfreshTail]

/-- Adding a free edge within the threshold to an invariant matching preserves the invariant. -/
theorem MatchingInvariant.pair_update {p q : ℕ} {κ : Type u}
    [LinearOrder κ] {C : CostTable p q κ} {bound : WithBot κ}
    {M : MatchingState p q} (hM : MatchingInvariant C bound M)
    {l : Fin p ⊕ Fin q} {r : Fin q ⊕ Fin p}
    (hl : leftMate M l = none) (hr : rightMate M r = none)
    (hedge : ∃ c, edgeCostSpec C l r = some c ∧ c ≤ bound) :
    MatchingInvariant C bound (matchingSetPair M l r) := by
  rcases hM with ⟨hleftSize, hrightSize, hconsistent, hcost⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold matchingSetPair
    simp only [Array.size_set!]
    exact hleftSize
  · unfold matchingSetPair
    simp only [Array.size_set!]
    exact hrightSize
  · intro l' r'
    rw [leftMate_setPair M hleftSize l r l',
      rightMate_setPair M hrightSize l r r']
    by_cases hL : l' = l <;> by_cases hR : r' = r
    · subst l'
      subst r'
      simp
    · subst l'
      have hnoRight : rightMate M r' ≠ some l := by
        intro hsome
        have := (hconsistent l r').mpr hsome
        simp [hl] at this
      have hneq : r ≠ r' := fun heq => hR heq.symm
      simp [hR, hnoRight, hneq]
    · subst r'
      have hnoLeft : leftMate M l' ≠ some r := by
        intro hsome
        have := (hconsistent l' r).mp hsome
        simp [hr] at this
      have hneq : l ≠ l' := fun heq => hL heq.symm
      simp [hL, hnoLeft, hneq]
    · simp [hL, hR, hconsistent]
  · intro l' r' hpair
    by_cases hL : l' = l
    · subst l'
      rw [leftMate_setPair M hleftSize l r l] at hpair
      simp at hpair
      have hrr : r' = r := hpair.symm
      subst r'
      exact hedge
    · rw [leftMate_setPair M hleftSize l r l'] at hpair
      simp [hL] at hpair
      exact hcost l' r' hpair

def emptyMatching {p q : ℕ} : MatchingState p q :=
  ⟨Array.replicate (p + q) none, Array.replicate (p + q) none⟩

/-- The all-`none` matching state satisfies the threshold matching invariant. -/
theorem emptyMatching_invariant {p q : ℕ} {κ : Type u}
    [LinearOrder κ] (C : CostTable p q κ) (bound : WithBot κ) :
    MatchingInvariant C bound (emptyMatching (p := p) (q := q)) := by
  refine ⟨by simp [emptyMatching], by simp [emptyMatching], ?_, ?_⟩
  · intro l r
    simp [leftMate, rightMate, emptyMatching, leftIndex_lt, rightIndex_lt]
  · intro l r h
    simp [leftMate, emptyMatching, leftIndex_lt] at h

def reversePath {p q : ℕ} {κ : Type u} :
    List ((Fin p ⊕ Fin q) × (Fin q ⊕ Fin p)) →
      List ((Fin p ⊕ Fin q) × (Fin q ⊕ Fin p)) →
        TickM κ (ULift.{u, 0} (List ((Fin p ⊕ Fin q) × (Fin q ⊕ Fin p))))
  | [], reversed => (ULift.up reversed, 0)
  | edge :: path, reversed =>
      let (result, count) := @reversePath p q κ path (edge :: reversed)
      (result, count + 1)

/-- The counted reversal returns `path.reverse ++ reversed`. -/
theorem reversePath_value {p q : ℕ} {κ : Type u}
    (path reversed : List ((Fin p ⊕ Fin q) × (Fin q ⊕ Fin p))) :
    (@reversePath p q κ path reversed).1.down = path.reverse ++ reversed := by
  induction path generalizing reversed with
  | nil => rfl
  | cons edge path ih =>
      simp only [reversePath]
      rw [ih, List.reverse_cons]
      exact (List.append_assoc path.reverse [edge] reversed).symm

def flipPath {p q : ℕ} {κ : Type u} :
    List ((Fin p ⊕ Fin q) × (Fin q ⊕ Fin p)) →
      MatchingState p q → TickM κ (ULift.{u, 0} (MatchingState p q))
  | [], matching => (ULift.up matching, 0)
  | (l, r) :: rest, matching =>
      match rest with
      | [] => (ULift.up (matchingSetPair matching l r), 3)
      | (nextLeft, _) :: _ =>
          let (result, count) :=
            @flipPath p q κ rest (transferPair matching l nextLeft r)
          (result, count + 4)

def leftMatched {p q : ℕ} (M : MatchingState p q)
    (l : Fin p ⊕ Fin q) : Prop := leftMate M l ≠ none

/-- A transfer matches the new left vertex and leaves the previous left vertices except the displaced one. -/
theorem transferPair_leftMatched {p q : ℕ} {κ : Type u}
    [LinearOrder κ] {C : CostTable p q κ} {bound : WithBot κ}
    {M : MatchingState p q} (hM : MatchingInvariant C bound M)
    {l nextLeft : Fin p ⊕ Fin q} {r : Fin q ⊕ Fin p}
    (hl : leftMate M l = none) (hr : rightMate M r = some nextLeft)
    (hne : l ≠ nextLeft) (x : Fin p ⊕ Fin q) :
    leftMatched (transferPair M l nextLeft r) x ↔
      (leftMatched M x ∧ x ≠ nextLeft) ∨ x = l := by
  unfold leftMatched
  rw [leftMate_transferPair M hM.1 l nextLeft hne r x]
  by_cases hx : x = l
  · subst x
    simp [leftMatched, hl, hne]
  · by_cases hx' : x = nextLeft
    · subst x
      have hsome : leftMate M nextLeft = some r :=
        (hM.2.2.1 nextLeft r).mpr hr
      simp [leftMatched, hx, hsome]
    · simp [leftMatched, hx, hx']

inductive FlipPathSpec {p q : ℕ} {κ : Type u}
    [LinearOrder κ] (C : CostTable p q κ) (bound : WithBot κ) :
    (Fin p ⊕ Fin q) → MatchingState p q →
      List ((Fin p ⊕ Fin q) × (Fin q ⊕ Fin p)) → Prop where
  | last {M : MatchingState p q} {l : Fin p ⊕ Fin q} {r : Fin q ⊕ Fin p}
      (hl : leftMate M l = none) (hr : rightMate M r = none)
      (hedge : ∃ c, edgeCostSpec C l r = some c ∧ c ≤ bound) :
      FlipPathSpec C bound l M [(l, r)]
  | cons {M : MatchingState p q} {l nextLeft : Fin p ⊕ Fin q}
      {r nextRight : Fin q ⊕ Fin p}
      {rest : List ((Fin p ⊕ Fin q) × (Fin q ⊕ Fin p))}
      (hl : leftMate M l = none)
      (hr : rightMate M r = some nextLeft) (hne : l ≠ nextLeft)
      (hedge : ∃ c, edgeCostSpec C l r = some c ∧ c ≤ bound)
      (htail : FlipPathSpec C bound nextLeft
        (transferPair M l nextLeft r) ((nextLeft, nextRight) :: rest)) :
      FlipPathSpec C bound l M ((l, r) :: (nextLeft, nextRight) :: rest)

/-- Appending a valid suffix to a flip prefix gives a valid path from the original root. -/
theorem FlipPrefixSpec.appendFlipPath {p q : ℕ} {κ : Type u}
    [LinearOrder κ] {C : CostTable p q κ} {bound : WithBot κ}
    {initial : MatchingState p q} {root current : Fin p ⊕ Fin q}
    {path : List ((Fin p ⊕ Fin q) × (Fin q ⊕ Fin p))}
    {matching : MatchingState p q}
    (hprefix : FlipPrefixSpec C bound initial root current path matching)
    (lastRight : Fin q ⊕ Fin p)
    (rest : List ((Fin p ⊕ Fin q) × (Fin q ⊕ Fin p)))
    (hsuffix : FlipPathSpec C bound current matching ((current, lastRight) :: rest)) :
    FlipPathSpec C bound root initial
      (path.reverse ++ ((current, lastRight) :: rest)) := by
  revert lastRight rest
  induction hprefix with
  | start =>
      intro lastRight rest hsuffix
      simpa using hsuffix
  | @step parent current r path prefixMatching hprev hfree hright hedge hne hmatching ih =>
      intro lastRight rest hsuffix
      have hnext : FlipPathSpec C bound parent prefixMatching
          ((parent, r) :: (current, lastRight) :: rest) :=
        FlipPathSpec.cons hfree hright hne hedge hsuffix
      simpa [List.reverse_cons, List.append_assoc] using
        ih r ((current, lastRight) :: rest) hnext

/-- Flipping an alternating path preserves the invariant and matches exactly its root in addition. -/
theorem flipPath_spec {p q : ℕ} {κ : Type u} [LinearOrder κ]
    {C : CostTable p q κ} {bound : WithBot κ}
    {root : Fin p ⊕ Fin q} {M : MatchingState p q}
    {path : List ((Fin p ⊕ Fin q) × (Fin q ⊕ Fin p))}
    (hM : MatchingInvariant C bound M)
    (hp : FlipPathSpec C bound root M path) :
    MatchingInvariant C bound (@flipPath p q κ path M).1.down ∧
      ∀ x, leftMatched (@flipPath p q κ path M).1.down x ↔
        leftMatched M x ∨ x = root := by
  revert hM
  induction hp with
  | @last M' l r hl hr hedge =>
      intro hM
      have hfinal := hM.pair_update hl hr hedge
      change MatchingInvariant C bound (matchingSetPair M' l r) ∧
        ∀ x, leftMatched (matchingSetPair M' l r) x ↔
          leftMatched M' x ∨ x = l
      refine ⟨hfinal, ?_⟩
      intro x
      unfold leftMatched
      rw [leftMate_setPair M' hM.1 l r x]
      by_cases hx : x = l
      · subst x
        simp [leftMatched, hl]
      · simp [leftMatched, hx]
  | @cons M' l nextLeft r nextRight rest hl hr hne hedge htail ih =>
      intro hM
      have hM' := transferPair_preserves_matching hM hl hr hne hedge
      have hnext : leftMate M' nextLeft = some r :=
        (hM.2.2.1 nextLeft r).mpr hr
      have htailResult := ih hM'
      refine ⟨?_, ?_⟩
      · change MatchingInvariant C bound
          (@flipPath p q κ ((nextLeft, nextRight) :: rest)
            (transferPair M' l nextLeft r)).1.down
        exact htailResult.1
      · intro x
        change leftMatched
            (@flipPath p q κ ((nextLeft, nextRight) :: rest)
              (transferPair M' l nextLeft r)).1.down x ↔
          leftMatched M' x ∨ x = l
        rw [htailResult.2 x]
        rw [transferPair_leftMatched hM hl hr hne x]
        by_cases hx : x = l
        · subst x
          simp [hne, hl]
        · by_cases hx' : x = nextLeft
          · subst x
            simp [leftMatched, hx, hnext]
          · simp [hx, hx']

noncomputable def matchingSize {p q : ℕ} (M : MatchingState p q) : ℕ := by
  classical
  exact (Finset.univ.filter (leftMatched M)).card

/-- Flipping an augmenting path increases the matching size by one. -/
theorem flipPath_adds_one {p q : ℕ} {κ : Type u} [LinearOrder κ]
    {C : CostTable p q κ} {bound : WithBot κ}
    {root : Fin p ⊕ Fin q} {M : MatchingState p q}
    {path : List ((Fin p ⊕ Fin q) × (Fin q ⊕ Fin p))}
    (hM : MatchingInvariant C bound M)
    (hp : FlipPathSpec C bound root M path) :
    matchingSize (@flipPath p q κ path M).1.down = matchingSize M + 1 := by
  classical
  have hspec := flipPath_spec hM hp
  have hroot : leftMate M root = none := by
    cases hp <;> assumption
  let S := Finset.univ.filter (leftMatched M)
  have hrootNot : root ∉ S := by
    simp [S, leftMatched, hroot]
  have hset :
      Finset.univ.filter (leftMatched (@flipPath p q κ path M).1.down) =
        insert root S := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hspec.2 x]
    exact or_comm
  unfold matchingSize
  rw [hset]
  rw [Finset.card_insert_of_notMem hrootNot]


end TDA.Persistence.ThresholdMatching
