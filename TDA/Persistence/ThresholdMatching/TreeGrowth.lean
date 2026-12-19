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

private def leftIndex {p q : ℕ} : Fin p ⊕ Fin q → ℕ
  | .inl i => i.val
  | .inr j => p + j.val

private def rightIndex {p q : ℕ} : Fin q ⊕ Fin p → ℕ
  | .inl j => j.val
  | .inr i => q + i.val

private theorem leftIndex_lt {p q : ℕ} (l : Fin p ⊕ Fin q) :
    leftIndex l < p + q := by
  cases l <;> simp only [leftIndex] <;> omega

private theorem rightIndex_lt {p q : ℕ} (r : Fin q ⊕ Fin p) :
    rightIndex r < p + q := by
  cases r <;> simp only [rightIndex] <;> omega

private theorem leftIndex_injective {p q : ℕ} :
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

private theorem rightIndex_injective {p q : ℕ} :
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

private abbrev TickM (_κ : Type u) (α : Type v) := α × ℕ

private instance {_κ : Type u} : Monad (TickM _κ) where
  pure x := (x, 0)
  bind x f :=
    let (y, count) := f x.1
    (y, x.2 + count)

private theorem tickM_fst_bind {κ : Type u} {α β : Type v}
    (x : TickM κ α) (f : α → TickM κ β) :
    (x >>= f).1 = (f x.1).1 := rfl

private theorem tickM_fst_pure {κ : Type u} {α : Type v} (x : α) :
    (pure x : TickM κ α).1 = x := rfl

private theorem tickM_snd_bind {κ : Type u} {α β : Type v}
    (x : TickM κ α) (f : α → TickM κ β) :
    (x >>= f).2 = x.2 + (f x.1).2 := rfl

private theorem tickM_snd_pure {κ : Type u} {α : Type v} (x : α) :
    (pure x : TickM κ α).2 = 0 := rfl

private def tick {κ : Type u} : TickM κ (PUnit.{u + 1}) := (PUnit.unit, 1)

private def leftVertices (p q : ℕ) : List (Fin p ⊕ Fin q) :=
  (List.finRange p).map Sum.inl ++ (List.finRange q).map Sum.inr

private def rightVertices (p q : ℕ) : List (Fin q ⊕ Fin p) :=
  (List.finRange q).map Sum.inl ++ (List.finRange p).map Sum.inr

private theorem rightVertices_length (p q : ℕ) :
    (rightVertices p q).length = p + q := by
  simp [rightVertices, Nat.add_comm]

private theorem leftVertices_nodup (p q : ℕ) : (leftVertices p q).Nodup := by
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

private theorem leftVertices_complete {p q : ℕ} (l : Fin p ⊕ Fin q) :
    l ∈ leftVertices p q := by
  cases l <;> simp [leftVertices]

private theorem rightVertices_nodup (p q : ℕ) : (rightVertices p q).Nodup := by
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

private theorem rightVertices_complete {p q : ℕ} (r : Fin q ⊕ Fin p) :
    r ∈ rightVertices p q := by
  cases r with
  | inl j => simp [rightVertices]
  | inr i => simp [rightVertices]

private def readBool {κ : Type u} (a : Array Bool) (i : ℕ) :
    TickM κ (ULift.{u, 0} Bool) := do
  tick
  return ULift.up ((a[i]?).getD false)

private def writeBool {κ : Type u} (a : Array Bool) (i : ℕ) (v : Bool) :
    TickM κ (ULift.{u, 0} (Array Bool)) := do
  tick
  return ULift.up (a.set! i v)

private def readLeftPartner {p q : ℕ} {κ : Type u}
    (a : Array (Option (Fin q ⊕ Fin p)))
    (i : Fin p ⊕ Fin q) : TickM κ (ULift.{u, 0} (Option (Fin q ⊕ Fin p))) := do
  tick
  return ULift.up ((a[leftIndex i]?).getD none)

private def writeLeftPartner {p q : ℕ} {κ : Type u}
    (a : Array (Option (Fin q ⊕ Fin p))) (i : Fin p ⊕ Fin q)
    (v : Option (Fin q ⊕ Fin p)) :
    TickM κ (ULift.{u, 0} (Array (Option (Fin q ⊕ Fin p)))) := do
  tick
  return ULift.up (a.set! (leftIndex i) v)

private def readRightMate {p q : ℕ} {κ : Type u} (a : Array (Option (Fin p ⊕ Fin q)))
    (i : Fin q ⊕ Fin p) : TickM κ (ULift.{u, 0} (Option (Fin p ⊕ Fin q))) := do
  tick
  return ULift.up ((a[rightIndex i]?).getD none)

private def writeRightMate {p q : ℕ} {κ : Type u}
    (a : Array (Option (Fin p ⊕ Fin q))) (i : Fin q ⊕ Fin p)
    (v : Option (Fin p ⊕ Fin q)) :
    TickM κ (ULift.{u, 0} (Array (Option (Fin p ⊕ Fin q)))) := do
  tick
  return ULift.up (a.set! (rightIndex i) v)

private def readLeftPath {p q : ℕ} {κ : Type u}
    (a : Array (List ((Fin p ⊕ Fin q) × (Fin q ⊕ Fin p))))
    (i : Fin p ⊕ Fin q) :
    TickM κ (ULift.{u, 0} (List ((Fin p ⊕ Fin q) × (Fin q ⊕ Fin p)))) := do
  tick
  return ULift.up ((a[leftIndex i]?).getD [])

private def writeLeftPath {p q : ℕ} {κ : Type u}
    (a : Array (List ((Fin p ⊕ Fin q) × (Fin q ⊕ Fin p))))
    (i : Fin p ⊕ Fin q) (path : List ((Fin p ⊕ Fin q) × (Fin q ⊕ Fin p))) :
    TickM κ (ULift.{u, 0} (Array (List ((Fin p ⊕ Fin q) × (Fin q ⊕ Fin p))))) := do
  tick
  return ULift.up (a.set! (leftIndex i) path)

private theorem writeBool_count {κ : Type u} (a : Array Bool) (i : ℕ) (v : Bool) :
    (writeBool (κ := κ) a i v).2 = 1 := by
  simp [writeBool, tickM_snd_bind, tickM_snd_pure, tick]

private theorem readRightMate_count {p q : ℕ} {κ : Type u}
    (a : Array (Option (Fin p ⊕ Fin q))) (i : Fin q ⊕ Fin p) :
    (readRightMate (κ := κ) a i).2 = 1 := by
  simp [readRightMate, tickM_snd_bind, tickM_snd_pure, tick]

private theorem readLeftPath_count {p q : ℕ} {κ : Type u}
    (a : Array (List ((Fin p ⊕ Fin q) × (Fin q ⊕ Fin p))))
    (i : Fin p ⊕ Fin q) :
    (readLeftPath (κ := κ) a i).2 = 1 := by
  simp [readLeftPath, tickM_snd_bind, tickM_snd_pure, tick]

private theorem writeLeftPath_count {p q : ℕ} {κ : Type u}
    (a : Array (List ((Fin p ⊕ Fin q) × (Fin q ⊕ Fin p))))
    (i : Fin p ⊕ Fin q) (path : List ((Fin p ⊕ Fin q) × (Fin q ⊕ Fin p))) :
    (writeLeftPath (κ := κ) a i path).2 = 1 := by
  simp [writeLeftPath, tickM_snd_bind, tickM_snd_pure, tick]

private theorem writeBool_value {κ : Type u} (a : Array Bool) (i : ℕ) (v : Bool) :
    (writeBool (κ := κ) a i v).1.down = a.set! i v := by
  simp [writeBool, tickM_fst_bind, tickM_fst_pure, tick]

private theorem readRightMate_value {p q : ℕ} {κ : Type u}
    (a : Array (Option (Fin p ⊕ Fin q))) (i : Fin q ⊕ Fin p) :
    (readRightMate (κ := κ) a i).1.down = (a[rightIndex i]?).getD none := by
  simp [readRightMate, tickM_fst_bind, tickM_fst_pure, tick]

private theorem readLeftPath_value {p q : ℕ} {κ : Type u}
    (a : Array (List ((Fin p ⊕ Fin q) × (Fin q ⊕ Fin p))))
    (i : Fin p ⊕ Fin q) :
    (readLeftPath (κ := κ) a i).1.down = (a[leftIndex i]?).getD [] := by
  simp [readLeftPath, tickM_fst_bind, tickM_fst_pure, tick]

private theorem writeLeftPath_value {p q : ℕ} {κ : Type u}
    (a : Array (List ((Fin p ⊕ Fin q) × (Fin q ⊕ Fin p))))
    (i : Fin p ⊕ Fin q) (path : List ((Fin p ⊕ Fin q) × (Fin q ⊕ Fin p))) :
    (writeLeftPath (κ := κ) a i path).1.down = a.set! (leftIndex i) path := by
  simp [writeLeftPath, tickM_fst_bind, tickM_fst_pure, tick]

private def edgeCostSpec {p q : ℕ} {κ : Type u} [LinearOrder κ]
    (C : CostTable p q κ) :
    (Fin p ⊕ Fin q) → (Fin q ⊕ Fin p) → Option (WithBot κ)
  | .inl i, .inl j => some (C.pairCost i j)
  | .inl i, .inr i' =>
      if i = i' then some (C.leftDeletionCost i) else none
  | .inr j, .inl j' =>
      if j = j' then some (C.rightDeletionCost j) else none
  | .inr _, .inr _ => some ⊥

private def edgeWithin {p q : ℕ} {κ : Type u} [LinearOrder κ]
    (C : CostTable p q κ) (bound : WithBot κ)
    (l : Fin p ⊕ Fin q) (r : Fin q ⊕ Fin p) : Prop :=
  ∃ c, edgeCostSpec C l r = some c ∧ c ≤ bound

private def readEdgeCost {p q : ℕ} {κ : Type u}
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

private theorem readEdgeCost_fst {p q : ℕ} {κ : Type u} [LinearOrder κ]
    (C : CostTable p q κ) (l : Fin p ⊕ Fin q) (r : Fin q ⊕ Fin p) :
    (readEdgeCost C l r).1 = edgeCostSpec C l r := by
  cases l <;> cases r <;> simp [readEdgeCost, edgeCostSpec] <;> split <;> rfl

private theorem readEdgeCost_count_le {p q : ℕ} {κ : Type u}
    [LinearOrder κ] (C : CostTable p q κ)
    (l : Fin p ⊕ Fin q) (r : Fin q ⊕ Fin p) :
    (readEdgeCost C l r).2 ≤ 2 := by
  cases l <;> cases r <;> simp [readEdgeCost] <;> split <;> omega

private structure MatchingState (p q : ℕ) where
  left : Array (Option (Fin q ⊕ Fin p))
  right : Array (Option (Fin p ⊕ Fin q))

private theorem edgeAt_iff_edgeCostSpec {p q : ℕ} {κ : Type u}
    [LinearOrder κ] (C : CostTable p q κ) (t : κ)
    (l : Fin p ⊕ Fin q) (r : Fin q ⊕ Fin p) :
    C.edgeAt t l r ↔
      ∃ c, edgeCostSpec C l r = some c ∧ c ≤ (t : WithBot κ) := by
  cases l <;> cases r <;> simp [edgeCostSpec, CostTable.edgeAt]

private def leftMate {p q : ℕ} (M : MatchingState p q)
    (l : Fin p ⊕ Fin q) : Option (Fin q ⊕ Fin p) :=
  (M.left[leftIndex l]?).getD none

private def rightMate {p q : ℕ} (M : MatchingState p q)
    (r : Fin q ⊕ Fin p) : Option (Fin p ⊕ Fin q) :=
  (M.right[rightIndex r]?).getD none

private inductive TreePath {p q : ℕ} {κ : Type u} [LinearOrder κ]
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

private theorem TreePath.current_notin {p q : ℕ} {κ : Type u}
    [LinearOrder κ] {C : CostTable p q κ} {bound : WithBot κ}
    {M : MatchingState p q} {root current : Fin p ⊕ Fin q}
    {path : List ((Fin p ⊕ Fin q) × (Fin q ⊕ Fin p))}
    (hpath : TreePath C bound M root current path) :
    current ∉ path.map Prod.fst := by
  induction hpath with
  | start => simp
  | step _ _ _ _ hfresh _ => exact hfresh

private theorem TreePath.rights_nodup {p q : ℕ} {κ : Type u}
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

private theorem TreePath.lefts_nodup {p q : ℕ} {κ : Type u}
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

private def MatchingInvariant {p q : ℕ} {κ : Type u} [LinearOrder κ]
    (C : CostTable p q κ) (bound : WithBot κ) (M : MatchingState p q) : Prop :=
  M.left.size = p + q ∧ M.right.size = p + q ∧
  (∀ l r, leftMate M l = some r ↔ rightMate M r = some l) ∧
  ∀ l r, leftMate M l = some r →
    ∃ c, edgeCostSpec C l r = some c ∧ c ≤ bound

private def matchingSetPair {p q : ℕ} (M : MatchingState p q)
    (l : Fin p ⊕ Fin q) (r : Fin q ⊕ Fin p) : MatchingState p q :=
  ⟨M.left.set! (leftIndex l) (some r), M.right.set! (rightIndex r) (some l)⟩

private def transferPair {p q : ℕ} (M : MatchingState p q)
    (l nextLeft : Fin p ⊕ Fin q) (r : Fin q ⊕ Fin p) : MatchingState p q :=
  ⟨(M.left.set! (leftIndex l) (some r)).set! (leftIndex nextLeft) none,
    M.right.set! (rightIndex r) (some l)⟩

private theorem leftMate_setPair {p q : ℕ} (M : MatchingState p q)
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

private theorem rightMate_setPair {p q : ℕ} (M : MatchingState p q)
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

private theorem leftMate_transferPair {p q : ℕ} (M : MatchingState p q)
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

private theorem rightMate_transferPair {p q : ℕ} (M : MatchingState p q)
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

private theorem transferPair_preserves_matching {p q : ℕ} {κ : Type u}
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

private inductive FlipPrefixSpec {p q : ℕ} {κ : Type u}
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

private theorem FlipPrefixSpec.matching {p q : ℕ} {κ : Type u}
    [LinearOrder κ] {C : CostTable p q κ} {bound : WithBot κ}
    {initial : MatchingState p q} {root current : Fin p ⊕ Fin q}
    {path : List ((Fin p ⊕ Fin q) × (Fin q ⊕ Fin p))}
    {matching : MatchingState p q}
    (h : FlipPrefixSpec C bound initial root current path matching) :
    MatchingInvariant C bound matching := by
  cases h with
  | start hmatching _ => exact hmatching
  | step _ _ _ _ _ hmatching => exact hmatching

private theorem FlipPrefixSpec.rightMate_eq_of_fresh {p q : ℕ}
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

private theorem MatchingInvariant.pair_update {p q : ℕ} {κ : Type u}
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

private def emptyMatching {p q : ℕ} : MatchingState p q :=
  ⟨Array.replicate (p + q) none, Array.replicate (p + q) none⟩

private theorem emptyMatching_invariant {p q : ℕ} {κ : Type u}
    [LinearOrder κ] (C : CostTable p q κ) (bound : WithBot κ) :
    MatchingInvariant C bound (emptyMatching (p := p) (q := q)) := by
  refine ⟨by simp [emptyMatching], by simp [emptyMatching], ?_, ?_⟩
  · intro l r
    simp [leftMate, rightMate, emptyMatching, leftIndex_lt, rightIndex_lt]
  · intro l r h
    simp [leftMate, emptyMatching, leftIndex_lt] at h

private structure GrowthState (p q : ℕ) (κ : Type u) where
  matching : MatchingState p q
  root : Fin p ⊕ Fin q
  reachedLeft : Array Bool
  reachedRight : Array Bool
  pathLeft : Array (List ((Fin p ⊕ Fin q) × (Fin q ⊕ Fin p)))
  best : Array (Option (WithBot κ × (Fin p ⊕ Fin q)))

private def maskAt (a : Array Bool) (i : ℕ) : Bool := (a[i]?).getD false

private theorem maskAt_set! {a : Array Bool} {i j : ℕ} {v : Bool}
    (hi : i < a.size) :
    maskAt (a.set! i v) j = if i = j then v else maskAt a j := by
  by_cases h : i = j
  · subst j
    simp [maskAt, Array.set!_eq_setIfInBounds, hi]
  · simp [maskAt, Array.set!_eq_setIfInBounds, h]

private def leftReached {p q : ℕ} {κ : Type u}
    (tree : GrowthState p q κ) (l : Fin p ⊕ Fin q) : Prop :=
  maskAt tree.reachedLeft (leftIndex l) = true

private def rightReached {p q : ℕ} {κ : Type u}
    (tree : GrowthState p q κ) (r : Fin q ⊕ Fin p) : Prop :=
  maskAt tree.reachedRight (rightIndex r) = true

private def leftMaskSet {p q : ℕ} (a : Array Bool) : Finset (Fin p ⊕ Fin q) :=
  Finset.univ.filter fun l => maskAt a (leftIndex l) = true

private def rightMaskSet {p q : ℕ} (a : Array Bool) : Finset (Fin q ⊕ Fin p) :=
  Finset.univ.filter fun r => maskAt a (rightIndex r) = true

private theorem leftMaskSet_set! {p q : ℕ} (a : Array Bool)
    (l : Fin p ⊕ Fin q) (hi : leftIndex l < a.size) :
    leftMaskSet (a.set! (leftIndex l) true) = insert l (leftMaskSet a) := by
  ext x
  simp only [leftMaskSet, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_insert]
  rw [maskAt_set! hi]
  by_cases hx : x = l
  · subst x
    simp
  · have hidx : leftIndex l ≠ leftIndex x := by
      intro he
      exact hx (leftIndex_injective he).symm
    simp [hx, hidx]

private theorem rightMaskSet_set! {p q : ℕ} (a : Array Bool)
    (r : Fin q ⊕ Fin p) (hi : rightIndex r < a.size) :
    rightMaskSet (a.set! (rightIndex r) true) = insert r (rightMaskSet a) := by
  ext x
  simp only [rightMaskSet, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_insert]
  rw [maskAt_set! hi]
  by_cases hx : x = r
  · subst x
    simp
  · have hidx : rightIndex r ≠ rightIndex x := by
      intro he
      exact hx (rightIndex_injective he).symm
    simp [hx, hidx]

private def pathAt {p q : ℕ} {κ : Type u}
    (tree : GrowthState p q κ) (l : Fin p ⊕ Fin q) :
    List ((Fin p ⊕ Fin q) × (Fin q ⊕ Fin p)) :=
  (tree.pathLeft[leftIndex l]?).getD []

private theorem pathAt_set_ne {p q : ℕ} {κ : Type u}
    (tree : GrowthState p q κ) (l l' : Fin p ⊕ Fin q)
    (hne : l ≠ l')
    (path : List ((Fin p ⊕ Fin q) × (Fin q ⊕ Fin p))) :
    pathAt { tree with pathLeft := tree.pathLeft.set! (leftIndex l) path } l' =
      pathAt tree l' := by
  have hidx : leftIndex l ≠ leftIndex l' := fun he => hne (leftIndex_injective he)
  simp only [pathAt, Array.set!_eq_setIfInBounds]
  rw [Array.getElem?_setIfInBounds_ne hidx]

private theorem pathAt_set_same {p q : ℕ} {κ : Type u}
    (tree : GrowthState p q κ) (l : Fin p ⊕ Fin q)
    (hsize : tree.pathLeft.size = p + q)
    (path : List ((Fin p ⊕ Fin q) × (Fin q ⊕ Fin p))) :
    pathAt { tree with pathLeft := tree.pathLeft.set! (leftIndex l) path } l =
      path := by
  simp [pathAt, Array.set!_eq_setIfInBounds, leftIndex_lt, hsize]

private def bestAt {p q : ℕ} {κ : Type u}
    (tree : GrowthState p q κ) (r : Fin q ⊕ Fin p) :
    Option (WithBot κ × (Fin p ⊕ Fin q)) :=
  (tree.best[rightIndex r]?).getD none

private def bestArrayAt {p q : ℕ} {κ : Type u}
    (best : Array (Option (WithBot κ × (Fin p ⊕ Fin q))))
    (r : Fin q ⊕ Fin p) : Option (WithBot κ × (Fin p ⊕ Fin q)) :=
  (best[rightIndex r]?).getD none

private theorem bestArrayAt_set_same {p q : ℕ} {κ : Type u}
    (best : Array (Option (WithBot κ × (Fin p ⊕ Fin q))))
    (hsize : best.size = p + q) (r : Fin q ⊕ Fin p)
    (value : Option (WithBot κ × (Fin p ⊕ Fin q))) :
    bestArrayAt (best.set! (rightIndex r) value) r = value := by
  simp [bestArrayAt, rightIndex_lt, hsize]

private theorem bestArrayAt_set_ne {p q : ℕ} {κ : Type u}
    (best : Array (Option (WithBot κ × (Fin p ⊕ Fin q))))
    (r r' : Fin q ⊕ Fin p) (hne : r ≠ r')
    (value : Option (WithBot κ × (Fin p ⊕ Fin q))) :
    bestArrayAt (best.set! (rightIndex r) value) r' = bestArrayAt best r' := by
  have hidx : rightIndex r ≠ rightIndex r' := fun he => hne (rightIndex_injective he)
  simp only [bestArrayAt, Array.set!_eq_setIfInBounds]
  rw [Array.getElem?_setIfInBounds_ne hidx]

private def BestMinimum {p q : ℕ} {κ : Type u} [LinearOrder κ]
    (C : CostTable p q κ) (S : Finset (Fin p ⊕ Fin q))
    (r : Fin q ⊕ Fin p) :
    Option (WithBot κ × (Fin p ⊕ Fin q)) → Prop
  | none => ∀ l ∈ S, edgeCostSpec C l r = none
  | some (cost, l) =>
      l ∈ S ∧ edgeCostSpec C l r = some cost ∧
        ∀ l' ∈ S, ∀ cost', edgeCostSpec C l' r = some cost' → cost ≤ cost'

private def updateBestValue {p q : ℕ} {κ : Type u} [LinearOrder κ]
    (old : Option (WithBot κ × (Fin p ⊕ Fin q)))
    (candidate : Option (WithBot κ × (Fin p ⊕ Fin q))) :=
  match candidate with
  | none => old
  | some (cost, l) =>
      match old with
      | none => some (cost, l)
      | some (oldCost, oldLeft) =>
          if cost < oldCost then some (cost, l) else some (oldCost, oldLeft)

private theorem BestMinimum.update_none {p q : ℕ} {κ : Type u} [LinearOrder κ]
    {C : CostTable p q κ} {S : Finset (Fin p ⊕ Fin q)}
    {r : Fin q ⊕ Fin p} {old : Option (WithBot κ × (Fin p ⊕ Fin q))}
    (hOld : BestMinimum C S r old) {l : Fin p ⊕ Fin q}
    (hEdge : edgeCostSpec C l r = none) :
    BestMinimum C (insert l S) r (updateBestValue old none) := by
  cases old with
  | none =>
      change ∀ l' ∈ insert l S, edgeCostSpec C l' r = none
      intro l' hl'
      rcases Finset.mem_insert.mp hl' with heq | hmem
      · subst l'
        exact hEdge
      · exact hOld l' hmem
  | some previous =>
      rcases previous with ⟨oldCost, oldLeft⟩
      rcases hOld with ⟨holdLeft, holdEdge, holdMin⟩
      change oldLeft ∈ insert l S ∧ edgeCostSpec C oldLeft r = some oldCost ∧ _
      refine ⟨Finset.mem_insert.mpr (Or.inr holdLeft), holdEdge, ?_⟩
      intro l' hl' cost' hedge'
      rcases Finset.mem_insert.mp hl' with heq | hmem
      · subst l'
        rw [hEdge] at hedge'
        cases hedge'
      · exact holdMin l' hmem cost' hedge'

private theorem BestMinimum.update_some {p q : ℕ} {κ : Type u} [LinearOrder κ]
    {C : CostTable p q κ} {S : Finset (Fin p ⊕ Fin q)}
    {r : Fin q ⊕ Fin p} {old : Option (WithBot κ × (Fin p ⊕ Fin q))}
    (hOld : BestMinimum C S r old) {l : Fin p ⊕ Fin q}
    {cost : WithBot κ} (hEdge : edgeCostSpec C l r = some cost) :
    BestMinimum C (insert l S) r (updateBestValue old (some (cost, l))) := by
  cases old with
  | none =>
      change l ∈ insert l S ∧ edgeCostSpec C l r = some cost ∧ _
      refine ⟨by simp, hEdge, ?_⟩
      intro l' hl' cost' hedge'
      rcases Finset.mem_insert.mp hl' with heq | hmem
      · subst l'
        rw [hEdge] at hedge'
        exact le_of_eq (Option.some.inj hedge')
      · have hnone := hOld l' hmem
        rw [hnone] at hedge'
        cases hedge'
  | some previous =>
      rcases previous with ⟨oldCost, oldLeft⟩
      rcases hOld with ⟨holdLeft, holdEdge, holdMin⟩
      by_cases hlt : cost < oldCost
      · simp only [updateBestValue, hlt]
        change l ∈ insert l S ∧ edgeCostSpec C l r = some cost ∧ _
        refine ⟨by simp, hEdge, ?_⟩
        intro l' hl' cost' hedge'
        rcases Finset.mem_insert.mp hl' with heq | hmem
        · subst l'
          rw [hEdge] at hedge'
          exact le_of_eq (Option.some.inj hedge')
        · exact le_trans (le_of_lt hlt) (holdMin l' hmem cost' hedge')
      · have holdLe : oldCost ≤ cost := le_of_not_gt hlt
        simp only [updateBestValue, hlt]
        change oldLeft ∈ insert l S ∧ edgeCostSpec C oldLeft r = some oldCost ∧ _
        refine ⟨Finset.mem_insert.mpr (Or.inr holdLeft), holdEdge, ?_⟩
        intro l' hl' cost' hedge'
        rcases Finset.mem_insert.mp hl' with heq | hmem
        · subst l'
          rw [hEdge] at hedge'
          exact le_trans holdLe (le_of_eq (Option.some.inj hedge'))
        · exact holdMin l' hmem cost' hedge'

private def BestInvariant {p q : ℕ} {κ : Type u} [LinearOrder κ]
    (C : CostTable p q κ) (tree : GrowthState p q κ) : Prop :=
  ∀ r, ¬rightReached tree r →
    BestMinimum C (leftMaskSet tree.reachedLeft) r (bestAt tree r)

private def GrowthInvariant {p q : ℕ} {κ : Type u} [LinearOrder κ]
    (C : CostTable p q κ) (bound : WithBot κ)
    (tree : GrowthState p q κ) : Prop :=
  tree.matching.left.size = p + q ∧
  tree.matching.right.size = p + q ∧
  tree.reachedLeft.size = p + q ∧
  tree.reachedRight.size = p + q ∧
  tree.pathLeft.size = p + q ∧
  tree.best.size = p + q ∧
  MatchingInvariant C bound tree.matching ∧
  leftReached tree tree.root ∧
  leftMate tree.matching tree.root = none ∧
  (∀ l, leftReached tree l ↔
    l = tree.root ∨ ∃ r, rightReached tree r ∧
      rightMate tree.matching r = some l) ∧
  (∀ r, rightReached tree r →
    ∃ l, leftReached tree l ∧ rightMate tree.matching r = some l) ∧
  (leftMaskSet (p := p) (q := q) tree.reachedLeft).card =
    (rightMaskSet (p := p) (q := q) tree.reachedRight).card + 1 ∧
  (∀ l, leftReached tree l →
    TreePath C bound tree.matching tree.root l (pathAt tree l)) ∧
  (∀ l, leftReached tree l → ∀ e ∈ pathAt tree l,
    leftReached tree e.1 ∧ rightReached tree e.2) ∧
  (∀ l, leftReached tree l → ∃ prefixMatching,
    FlipPrefixSpec C bound tree.matching tree.root l (pathAt tree l) prefixMatching ∧
      leftMate prefixMatching l = none) ∧
  BestInvariant C tree

private theorem matched_mate_unreached {p q : ℕ} {κ : Type u}
    [LinearOrder κ] {C : CostTable p q κ} {bound : WithBot κ}
    {tree : GrowthState p q κ} {r : Fin q ⊕ Fin p}
    {l' : Fin p ⊕ Fin q}
    (hInv : GrowthInvariant C bound tree)
    (hrFresh : ¬ rightReached tree r)
    (hmate : rightMate tree.matching r = some l') :
    ¬ leftReached tree l' := by
  rcases hInv with ⟨_, _, _, _, _, _, hmatching, hrootReached, hrootFree,
    hleftChar, hrightChar, _, _, _, _, _⟩
  have hleftMate : leftMate tree.matching l' = some r :=
    (hmatching.2.2.1 l' r).mpr hmate
  intro hl'
  have hchar := hleftChar l'
  rcases hchar.mp hl' with hroot | ⟨r', hr', hmate'⟩
  · have : leftMate tree.matching tree.root = some r := by simpa [hroot] using hleftMate
    rw [hrootFree] at this
    cases this
  · have hleftMate' : leftMate tree.matching l' = some r' :=
      (hmatching.2.2.1 l' r').mpr hmate'
    have hrsame : r' = r := Option.some.inj (hleftMate'.symm.trans hleftMate)
    subst r'
    exact hrFresh hr'

private theorem matchedGrowthInvariant {p q : ℕ} {κ : Type u}
    [LinearOrder κ] {C : CostTable p q κ} {bound : WithBot κ}
    {tree : GrowthState p q κ} (hInv : GrowthInvariant C bound tree)
    {l : Fin p ⊕ Fin q} {r : Fin q ⊕ Fin p}
    {l' : Fin p ⊕ Fin q}
    (hl : leftReached tree l) (hr : ¬ rightReached tree r)
    (hedge : edgeWithin C bound l r)
    (hmate : rightMate tree.matching r = some l')
    (hleftFresh : ¬ leftReached tree l')
    (reachedLeft' reachedRight' : Array Bool)
    (pathLeft' : Array (List ((Fin p ⊕ Fin q) × (Fin q ⊕ Fin p))))
    (best' : Array (Option (WithBot κ × (Fin p ⊕ Fin q))))
    (hleftUpdate : reachedLeft' = tree.reachedLeft.set! (leftIndex l') true)
    (hrightUpdate : reachedRight' = tree.reachedRight.set! (rightIndex r) true)
    (hpathUpdate : pathLeft' = tree.pathLeft.set! (leftIndex l')
      ((l, r) :: pathAt tree l))
    (hbestSize' : best'.size = p + q)
    (hFlipPrefixNew : ∀ x, leftReached
      ({ tree with
        reachedLeft := reachedLeft'
        reachedRight := reachedRight'
        pathLeft := pathLeft'
        best := best' }) x →
      ∃ prefixMatching,
        FlipPrefixSpec C bound tree.matching tree.root x
          (pathAt ({ tree with
            reachedLeft := reachedLeft'
            reachedRight := reachedRight'
            pathLeft := pathLeft'
            best := best' }) x) prefixMatching ∧
          leftMate prefixMatching x = none)
    (hBestInvariantNew : BestInvariant C
      ({ tree with
        reachedLeft := reachedLeft'
        reachedRight := reachedRight'
        pathLeft := pathLeft'
        best := best' })) :
    GrowthInvariant C bound
      ({ tree with
        reachedLeft := reachedLeft'
        reachedRight := reachedRight'
        pathLeft := pathLeft'
        best := best' }) := by
  rcases hInv with ⟨hmatchLeftSize, hmatchRightSize, hleftSize, hrightSize,
    hpathSize, hbestSize, hmatching, hrootReached, hrootFree, hleftChar,
    hrightChar, hcard, hpaths, hpathEdges, hflipPrefixes, hbestInvariant⟩
  let tree' : GrowthState p q κ :=
    { tree with
      reachedLeft := reachedLeft'
      reachedRight := reachedRight'
      pathLeft := pathLeft'
      best := best' }
  have hleftIndex : leftIndex l' < tree.reachedLeft.size := by
    have h := leftIndex_lt l'
    omega
  have hrightIndex : rightIndex r < tree.reachedRight.size := by
    have h := rightIndex_lt r
    omega
  have hleftSet :
      leftMaskSet (p := p) (q := q) reachedLeft' =
        insert l' (leftMaskSet tree.reachedLeft) := by
    rw [hleftUpdate]
    exact leftMaskSet_set! tree.reachedLeft l' hleftIndex
  have hrightSet :
      rightMaskSet (p := p) (q := q) reachedRight' =
        insert r (rightMaskSet tree.reachedRight) := by
    rw [hrightUpdate]
    exact rightMaskSet_set! tree.reachedRight r hrightIndex
  have hleftNew : ∀ x, leftReached tree' x ↔ leftReached tree x ∨ x = l' := by
    intro x
    change maskAt reachedLeft' (leftIndex x) = true ↔
      maskAt tree.reachedLeft (leftIndex x) = true ∨ x = l'
    rw [hleftUpdate, maskAt_set! hleftIndex]
    by_cases hx : x = l'
    · subst x
      simp
    · have hidx : leftIndex l' ≠ leftIndex x := fun he =>
        hx (leftIndex_injective he).symm
      simp [hx, hidx]
  have hrightNew : ∀ x, rightReached tree' x ↔ rightReached tree x ∨ x = r := by
    intro x
    change maskAt reachedRight' (rightIndex x) = true ↔
      maskAt tree.reachedRight (rightIndex x) = true ∨ x = r
    rw [hrightUpdate, maskAt_set! hrightIndex]
    by_cases hx : x = r
    · subst x
      simp
    · have hidx : rightIndex r ≠ rightIndex x := fun he =>
        hx (rightIndex_injective he).symm
      simp [hx, hidx]
  have hleftSetNot : l' ∉ leftMaskSet (p := p) (q := q) tree.reachedLeft := by
    intro hmem
    exact hleftFresh (Finset.mem_filter.mp hmem).2
  have hrightSetNot : r ∉ rightMaskSet (p := p) (q := q) tree.reachedRight := by
    intro hmem
    exact hr (Finset.mem_filter.mp hmem).2
  have hcard' :
      (leftMaskSet (p := p) (q := q) reachedLeft').card =
        (rightMaskSet (p := p) (q := q) reachedRight').card + 1 := by
    rw [hleftSet, hrightSet, Finset.card_insert_of_notMem hleftSetNot,
      Finset.card_insert_of_notMem hrightSetNot, hcard]
  have hpathFreshRight : r ∉ (pathAt tree l).map Prod.snd := by
    intro hmem
    rcases List.mem_map.mp hmem with ⟨e, he, hEq⟩
    have hreach := (hpathEdges l hl e he).2
    have hr' : rightReached tree r := by simpa [hEq] using hreach
    exact hr hr'
  have hpathFreshLeft : l' ∉ l :: (pathAt tree l).map Prod.fst := by
    intro hmem
    rcases List.mem_cons.mp hmem with heq | htail
    · subst l'
      exact hleftFresh hl
    · rcases List.mem_map.mp htail with ⟨e, he, hEq⟩
      have hreach := (hpathEdges l hl e he).1
      exact hleftFresh (by simpa [hEq] using hreach)
  have hleftCharNew : ∀ x, leftReached tree' x ↔
      x = tree.root ∨ ∃ r', rightReached tree' r' ∧
        rightMate tree'.matching r' = some x := by
    intro x
    rw [hleftNew x]
    constructor
    · intro hx
      rcases hx with hxOld | hxNew
      · have hchar := hleftChar x
        rcases hchar.mp hxOld with hroot | ⟨r', hr', hm'⟩
        · exact Or.inl hroot
        · exact Or.inr ⟨r', (hrightNew r').mpr (Or.inl hr'), hm'⟩
      · subst x
        exact Or.inr ⟨r, (hrightNew r).mpr (Or.inr rfl), hmate⟩
    · intro hx
      rcases hx with hroot | ⟨r', hr', hm'⟩
      · exact Or.inl ((hleftChar x).mpr (Or.inl hroot))
      · rcases (hrightNew r').mp hr' with hrOld | hrEq
        · obtain ⟨y, hy, hmy⟩ := hrightChar r' hrOld
          have hyx : y = x := Option.some.inj (hmy.symm.trans hm')
          subst x
          exact Or.inl hy
        · subst r'
          have hxl : x = l' := Option.some.inj (hm'.symm.trans hmate)
          subst x
          exact Or.inr rfl
  have hrightCharNew : ∀ r', rightReached tree' r' →
      ∃ x, leftReached tree' x ∧
        rightMate tree'.matching r' = some x := by
    intro r' hr'
    rcases (hrightNew r').mp hr' with hrOld | heq
    · obtain ⟨x, hx, hm⟩ := hrightChar r' hrOld
      exact ⟨x, (hleftNew x).mpr (Or.inl hx), hm⟩
    · subst r'
      exact ⟨l', (hleftNew l').mpr (Or.inr rfl), hmate⟩
  have hpathLeaf : pathAt tree' l' = (l, r) :: pathAt tree l := by
    change pathAt { tree with pathLeft := pathLeft' } l' = _
    rw [hpathUpdate]
    exact pathAt_set_same tree l' hpathSize ((l, r) :: pathAt tree l)
  have hpathsNew : ∀ x, leftReached tree' x →
      TreePath C bound tree'.matching tree'.root x (pathAt tree' x) := by
    intro x hx
    rcases (hleftNew x).mp hx with hxOld | hxNew
    · have hne : l' ≠ x := by
        intro hEq
        subst x
        exact hleftFresh hxOld
      have hpathEq : pathAt tree' x = pathAt tree x := by
        change pathAt { tree with pathLeft := pathLeft' } x = _
        rw [hpathUpdate]
        exact pathAt_set_ne tree l' x hne ((l, r) :: pathAt tree l)
      rw [hpathEq]
      exact hpaths x hxOld
    · subst x
      rw [hpathLeaf]
      exact TreePath.step (hpaths l hl) hedge hmate hpathFreshRight hpathFreshLeft
  have hpathEdgesNew : ∀ x, leftReached tree' x →
      ∀ e ∈ pathAt tree' x,
        leftReached tree' e.1 ∧ rightReached tree' e.2 := by
    intro x hx e he
    rcases (hleftNew x).mp hx with hxOld | hxNew
    · have hne : l' ≠ x := by
        intro hEq
        subst x
        exact hleftFresh hxOld
      have hpathEq : pathAt tree' x = pathAt tree x := by
        change pathAt { tree with pathLeft := pathLeft' } x = _
        rw [hpathUpdate]
        exact pathAt_set_ne tree l' x hne ((l, r) :: pathAt tree l)
      rw [hpathEq] at he
      obtain ⟨hleftEdge, hrightEdge⟩ := hpathEdges x hxOld e he
      exact ⟨(hleftNew e.1).mpr (Or.inl hleftEdge),
        (hrightNew e.2).mpr (Or.inl hrightEdge)⟩
    · subst x
      rw [hpathLeaf] at he
      rcases List.mem_cons.mp he with heq | htail
      · subst e
        exact ⟨(hleftNew l).mpr (Or.inl hl),
          (hrightNew r).mpr (Or.inr rfl)⟩
      · obtain ⟨hleftEdge, hrightEdge⟩ := hpathEdges l hl e htail
        exact ⟨(hleftNew e.1).mpr (Or.inl hleftEdge),
          (hrightNew e.2).mpr (Or.inl hrightEdge)⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hmatching, ?_, hrootFree,
    hleftCharNew, hrightCharNew, hcard', hpathsNew, hpathEdgesNew,
    hFlipPrefixNew, hBestInvariantNew⟩
  · exact hmatchLeftSize
  · exact hmatchRightSize
  · simpa [tree', hleftUpdate] using hleftSize
  · simpa [tree', hrightUpdate] using hrightSize
  · simpa [tree', hpathUpdate] using hpathSize
  · simpa [tree'] using hbestSize'
  · exact (hleftNew tree.root).mpr (Or.inl hrootReached)

private inductive GrowthOutcome (p q : ℕ) where
  | augmented : MatchingState p q → GrowthOutcome p q
  | hall : HallCertificate p q → GrowthOutcome p q
  | stalled : MatchingState p q → GrowthOutcome p q

private inductive GrowthCompletion (p q : ℕ) where
  | finished : MatchingState p q → GrowthCompletion p q
  | hall : MatchingState p q → HallCertificate p q → GrowthCompletion p q
  | stalled : MatchingState p q → GrowthCompletion p q

private def tickN {κ : Type u} : ℕ → TickM κ (PUnit.{u + 1})
  | 0 => pure PUnit.unit
  | n + 1 => do
      tick
      tickN n

private def updateBestAt {p q : ℕ} {κ : Type u} [LinearOrder κ]
    (C : CostTable p q κ) (reachedRight : Array Bool)
    (best : Array (Option (WithBot κ × (Fin p ⊕ Fin q))))
    (l : Fin p ⊕ Fin q) (r : Fin q ⊕ Fin p) :
    TickM κ (Array (Option (WithBot κ × (Fin p ⊕ Fin q)))) :=
  if maskAt reachedRight (rightIndex r) then
    (best, 2)
  else
    let (edgeCost, edgeTicks) := readEdgeCost C l r
    match edgeCost with
    | none => (best, edgeTicks + 2)
    | some cost =>
        match bestArrayAt best r with
        | none => (best.set! (rightIndex r) (some (cost, l)), edgeTicks + 4)
        | some (oldCost, _) =>
            if cost < oldCost then
              (best.set! (rightIndex r) (some (cost, l)), edgeTicks + 5)
            else
              (best, edgeTicks + 4)

private theorem updateBestAt_count_le {p q : ℕ} {κ : Type u}
    [LinearOrder κ] (C : CostTable p q κ) (reachedRight : Array Bool)
    (best : Array (Option (WithBot κ × (Fin p ⊕ Fin q))))
    (l : Fin p ⊕ Fin q) (r : Fin q ⊕ Fin p) :
    (updateBestAt C reachedRight best l r).2 ≤ 7 := by
  by_cases hseen : maskAt reachedRight (rightIndex r) = true
  · simp [updateBestAt, hseen]
  · cases hread : readEdgeCost C l r with
    | mk edgeCost edgeTicks =>
        have hreadle : edgeTicks ≤ 2 := by
          have h := readEdgeCost_count_le C l r
          simpa [hread] using h
        cases edgeCost with
        | none =>
            simp [updateBestAt, hseen, hread]
            omega
        | some cost =>
            cases hbest : bestArrayAt best r with
            | none =>
                simp [updateBestAt, hseen, hread, hbest]
                omega
            | some old =>
                rcases old with ⟨oldCost, oldLeft⟩
                by_cases hlt : cost < oldCost
                · simp [updateBestAt, hseen, hread, hbest, hlt]
                  omega
                · simp [updateBestAt, hseen, hread, hbest, hlt]
                  omega

private def updateBestForLeft {p q : ℕ} {κ : Type u} [LinearOrder κ]
    (C : CostTable p q κ) (reachedRight : Array Bool)
    (best : Array (Option (WithBot κ × (Fin p ⊕ Fin q))))
    (l : Fin p ⊕ Fin q) :
    List (Fin q ⊕ Fin p) → TickM κ (Array (Option (WithBot κ × (Fin p ⊕ Fin q))))
  | [] => (best, 0)
  | r :: rs =>
      let head := updateBestAt C reachedRight best l r
      let tail := updateBestForLeft C reachedRight head.1 l rs
      (tail.1, tail.2 + head.2)

private theorem updateBestForLeft_count_le {p q : ℕ} {κ : Type u}
    [LinearOrder κ] (C : CostTable p q κ) (reachedRight : Array Bool)
    (best : Array (Option (WithBot κ × (Fin p ⊕ Fin q))))
    (l : Fin p ⊕ Fin q) (rights : List (Fin q ⊕ Fin p)) :
    (updateBestForLeft C reachedRight best l rights).2 ≤ 7 * rights.length := by
  induction rights generalizing best with
  | nil => simp [updateBestForLeft]
  | cons r rs ih =>
      change (updateBestForLeft C reachedRight
        (updateBestAt C reachedRight best l r).1 l rs).2 +
          (updateBestAt C reachedRight best l r).2 ≤
        7 * (rs.length + 1)
      have htail := ih (best := (updateBestAt C reachedRight best l r).1)
      have hhead := updateBestAt_count_le C reachedRight best l r
      omega

private theorem updateBestAt_preserves {p q : ℕ} {κ : Type u}
    [LinearOrder κ] (C : CostTable p q κ) (reachedRight : Array Bool)
    (best : Array (Option (WithBot κ × (Fin p ⊕ Fin q))))
    (l : Fin p ⊕ Fin q) (r r' : Fin q ⊕ Fin p) (hne : r ≠ r') :
    bestArrayAt (updateBestAt C reachedRight best l r).1 r' =
      bestArrayAt best r' := by
  by_cases hseen : maskAt reachedRight (rightIndex r) = true
  · simp [updateBestAt, hseen]
  · cases hread : readEdgeCost C l r with
    | mk edge edgeTicks =>
        cases edge with
        | none =>
            simp [updateBestAt, hseen, hread]
        | some cost =>
            cases hold : bestArrayAt best r with
            | none =>
                simp only [updateBestAt, if_neg hseen, hread, hold]
                exact bestArrayAt_set_ne best r r' hne (some (cost, l))
            | some old =>
                rcases old with ⟨oldCost, oldLeft⟩
                by_cases hlt : cost < oldCost
                · simp only [updateBestAt, if_neg hseen, hread, hold, if_pos hlt]
                  exact bestArrayAt_set_ne best r r' hne (some (cost, l))
                · simp only [updateBestAt, if_neg hseen, hread, hold, if_neg hlt]

private theorem updateBestAt_size {p q : ℕ} {κ : Type u}
    [LinearOrder κ] (C : CostTable p q κ) (reachedRight : Array Bool)
    (best : Array (Option (WithBot κ × (Fin p ⊕ Fin q))))
    (l : Fin p ⊕ Fin q) (r : Fin q ⊕ Fin p) :
    (updateBestAt C reachedRight best l r).1.size = best.size := by
  by_cases hseen : maskAt reachedRight (rightIndex r) = true
  · simp [updateBestAt, hseen]
  · cases hread : readEdgeCost C l r with
    | mk edge edgeTicks =>
        cases edge with
        | none =>
            simp [updateBestAt, hseen, hread]
        | some cost =>
            cases hold : bestArrayAt best r with
            | none =>
                simp [updateBestAt, hseen, hread, hold, Array.size_set!]
            | some old =>
                rcases old with ⟨oldCost, oldLeft⟩
                by_cases hlt : cost < oldCost
                · simp [updateBestAt, hseen, hread, hold, hlt, Array.size_set!]
                · simp [updateBestAt, hseen, hread, hold, hlt]

private def edgeBestCandidate {p q : ℕ} {κ : Type u} [LinearOrder κ]
    (C : CostTable p q κ) (l : Fin p ⊕ Fin q) (r : Fin q ⊕ Fin p) :=
  ((readEdgeCost C l r).1).map fun cost => (cost, l)

private theorem updateBestAt_cell {p q : ℕ} {κ : Type u} [LinearOrder κ]
    (C : CostTable p q κ) (reachedRight : Array Bool)
    (best : Array (Option (WithBot κ × (Fin p ⊕ Fin q))))
    (hsize : best.size = p + q) (l : Fin p ⊕ Fin q) (r : Fin q ⊕ Fin p)
    (hunseen : ¬ (maskAt reachedRight (rightIndex r) = true)) :
    bestArrayAt (updateBestAt C reachedRight best l r).1 r =
      updateBestValue (bestArrayAt best r) (edgeBestCandidate C l r) := by
  by_cases hseen : maskAt reachedRight (rightIndex r) = true
  · exact (hunseen hseen).elim
  · cases hread : readEdgeCost C l r with
    | mk edge edgeTicks =>
        cases edge with
        | none =>
            simp [updateBestAt, if_neg hseen, hread, edgeBestCandidate,
              updateBestValue]
        | some cost =>
            cases hold : bestArrayAt best r with
            | none =>
                have hset := bestArrayAt_set_same best hsize r (some (cost, l))
                simpa [updateBestAt, if_neg hseen, hread, hold,
                  edgeBestCandidate, updateBestValue] using hset
            | some old =>
                rcases old with ⟨oldCost, oldLeft⟩
                by_cases hlt : cost < oldCost
                · have hset := bestArrayAt_set_same best hsize r (some (cost, l))
                  simpa [updateBestAt, if_neg hseen, hread, hold, hlt,
                    edgeBestCandidate, updateBestValue] using hset
                · simpa [updateBestAt, if_neg hseen, hread, hold, hlt,
                    edgeBestCandidate, updateBestValue]

private theorem updateBestAt_min {p q : ℕ} {κ : Type u} [LinearOrder κ]
    {C : CostTable p q κ} {S : Finset (Fin p ⊕ Fin q)}
    (reachedRight : Array Bool)
    (best : Array (Option (WithBot κ × (Fin p ⊕ Fin q))))
    (hsize : best.size = p + q) (l : Fin p ⊕ Fin q) (r : Fin q ⊕ Fin p)
    (hOld : BestMinimum C S r (bestArrayAt best r))
    (hunseen : ¬ (maskAt reachedRight (rightIndex r) = true)) :
    BestMinimum C (insert l S) r
      (bestArrayAt (updateBestAt C reachedRight best l r).1 r) := by
  cases hread : readEdgeCost C l r with
  | mk edge edgeTicks =>
      cases edge with
      | none =>
          have hEdge : edgeCostSpec C l r = none := by
            rw [← readEdgeCost_fst C l r, hread]
          rw [updateBestAt_cell C reachedRight best hsize l r hunseen]
          simpa [edgeBestCandidate, hread] using
            BestMinimum.update_none hOld hEdge
      | some cost =>
          have hEdge : edgeCostSpec C l r = some cost := by
            rw [← readEdgeCost_fst C l r, hread]
          rw [updateBestAt_cell C reachedRight best hsize l r hunseen]
          simpa [edgeBestCandidate, hread] using
            BestMinimum.update_some hOld hEdge

private theorem updateBestForLeft_preserves {p q : ℕ} {κ : Type u}
    [LinearOrder κ] (C : CostTable p q κ) (reachedRight : Array Bool)
    (l : Fin p ⊕ Fin q) (rights : List (Fin q ⊕ Fin p)) :
    ∀ (best : Array (Option (WithBot κ × (Fin p ⊕ Fin q))))
      (r : Fin q ⊕ Fin p), r ∉ rights →
      bestArrayAt (updateBestForLeft C reachedRight best l rights).1 r =
        bestArrayAt best r := by
  induction rights with
  | nil =>
      intro best r _
      rfl
  | cons x xs ih =>
      intro best r hnot
      have hxr : x ≠ r := by
        intro heq
        apply hnot
        simp [heq]
      have hnotTail : r ∉ xs := by
        intro hmem
        exact hnot (List.mem_cons_of_mem x hmem)
      let head := updateBestAt C reachedRight best l x
      have hhead := updateBestAt_preserves C reachedRight best l x r hxr
      have htail := ih head.1 r hnotTail
      simpa [updateBestForLeft, head] using htail.trans hhead

private theorem updateBestForLeft_size {p q : ℕ} {κ : Type u}
    [LinearOrder κ] (C : CostTable p q κ) (reachedRight : Array Bool)
    (l : Fin p ⊕ Fin q) (rights : List (Fin q ⊕ Fin p)) :
    ∀ (best : Array (Option (WithBot κ × (Fin p ⊕ Fin q)))),
      (updateBestForLeft C reachedRight best l rights).1.size = best.size := by
  induction rights with
  | nil =>
      intro best
      rfl
  | cons x xs ih =>
      intro best
      let head := updateBestAt C reachedRight best l x
      have hhead := updateBestAt_size C reachedRight best l x
      have htail := ih head.1
      simpa [updateBestForLeft, head] using htail.trans hhead

private theorem updateBestForLeft_min {p q : ℕ} {κ : Type u}
    [LinearOrder κ] (C : CostTable p q κ) (reachedRight : Array Bool)
    {S : Finset (Fin p ⊕ Fin q)} (l : Fin p ⊕ Fin q) :
    ∀ (rights : List (Fin q ⊕ Fin p))
      (best : Array (Option (WithBot κ × (Fin p ⊕ Fin q)))),
      rights.Nodup → best.size = p + q →
      (∀ r, r ∈ rights →
        ¬ (maskAt reachedRight (rightIndex r) = true) →
        BestMinimum C S r (bestArrayAt best r)) →
      ∀ r, r ∈ rights →
        ¬ (maskAt reachedRight (rightIndex r) = true) →
        BestMinimum C (insert l S) r
          (bestArrayAt (updateBestForLeft C reachedRight best l rights).1 r) := by
  intro rights
  induction rights with
  | nil =>
      intro best _ _ _ r hr
      cases hr
  | cons x xs ih =>
      intro best hnodup hsize hOld r hr hunseen
      rcases List.nodup_cons.mp hnodup with ⟨hxNot, hxsNodup⟩
      let head := updateBestAt C reachedRight best l x
      have hsizeHead : head.1.size = p + q := by
        rw [updateBestAt_size C reachedRight best l x, hsize]
      have hOldTail : ∀ y, y ∈ xs →
          ¬ (maskAt reachedRight (rightIndex y) = true) →
          BestMinimum C S y (bestArrayAt head.1 y) := by
        intro y hy hyUnseen
        have hxy : x ≠ y := by
          intro heq
          apply hxNot
          simpa [heq] using hy
        have hpres := updateBestAt_preserves C reachedRight best l x y hxy
        rw [hpres]
        exact hOld y (List.mem_cons_of_mem x hy) hyUnseen
      rcases List.mem_cons.mp hr with heq | hmem
      · subst r
        have hOldX := hOld x (by simp) hunseen
        have hone := updateBestAt_min (C := C) (S := S) reachedRight best
          hsize l x hOldX hunseen
        have htailPres := updateBestForLeft_preserves C reachedRight l xs
          head.1 x hxNot
        have hfinal :
            bestArrayAt (updateBestForLeft C reachedRight best l (x :: xs)).1 x =
              bestArrayAt head.1 x := by
          simpa [updateBestForLeft, head] using htailPres
        rw [hfinal]
        exact hone
      · have htail := ih head.1 hxsNodup hsizeHead hOldTail r hmem hunseen
        simpa [updateBestForLeft, head] using htail

private theorem updateBestForLeft_all {p q : ℕ} {κ : Type u}
    [LinearOrder κ] (C : CostTable p q κ) (reachedRight : Array Bool)
    {S : Finset (Fin p ⊕ Fin q)}
    (best : Array (Option (WithBot κ × (Fin p ⊕ Fin q))))
    (hsize : best.size = p + q) (l : Fin p ⊕ Fin q)
    (hOld : ∀ r, ¬ (maskAt reachedRight (rightIndex r) = true) →
      BestMinimum C S r (bestArrayAt best r)) :
    ∀ r, ¬ (maskAt reachedRight (rightIndex r) = true) →
      BestMinimum C (insert l S) r
        (bestArrayAt
          (updateBestForLeft C reachedRight best l (rightVertices p q)).1 r) := by
  intro r hunseen
  have hOldList : ∀ r', r' ∈ rightVertices p q →
      ¬ (maskAt reachedRight (rightIndex r') = true) →
      BestMinimum C S r' (bestArrayAt best r') := by
    intro r' _ hUnseen
    exact hOld r' hUnseen
  exact updateBestForLeft_min C reachedRight (S := S) l
    (rightVertices p q) best (rightVertices_nodup p q) hsize hOldList r
    (rightVertices_complete r) hunseen

private def initializeGrowthTree {p q : ℕ} {κ : Type u}
    [LinearOrder κ] (C : CostTable p q κ)
    (root : Fin p ⊕ Fin q) (matching : MatchingState p q) :
    TickM κ (GrowthState p q κ) :=
  let size := p + q
  let reachedLeft := Array.replicate size false
  let reachedRight := Array.replicate size false
  let pathLeft := Array.replicate size
    ([] : List ((Fin p ⊕ Fin q) × (Fin q ⊕ Fin p)))
  let best := Array.replicate size none
  let (reachedLeft', rootTicks) := @writeBool κ reachedLeft (leftIndex root) true
  let (best', bestTicks) := updateBestForLeft C reachedRight best root
    (rightVertices p q)
  let tree : GrowthState p q κ :=
    ⟨matching, root, reachedLeft'.down, reachedRight, pathLeft, best'⟩
  (tree, 4 * size + rootTicks + bestTicks)

private theorem initializeGrowthTree_count_le {p q : ℕ} {κ : Type u}
    [LinearOrder κ] (C : CostTable p q κ)
    (root : Fin p ⊕ Fin q) (matching : MatchingState p q) :
    (initializeGrowthTree C root matching).2 ≤ 11 * (p + q) + 1 := by
  have hbest := updateBestForLeft_count_le C
    (Array.replicate (p + q) false)
    (Array.replicate (p + q) none) root (rightVertices p q)
  have hroots : (rightVertices p q).length = p + q := rightVertices_length p q
  have hroot :
      (@writeBool κ (Array.replicate (p + q) false)
        (leftIndex root) true).2 = 1 := by rfl
  simp only [initializeGrowthTree]
  rw [hroot]
  omega

private theorem initializeGrowthTree_pathBound {p q : ℕ} {κ : Type u}
    [LinearOrder κ] (C : CostTable p q κ)
    (root : Fin p ⊕ Fin q) (matching : MatchingState p q) :
    (initializeGrowthTree C root matching).1.pathLeft.size = p + q ∧
      ∀ l, (pathAt (initializeGrowthTree C root matching).1 l).length ≤ 0 := by
  constructor
  · simp [initializeGrowthTree]
  · intro l
    simp [initializeGrowthTree, pathAt, leftIndex_lt]

private theorem initializeGrowthTree_invariant {p q : ℕ} {κ : Type u}
    [LinearOrder κ] {C : CostTable p q κ} {bound : WithBot κ}
    (root : Fin p ⊕ Fin q) (matching : MatchingState p q)
    (hmatching : MatchingInvariant C bound matching)
    (hroot : leftMate matching root = none) :
    GrowthInvariant C bound (initializeGrowthTree C root matching).1 := by
  let size := p + q
  let left0 := Array.replicate size false
  let right0 := Array.replicate size false
  let paths := Array.replicate size
    ([] : List ((Fin p ⊕ Fin q) × (Fin q ⊕ Fin p)))
  let best0 := Array.replicate size
    (none : Option (WithBot κ × (Fin p ⊕ Fin q)))
  let reachedLeft := (@writeBool κ left0 (leftIndex root) true).1.down
  let best := (updateBestForLeft C right0 best0 root
    (rightVertices p q)).1
  let tree : GrowthState p q κ :=
    ⟨matching, root, reachedLeft, right0, paths, best⟩
  change GrowthInvariant C bound tree
  have hleft0 : leftMaskSet (p := p) (q := q) left0 = ∅ := by
    ext l
    simp [leftMaskSet, left0, maskAt, size, leftIndex_lt]
  have hright0 : rightMaskSet (p := p) (q := q) right0 = ∅ := by
    ext r
    simp [rightMaskSet, right0, maskAt, size, rightIndex_lt]
  have hleftWrite : reachedLeft = left0.set! (leftIndex root) true := by
    rfl
  have hleftIndex : leftIndex root < left0.size := by
    simpa [left0, size] using leftIndex_lt root
  have hleftSet :
      leftMaskSet (p := p) (q := q) reachedLeft = {root} := by
    rw [hleftWrite, leftMaskSet_set! left0 root hleftIndex]
    simp [hleft0]
  have hrightFalse : ∀ r, ¬ rightReached tree r := by
    intro r
    simp [rightReached, tree, right0, maskAt, size, rightIndex_lt]
  have hbest0 : ∀ r, bestArrayAt best0 r = none := by
    intro r
    simp [bestArrayAt, best0, size, rightIndex_lt]
  have hbestSize : best0.size = p + q := by simp [best0, size]
  have hbestOld : ∀ r, ¬ (maskAt right0 (rightIndex r) = true) →
      BestMinimum C (∅ : Finset (Fin p ⊕ Fin q)) r
        (bestArrayAt best0 r) := by
    intro r _
    rw [hbest0]
    simp [BestMinimum]
  have hbestUpdate := updateBestForLeft_all C right0 best0 hbestSize root hbestOld
  have htreeBest : BestInvariant C tree := by
    intro r hr
    have hrUnseen : ¬ (maskAt right0 (rightIndex r) = true) := by
      simpa [rightReached, tree, right0, maskAt] using hr
    have h := hbestUpdate r hrUnseen
    have htable : BestMinimum C (insert root ∅) r
        (bestArrayAt best r) := by
      simpa [best] using h
    have hset :
        leftMaskSet (p := p) (q := q) reachedLeft =
          insert root (∅ : Finset (Fin p ⊕ Fin q)) := by
      rw [hleftSet]
      simp
    rw [hset]
    change BestMinimum C (insert root ∅) r (bestArrayAt best r)
    exact htable
  have hrootReached : leftReached tree root := by
    change maskAt reachedLeft (leftIndex root) = true
    rw [hleftWrite, maskAt_set! hleftIndex]
    simp
  have hpathRoot : pathAt tree root = [] := by
    simp [pathAt, tree, paths, size, leftIndex_lt]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hmatching, hrootReached, hroot,
    ?_, ?_, ?_, ?_, ?_, ?_, htreeBest⟩
  · exact hmatching.1
  · exact hmatching.2.1
  · simp [tree, hleftWrite, left0, size]
  · simp [tree, right0, size]
  · simp [tree, paths, size]
  · simpa [tree, best0, size] using
      updateBestForLeft_size C right0 root (rightVertices p q) best0
  · intro l
    constructor
    · intro hl
      have hmem : l ∈ leftMaskSet (p := p) (q := q) reachedLeft :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ l, hl⟩
      rw [hleftSet] at hmem
      exact Or.inl (Finset.mem_singleton.mp hmem)
    · intro h
      rcases h with hroot' | ⟨r, hr, _⟩
      · subst l
        exact hrootReached
      · exact (hrightFalse r hr).elim
  · intro r hr
    exact (hrightFalse r hr).elim
  · rw [hleftSet, hright0]
    simp
  · intro l hl
    rcases (show l = root by
      have hmem : l ∈ leftMaskSet (p := p) (q := q) reachedLeft :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ l, hl⟩
      rw [hleftSet] at hmem
      exact Finset.mem_singleton.mp hmem) with rfl
    rw [hpathRoot]
    exact TreePath.start hroot
  · intro l hl e he
    have hlEq : l = root := by
      have hmem : l ∈ leftMaskSet (p := p) (q := q) reachedLeft :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ l, hl⟩
      rw [hleftSet] at hmem
      exact Finset.mem_singleton.mp hmem
    subst l
    rw [hpathRoot] at he
    cases he
  · intro l hl
    have hlEq : l = root := by
      have hmem : l ∈ leftMaskSet (p := p) (q := q) reachedLeft :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ l, hl⟩
      rw [hleftSet] at hmem
      exact Finset.mem_singleton.mp hmem
    subst l
    exact ⟨matching, by simpa [hpathRoot] using
      (FlipPrefixSpec.start hmatching hroot), hroot⟩

private abbrev ScanEntry {p q : ℕ} (κ : Type u) :=
  (Fin q ⊕ Fin p) × (WithBot κ × (Fin p ⊕ Fin q))

private def scanEntryCost {p q : ℕ} {κ : Type u} (entry : ScanEntry (p := p) (q := q) κ) :
    WithBot κ := entry.2.1

private def betterEntry {p q : ℕ} {κ : Type u} [LinearOrder κ]
    (old candidate : Option (ScanEntry (p := p) (q := q) κ)) :
    Option (ScanEntry (p := p) (q := q) κ) :=
  match candidate with
  | none => old
  | some entry =>
      match old with
      | none => some entry
      | some oldEntry =>
          if scanEntryCost entry < scanEntryCost oldEntry then some entry else old

private def scanBest {p q : ℕ} {κ : Type u} [LinearOrder κ]
    (reachedRight : Array Bool)
    (best : Array (Option (WithBot κ × (Fin p ⊕ Fin q)))) :
    List (Fin q ⊕ Fin p) →
      Option (ScanEntry (p := p) (q := q) κ) →
        TickM κ (Option (ScanEntry (p := p) (q := q) κ))
  | [], selected => (selected, 0)
  | r :: rs, selected =>
      if maskAt reachedRight (rightIndex r) then
        let tail := scanBest reachedRight best rs selected
        (tail.1, tail.2 + 2)
      else
        match bestArrayAt best r with
        | none =>
            let tail := scanBest reachedRight best rs selected
            (tail.1, tail.2 + 3)
        | some (cost, l) =>
            let selected' := betterEntry selected (some (r, (cost, l)))
            let tail := scanBest reachedRight best rs selected'
            let count := if selected.isSome then 4 else 3
            (tail.1, tail.2 + count)

private theorem scanBest_count_le {p q : ℕ} {κ : Type u}
    [LinearOrder κ] (reachedRight : Array Bool)
    (best : Array (Option (WithBot κ × (Fin p ⊕ Fin q))))
    (rights : List (Fin q ⊕ Fin p)) :
    ∀ selected, (scanBest reachedRight best rights selected).2 ≤ 4 * rights.length := by
  induction rights with
  | nil => intro selected; simp [scanBest]
  | cons r rs ih =>
      intro selected
      by_cases hseen : maskAt reachedRight (rightIndex r) = true
      · have htail := ih selected
        simp [scanBest, hseen, List.length_cons]
        omega
      · cases hbest : bestArrayAt best r with
        | none =>
            have htail := ih selected
            simp [scanBest, hseen, hbest, List.length_cons]
            omega
        | some entry =>
            by_cases hselected : selected.isSome
            · have htail := ih (betterEntry selected (some (r, entry)))
              simp [scanBest, hseen, hbest, hselected, List.length_cons]
              omega
            · have htail := ih (betterEntry selected (some (r, entry)))
              simp [scanBest, hseen, hbest, hselected, List.length_cons]
              omega

private def ScanCandidate {p q : ℕ} {κ : Type u} [LinearOrder κ]
    (reachedRight : Array Bool)
    (best : Array (Option (WithBot κ × (Fin p ⊕ Fin q))))
    (rights : List (Fin q ⊕ Fin p))
    (selected : Option (ScanEntry (p := p) (q := q) κ))
    (entry : ScanEntry (p := p) (q := q) κ) : Prop :=
  selected = some entry ∨
    (entry.1 ∈ rights ∧
      maskAt reachedRight (rightIndex entry.1) = false ∧
      bestArrayAt best entry.1 = some entry.2)

private theorem scanCandidate_cons_iff {p q : ℕ} {κ : Type u}
    [LinearOrder κ] (reachedRight : Array Bool)
    (best : Array (Option (WithBot κ × (Fin p ⊕ Fin q))))
    (r : Fin q ⊕ Fin p) (rights : List (Fin q ⊕ Fin p))
    (hhead : maskAt reachedRight (rightIndex r) = true ∨
      bestArrayAt best r = none)
    (selected : Option (ScanEntry (p := p) (q := q) κ))
    (entry : ScanEntry (p := p) (q := q) κ) :
    ScanCandidate reachedRight best (r :: rights) selected entry ↔
      ScanCandidate reachedRight best rights selected entry := by
  constructor
  · intro h
    rcases h with hselected | ⟨hmem, hmask, hvalue⟩
    · exact Or.inl hselected
    · rcases List.mem_cons.mp hmem with heq | hmemTail
      · rcases hhead with hseen | hnone
        · rw [heq] at hmask
          simp [hseen] at hmask
        · rw [heq] at hvalue
          rw [hnone] at hvalue
          cases hvalue
      · exact Or.inr ⟨hmemTail, hmask, hvalue⟩
  · intro h
    rcases h with hselected | ⟨hmem, hmask, hvalue⟩
    · exact Or.inl hselected
    · exact Or.inr ⟨List.mem_cons_of_mem r hmem, hmask, hvalue⟩

private theorem betterEntry_spec {p q : ℕ} {κ : Type u} [LinearOrder κ]
    (old : Option (ScanEntry (p := p) (q := q) κ))
    (candidate : ScanEntry (p := p) (q := q) κ) :
    ∃ chosen,
      betterEntry old (some candidate) = some chosen ∧
      (chosen = candidate ∨ old = some chosen) ∧
      (∀ oldEntry, old = some oldEntry →
        scanEntryCost chosen ≤ scanEntryCost oldEntry) ∧
      scanEntryCost chosen ≤ scanEntryCost candidate := by
  cases old with
  | none =>
      refine ⟨candidate, by simp [betterEntry], Or.inl rfl, ?_, le_rfl⟩
      intro oldEntry h
      cases h
  | some oldEntry =>
      by_cases hlt : scanEntryCost candidate < scanEntryCost oldEntry
      · refine ⟨candidate, by simp [betterEntry, hlt], Or.inl rfl, ?_, le_rfl⟩
        intro e h
        have heq := Option.some.inj h
        subst e
        exact le_of_lt hlt
      · have hle : scanEntryCost oldEntry ≤ scanEntryCost candidate := le_of_not_gt hlt
        refine ⟨oldEntry, by simp [betterEntry, hlt], Or.inr rfl, ?_, hle⟩
        intro e h
        have heq := Option.some.inj h
        subst e
        exact le_rfl

private theorem scanBest_spec {p q : ℕ} {κ : Type u} [LinearOrder κ]
    (reachedRight : Array Bool)
    (best : Array (Option (WithBot κ × (Fin p ⊕ Fin q)))) :
    ∀ (rights : List (Fin q ⊕ Fin p))
      (selected : Option (ScanEntry (p := p) (q := q) κ)),
      ((scanBest reachedRight best rights selected).1 = none ↔
        ¬ ∃ entry, ScanCandidate reachedRight best rights selected entry) ∧
      (∀ entry, (scanBest reachedRight best rights selected).1 = some entry →
        ScanCandidate reachedRight best rights selected entry) ∧
      (∀ entry, (scanBest reachedRight best rights selected).1 = some entry →
        ∀ candidate, ScanCandidate reachedRight best rights selected candidate →
          scanEntryCost entry ≤ scanEntryCost candidate) := by
  intro rights
  induction rights with
  | nil =>
      intro selected
      cases selected <;> simp [scanBest, ScanCandidate, scanEntryCost]
  | cons r rs ih =>
      intro selected
      cases hseen : maskAt reachedRight (rightIndex r) with
      | true =>
          have hcan := scanCandidate_cons_iff reachedRight best r rs
            (Or.inl hseen)
          have htail := ih selected
          refine ⟨?_, ?_, ?_⟩
          · constructor
            · intro hnone
              have hnoneTail : (scanBest reachedRight best rs selected).1 = none := by
                simpa [scanBest, hseen] using hnone
              intro hcandidate
              rcases hcandidate with ⟨entry, hc⟩
              exact (htail.1.mp hnoneTail) ⟨entry, (hcan selected entry).mp hc⟩
            · intro hnone
              have hnoneTail : ¬ ∃ entry,
                  ScanCandidate reachedRight best rs selected entry := by
                intro hcandidate
                rcases hcandidate with ⟨entry, hc⟩
                exact hnone ⟨entry, (hcan selected entry).mpr hc⟩
              have hnoneResult := htail.1.mpr hnoneTail
              simpa [scanBest, hseen] using hnoneResult
          · intro entry hout
            have houtTail : (scanBest reachedRight best rs selected).1 = some entry := by
              simpa [scanBest, hseen] using hout
            exact (hcan selected entry).mpr (htail.2.1 entry houtTail)
          · intro entry hout candidate hc
            have houtTail : (scanBest reachedRight best rs selected).1 = some entry := by
              simpa [scanBest, hseen] using hout
            have hcTail : ScanCandidate reachedRight best rs selected candidate :=
              (hcan selected candidate).mp hc
            exact htail.2.2 entry houtTail candidate hcTail
      | false =>
          cases hbest : bestArrayAt best r with
          | none =>
              have hcan := scanCandidate_cons_iff reachedRight best r rs
                (Or.inr hbest)
              have htail := ih selected
              refine ⟨?_, ?_, ?_⟩
              · constructor
                · intro hnone
                  have hnoneTail : (scanBest reachedRight best rs selected).1 = none := by
                    simpa [scanBest, hseen, hbest] using hnone
                  intro hcandidate
                  rcases hcandidate with ⟨entry, hc⟩
                  exact (htail.1.mp hnoneTail) ⟨entry, (hcan selected entry).mp hc⟩
                · intro hnone
                  have hnoneTail : ¬ ∃ entry,
                      ScanCandidate reachedRight best rs selected entry := by
                    intro hcandidate
                    rcases hcandidate with ⟨entry, hc⟩
                    exact hnone ⟨entry, (hcan selected entry).mpr hc⟩
                  have hnoneResult := htail.1.mpr hnoneTail
                  simpa [scanBest, hseen, hbest] using hnoneResult
              · intro entry hout
                have houtTail : (scanBest reachedRight best rs selected).1 = some entry := by
                  simpa [scanBest, hseen, hbest] using hout
                exact (hcan selected entry).mpr (htail.2.1 entry houtTail)
              · intro entry hout candidate hc
                have houtTail : (scanBest reachedRight best rs selected).1 = some entry := by
                  simpa [scanBest, hseen, hbest] using hout
                have hcTail : ScanCandidate reachedRight best rs selected candidate :=
                  (hcan selected candidate).mp hc
                exact htail.2.2 entry houtTail candidate hcTail
          | some value =>
              rcases value with ⟨cost, l⟩
              let entry : ScanEntry (p := p) (q := q) κ := (r, (cost, l))
              let selected' := betterEntry selected (some entry)
              obtain ⟨chosen, hchosen, hsource, holdMin, hentryMin⟩ :=
                betterEntry_spec selected entry
              have htail := ih selected'
              have hscan :
                  (scanBest reachedRight best (r :: rs) selected).1 =
                    (scanBest reachedRight best rs selected').1 := by
                simp [scanBest, hseen, hbest, entry, selected']
              have hchosenCandidate :
                  ScanCandidate reachedRight best rs selected' chosen :=
                Or.inl hchosen
              have hheadCandidate :
                  ScanCandidate reachedRight best (r :: rs) selected entry := by
                exact Or.inr ⟨by simp [entry], hseen, by simpa [entry] using hbest⟩
              refine ⟨?_, ?_, ?_⟩
              · constructor
                · intro hout
                  have houtTail :
                      (scanBest reachedRight best rs selected').1 = none := by
                    rw [← hscan]
                    exact hout
                  have hnoTail := htail.1.mp houtTail
                  exact (hnoTail ⟨chosen, hchosenCandidate⟩).elim
                · intro hno
                  exact (hno ⟨entry, hheadCandidate⟩).elim
              · intro out hout
                have houtTail :
                    (scanBest reachedRight best rs selected').1 = some out := by
                  rw [← hscan]
                  exact hout
                rcases htail.2.1 out houtTail with hselected | htailCandidate
                · have houtChosen : out = chosen :=
                    Option.some.inj (hselected.symm.trans hchosen)
                  subst out
                  rcases hsource with hEq | hOld
                  · subst chosen
                    have hmem : entry.1 ∈ r :: rs := by
                      simp [entry]
                    exact Or.inr ⟨hmem, hseen, by simpa [entry] using hbest⟩
                  · exact Or.inl hOld
                · rcases htailCandidate with ⟨hmem, hmask, hvalue⟩
                  exact Or.inr ⟨List.mem_cons_of_mem r hmem, hmask, hvalue⟩
              · intro out hout candidate hcandidate
                have houtTail :
                    (scanBest reachedRight best rs selected').1 = some out := by
                  rw [← hscan]
                  exact hout
                have hleChosen := htail.2.2 out houtTail chosen hchosenCandidate
                rcases hcandidate with hselected | ⟨hmem, hmask, hvalue⟩
                · exact le_trans hleChosen (holdMin candidate hselected)
                ·
                  rcases List.mem_cons.mp hmem with heq | hmemTail
                  · have hvalue' : bestArrayAt best r = some candidate.2 := by
                      simpa [heq] using hvalue
                    have hentryValue : entry.2 = candidate.2 :=
                      Option.some.inj (hbest.symm.trans hvalue')
                    have hentryEq : candidate = entry := by
                      apply Prod.ext
                      · simpa [entry] using heq
                      · exact hentryValue.symm
                    rw [hentryEq]
                    exact le_trans hleChosen hentryMin
                  · exact htail.2.2 out houtTail candidate
                      (Or.inr ⟨hmemTail, hmask, hvalue⟩)

private theorem bestSelected_is_min {p q : ℕ} {κ : Type u}
    [LinearOrder κ] {C : CostTable p q κ}
    (tree : GrowthState p q κ) (rights : List (Fin q ⊕ Fin p))
    (hcomplete : ∀ r, r ∈ rights)
    (hbest : BestInvariant C tree)
    {r : Fin q ⊕ Fin p} {cost : WithBot κ} {l : Fin p ⊕ Fin q}
    (hselected : (scanBest tree.reachedRight tree.best rights none).1 =
      some (r, (cost, l))) :
    l ∈ leftMaskSet tree.reachedLeft ∧
      edgeCostSpec C l r = some cost ∧
      ¬ rightReached tree r ∧
      ∀ l' ∈ leftMaskSet tree.reachedLeft, ∀ r',
        ¬ rightReached tree r' → ∀ cost',
          edgeCostSpec C l' r' = some cost' → cost ≤ cost' := by
  have hsource :=
    (scanBest_spec tree.reachedRight tree.best rights none).2.1
      (r, (cost, l)) hselected
  have hcandidate :
      ScanCandidate tree.reachedRight tree.best rights none (r, (cost, l)) := by
    exact hsource
  rcases hcandidate with hnone | ⟨hmem, hmask, hvalue⟩
  · cases hnone
  · have hnot : ¬ rightReached tree r := by
      simpa [rightReached] using hmask
    have hmin := hbest r hnot
    change BestMinimum C (leftMaskSet tree.reachedLeft) r
      (bestArrayAt tree.best r) at hmin
    rw [hvalue] at hmin
    rcases hmin with ⟨hl, hedge, hminimum⟩
    refine ⟨hl, hedge, hnot, ?_⟩
    intro l' hl' r' hr' cost' hedge'
    have hmin' := hbest r' hr'
    change BestMinimum C (leftMaskSet tree.reachedLeft) r'
      (bestArrayAt tree.best r') at hmin'
    cases hentry : bestArrayAt tree.best r' with
    | none =>
      rw [hentry] at hmin'
      have hnoneEdge := hmin' l' hl'
      rw [hedge'] at hnoneEdge
      cases hnoneEdge
    | some entry =>
      rw [hentry] at hmin'
      rcases entry with ⟨costMin, lMin⟩
      rcases hmin' with ⟨hlMin, hedgeMin, hminimum'⟩
      have hcandidateMin :
          ScanCandidate tree.reachedRight tree.best rights none
            (r', (costMin, lMin)) := by
        exact Or.inr ⟨hcomplete r', by simpa [rightReached] using hr', hentry⟩
      have hscanMin :=
        (scanBest_spec tree.reachedRight tree.best rights none).2.2
          (r, (cost, l)) hselected (r', (costMin, lMin)) hcandidateMin
      exact le_trans hscanMin (hminimum' l' hl' cost' hedge')

private def reversePath {p q : ℕ} {κ : Type u} :
    List ((Fin p ⊕ Fin q) × (Fin q ⊕ Fin p)) →
      List ((Fin p ⊕ Fin q) × (Fin q ⊕ Fin p)) →
        TickM κ (ULift.{u, 0} (List ((Fin p ⊕ Fin q) × (Fin q ⊕ Fin p))))
  | [], reversed => (ULift.up reversed, 0)
  | edge :: path, reversed =>
      let (result, count) := @reversePath p q κ path (edge :: reversed)
      (result, count + 1)

private theorem reversePath_count {p q : ℕ} {κ : Type u}
    (path reversed : List ((Fin p ⊕ Fin q) × (Fin q ⊕ Fin p))) :
    (@reversePath p q κ path reversed).2 = path.length := by
  induction path generalizing reversed with
  | nil => rfl
  | cons edge path ih =>
      simp only [reversePath, List.length_cons]
      rw [ih]

private theorem reversePath_value {p q : ℕ} {κ : Type u}
    (path reversed : List ((Fin p ⊕ Fin q) × (Fin q ⊕ Fin p))) :
    (@reversePath p q κ path reversed).1.down = path.reverse ++ reversed := by
  induction path generalizing reversed with
  | nil => rfl
  | cons edge path ih =>
      simp only [reversePath]
      rw [ih, List.reverse_cons]
      exact (List.append_assoc path.reverse [edge] reversed).symm

private def flipPath {p q : ℕ} {κ : Type u} :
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

private theorem flipPath_count_le {p q : ℕ} {κ : Type u}
    (path : List ((Fin p ⊕ Fin q) × (Fin q ⊕ Fin p))):
    ∀ matching, (@flipPath p q κ path matching).2 ≤ 4 * path.length := by
  induction path with
  | nil => intro matching; simp [flipPath]
  | cons edge rest ih =>
      intro matching
      cases rest with
      | nil => simp [flipPath]
      | cons nextEdge tail =>
          have htail := ih (transferPair matching edge.1 nextEdge.1 edge.2)
          change (@flipPath p q κ (nextEdge :: tail)
            (transferPair matching edge.1 nextEdge.1 edge.2)).2 + 4 ≤
            4 * (tail.length + 2)
          have htail' :
              (@flipPath p q κ (nextEdge :: tail)
                (transferPair matching edge.1 nextEdge.1 edge.2)).2 ≤
                4 * (tail.length + 1) := by
            simpa using htail
          omega

private def leftMatched {p q : ℕ} (M : MatchingState p q)
    (l : Fin p ⊕ Fin q) : Prop := leftMate M l ≠ none

private theorem transferPair_leftMatched {p q : ℕ} {κ : Type u}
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

private inductive FlipPathSpec {p q : ℕ} {κ : Type u}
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

private theorem FlipPrefixSpec.appendFlipPath {p q : ℕ} {κ : Type u}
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

private theorem flipPath_spec {p q : ℕ} {κ : Type u} [LinearOrder κ]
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

private noncomputable def matchingSize {p q : ℕ} (M : MatchingState p q) : ℕ := by
  classical
  exact (Finset.univ.filter (leftMatched M)).card

private theorem flipPath_adds_one {p q : ℕ} {κ : Type u} [LinearOrder κ]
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

private theorem growth_crossing_edge {p q : ℕ} {κ : Type u}
    [LinearOrder κ] {C : CostTable p q κ} {threshold : κ}
    {tree : GrowthState p q κ}
    (hcard :
      (leftMaskSet (p := p) (q := q) tree.reachedLeft).card =
        (rightMaskSet (p := p) (q := q) tree.reachedRight).card + 1)
    (hperfect : Nonempty (PerfectMatching C threshold)) :
    ∃ l r cost, leftReached tree l ∧ ¬ rightReached tree r ∧
      edgeCostSpec C l r = some cost ∧ cost ≤ (threshold : WithBot κ) := by
  classical
  let S := leftMaskSet (p := p) (q := q) tree.reachedLeft
  let Rset := rightMaskSet (p := p) (q := q) tree.reachedRight
  have hSle : S.card ≤ p + q := by
    calc
      S.card ≤ (Finset.univ : Finset (Fin p ⊕ Fin q)).card :=
        Finset.card_le_card (Finset.subset_univ S)
      _ = p + q := by simp
  have hRle : Rset.card ≤ p + q := by
    calc
      Rset.card ≤ (Finset.univ : Finset (Fin q ⊕ Fin p)).card :=
        Finset.card_le_card (Finset.subset_univ Rset)
      _ = p + q := by simp [Nat.add_comm]
  have hcard' : S.card = Rset.card + 1 := by simpa [S, Rset] using hcard
  have hsmall : Rset.card < S.card := by omega
  obtain ⟨P⟩ := hperfect
  have hcross : ∃ l, l ∈ S ∧ ∃ r, r ∉ Rset ∧
      C.edgeAt threshold l r := by
    by_contra hcross
    have hneighbors : ∀ l ∈ S, ∀ r, C.edgeAt threshold l r → r ∈ Rset := by
      intro l hl r hedge
      by_contra hr
      exact hcross ⟨l, hl, r, hr, hedge⟩
    have hno := noPerfectMatching_of_small_neighborSet
      (C.edgeAt threshold) S Rset hsmall hneighbors
    exact hno ⟨P.partner, P.edge⟩
  obtain ⟨l, hl, r, hr, hedge⟩ := hcross
  have hlReached : leftReached tree l := by
    change l ∈ leftMaskSet (p := p) (q := q) tree.reachedLeft at hl
    change maskAt tree.reachedLeft (leftIndex l) = true
    exact (Finset.mem_filter.mp hl).2
  have hrUnreached : ¬ rightReached tree r := by
    intro hrReached
    apply hr
    change r ∈ rightMaskSet (p := p) (q := q) tree.reachedRight
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ r, hrReached⟩
  rcases (edgeAt_iff_edgeCostSpec C threshold l r).mp hedge with
    ⟨cost, hcost, hle⟩
  exact ⟨l, r, cost, hlReached, hrUnreached, hcost, hle⟩

private theorem bestSelected_below_threshold {p q : ℕ} {κ : Type u}
    [LinearOrder κ] {C : CostTable p q κ} {threshold : κ}
    {tree : GrowthState p q κ}
    (hcard :
      (leftMaskSet (p := p) (q := q) tree.reachedLeft).card =
        (rightMaskSet (p := p) (q := q) tree.reachedRight).card + 1)
    (hperfect : Nonempty (PerfectMatching C threshold))
    (hbest : BestInvariant C tree)
    {r : Fin q ⊕ Fin p} {cost : WithBot κ} {l : Fin p ⊕ Fin q}
    (hselected : (scanBest tree.reachedRight tree.best
      (rightVertices p q) none).1 = some (r, (cost, l))) :
    cost ≤ (threshold : WithBot κ) := by
  have hmin := bestSelected_is_min tree (rightVertices p q)
    (rightVertices_complete) hbest hselected
  obtain ⟨l', r', cost', hl', hr', hedge', hle'⟩ :=
    growth_crossing_edge hcard hperfect
  have hl'Set : l' ∈ leftMaskSet (p := p) (q := q) tree.reachedLeft := by
    change maskAt tree.reachedLeft (leftIndex l') = true at hl'
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ l', hl'⟩
  exact (hmin.2.2.2 l' hl'Set r' hr' cost' hedge').trans hle'

private def hallReachedLeft {p q : ℕ} (H : HallCertificate p q)
    (l : Fin p ⊕ Fin q) : Bool :=
  (H.leftReached[leftIndex l]?).getD false

private def hallReachedRight {p q : ℕ} (H : HallCertificate p q)
    (r : Fin q ⊕ Fin p) : Bool :=
  (H.rightReached[rightIndex r]?).getD false

private def HallCertificateValid {p q : ℕ} {κ : Type u}
    [LinearOrder κ] [DecidableLE κ]
    (C : CostTable p q κ) (t : κ) (H : HallCertificate p q) : Prop :=
  H.leftReached.size = p + q ∧
  H.rightReached.size = p + q ∧
  (rightVertices p q).countP (fun r => hallReachedRight H r = true) <
    (leftVertices p q).countP (fun l => hallReachedLeft H l = true) ∧
  ∀ l, hallReachedLeft H l = true →
    ∀ r, edgeAtBool C t l r = true → hallReachedRight H r = true

private theorem scanBest_nonempty_of_growth {p q : ℕ} {κ : Type u}
    [LinearOrder κ] {C : CostTable p q κ}
    {tree : GrowthState p q κ}
    (hcard :
      (leftMaskSet (p := p) (q := q) tree.reachedLeft).card =
        (rightMaskSet (p := p) (q := q) tree.reachedRight).card + 1)
    (hbest : BestInvariant C tree) {limit : κ}
    (hperfect : Nonempty (PerfectMatching C limit)) :
    (scanBest tree.reachedRight tree.best (rightVertices p q) none).1 ≠ none := by
  obtain ⟨l, r, cost, hl, hr, hedge, _⟩ :=
    growth_crossing_edge hcard hperfect
  have hlSet : l ∈ leftMaskSet (p := p) (q := q) tree.reachedLeft := by
    change maskAt tree.reachedLeft (leftIndex l) = true at hl
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ l, hl⟩
  have hbestR := hbest r hr
  change BestMinimum C (leftMaskSet tree.reachedLeft) r
    (bestArrayAt tree.best r) at hbestR
  have hnone :=
    (scanBest_spec tree.reachedRight tree.best (rightVertices p q) none).1
  intro hout
  have hnoCandidate := hnone.mp hout
  cases hentry : bestArrayAt tree.best r with
  | none =>
      rw [hentry] at hbestR
      have hnoneEdge := hbestR l hlSet
      rw [hedge] at hnoneEdge
      cases hnoneEdge
  | some value =>
      rcases value with ⟨minCost, minLeft⟩
      rw [hentry] at hbestR
      change BestMinimum C (leftMaskSet tree.reachedLeft) r
        (some (minCost, minLeft)) at hbestR
      rcases hbestR with ⟨_, hedgeMin, _⟩
      have hmask : maskAt tree.reachedRight (rightIndex r) = false := by
        cases hv : maskAt tree.reachedRight (rightIndex r) with
        | false => rfl
        | true => exact (hr hv).elim
      have hcandidate :
          ScanCandidate tree.reachedRight tree.best (rightVertices p q) none
            (r, (minCost, minLeft)) := by
        exact Or.inr ⟨rightVertices_complete r, hmask, hentry⟩
      exact hnoCandidate ⟨(r, (minCost, minLeft)), hcandidate⟩

private theorem growth_hall_valid {p q : ℕ} {κ : Type u}
    [LinearOrder κ] [DecidableLE κ]
    {C : CostTable p q κ} {bound : WithBot κ} {t : κ}
    {tree : GrowthState p q κ} {r : Fin q ⊕ Fin p}
    {cost : WithBot κ} {l : Fin p ⊕ Fin q}
    (hInv : GrowthInvariant C bound tree)
    (hselected : (scanBest tree.reachedRight tree.best
      (rightVertices p q) none).1 = some (r, (cost, l)))
    (hover : (t : WithBot κ) < cost) :
    HallCertificateValid C t ⟨tree.reachedLeft, tree.reachedRight⟩ := by
  rcases hInv with ⟨_, _, hleftSize, hrightSize, _, _, _, _, _, _, _,
    hcard, _, _, _, hbest⟩
  let H : HallCertificate p q := ⟨tree.reachedLeft, tree.reachedRight⟩
  let S : Finset (Fin p ⊕ Fin q) :=
    (leftVertices p q).toFinset.filter fun x => hallReachedLeft H x = true
  let Rset : Finset (Fin q ⊕ Fin p) :=
    (rightVertices p q).toFinset.filter fun x => hallReachedRight H x = true
  have hSset : S = leftMaskSet (p := p) (q := q) tree.reachedLeft := by
    ext x
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and,
      leftMaskSet, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨_, hx⟩
      simpa [H, hallReachedLeft, maskAt] using hx
    · intro hx
      refine ⟨List.mem_toFinset.mpr (leftVertices_complete x), ?_⟩
      simpa [H, hallReachedLeft, maskAt] using hx
  have hRset : Rset = rightMaskSet (p := p) (q := q) tree.reachedRight := by
    ext x
    simp only [Rset, Finset.mem_filter, Finset.mem_univ, true_and,
      rightMaskSet, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨_, hx⟩
      simpa [H, hallReachedRight, maskAt] using hx
    · intro hx
      refine ⟨List.mem_toFinset.mpr (rightVertices_complete x), ?_⟩
      simpa [H, hallReachedRight, maskAt] using hx
  have hScard : S.card =
      (leftVertices p q).countP (fun x => hallReachedLeft H x = true) := by
    dsimp [S]
    exact (leftVertices_nodup p q).card_eq_countP
  have hRcard : Rset.card =
      (rightVertices p q).countP (fun x => hallReachedRight H x = true) := by
    dsimp [Rset]
    exact (rightVertices_nodup p q).card_eq_countP
  have hcount :
      (rightVertices p q).countP (fun x => hallReachedRight H x = true) <
        (leftVertices p q).countP (fun x => hallReachedLeft H x = true) := by
    rw [← hRcard, ← hScard, hRset, hSset]
    omega
  have hmin := bestSelected_is_min tree (rightVertices p q)
    rightVertices_complete hbest hselected
  have hneighbors : ∀ x, hallReachedLeft H x = true →
      ∀ y, edgeAtBool C t x y = true → hallReachedRight H y = true := by
    intro x hx y hy
    have hxReached : leftReached tree x := by
      simpa [H, hallReachedLeft, leftReached, maskAt] using hx
    have hxSet : x ∈ leftMaskSet (p := p) (q := q) tree.reachedLeft := by
      change maskAt tree.reachedLeft (leftIndex x) = true at hxReached
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, hxReached⟩
    have hedgeBool := (edgeAtBool_eq_true_iff C t x y).mp hy
    by_contra hyUnreached
    have hyProp : ¬ rightReached tree y := by
      intro hreach
      have hbool : hallReachedRight H y = true := by
        simpa [H, hallReachedRight, rightReached, maskAt] using hreach
      rw [hbool] at hyUnreached
      exact hyUnreached rfl
    rcases (edgeAt_iff_edgeCostSpec C t x y).mp hedgeBool with
      ⟨edgeCost, hedgeCost, hle⟩
    have hcostle := hmin.2.2.2 x hxSet y hyProp edgeCost hedgeCost
    exact (not_lt_of_ge (hcostle.trans hle)) hover
  change H.leftReached.size = p + q ∧ H.rightReached.size = p + q ∧
    (rightVertices p q).countP (fun y => hallReachedRight H y = true) <
      (leftVertices p q).countP (fun x => hallReachedLeft H x = true) ∧
    ∀ x, hallReachedLeft H x = true →
      ∀ y, edgeAtBool C t x y = true → hallReachedRight H y = true
  exact ⟨by simpa [H] using hleftSize, by simpa [H] using hrightSize,
    hcount, hneighbors⟩

private def growSteps {p q : ℕ} {κ : Type u} [LinearOrder κ]
    (C : CostTable p q κ) (threshold : Option κ)
    (rightVertices : List (Fin q ⊕ Fin p)) :
    ℕ → GrowthState p q κ → TickM κ (ULift.{u, 0} (GrowthOutcome p q))
  | 0, tree => pure (ULift.up (.stalled tree.matching))
  | fuel + 1, tree => do
      tick
      let selected ← scanBest tree.reachedRight tree.best rightVertices none
      match selected with
      | none => pure (ULift.up (.stalled tree.matching))
      | some (r, (cost, l)) => do
          let comparison : TickM κ (ULift.{u, 0} Bool) := match threshold with
            | none => (ULift.up false, 0)
            | some t => (ULift.up (decide ((t : WithBot κ) < cost)), 1)
          let overThreshold ← comparison
          match overThreshold.down with
          | true => pure (ULift.up (.hall ⟨tree.reachedLeft, tree.reachedRight⟩))
          | false => do
            let reachedRight' := (← writeBool tree.reachedRight (rightIndex r) true).down
            let mate := (← readRightMate tree.matching.right r).down
            match mate with
            | none => do
                let path := (← readLeftPath tree.pathLeft l).down
                let pathForward :=
                  (← @reversePath p q κ ((l, r) :: path) []).down
                let matching' :=
                  (← @flipPath p q κ pathForward tree.matching).down
                pure (ULift.up (.augmented matching'))
            | some l' => do
                let reachedLeft' :=
                  (← writeBool tree.reachedLeft (leftIndex l') true).down
                let best' ← updateBestForLeft C reachedRight' tree.best l' rightVertices
                let path := (← readLeftPath tree.pathLeft l).down
                let pathLeft' :=
                  (← writeLeftPath tree.pathLeft l' ((l, r) :: path)).down
                let tree' : GrowthState p q κ :=
                  { tree with
                    reachedLeft := reachedLeft'
                    reachedRight := reachedRight'
                    pathLeft := pathLeft'
                    best := best' }
                growSteps C threshold rightVertices fuel tree'

private theorem growSteps_count_le {p q : ℕ} {κ : Type u}
    [LinearOrder κ] (C : CostTable p q κ) (threshold : Option κ)
    (rights : List (Fin q ⊕ Fin p)) (hrights : rights.length = p + q) :
    ∀ fuel depth (tree : GrowthState p q κ),
      depth + fuel = p + q →
      tree.pathLeft.size = p + q →
      (∀ l, (pathAt tree l).length ≤ depth) →
      (growSteps C threshold rights fuel tree).2 ≤
        fuel * (12 * (p + q) + 10) := by
  intro fuel
  induction fuel with
  | zero =>
      intro depth tree hsum _ _
      simp [growSteps, tickM_snd_pure]
  | succ fuel ih =>
      intro depth tree hsum hsize hpaths
      have hscanBound := scanBest_count_le tree.reachedRight tree.best rights none
      cases hscan : (scanBest tree.reachedRight tree.best rights none).1 with
      | none =>
          simp [growSteps, hscan, tickM_snd_bind, tickM_snd_pure,
            tickM_fst_bind, tickM_fst_pure, tick]
          rw [hrights] at hscanBound
          rw [Nat.succ_mul]
          omega
      | some selected =>
          rcases selected with ⟨r, cost, l⟩
          cases threshold with
          | none =>
              cases hm : (tree.matching.right[rightIndex r]?).getD none with
              | none =>
                  let pathInput := (l, r) :: pathAt tree l
                  let pathForward := (@reversePath p q κ pathInput []).1.down
                  have hinput : pathInput.length ≤ depth + 1 := by
                    dsimp [pathInput]
                    simpa only [List.length_cons] using Nat.succ_le_succ (hpaths l)
                  have hforward : pathForward = pathInput.reverse := by
                    simpa [pathForward] using
                      (reversePath_value (p := p) (q := q) (κ := κ)
                        pathInput ([] : List ((Fin p ⊕ Fin q) × (Fin q ⊕ Fin p))))
                  have hforwardLen : pathForward.length ≤ depth + 1 := by
                    rw [hforward]
                    simpa using hinput
                  have hflip :
                      (@flipPath p q κ pathForward tree.matching).2 ≤
                        4 * (depth + 1) := by
                    calc
                      _ ≤ 4 * pathForward.length :=
                        flipPath_count_le pathForward tree.matching
                      _ ≤ 4 * (depth + 1) := Nat.mul_le_mul_left 4 hforwardLen
                  have hflipExact :
                      (@flipPath p q κ
                        ((@reversePath p q κ pathInput []).1.down)
                        tree.matching).2 ≤ 4 * (depth + 1) := by
                    simpa [pathForward] using hflip
                  have hdepth : depth + 1 ≤ p + q := by omega
                  have hflipBound :
                      (@flipPath p q κ
                        ((@reversePath p q κ pathInput []).1.down)
                        tree.matching).2 ≤ 4 * (p + q) := by
                    exact le_trans hflipExact (Nat.mul_le_mul_left 4 hdepth)
                  have hpathBound : pathInput.length ≤ p + q :=
                    le_trans hinput hdepth
                  have hflipBound' :
                      (@flipPath p q κ
                        ((@reversePath p q κ
                          ((l, r) :: ((tree.pathLeft[leftIndex l]?).getD [])) []).1.down)
                        tree.matching).2 ≤ 4 * (p + q) := by
                    simpa [pathInput, pathAt] using hflipBound
                  have hpathBound' :
                      ((l, r) :: ((tree.pathLeft[leftIndex l]?).getD [])).length ≤ p + q := by
                    simpa [pathInput, pathAt] using hpathBound
                  have hcount : (growSteps C none rights (fuel + 1) tree).2 =
                      4 + (scanBest tree.reachedRight tree.best rights none).2 +
                        ((l, r) :: ((tree.pathLeft[leftIndex l]?).getD [])).length +
                          (@flipPath p q κ
                            ((@reversePath p q κ
                              ((l, r) :: ((tree.pathLeft[leftIndex l]?).getD [])) []).1.down)
                            tree.matching).2 := by
                    simp [growSteps, hscan, hm, tickM_snd_bind, tickM_snd_pure,
                      tickM_fst_bind, tickM_fst_pure, pathAt,
                      writeBool_count, readRightMate_count, readLeftPath_count,
                      writeBool_value, readRightMate_value, readLeftPath_value,
                      ULift.down_up, reversePath_count, tick] <;> omega
                  rw [hrights] at hscanBound
                  rw [hcount]
                  rw [Nat.succ_mul]
                  clear hflip hflipExact hflipBound hforward hforwardLen hpathBound hinput
                  omega
              | some l' =>
                  let tree' : GrowthState p q κ :=
                    { tree with
                      reachedLeft := tree.reachedLeft.set! (leftIndex l') true
                      reachedRight := tree.reachedRight.set! (rightIndex r) true
                      pathLeft := tree.pathLeft.set! (leftIndex l')
                        ((l, r) :: pathAt tree l)
                      best := (updateBestForLeft C
                        (tree.reachedRight.set! (rightIndex r) true)
                        tree.best l' rights).1 }
                  have hsize' : tree'.pathLeft.size = p + q := by
                    simp [tree', hsize]
                  have hpaths' : ∀ x, (pathAt tree' x).length ≤ depth + 1 := by
                    intro x
                    by_cases hx : x = l'
                    · subst x
                      have hsame :
                          pathAt tree' l' = (l, r) :: pathAt tree l := by
                        dsimp [tree']
                        exact pathAt_set_same tree l' hsize _
                      rw [hsame]
                      simpa only [List.length_cons] using Nat.succ_le_succ (hpaths l)
                    · have hsame : pathAt tree' x = pathAt tree x := by
                        dsimp [tree']
                        exact pathAt_set_ne tree l' x (Ne.symm hx) _
                      rw [hsame]
                      exact le_trans (hpaths x) (Nat.le_add_right depth 1)
                  have hsum' : (depth + 1) + fuel = p + q := by omega
                  have hrec := ih (depth + 1) tree' hsum' hsize' hpaths'
                  have hbestCount := updateBestForLeft_count_le C
                    ((writeBool (κ := κ) tree.reachedRight (rightIndex r) true).1.down)
                    tree.best l' rights
                  have hcount : (growSteps C none rights (fuel + 1) tree).2 =
                      6 + (scanBest tree.reachedRight tree.best rights none).2 +
                        (updateBestForLeft C
                          ((writeBool (κ := κ) tree.reachedRight (rightIndex r) true).1.down)
                          tree.best l' rights).2 +
                        (growSteps C none rights fuel tree').2 := by
                    simp [growSteps, hscan, hm, tickM_snd_bind, tickM_snd_pure,
                      tickM_fst_bind, tickM_fst_pure, pathAt,
                      readRightMate_count, readLeftPath_count, writeBool_count,
                      writeLeftPath_count, writeBool_value, readRightMate_value,
                      readLeftPath_value, writeLeftPath_value, ULift.down_up, tree', tick] <;> omega
                  rw [hrights] at hscanBound hbestCount
                  rw [hcount]
                  rw [Nat.succ_mul]
                  omega
          | some t =>
              cases hcmp : decide ((t : WithBot κ) < cost) with
              | true =>
                  simp [growSteps, hscan, hcmp, tickM_snd_bind, tickM_snd_pure,
                    tickM_fst_bind, tickM_fst_pure, tick]
                  rw [hrights] at hscanBound
                  rw [Nat.succ_mul]
                  omega
              | false =>
                  cases hm : (tree.matching.right[rightIndex r]?).getD none with
                  | none =>
                      let pathInput := (l, r) :: pathAt tree l
                      let pathForward := (@reversePath p q κ pathInput []).1.down
                      have hinput : pathInput.length ≤ depth + 1 := by
                        dsimp [pathInput]
                        simpa only [List.length_cons] using Nat.succ_le_succ (hpaths l)
                      have hforward : pathForward = pathInput.reverse := by
                        simpa [pathForward] using
                          (reversePath_value (p := p) (q := q) (κ := κ)
                            pathInput ([] : List ((Fin p ⊕ Fin q) × (Fin q ⊕ Fin p))))
                      have hforwardLen : pathForward.length ≤ depth + 1 := by
                        rw [hforward]
                        simpa using hinput
                      have hflip :
                          (@flipPath p q κ pathForward tree.matching).2 ≤
                            4 * (depth + 1) := by
                        calc
                          _ ≤ 4 * pathForward.length :=
                            flipPath_count_le pathForward tree.matching
                          _ ≤ 4 * (depth + 1) := Nat.mul_le_mul_left 4 hforwardLen
                      have hflipExact :
                          (@flipPath p q κ
                            ((@reversePath p q κ pathInput []).1.down)
                            tree.matching).2 ≤ 4 * (depth + 1) := by
                        simpa [pathForward] using hflip
                      have hdepth : depth + 1 ≤ p + q := by omega
                      have hflipBound :
                          (@flipPath p q κ
                            ((@reversePath p q κ pathInput []).1.down)
                            tree.matching).2 ≤ 4 * (p + q) := by
                        exact le_trans hflipExact (Nat.mul_le_mul_left 4 hdepth)
                      have hpathBound : pathInput.length ≤ p + q :=
                        le_trans hinput hdepth
                      have hflipBound' :
                          (@flipPath p q κ
                            ((@reversePath p q κ
                              ((l, r) :: ((tree.pathLeft[leftIndex l]?).getD [])) []).1.down)
                            tree.matching).2 ≤ 4 * (p + q) := by
                        simpa [pathInput, pathAt] using hflipBound
                      have hpathBound' :
                          ((l, r) :: ((tree.pathLeft[leftIndex l]?).getD [])).length ≤ p + q := by
                        simpa [pathInput, pathAt] using hpathBound
                      have hcount : (growSteps C (some t) rights (fuel + 1) tree).2 =
                          5 + (scanBest tree.reachedRight tree.best rights none).2 +
                            ((l, r) :: ((tree.pathLeft[leftIndex l]?).getD [])).length +
                              (@flipPath p q κ
                                ((@reversePath p q κ
                                  ((l, r) :: ((tree.pathLeft[leftIndex l]?).getD [])) []).1.down)
                                tree.matching).2 := by
                        simp [growSteps, hscan, hcmp, hm, tickM_snd_bind, tickM_snd_pure,
                          tickM_fst_bind, tickM_fst_pure, pathAt,
                          readRightMate_count, readLeftPath_count, writeBool_count,
                          writeBool_value, readRightMate_value, readLeftPath_value,
                          ULift.down_up, reversePath_count, tick] <;> omega
                      rw [hrights] at hscanBound
                      rw [hcount]
                      rw [Nat.succ_mul]
                      clear hflip hflipExact hflipBound hforward hforwardLen hpathBound hinput
                      omega
                  | some l' =>
                      let tree' : GrowthState p q κ :=
                        { tree with
                          reachedLeft := tree.reachedLeft.set! (leftIndex l') true
                          reachedRight := tree.reachedRight.set! (rightIndex r) true
                          pathLeft := tree.pathLeft.set! (leftIndex l')
                            ((l, r) :: pathAt tree l)
                          best := (updateBestForLeft C
                            (tree.reachedRight.set! (rightIndex r) true)
                            tree.best l' rights).1 }
                      have hsize' : tree'.pathLeft.size = p + q := by
                        simp [tree', hsize]
                      have hpaths' : ∀ x, (pathAt tree' x).length ≤ depth + 1 := by
                        intro x
                        by_cases hx : x = l'
                        · subst x
                          have hsame :
                              pathAt tree' l' = (l, r) :: pathAt tree l := by
                            dsimp [tree']
                            exact pathAt_set_same tree l' hsize _
                          rw [hsame]
                          simpa only [List.length_cons] using Nat.succ_le_succ (hpaths l)
                        · have hsame : pathAt tree' x = pathAt tree x := by
                            dsimp [tree']
                            exact pathAt_set_ne tree l' x (Ne.symm hx) _
                          rw [hsame]
                          exact le_trans (hpaths x) (Nat.le_add_right depth 1)
                      have hsum' : (depth + 1) + fuel = p + q := by omega
                      have hrec := ih (depth + 1) tree' hsum' hsize' hpaths'
                      have hbestCount := updateBestForLeft_count_le C
                        ((writeBool (κ := κ) tree.reachedRight (rightIndex r) true).1.down)
                        tree.best l' rights
                      have hcount : (growSteps C (some t) rights (fuel + 1) tree).2 =
                          7 + (scanBest tree.reachedRight tree.best rights none).2 +
                            (updateBestForLeft C
                              ((writeBool (κ := κ) tree.reachedRight (rightIndex r) true).1.down)
                              tree.best l' rights).2 +
                            (growSteps C (some t) rights fuel tree').2 := by
                        simp [growSteps, hscan, hcmp, hm, tickM_snd_bind, tickM_snd_pure,
                          tickM_fst_bind, tickM_fst_pure, pathAt,
                          readRightMate_count, readLeftPath_count, writeBool_count,
                          writeLeftPath_count, writeBool_value, readRightMate_value,
                          readLeftPath_value, writeLeftPath_value, ULift.down_up, tree', tick] <;> omega
                      rw [hrights] at hscanBound hbestCount
                      rw [hcount]
                      rw [Nat.succ_mul]
                      omega

private theorem growSteps_succ_value {p q : ℕ} {κ : Type u}
    [LinearOrder κ] (C : CostTable p q κ) (threshold : Option κ)
    (rights : List (Fin q ⊕ Fin p)) (fuel : ℕ) (tree : GrowthState p q κ) :
    (growSteps C threshold rights (fuel + 1) tree).1.down =
      match (scanBest tree.reachedRight tree.best rights none).1 with
      | none => .stalled tree.matching
      | some (r, (cost, l)) =>
        match threshold with
        | none =>
          match rightMate tree.matching r with
          | none => .augmented
              (@flipPath p q κ
                (@reversePath p q κ ((l, r) :: pathAt tree l) []).1.down
                tree.matching).1.down
          | some l' =>
            (growSteps C threshold rights fuel
              { tree with
                reachedLeft := tree.reachedLeft.set! (leftIndex l') true
                reachedRight := tree.reachedRight.set! (rightIndex r) true
                pathLeft := tree.pathLeft.set! (leftIndex l')
                  ((l, r) :: pathAt tree l)
                best := (updateBestForLeft C
                  (tree.reachedRight.set! (rightIndex r) true) tree.best l' rights).1 }).1.down
        | some t =>
          if decide ((t : WithBot κ) < cost) = true then
            .hall ⟨tree.reachedLeft, tree.reachedRight⟩
          else
            match rightMate tree.matching r with
            | none => .augmented
                (@flipPath p q κ
                  (@reversePath p q κ ((l, r) :: pathAt tree l) []).1.down
                  tree.matching).1.down
            | some l' =>
              (growSteps C threshold rights fuel
                { tree with
                  reachedLeft := tree.reachedLeft.set! (leftIndex l') true
                  reachedRight := tree.reachedRight.set! (rightIndex r) true
                  pathLeft := tree.pathLeft.set! (leftIndex l')
                    ((l, r) :: pathAt tree l)
                  best := (updateBestForLeft C
                    (tree.reachedRight.set! (rightIndex r) true) tree.best l' rights).1 }).1.down := by
  cases hscan : (scanBest tree.reachedRight tree.best rights none).1 with
  | none =>
      simp [growSteps, hscan, tickM_fst_bind, tickM_fst_pure,
        readRightMate, rightMate, readLeftPath, pathAt, writeBool, writeLeftPath,
        ULift.down_up]
  | some selected =>
      rcases selected with ⟨r, cost, l⟩
      cases threshold with
      | none =>
          cases hm : (tree.matching.right[rightIndex r]?).getD none <;>
            simp [growSteps, hscan, hm, tickM_fst_bind, tickM_fst_pure,
              readRightMate, rightMate, readLeftPath, pathAt, writeBool, writeLeftPath,
              ULift.down_up]
      | some t =>
          cases hcmp : decide ((t : WithBot κ) < cost) <;>
            cases hm : (tree.matching.right[rightIndex r]?).getD none <;>
            simp [growSteps, hscan, hcmp, hm, tickM_fst_bind, tickM_fst_pure,
              readRightMate, rightMate, readLeftPath, pathAt, writeBool, writeLeftPath,
              ULift.down_up]

private theorem GrowthInvariant.rightCard_lt {p q : ℕ} {κ : Type u}
    [LinearOrder κ] {C : CostTable p q κ} {bound : WithBot κ}
    {tree : GrowthState p q κ}
    (hInv : GrowthInvariant C bound tree) :
    (rightMaskSet (p := p) (q := q) tree.reachedRight).card < p + q := by
  rcases hInv with ⟨_, _, _, _, _, _, _, _, _, _, _, hcard, _, _, _, _⟩
  have hleft : (leftMaskSet (p := p) (q := q) tree.reachedLeft).card ≤ p + q := by
    calc
      _ ≤ (Finset.univ : Finset (Fin p ⊕ Fin q)).card :=
        Finset.card_le_card (Finset.subset_univ _)
      _ = p + q := by simp
  omega

private theorem reversePath_value_roundtrip {p q : ℕ} {κ : Type u}
    (path : List ((Fin p ⊕ Fin q) × (Fin q ⊕ Fin p))) :
    (@reversePath p q κ path []).1.down = path.reverse := by
  simpa using (reversePath_value (p := p) (q := q) (κ := κ) path [])

private def GrowthOutcomeSpec {p q : ℕ} {κ : Type u}
    [LinearOrder κ] [DecidableLE κ] (C : CostTable p q κ)
    (bound : WithBot κ) (threshold : Option κ)
    (tree : GrowthState p q κ) : GrowthOutcome p q → Prop
  | .augmented matching =>
      MatchingInvariant C bound matching ∧
      (∀ x, leftMatched matching x ↔
        leftMatched tree.matching x ∨ x = tree.root) ∧
      matchingSize matching = matchingSize tree.matching + 1
  | .hall H => ∃ t, threshold = some t ∧ HallCertificateValid C t H
  | .stalled _ => False

private theorem growSteps_spec {p q : ℕ} {κ : Type u}
    [LinearOrder κ] [DecidableLE κ] {C : CostTable p q κ}
    (threshold : Option κ) (limit : κ)
    (hperfect : Nonempty (PerfectMatching C limit)) :
    ∀ fuel (tree : GrowthState p q κ),
      GrowthInvariant C ((threshold.getD limit : κ) : WithBot κ) tree →
      fuel + (rightMaskSet (p := p) (q := q) tree.reachedRight).card = p + q →
      GrowthOutcomeSpec C ((threshold.getD limit : κ) : WithBot κ)
        threshold tree (growSteps C threshold (rightVertices p q) fuel tree).1.down := by
  classical
  intro fuel
  induction fuel with
  | zero =>
      intro tree hInv hFuel
      have hcard := GrowthInvariant.rightCard_lt hInv
      simp only [growSteps, GrowthOutcomeSpec]
      omega
  | succ fuel ih =>
      intro tree hInv hFuel
      rw [growSteps_succ_value]
      have hInvFields := hInv
      rcases hInvFields with ⟨_, _, hleftSize, hrightSize, hpathSize,
        hbestSize, hmatching, hrootReached, hrootFree, hleftChar,
        hrightChar, hcard, hpaths, hpathEdges, hflipPrefixes, hbest⟩
      have hselectedNonempty :=
        scanBest_nonempty_of_growth hcard hbest hperfect
      cases hscan : (scanBest tree.reachedRight tree.best
        (rightVertices p q) none).1 with
      | none =>
          exact (hselectedNonempty hscan).elim
      | some selected =>
          rcases selected with ⟨r, cost, l⟩
          dsimp only
          have hselected : (scanBest tree.reachedRight tree.best
              (rightVertices p q) none).1 = some (r, (cost, l)) := hscan
          have hminimum := bestSelected_is_min tree (rightVertices p q)
            rightVertices_complete hbest hselected
          rcases hminimum with ⟨hlSet, hedgeSpec, hrFresh, hminimum⟩
          have hl : leftReached tree l := (Finset.mem_filter.mp hlSet).2
          cases threshold with
          | none =>
              have hcostBound : cost ≤ (limit : WithBot κ) :=
                bestSelected_below_threshold hcard hperfect hbest hselected
              have hedgeBound : edgeWithin C (limit : WithBot κ) l r :=
                ⟨cost, hedgeSpec, hcostBound⟩
              cases hm : rightMate tree.matching r with
              | none =>
                  have hfreshPath : r ∉ (pathAt tree l).map Prod.snd := by
                    intro hmem
                    obtain ⟨e, he, heq⟩ := List.mem_map.mp hmem
                    have hreach := (hpathEdges l hl e he).2
                    exact hrFresh (by simpa [heq] using hreach)
                  obtain ⟨prefixMatching, hprefix, hfree⟩ := hflipPrefixes l hl
                  have hprefixFreeRight : rightMate prefixMatching r = none := by
                    rw [hprefix.rightMate_eq_of_fresh r hfreshPath, hm]
                  have htail : FlipPathSpec C (limit : WithBot κ) l
                      prefixMatching [(l, r)] :=
                    FlipPathSpec.last hfree hprefixFreeRight hedgeBound
                  have hpathSpec := hprefix.appendFlipPath r [] htail
                  have hpathEq :
                      (@reversePath p q κ ((l, r) :: pathAt tree l) []).1.down =
                        (pathAt tree l).reverse ++ [(l, r)] := by
                    rw [reversePath_value_roundtrip, List.reverse_cons]
                  have hpathSpec' : FlipPathSpec C (limit : WithBot κ)
                      tree.root tree.matching
                      (@reversePath p q κ ((l, r) :: pathAt tree l) []).1.down := by
                    rw [hpathEq]
                    simpa using hpathSpec
                  have hflipped := flipPath_spec hmatching hpathSpec'
                  have hsize := flipPath_adds_one hmatching hpathSpec'
                  simpa [GrowthOutcomeSpec, hm] using
                    (show MatchingInvariant C (limit : WithBot κ)
                        (@flipPath p q κ
                          (@reversePath p q κ ((l, r) :: pathAt tree l) []).1.down
                          tree.matching).1.down ∧
                      (∀ x, leftMatched
                          (@flipPath p q κ
                            (@reversePath p q κ ((l, r) :: pathAt tree l) []).1.down
                            tree.matching).1.down x ↔
                        leftMatched tree.matching x ∨ x = tree.root) ∧
                      matchingSize
                          (@flipPath p q κ
                            (@reversePath p q κ ((l, r) :: pathAt tree l) []).1.down
                            tree.matching).1.down =
                        matchingSize tree.matching + 1 from
                      ⟨hflipped.1, hflipped.2, hsize⟩)
              | some l' =>
                  have hcostBound : cost ≤ (limit : WithBot κ) :=
                    bestSelected_below_threshold hcard hperfect hbest hselected
                  have hedgeBound : edgeWithin C (limit : WithBot κ) l r :=
                    ⟨cost, hedgeSpec, hcostBound⟩
                  have hleftFresh := matched_mate_unreached hInv hrFresh hm
                  let reachedLeft' := tree.reachedLeft.set! (leftIndex l') true
                  let reachedRight' := tree.reachedRight.set! (rightIndex r) true
                  let pathLeft' := tree.pathLeft.set! (leftIndex l')
                    ((l, r) :: pathAt tree l)
                  let best' := (updateBestForLeft C reachedRight' tree.best l'
                    (rightVertices p q)).1
                  let tree' : GrowthState p q κ :=
                    { tree with
                      reachedLeft := reachedLeft'
                      reachedRight := reachedRight'
                      pathLeft := pathLeft'
                      best := best' }
                  have hleftIndex : leftIndex l' < tree.reachedLeft.size := by
                    have h := leftIndex_lt l'
                    omega
                  have hrightIndex : rightIndex r < tree.reachedRight.size := by
                    have h := rightIndex_lt r
                    omega
                  have hleftUpdate : reachedLeft' =
                      tree.reachedLeft.set! (leftIndex l') true := rfl
                  have hrightUpdate : reachedRight' =
                      tree.reachedRight.set! (rightIndex r) true := rfl
                  have hpathUpdate : pathLeft' = tree.pathLeft.set!
                      (leftIndex l') ((l, r) :: pathAt tree l) := rfl
                  have hleftSet : leftMaskSet (p := p) (q := q) reachedLeft' =
                      insert l' (leftMaskSet tree.reachedLeft) := by
                    rw [hleftUpdate]
                    exact leftMaskSet_set! tree.reachedLeft l' hleftIndex
                  have hrightSet : rightMaskSet (p := p) (q := q) reachedRight' =
                      insert r (rightMaskSet tree.reachedRight) := by
                    rw [hrightUpdate]
                    exact rightMaskSet_set! tree.reachedRight r hrightIndex
                  have hleftNew : ∀ x, leftReached tree' x ↔
                      leftReached tree x ∨ x = l' := by
                    intro x
                    change maskAt reachedLeft' (leftIndex x) = true ↔
                      maskAt tree.reachedLeft (leftIndex x) = true ∨ x = l'
                    rw [hleftUpdate, maskAt_set! hleftIndex]
                    by_cases hx : x = l'
                    · subst x
                      simp
                    · have hidx : leftIndex l' ≠ leftIndex x :=
                        fun he => hx (leftIndex_injective he).symm
                      simp [hx, hidx]
                  have hpathFresh : r ∉ (pathAt tree l).map Prod.snd := by
                    intro hmem
                    obtain ⟨e, he, heq⟩ := List.mem_map.mp hmem
                    have hreach := (hpathEdges l hl e he).2
                    exact hrFresh (by simpa [heq] using hreach)
                  have hpathLeaf : pathAt tree' l' =
                      (l, r) :: pathAt tree l := by
                    change pathAt { tree with pathLeft := pathLeft' } l' = _
                    rw [hpathUpdate]
                    exact pathAt_set_same tree l' hpathSize _
                  have hFlipPrefixNew : ∀ x, leftReached tree' x →
                      ∃ prefixMatching,
                        FlipPrefixSpec C (limit : WithBot κ) tree.matching
                          tree.root x (pathAt tree' x) prefixMatching ∧
                          leftMate prefixMatching x = none := by
                    intro x hx
                    rcases (hleftNew x).mp hx with hxOld | hxNew
                    · obtain ⟨prefixMatching, hprefix, hfree⟩ :=
                        hflipPrefixes x hxOld
                      have hne : l' ≠ x := by
                        intro heq
                        subst x
                        exact hleftFresh hxOld
                      have hpathEq : pathAt tree' x = pathAt tree x := by
                        change pathAt { tree with pathLeft := pathLeft' } x = _
                        rw [hpathUpdate]
                        exact pathAt_set_ne tree l' x hne
                          ((l, r) :: pathAt tree l)
                      refine ⟨prefixMatching, ?_, hfree⟩
                      rw [hpathEq]
                      simpa using hprefix
                    · subst x
                      obtain ⟨prefixMatching, hprefix, hfree⟩ :=
                        hflipPrefixes l hl
                      have hrightPrefix :
                          rightMate prefixMatching r = some l' := by
                        rw [hprefix.rightMate_eq_of_fresh r hpathFresh, hm]
                      have hne : l ≠ l' := by
                        intro heq
                        subst l'
                        have hmateLeft :=
                          (hprefix.matching.2.2.1 l r).mpr hrightPrefix
                        rw [hfree] at hmateLeft
                        cases hmateLeft
                      have hmatching' := transferPair_preserves_matching
                        hprefix.matching hfree hrightPrefix hne hedgeBound
                      have hfree' :
                          leftMate (transferPair prefixMatching l l' r) l' = none := by
                        rw [leftMate_transferPair prefixMatching
                          hprefix.matching.1 l l' hne r l']
                        simp [hne.symm]
                      refine ⟨transferPair prefixMatching l l' r,
                        ?_, hfree'⟩
                      rw [hpathLeaf]
                      exact FlipPrefixSpec.step hprefix hfree hrightPrefix
                        hedgeBound hne hmatching'
                  have hOldBest : ∀ y, ¬ maskAt reachedRight'
                      (rightIndex y) = true →
                      BestMinimum C (leftMaskSet tree.reachedLeft) y
                        (bestArrayAt tree.best y) := by
                    intro y hy
                    have hyOld : ¬ rightReached tree y := by
                      intro hyReached
                      have hyOldBool :
                          maskAt tree.reachedRight (rightIndex y) = true := hyReached
                      have hnewReached :
                          maskAt reachedRight' (rightIndex y) = true := by
                        rw [hrightUpdate, maskAt_set! hrightIndex]
                        by_cases hEq : y = r
                        · subst y
                          simp
                        · have hidx : rightIndex r ≠ rightIndex y :=
                            fun he => hEq (rightIndex_injective he).symm
                          rw [if_neg hidx]
                          exact hyOldBool
                      exact hy hnewReached
                    exact hbest y hyOld
                  have hbestInvariantNew : BestInvariant C tree' := by
                    intro y hy
                    have hyMask : ¬ maskAt reachedRight'
                        (rightIndex y) = true := by
                      simpa [rightReached, tree'] using hy
                    have hnewMinimum := updateBestForLeft_all C reachedRight'
                      tree.best hbestSize l' hOldBest y hyMask
                    change BestMinimum C (leftMaskSet reachedLeft') y
                      (bestArrayAt best' y)
                    rw [hleftSet]
                    simpa [best'] using hnewMinimum
                  have hbestSize' : best'.size = p + q := by
                    calc
                      best'.size = tree.best.size :=
                        updateBestForLeft_size C reachedRight' l'
                          (rightVertices p q) tree.best
                      _ = p + q := hbestSize
                  have hInv' := matchedGrowthInvariant hInv hl hrFresh
                    hedgeBound hm hleftFresh reachedLeft' reachedRight' pathLeft'
                    best' hleftUpdate hrightUpdate hpathUpdate hbestSize'
                    hFlipPrefixNew hbestInvariantNew
                  have hrNotMem : r ∉ rightMaskSet tree.reachedRight := by
                    intro hrMem
                    exact hrFresh (Finset.mem_filter.mp hrMem).2
                  have hFuel' : fuel +
                      (rightMaskSet (p := p) (q := q) tree'.reachedRight).card =
                        p + q := by
                    rw [show tree'.reachedRight = reachedRight' by rfl,
                      hrightSet, Finset.card_insert_of_notMem hrNotMem]
                    omega
                  have hrec := ih tree' hInv' hFuel'
                  simp only [hm]
                  change GrowthOutcomeSpec C (limit : WithBot κ) none tree'
                    (growSteps C none (rightVertices p q) fuel tree').1.down
                  exact hrec
          | some t =>
              cases hcmp : decide ((t : WithBot κ) < cost) with
              | true =>
                  have hover : (t : WithBot κ) < cost :=
                    of_decide_eq_true hcmp
                  have hvalid := growth_hall_valid hInv hselected hover
                  simpa [GrowthOutcomeSpec, hcmp] using
                    (show ∃ u, some t = some u ∧
                        HallCertificateValid C u
                          ⟨tree.reachedLeft, tree.reachedRight⟩ from
                      ⟨t, rfl, hvalid⟩)
              | false =>
                  have hcostBound : cost ≤ (t : WithBot κ) :=
                    le_of_not_gt (of_decide_eq_false hcmp)
                  have hedgeBound : edgeWithin C (t : WithBot κ) l r :=
                    ⟨cost, hedgeSpec, hcostBound⟩
                  cases hm : rightMate tree.matching r with
                  | none =>
                      have hfreshPath : r ∉ (pathAt tree l).map Prod.snd := by
                        intro hmem
                        obtain ⟨e, he, heq⟩ := List.mem_map.mp hmem
                        have hreach := (hpathEdges l hl e he).2
                        exact hrFresh (by simpa [heq] using hreach)
                      obtain ⟨prefixMatching, hprefix, hfree⟩ :=
                        hflipPrefixes l hl
                      have hprefixFreeRight : rightMate prefixMatching r = none := by
                        rw [hprefix.rightMate_eq_of_fresh r hfreshPath, hm]
                      have htail : FlipPathSpec C (t : WithBot κ) l
                          prefixMatching [(l, r)] :=
                        FlipPathSpec.last hfree hprefixFreeRight hedgeBound
                      have hpathSpec := hprefix.appendFlipPath r [] htail
                      have hpathEq :
                          (@reversePath p q κ ((l, r) :: pathAt tree l) []).1.down =
                            (pathAt tree l).reverse ++ [(l, r)] := by
                        rw [reversePath_value_roundtrip, List.reverse_cons]
                      have hpathSpec' : FlipPathSpec C (t : WithBot κ)
                          tree.root tree.matching
                          (@reversePath p q κ ((l, r) :: pathAt tree l) []).1.down := by
                        rw [hpathEq]
                        simpa using hpathSpec
                      have hflipped := flipPath_spec hmatching hpathSpec'
                      have hsize := flipPath_adds_one hmatching hpathSpec'
                      simpa [GrowthOutcomeSpec, hcmp, hm] using
                        (show MatchingInvariant C (t : WithBot κ)
                            (@flipPath p q κ
                              (@reversePath p q κ ((l, r) :: pathAt tree l) []).1.down
                              tree.matching).1.down ∧
                          (∀ x, leftMatched
                              (@flipPath p q κ
                                (@reversePath p q κ ((l, r) :: pathAt tree l) []).1.down
                                tree.matching).1.down x ↔
                            leftMatched tree.matching x ∨ x = tree.root) ∧
                          matchingSize
                              (@flipPath p q κ
                                (@reversePath p q κ ((l, r) :: pathAt tree l) []).1.down
                                tree.matching).1.down =
                            matchingSize tree.matching + 1 from
                          ⟨hflipped.1, hflipped.2, hsize⟩)
                  | some l' =>
                      have hleftFresh := matched_mate_unreached hInv hrFresh hm
                      let reachedLeft' := tree.reachedLeft.set! (leftIndex l') true
                      let reachedRight' := tree.reachedRight.set! (rightIndex r) true
                      let pathLeft' := tree.pathLeft.set! (leftIndex l')
                        ((l, r) :: pathAt tree l)
                      let best' := (updateBestForLeft C reachedRight' tree.best l'
                        (rightVertices p q)).1
                      let tree' : GrowthState p q κ :=
                        { tree with
                          reachedLeft := reachedLeft'
                          reachedRight := reachedRight'
                          pathLeft := pathLeft'
                          best := best' }
                      have hleftIndex : leftIndex l' < tree.reachedLeft.size := by
                        have h := leftIndex_lt l'
                        omega
                      have hrightIndex : rightIndex r < tree.reachedRight.size := by
                        have h := rightIndex_lt r
                        omega
                      have hleftUpdate : reachedLeft' =
                          tree.reachedLeft.set! (leftIndex l') true := rfl
                      have hrightUpdate : reachedRight' =
                          tree.reachedRight.set! (rightIndex r) true := rfl
                      have hpathUpdate : pathLeft' = tree.pathLeft.set!
                          (leftIndex l') ((l, r) :: pathAt tree l) := rfl
                      have hleftSet : leftMaskSet (p := p) (q := q) reachedLeft' =
                          insert l' (leftMaskSet tree.reachedLeft) := by
                        rw [hleftUpdate]
                        exact leftMaskSet_set! tree.reachedLeft l' hleftIndex
                      have hrightSet : rightMaskSet (p := p) (q := q) reachedRight' =
                          insert r (rightMaskSet tree.reachedRight) := by
                        rw [hrightUpdate]
                        exact rightMaskSet_set! tree.reachedRight r hrightIndex
                      have hleftNew : ∀ x, leftReached tree' x ↔
                          leftReached tree x ∨ x = l' := by
                        intro x
                        change maskAt reachedLeft' (leftIndex x) = true ↔
                          maskAt tree.reachedLeft (leftIndex x) = true ∨ x = l'
                        rw [hleftUpdate, maskAt_set! hleftIndex]
                        by_cases hx : x = l'
                        · subst x
                          simp
                        · have hidx : leftIndex l' ≠ leftIndex x :=
                            fun he => hx (leftIndex_injective he).symm
                          simp [hx, hidx]
                      have hpathFresh : r ∉ (pathAt tree l).map Prod.snd := by
                        intro hmem
                        obtain ⟨e, he, heq⟩ := List.mem_map.mp hmem
                        have hreach := (hpathEdges l hl e he).2
                        exact hrFresh (by simpa [heq] using hreach)
                      have hpathLeaf : pathAt tree' l' =
                          (l, r) :: pathAt tree l := by
                        change pathAt { tree with pathLeft := pathLeft' } l' = _
                        rw [hpathUpdate]
                        exact pathAt_set_same tree l' hpathSize _
                      have hFlipPrefixNew : ∀ x, leftReached tree' x →
                          ∃ prefixMatching,
                            FlipPrefixSpec C (t : WithBot κ) tree.matching
                              tree.root x (pathAt tree' x) prefixMatching ∧
                              leftMate prefixMatching x = none := by
                        intro x hx
                        rcases (hleftNew x).mp hx with hxOld | hxNew
                        · obtain ⟨prefixMatching, hprefix, hfree⟩ :=
                            hflipPrefixes x hxOld
                          have hne : l' ≠ x := by
                            intro heq
                            subst x
                            exact hleftFresh hxOld
                          have hpathEq : pathAt tree' x = pathAt tree x := by
                            change pathAt { tree with pathLeft := pathLeft' } x = _
                            rw [hpathUpdate]
                            exact pathAt_set_ne tree l' x hne
                              ((l, r) :: pathAt tree l)
                          refine ⟨prefixMatching, ?_, hfree⟩
                          rw [hpathEq]
                          simpa using hprefix
                        · subst x
                          obtain ⟨prefixMatching, hprefix, hfree⟩ :=
                            hflipPrefixes l hl
                          have hrightPrefix :
                              rightMate prefixMatching r = some l' := by
                            rw [hprefix.rightMate_eq_of_fresh r hpathFresh, hm]
                          have hne : l ≠ l' := by
                            intro heq
                            subst l'
                            have hmateLeft :=
                              (hprefix.matching.2.2.1 l r).mpr hrightPrefix
                            rw [hfree] at hmateLeft
                            cases hmateLeft
                          have hmatching' := transferPair_preserves_matching
                            hprefix.matching hfree hrightPrefix hne hedgeBound
                          have hfree' :
                              leftMate (transferPair prefixMatching l l' r) l' = none := by
                            rw [leftMate_transferPair prefixMatching
                              hprefix.matching.1 l l' hne r l']
                            simp [hne.symm]
                          refine ⟨transferPair prefixMatching l l' r,
                            ?_, hfree'⟩
                          rw [hpathLeaf]
                          exact FlipPrefixSpec.step hprefix hfree hrightPrefix
                            hedgeBound hne hmatching'
                      have hOldBest : ∀ y, ¬ maskAt reachedRight'
                          (rightIndex y) = true →
                          BestMinimum C (leftMaskSet tree.reachedLeft) y
                            (bestArrayAt tree.best y) := by
                        intro y hy
                        have hyOld : ¬ rightReached tree y := by
                          intro hyReached
                          have hyOldBool :
                              maskAt tree.reachedRight (rightIndex y) = true := hyReached
                          have hnewReached :
                              maskAt reachedRight' (rightIndex y) = true := by
                            rw [hrightUpdate, maskAt_set! hrightIndex]
                            by_cases hEq : y = r
                            · subst y
                              simp
                            · have hidx : rightIndex r ≠ rightIndex y :=
                                fun he => hEq (rightIndex_injective he).symm
                              rw [if_neg hidx]
                              exact hyOldBool
                          exact hy hnewReached
                        exact hbest y hyOld
                      have hbestInvariantNew : BestInvariant C tree' := by
                        intro y hy
                        have hyMask : ¬ maskAt reachedRight'
                            (rightIndex y) = true := by
                          simpa [rightReached, tree'] using hy
                        have hnewMinimum := updateBestForLeft_all C reachedRight'
                          tree.best hbestSize l' hOldBest y hyMask
                        change BestMinimum C (leftMaskSet reachedLeft') y
                          (bestArrayAt best' y)
                        rw [hleftSet]
                        simpa [best'] using hnewMinimum
                      have hbestSize' : best'.size = p + q := by
                        calc
                          best'.size = tree.best.size :=
                            updateBestForLeft_size C reachedRight' l'
                              (rightVertices p q) tree.best
                          _ = p + q := hbestSize
                      have hInv' := matchedGrowthInvariant hInv hl hrFresh
                        hedgeBound hm hleftFresh reachedLeft' reachedRight' pathLeft'
                        best' hleftUpdate hrightUpdate hpathUpdate hbestSize'
                        hFlipPrefixNew hbestInvariantNew
                      have hrNotMem : r ∉ rightMaskSet tree.reachedRight := by
                        intro hrMem
                        exact hrFresh (Finset.mem_filter.mp hrMem).2
                      have hFuel' : fuel +
                          (rightMaskSet (p := p) (q := q) tree'.reachedRight).card =
                            p + q := by
                        rw [show tree'.reachedRight = reachedRight' by rfl,
                          hrightSet, Finset.card_insert_of_notMem hrNotMem]
                        omega
                      have hrec := ih tree' hInv' hFuel'
                      simp [hm, hcmp]
                      change GrowthOutcomeSpec C (t : WithBot κ) (some t) tree'
                        (growSteps C (some t) (rightVertices p q) fuel tree').1.down
                      exact hrec

private def growRoot {p q : ℕ} {κ : Type u} [LinearOrder κ]
    (C : CostTable p q κ) (threshold : Option κ)
    (rightVertices : List (Fin q ⊕ Fin p)) (root : Fin p ⊕ Fin q)
    (matching : MatchingState p q) :
    TickM κ (ULift.{u, 0} (GrowthOutcome p q)) := do
  let size := p + q
  let tree ← initializeGrowthTree C root matching
  growSteps C threshold rightVertices size tree

private theorem growRoot_value {p q : ℕ} {κ : Type u} [LinearOrder κ]
    (C : CostTable p q κ) (threshold : Option κ)
    (rights : List (Fin q ⊕ Fin p)) (root : Fin p ⊕ Fin q)
    (matching : MatchingState p q) :
    (growRoot C threshold rights root matching).1.down =
      (growSteps C threshold rights (p + q)
        (initializeGrowthTree C root matching).1).1.down := by
  simp [growRoot, tickM_fst_bind, tickM_fst_pure]

private theorem growRoot_spec {p q : ℕ} {κ : Type u}
    [LinearOrder κ] [DecidableLE κ] {C : CostTable p q κ}
    (threshold : Option κ) (limit : κ) (hperfect : Nonempty (PerfectMatching C limit))
    (root : Fin p ⊕ Fin q) (matching : MatchingState p q)
    (hmatching : MatchingInvariant C
      ((threshold.getD limit : κ) : WithBot κ) matching)
    (hroot : leftMate matching root = none) :
    GrowthOutcomeSpec C ((threshold.getD limit : κ) : WithBot κ)
      threshold (initializeGrowthTree C root matching).1
      (growRoot C threshold (rightVertices p q) root matching).1.down := by
  have hInv := initializeGrowthTree_invariant root matching hmatching hroot
  have hright : rightMaskSet (p := p) (q := q)
      (initializeGrowthTree C root matching).1.reachedRight = ∅ := by
    simp [initializeGrowthTree, rightMaskSet, maskAt, rightIndex_lt]
  have hfuel : p + q +
      (rightMaskSet (p := p) (q := q)
        (initializeGrowthTree C root matching).1.reachedRight).card = p + q := by
    simp [hright]
  have hspec := growSteps_spec threshold limit hperfect (p + q)
    (initializeGrowthTree C root matching).1 hInv hfuel
  simpa [growRoot_value] using hspec

private def AllMatched {p q : ℕ} (M : MatchingState p q)
    (vertices : List (Fin p ⊕ Fin q)) : Prop :=
  ∀ l, l ∈ vertices → leftMatched M l

private def GrowthCompletionSpec {p q : ℕ} {κ : Type u}
    [LinearOrder κ] [DecidableLE κ] (C : CostTable p q κ)
    (bound : WithBot κ) (threshold : Option κ)
    (processed todo : List (Fin p ⊕ Fin q)) :
    GrowthCompletion p q → Prop
  | .finished M =>
      MatchingInvariant C bound M ∧ AllMatched M (processed ++ todo)
  | .hall M H =>
      MatchingInvariant C bound M ∧ AllMatched M processed ∧
        ∃ t, threshold = some t ∧ HallCertificateValid C t H
  | .stalled _ => False

private def augmentAll {p q : ℕ} {κ : Type u} [LinearOrder κ]
    (C : CostTable p q κ) (threshold : Option κ)
    (leftVertices : List (Fin p ⊕ Fin q))
    (rightVertices : List (Fin q ⊕ Fin p)) :
    List (Fin p ⊕ Fin q) → MatchingState p q →
      TickM κ (ULift.{u, 0} (GrowthCompletion p q))
  | [], matching => pure (ULift.up (.finished matching))
  | root :: roots, matching => do
      tick
      let partner := (← readLeftPartner matching.left root).down
      match partner with
      | some _ => augmentAll C threshold leftVertices rightVertices roots matching
      | none => do
          let outcome := (← growRoot C threshold rightVertices root matching).down
          match outcome with
          | .augmented matching' =>
              augmentAll C threshold leftVertices rightVertices roots matching'
          | .hall certificate =>
              pure (ULift.up (.hall matching certificate))
          | .stalled matching' =>
              pure (ULift.up (.stalled matching'))

private theorem augmentAll_cons_value {p q : ℕ} {κ : Type u}
    [LinearOrder κ] (C : CostTable p q κ) (threshold : Option κ)
    (lefts : List (Fin p ⊕ Fin q)) (rights : List (Fin q ⊕ Fin p))
    (root : Fin p ⊕ Fin q) (roots : List (Fin p ⊕ Fin q))
    (matching : MatchingState p q) :
    (augmentAll C threshold lefts rights (root :: roots) matching).1.down =
      match leftMate matching root with
      | some _ => (augmentAll C threshold lefts rights roots matching).1.down
      | none =>
        match (growRoot C threshold rights root matching).1.down with
        | .augmented matching' =>
            (augmentAll C threshold lefts rights roots matching').1.down
        | .hall certificate => .hall matching certificate
        | .stalled matching' => .stalled matching' := by
  cases hpartner : leftMate matching root with
  | none =>
      change (matching.left[leftIndex root]?).getD none = none at hpartner
      cases htree : (growRoot C threshold rights root matching).1.down <;>
        simp [augmentAll, hpartner, htree, readLeftPartner,
          tickM_fst_bind, tickM_fst_pure]
  | some r =>
      change (matching.left[leftIndex root]?).getD none = some r at hpartner
      simp [augmentAll, hpartner, readLeftPartner,
        tickM_fst_bind, tickM_fst_pure]

private theorem GrowthCompletionSpec.dropProcessed {p q : ℕ} {κ : Type u}
    [LinearOrder κ] [DecidableLE κ] {C : CostTable p q κ}
    {bound : WithBot κ} {threshold : Option κ}
    {processed : List (Fin p ⊕ Fin q)} {root : Fin p ⊕ Fin q}
    {roots : List (Fin p ⊕ Fin q)} {outcome : GrowthCompletion p q}
    (h : GrowthCompletionSpec C bound threshold (processed ++ [root]) roots outcome) :
    GrowthCompletionSpec C bound threshold processed (root :: roots) outcome := by
  cases outcome with
  | finished M =>
      rcases h with ⟨hmatching, hmatched⟩
      exact ⟨hmatching, by simpa [List.append_assoc] using hmatched⟩
  | hall M H =>
      rcases h with ⟨hmatching, hmatched, hcertificate⟩
      refine ⟨hmatching, ?_, hcertificate⟩
      intro l hl
      exact hmatched l (List.mem_append.mpr (Or.inl hl))
  | stalled M => exact h.elim

private theorem augmentAll_spec {p q : ℕ} {κ : Type u}
    [LinearOrder κ] [DecidableLE κ] {C : CostTable p q κ}
    (threshold : Option κ) (limit : κ)
    (hperfect : Nonempty (PerfectMatching C limit)) :
    ∀ (todo processed : List (Fin p ⊕ Fin q)) (matching : MatchingState p q),
      MatchingInvariant C ((threshold.getD limit : κ) : WithBot κ) matching →
      AllMatched matching processed →
      GrowthCompletionSpec C ((threshold.getD limit : κ) : WithBot κ)
        threshold processed todo
        (augmentAll C threshold (leftVertices p q) (rightVertices p q)
          todo matching).1.down := by
  classical
  intro todo
  induction todo with
  | nil =>
      intro processed matching hmatching hprocessed
      simp only [augmentAll, tickM_fst_pure, GrowthCompletionSpec]
      exact ⟨hmatching, by simpa using hprocessed⟩
  | cons root roots ih =>
      intro processed matching hmatching hprocessed
      rw [augmentAll_cons_value]
      cases hpartner : leftMate matching root with
      | some r =>
          have hroot : leftMatched matching root := by
            simp [leftMatched, hpartner]
          have hprocessed' : AllMatched matching (processed ++ [root]) := by
            intro x hx
            rcases List.mem_append.mp hx with hmem | hmem
            · exact hprocessed x hmem
            · simp only [List.mem_singleton] at hmem
              subst x
              exact hroot
          have hrec := ih (processed ++ [root]) matching hmatching hprocessed'
          exact GrowthCompletionSpec.dropProcessed hrec
      | none =>
          have hrootFree : leftMate matching root = none := hpartner
          have hgrowth := growRoot_spec threshold limit hperfect root matching
            hmatching hrootFree
          cases hout : (growRoot C threshold (rightVertices p q)
              root matching).1.down with
          | augmented matching' =>
              have haug := hgrowth
              rw [hout] at haug
              rcases haug with ⟨hmatching', hpreserves, _⟩
              have hrootMatched : leftMatched matching' root := by
                have h := hpreserves root
                simpa [leftMatched] using h.mpr (Or.inr rfl)
              have hprocessed' : AllMatched matching' (processed ++ [root]) := by
                intro x hx
                rcases List.mem_append.mp hx with hmem | hmem
                · exact (hpreserves x).mpr (Or.inl (hprocessed x hmem))
                · simp only [List.mem_singleton] at hmem
                  subst x
                  exact hrootMatched
              have hrec := ih (processed ++ [root]) matching'
                hmatching' hprocessed'
              exact GrowthCompletionSpec.dropProcessed hrec
          | hall certificate =>
              have hhall := hgrowth
              rw [hout] at hhall
              rcases hhall with ⟨t, hthreshold, hvalid⟩
              exact ⟨by simpa [hthreshold] using hmatching, hprocessed,
                ⟨t, hthreshold, hvalid⟩⟩
          | stalled matching' =>
              have hstalled := hgrowth
              rw [hout] at hstalled
              exact hstalled.elim

private noncomputable def matchingPartner {p q : ℕ}
    (matching : MatchingState p q)
    (hall : ∀ l, leftMate matching l ≠ none)
    (x : Fin p ⊕ Fin q) : Fin q ⊕ Fin p :=
  Classical.choose (show ∃ y, leftMate matching x = some y from by
    cases h : leftMate matching x with
    | none => exact (hall x h).elim
    | some y => exact ⟨y, rfl⟩)

private theorem matchingPartner_spec {p q : ℕ}
    {matching : MatchingState p q}
    (hall : ∀ l, leftMate matching l ≠ none)
    (x : Fin p ⊕ Fin q) :
    leftMate matching x = some (matchingPartner matching hall x) :=
  Classical.choose_spec (show ∃ y, leftMate matching x = some y from by
    cases h : leftMate matching x with
    | none => exact (hall x h).elim
    | some y => exact ⟨y, rfl⟩)

private noncomputable def MatchingInvariant.toPerfect {p q : ℕ} {κ : Type u}
    [LinearOrder κ] {C : CostTable p q κ} {t : κ}
    {matching : MatchingState p q}
    (hinvariant : MatchingInvariant C (t : WithBot κ) matching)
    (hall : ∀ l, leftMate matching l ≠ none) : PerfectMatching C t := by
  classical
  let partner : (Fin p ⊕ Fin q) → (Fin q ⊕ Fin p) :=
    matchingPartner matching hall
  have hpartner (x : Fin p ⊕ Fin q) :
      leftMate matching x = some (partner x) := matchingPartner_spec hall x
  have hinjective : Function.Injective partner := by
    intro x y hxy
    have hx := (hinvariant.2.2.1 x (partner x)).mp (hpartner x)
    have hy := (hinvariant.2.2.1 y (partner y)).mp (hpartner y)
    have hsame : some x = some y := by
      calc
        some x = rightMate matching (partner x) := hx.symm
        _ = rightMate matching (partner y) := by rw [hxy]
        _ = some y := hy
    exact Option.some.inj hsame
  have hcard : Fintype.card (Fin p ⊕ Fin q) =
      Fintype.card (Fin q ⊕ Fin p) := by simp [Nat.add_comm]
  have hbijective : Function.Bijective partner :=
    (Fintype.bijective_iff_injective_and_card partner).2 ⟨hinjective, hcard⟩
  refine ⟨Equiv.ofBijective partner hbijective, ?_⟩
  intro x
  rcases hinvariant.2.2.2 x (partner x) (hpartner x) with ⟨cost, hcost, hle⟩
  exact (edgeAt_iff_edgeCostSpec C t x (partner x)).2 ⟨cost, hcost, hle⟩

private theorem augmentAll_full_spec {p q : ℕ} {κ : Type u}
    [LinearOrder κ] [DecidableLE κ] {C : CostTable p q κ} (limit : κ)
    (hperfect : Nonempty (PerfectMatching C limit)) :
    ∃ matching,
      (augmentAll C none (leftVertices p q) (rightVertices p q)
        (leftVertices p q) (emptyMatching (p := p) (q := q))).1.down =
          .finished matching ∧
      MatchingInvariant C (limit : WithBot κ) matching ∧
      ∀ l, leftMate matching l ≠ none := by
  have hspec := augmentAll_spec (C := C) none limit hperfect
    (leftVertices p q) [] (emptyMatching (p := p) (q := q))
    (emptyMatching_invariant C (limit : WithBot κ)) (by simp [AllMatched])
  cases hrun : (augmentAll C none (leftVertices p q) (rightVertices p q)
      (leftVertices p q) (emptyMatching (p := p) (q := q))).1.down with
  | finished matching =>
      have hfinished : MatchingInvariant C (limit : WithBot κ) matching ∧
          AllMatched matching (leftVertices p q) := by
        simpa [hrun, GrowthCompletionSpec] using hspec
      refine ⟨matching, rfl, hfinished.1, ?_⟩
      intro l
      exact hfinished.2 l (leftVertices_complete l)
  | hall matching certificate =>
      have hfalse : False := by simpa [hrun, GrowthCompletionSpec] using hspec
      exact hfalse.elim
  | stalled matching =>
      have hfalse : False := by simpa [hrun, GrowthCompletionSpec] using hspec
      exact hfalse.elim

private def mergeValue {κ : Type u} [LinearOrder κ] : Option κ → Option κ → Option κ
  | none, next => next
  | current, none => current
  | some old, some cost => some (if old < cost then cost else old)

private def costedEdgeValue {p q : ℕ} {κ : Type u} [LinearOrder κ]
    (C : CostTable p q κ) (matching : MatchingState p q)
    (l : Fin p ⊕ Fin q) : Option κ :=
  match leftMate matching l with
  | none => none
  | some r =>
    match (readEdgeCost C l r).1 with
    | some (.some cost) => some cost
    | _ => none

private def matchingValueFold {p q : ℕ} {κ : Type u} [LinearOrder κ]
    (C : CostTable p q κ) (matching : MatchingState p q) :
    List (Fin p ⊕ Fin q) → Option κ → Option κ
  | [], current => current
  | l :: rest, current =>
      matchingValueFold C matching rest
        (mergeValue current (costedEdgeValue C matching l))

private def matchingValueLoop {p q : ℕ} {κ : Type u} [LinearOrder κ]
    (C : CostTable p q κ) (matching : MatchingState p q) :
    List (Fin p ⊕ Fin q) → Option κ → TickM κ (Option κ)
  | [], current => (current, 0)
  | l :: rest, current =>
      match (matching.left[leftIndex l]?).getD none with
      | none =>
          let result := matchingValueLoop C matching rest current
          (result.1, result.2 + 2)
      | some r =>
          let edgeCost := readEdgeCost C l r
          match edgeCost.1 with
          | none =>
              let result := matchingValueLoop C matching rest current
              (result.1, result.2 + edgeCost.2 + 2)
          | some none =>
              let result := matchingValueLoop C matching rest current
              (result.1, result.2 + edgeCost.2 + 2)
          | some (some cost) =>
              let comparisons := match current with
                | none => 0
                | some _ => 1
              let result := matchingValueLoop C matching rest
                (mergeValue current (some cost))
              (result.1, result.2 + comparisons + edgeCost.2 + 2)

private theorem matchingValueLoop_fst {p q : ℕ} {κ : Type u}
    [LinearOrder κ] (C : CostTable p q κ) (matching : MatchingState p q)
    (vertices : List (Fin p ⊕ Fin q)) (current : Option κ) :
    (matchingValueLoop C matching vertices current).1 =
      matchingValueFold C matching vertices current := by
  induction vertices generalizing current with
  | nil => simp [matchingValueLoop, matchingValueFold]
  | cons l rest ih =>
      cases hpartner : (matching.left[leftIndex l]?).getD none with
      | none =>
          cases current <;>
            simp [matchingValueLoop, matchingValueFold, costedEdgeValue,
              leftMate, hpartner, ih, mergeValue]
      | some r =>
          cases hcost : (readEdgeCost C l r).1 with
          | none =>
              cases current <;>
                simp [matchingValueLoop, matchingValueFold, costedEdgeValue,
                  leftMate, hpartner, hcost, ih, mergeValue]
          | some cost =>
              cases cost with
              | bot =>
                  cases current <;>
                    simp [matchingValueLoop, matchingValueFold, costedEdgeValue,
                      leftMate, hpartner, hcost, ih, mergeValue]
              | coe cost =>
                  cases current with
                  | none =>
                      simp [matchingValueLoop, matchingValueFold, costedEdgeValue,
                        leftMate, hpartner, hcost, ih, mergeValue]
                  | some old =>
                      by_cases hlt : old < cost
                      · simp [matchingValueLoop, matchingValueFold, costedEdgeValue,
                          leftMate, hpartner, hcost, hlt, ih, mergeValue]
                      · simp [matchingValueLoop, matchingValueFold, costedEdgeValue,
                          leftMate, hpartner, hcost, hlt, ih, mergeValue]

private theorem mergeValue_left_bound {κ : Type u} [LinearOrder κ]
    {current next : Option κ} {cost : κ} (hcurrent : current = some cost) :
    ∃ value, mergeValue current next = some value ∧ cost ≤ value := by
  rw [hcurrent]
  cases next with
  | none => exact ⟨cost, by simp [mergeValue], le_rfl⟩
  | some nextCost =>
      by_cases hlt : cost < nextCost
      · exact ⟨nextCost, by simp [mergeValue, hlt], le_of_lt hlt⟩
      · exact ⟨cost, by simp [mergeValue, hlt], le_rfl⟩

private theorem mergeValue_right_bound {κ : Type u} [LinearOrder κ]
    {current next : Option κ} {cost : κ} (hnext : next = some cost) :
    ∃ value, mergeValue current next = some value ∧ cost ≤ value := by
  rw [hnext]
  cases current with
  | none => exact ⟨cost, by simp [mergeValue], le_rfl⟩
  | some old =>
      by_cases hlt : old < cost
      · exact ⟨cost, by simp [mergeValue, hlt], le_rfl⟩
      · exact ⟨old, by simp [mergeValue, hlt], le_of_not_gt hlt⟩

private theorem mergeValue_source {κ : Type u} [LinearOrder κ]
    {current next : Option κ} {value : κ}
    (h : mergeValue current next = some value) :
    current = some value ∨ next = some value := by
  cases current with
  | none =>
      cases next with
      | none => simp [mergeValue] at h
      | some nextCost =>
          simp only [mergeValue] at h
          have hv := Option.some.inj h
          subst value
          exact Or.inr rfl
  | some old =>
      cases next with
      | none =>
          simp only [mergeValue] at h
          have hv := Option.some.inj h
          subst value
          exact Or.inl rfl
      | some nextCost =>
          by_cases hlt : old < nextCost
          · simp only [mergeValue, if_pos hlt] at h
            have hv := Option.some.inj h
            subst value
            exact Or.inr rfl
          · simp only [mergeValue, if_neg hlt] at h
            have hv := Option.some.inj h
            subst value
            exact Or.inl rfl

private theorem matchingValueFold_summary {p q : ℕ} {κ : Type u}
    [LinearOrder κ] (C : CostTable p q κ) (matching : MatchingState p q)
    (vertices : List (Fin p ⊕ Fin q)) (current : Option κ) :
    (∀ cost, current = some cost →
      ∃ value, matchingValueFold C matching vertices current = some value ∧
        cost ≤ value) ∧
    (∀ l, l ∈ vertices → ∀ cost, costedEdgeValue C matching l = some cost →
      ∃ value, matchingValueFold C matching vertices current = some value ∧
        cost ≤ value) ∧
    (∀ value, matchingValueFold C matching vertices current = some value →
      current = some value ∨
        ∃ l, l ∈ vertices ∧ costedEdgeValue C matching l = some value) := by
  induction vertices generalizing current with
  | nil =>
      simp only [matchingValueFold]
      refine ⟨?_, ?_, ?_⟩
      · intro cost hcost
        exact ⟨cost, hcost, le_rfl⟩
      · intro l hl cost hcost
        simp at hl
      · intro value hvalue
        exact Or.inl hvalue
  | cons l rest ih =>
      simp only [matchingValueFold]
      have hrec := ih (current :=
        mergeValue current (costedEdgeValue C matching l))
      rcases hrec with ⟨hcurrent, hrest, hsource⟩
      refine ⟨?_, ?_, ?_⟩
      · intro cost hcost
        obtain ⟨middle, hmerge, hle⟩ := mergeValue_left_bound hcost
        obtain ⟨value, hvalue, hmiddle⟩ := hcurrent middle hmerge
        exact ⟨value, hvalue, hle.trans hmiddle⟩
      · intro x hx cost hcost
        rcases List.mem_cons.mp hx with hhead | htail
        · cases hhead
          obtain ⟨middle, hmerge, hle⟩ :=
            mergeValue_right_bound hcost
          obtain ⟨value, hvalue, hmiddle⟩ := hcurrent middle hmerge
          exact ⟨value, hvalue, hle.trans hmiddle⟩
        · exact hrest x htail cost hcost
      · intro value hvalue
        rcases hsource value hvalue with hmerge | ⟨x, hx, hcost⟩
        · rcases mergeValue_source hmerge with hcurrent | hhead
          · exact Or.inl hcurrent
          · exact Or.inr ⟨l, List.mem_cons_self, hhead⟩
        · exact Or.inr ⟨x, List.mem_cons_of_mem l hx, hcost⟩

private def matchingValue {p q : ℕ} {κ : Type u} [LinearOrder κ]
    [Zero κ] (C : CostTable p q κ) (leftVertices : List (Fin p ⊕ Fin q))
    (matching : MatchingState p q) : TickM κ κ := do
  let maximumCost ← matchingValueLoop C matching leftVertices none
  return maximumCost.getD 0

private theorem matchingValue_fst_eq_fold {p q : ℕ} {κ : Type u}
    [LinearOrder κ] [Zero κ] (C : CostTable p q κ)
    (vertices : List (Fin p ⊕ Fin q)) (matching : MatchingState p q) :
    (matchingValue C vertices matching).1 =
      (matchingValueFold C matching vertices none).getD 0 := by
  simp [matchingValue, matchingValueLoop_fst, tickM_fst_bind, tickM_fst_pure]

private theorem costedEdgeValue_spec {p q : ℕ} {κ : Type u}
    [LinearOrder κ] (C : CostTable p q κ) (matching : MatchingState p q)
    {l : Fin p ⊕ Fin q} {cost : κ}
    (h : costedEdgeValue C matching l = some cost) :
    ∃ r, leftMate matching l = some r ∧
      edgeCostSpec C l r = some (cost : WithBot κ) := by
  unfold costedEdgeValue at h
  cases hpartner : leftMate matching l with
  | none => simp [hpartner] at h
  | some r =>
      simp only [hpartner, readEdgeCost_fst] at h
      cases hcost : edgeCostSpec C l r with
      | none => simp [hcost] at h
      | some value =>
          cases value with
          | bot => simp [hcost] at h
          | coe actual =>
              have hactual : actual = cost := by
                simpa [hcost] using h
              subst cost
              exact ⟨r, rfl, hcost⟩

private theorem costedEdgeValue_mem_thresholdList {p q : ℕ} {κ : Type u}
    [LinearOrder κ] [Zero κ] (C : CostTable p q κ)
    (matching : MatchingState p q)
    {l : Fin p ⊕ Fin q} {cost : κ}
    (h : costedEdgeValue C matching l = some cost) : cost ∈ C.thresholdList := by
  obtain ⟨r, _, hedge⟩ := costedEdgeValue_spec C matching h
  cases l with
  | inl i =>
      cases r with
      | inl j =>
          have hcost : C.pairCost i j = cost := by
            exact WithBot.coe_injective (Option.some.inj hedge)
          subst cost
          exact CostTable.pairCost_mem_thresholdList C i j
      | inr i' =>
          have hindex : i = i' := by
            by_contra hne
            simp [edgeCostSpec, hne] at hedge
          subst i'
          have hcost : C.leftDeletionCost i = cost := by
            exact WithBot.coe_injective (Option.some.inj (by simpa [edgeCostSpec] using hedge))
          subst cost
          exact CostTable.leftDeletionCost_mem_thresholdList C i
  | inr j =>
      cases r with
      | inl j' =>
          have hindex : j = j' := by
            by_contra hne
            simp [edgeCostSpec, hne] at hedge
          subst j'
          have hcost : C.rightDeletionCost j = cost := by
            exact WithBot.coe_injective (Option.some.inj (by simpa [edgeCostSpec] using hedge))
          subst cost
          exact CostTable.rightDeletionCost_mem_thresholdList C j
      | inr i => simp [edgeCostSpec] at hedge

private theorem mergeValue_le_bound {κ : Type u} [LinearOrder κ]
    {current next : Option κ} {bound : κ}
    (hcurrent : ∀ c, current = some c → c ≤ bound)
    (hnext : ∀ c, next = some c → c ≤ bound)
    {value : κ} (hmerge : mergeValue current next = some value) :
    value ≤ bound := by
  cases hcurrent' : current with
  | none =>
      cases hnext' : next with
      | none => simp [mergeValue, hcurrent', hnext'] at hmerge
      | some c =>
          have hvalue : c = value := by
            simpa [mergeValue, hcurrent', hnext'] using hmerge
          subst value
          exact hnext c hnext'
  | some old =>
      cases hnext' : next with
      | none =>
          have hvalue : old = value := by
            simpa [mergeValue, hcurrent', hnext'] using hmerge
          subst value
          exact hcurrent old hcurrent'
      | some cost =>
          by_cases hlt : old < cost
          · have hvalue : cost = value := by
              simpa [mergeValue, hcurrent', hnext', hlt] using hmerge
            subst value
            exact hnext cost hnext'
          · have hvalue : old = value := by
              simpa [mergeValue, hcurrent', hnext', hlt] using hmerge
            subst value
            exact hcurrent old hcurrent'

private theorem matchingValueFold_le {p q : ℕ} {κ : Type u}
    [LinearOrder κ] (C : CostTable p q κ) (matching : MatchingState p q)
    (vertices : List (Fin p ⊕ Fin q)) (current : Option κ) (bound : κ)
    (hcurrent : ∀ cost, current = some cost → cost ≤ bound)
    (hedge : ∀ l, l ∈ vertices → ∀ cost,
      costedEdgeValue C matching l = some cost → cost ≤ bound) :
    ∀ value, matchingValueFold C matching vertices current = some value →
      value ≤ bound := by
  induction vertices generalizing current with
  | nil =>
      intro value hvalue
      simpa [matchingValueFold] using hcurrent value hvalue
  | cons l rest ih =>
      intro value hvalue
      apply ih (current := mergeValue current (costedEdgeValue C matching l))
      · intro cost hcost
        exact mergeValue_le_bound hcurrent
          (hedge l List.mem_cons_self) hcost
      · intro x hx cost hcost
        exact hedge x (List.mem_cons_of_mem l hx) cost hcost
      · simpa [matchingValueFold] using hvalue

private theorem MatchingInvariant.exists_costedEdgeValue {p q : ℕ} {κ : Type u}
    [LinearOrder κ] {C : CostTable p q κ} {bound : WithBot κ}
    {matching : MatchingState p q}
    (hinvariant : MatchingInvariant C bound matching)
    (hall : ∀ l, leftMate matching l ≠ none) (hnonempty : p + q ≠ 0) :
    ∃ l cost, l ∈ leftVertices p q ∧
      costedEdgeValue C matching l = some cost := by
  by_cases hp : p = 0
  · have hq : q ≠ 0 := by omega
    let j : Fin q := ⟨0, Nat.pos_of_ne_zero hq⟩
    let l : Fin p ⊕ Fin q := .inr j
    have hl : l ∈ leftVertices p q := leftVertices_complete l
    cases hmate : leftMate matching l with
    | none => exact (hall l hmate).elim
    | some r =>
        cases r with
        | inl j' =>
            have hvalid := hinvariant.2.2.2 l (.inl j') hmate
            rcases hvalid with ⟨edgeCost, hedge, _⟩
            have hindex : j = j' := by
              by_contra hne
              change (if j = j' then some (C.rightDeletionCost j : WithBot κ)
                else none) = some edgeCost at hedge
              simp [hne] at hedge
            subst j'
            refine ⟨l, C.rightDeletionCost j, hl, ?_⟩
            simp [costedEdgeValue, hmate, readEdgeCost_fst, edgeCostSpec, l]
        | inr i => exact Fin.elim0 (hp ▸ i)
  · have hpPos : 0 < p := Nat.pos_of_ne_zero hp
    let i : Fin p := ⟨0, hpPos⟩
    let l : Fin p ⊕ Fin q := .inl i
    have hl : l ∈ leftVertices p q := leftVertices_complete l
    cases hmate : leftMate matching l with
    | none => exact (hall l hmate).elim
    | some r =>
        cases r with
        | inl j =>
            refine ⟨l, C.pairCost i j, hl, ?_⟩
            simp [costedEdgeValue, hmate, readEdgeCost_fst, edgeCostSpec, l]
        | inr i' =>
            have hvalid := hinvariant.2.2.2 l (.inr i') hmate
            rcases hvalid with ⟨edgeCost, hedge, _⟩
            have hindex : i = i' := by
              by_contra hne
              change (if i = i' then some (C.leftDeletionCost i : WithBot κ)
                else none) = some edgeCost at hedge
              simp [hne] at hedge
            subst i'
            refine ⟨l, C.leftDeletionCost i, hl, ?_⟩
            simp [costedEdgeValue, hmate, readEdgeCost_fst, edgeCostSpec, l]

private theorem MatchingInvariant.matchingValue_le {p q : ℕ} {κ : Type u}
    [LinearOrder κ] [Zero κ] {C : CostTable p q κ} {bound : κ}
    {matching : MatchingState p q}
    (hinvariant : MatchingInvariant C (bound : WithBot κ) matching)
    (hall : ∀ l, leftMate matching l ≠ none) (hnonempty : p + q ≠ 0) :
    (matchingValue C (leftVertices p q) matching).1 ≤ bound := by
  obtain ⟨l, cost, hl, hcosted⟩ :=
    MatchingInvariant.exists_costedEdgeValue hinvariant hall hnonempty
  obtain ⟨value, hfold, _⟩ :=
    (matchingValueFold_summary C matching (leftVertices p q) none).2.1
      l hl cost hcosted
  have hedgeBound : ∀ x, x ∈ leftVertices p q → ∀ c,
      costedEdgeValue C matching x = some c → c ≤ bound := by
    intro x hx c hcost
    obtain ⟨r, hleft, hedge⟩ := costedEdgeValue_spec C matching hcost
    obtain ⟨edgeCost, hedge', hle⟩ := hinvariant.2.2.2 x r hleft
    have hsame : edgeCost = (c : WithBot κ) :=
      Option.some.inj (hedge'.symm.trans hedge)
    rw [hsame] at hle
    exact WithBot.coe_le_coe.mp hle
  have hvalueBound := matchingValueFold_le C matching (leftVertices p q)
    none bound (by intro c hc; cases hc) hedgeBound value hfold
  have hvalue : (matchingValue C (leftVertices p q) matching).1 = value := by
    rw [matchingValue_fst_eq_fold, hfold]
    rfl
  rw [hvalue]
  exact hvalueBound

private theorem MatchingInvariant.at_matchingValue {p q : ℕ} {κ : Type u}
    [LinearOrder κ] [Zero κ] {C : CostTable p q κ} {limit : κ}
    {matching : MatchingState p q}
    (hinvariant : MatchingInvariant C (limit : WithBot κ) matching)
    :
    MatchingInvariant C ((matchingValue C (leftVertices p q) matching).1 : WithBot κ)
      matching := by
  refine ⟨hinvariant.1, hinvariant.2.1, hinvariant.2.2.1, ?_⟩
  intro l r hleft
  rcases hinvariant.2.2.2 l r hleft with ⟨edgeCost, hedge, _⟩
  cases edgeCost with
  | bot =>
      exact ⟨⊥, hedge, bot_le⟩
  | coe cost =>
      have hcosted : costedEdgeValue C matching l = some cost := by
        unfold costedEdgeValue
        simp only [hleft, readEdgeCost_fst, hedge]
      obtain ⟨value, hfold, hle⟩ :=
        (matchingValueFold_summary C matching (leftVertices p q) none).2.1
          l (leftVertices_complete l) cost hcosted
      have hvalue : (matchingValue C (leftVertices p q) matching).1 = value := by
        rw [matchingValue_fst_eq_fold, hfold]
        rfl
      refine ⟨cost, hedge, ?_⟩
      change (cost : WithBot κ) ≤
        ((matchingValue C (leftVertices p q) matching).1 : WithBot κ)
      rw [hvalue]
      exact WithBot.coe_le_coe.mpr hle

private def packageOutput {p q : ℕ} {κ : Type u} [LinearOrder κ]
    (C : CostTable p q κ) (threshold : Option κ)
    (result : TreeGrowthResult p q κ)
    (decision : ∀ t, TreeGrowthDecision C t) : TreeGrowthOutput C threshold := by
  cases threshold with
  | none => exact result
  | some t => exact decision t

private def runTreeGrowthM {p q : ℕ} {κ : Type u} [LinearOrder κ] [Zero κ]
    (C : CostTable p q κ) (threshold : Option κ) :
    TickM κ (TreeGrowthOutput C threshold) := do
  let size := p + q
  tickN size
  let lefts := leftVertices p q
  tickN size
  let rights := rightVertices p q
  tickN size
  let leftPartner := Array.replicate size none
  tickN size
  let rightMate := Array.replicate size none
  let initial : MatchingState p q := ⟨leftPartner, rightMate⟩
  let completion := (← augmentAll C threshold lefts rights lefts initial).down
  let matching := match completion with
    | .finished m => m
    | .hall m _ => m
    | .stalled m => m
  let value ← matchingValue C lefts matching
  let result : TreeGrowthResult p q κ := ⟨matching.left, value⟩
  let decision : ∀ t, TreeGrowthDecision C t := fun _t =>
    match completion with
    | .hall _ certificate => .hall certificate
    | .finished _ => .perfect result
    | .stalled _ => .perfect result
  return packageOutput C threshold result decision

/-- Run one counted tree-growth implementation, optionally stopping at a threshold. -/
def treeGrowthCounted {p q : ℕ} {κ : Type u} [LinearOrder κ] [Zero κ]
    (C : CostTable p q κ) (threshold : Option κ) :
    TreeGrowthOutput C threshold × ℕ :=
  runTreeGrowthM C threshold

/-- Uncounted view of the full tree-growth result, definitionally the counted result's first projection. -/
def treeGrowth {p q : ℕ} {κ : Type u} [LinearOrder κ] [Zero κ]
    (C : CostTable p q κ) : TreeGrowthResult p q κ :=
  (treeGrowthCounted C none).1

/-- Uncounted threshold decision, definitionally the counted result's first projection. -/
def treeGrowthDecision {p q : ℕ} {κ : Type u} [LinearOrder κ] [Zero κ]
    (C : CostTable p q κ) (t : κ) : TreeGrowthDecision C t :=
  (treeGrowthCounted C (some t)).1

private theorem treeGrowth_full_state {p q : ℕ} {κ : Type u}
    [LinearOrder κ] [Zero κ] [DecidableLE κ] (C : CostTable p q κ) :
    ∃ limit matching,
      C.leastFeasibleThreshold = some limit ∧
      treeGrowth C =
        ({ partner := matching.left,
           value := (matchingValue C (leftVertices p q) matching).1 } :
          TreeGrowthResult p q κ) ∧
      MatchingInvariant C (limit : WithBot κ) matching ∧
      ∀ l, leftMate matching l ≠ none := by
  obtain ⟨limit, hlimit⟩ := C.leastFeasibleThreshold_exists
  rcases C.leastFeasibleThreshold_spec hlimit with ⟨_, hperfect, _⟩
  obtain ⟨matching, hrun, hinvariant, hall⟩ :=
    augmentAll_full_spec limit hperfect
  have hrun' := hrun
  simp only [emptyMatching] at hrun'
  refine ⟨limit, matching, hlimit, ?_, hinvariant, hall⟩
  simp [treeGrowth, treeGrowthCounted, runTreeGrowthM, packageOutput,
    emptyMatching, hrun', tickM_fst_bind, tickM_fst_pure] <;> rfl

/-- Interpret the stored partner array as the optional assignment checked by `Graph`. -/
def TreeGrowthResult.candidate {p q : ℕ} {κ : Type u}
    (M : TreeGrowthResult p q κ) :
    (Fin p ⊕ Fin q) → Option (Fin q ⊕ Fin p) := fun x =>
  (M.partner[leftIndex x]?).getD none

/-- Check a stored tree-growth partner map at a supplied threshold. -/
def treeGrowthMatchingCheck {p q : ℕ} {κ : Type u} [LinearOrder κ]
    [DecidableLE κ] (C : CostTable p q κ) (t : κ)
    (M : TreeGrowthResult p q κ) : Bool :=
  perfectMatchingCheck C t M.candidate

theorem treeGrowthMatchingCheck_eq_true_iff {p q : ℕ} {κ : Type u}
    [LinearOrder κ] [DecidableLE κ] (C : CostTable p q κ) (t : κ)
    (M : TreeGrowthResult p q κ) :
    treeGrowthMatchingCheck C t M = true ↔
      ∃ P : PerfectMatching C t,
        ∀ x, M.candidate x = some (P.partner x) := by
  exact perfectMatchingCheck_eq_true_iff C t M.candidate

/-- The unrestricted run returns a perfect matching at its reported value. -/
theorem treeGrowth_correct {p q : ℕ} {κ : Type u}
    [LinearOrder κ] [Zero κ] [DecidableLE κ] (C : CostTable p q κ) :
    treeGrowthMatchingCheck C (treeGrowth C).value (treeGrowth C) = true := by
  obtain ⟨_, matching, _, hresult, hinvariant, hall⟩ := treeGrowth_full_state C
  rw [hresult]
  let valueInvariant := hinvariant.at_matchingValue
  let perfect := valueInvariant.toPerfect hall
  have hpartner : ∀ x, leftMate matching x = some (perfect.partner x) := by
    intro x
    change leftMate matching x = some (matchingPartner matching hall x)
    exact matchingPartner_spec hall x
  apply (treeGrowthMatchingCheck_eq_true_iff C _ _).2
  refine ⟨perfect, ?_⟩
  intro x
  simpa [TreeGrowthResult.candidate, leftMate] using hpartner x

/-- The tree-growth value is the least threshold admitting a perfect dummy matching. -/
theorem treeGrowth_value_eq_leastFeasibleThreshold {p q : ℕ} {κ : Type u}
    [LinearOrder κ] [Zero κ] (C : CostTable p q κ) :
    C.leastFeasibleThreshold = some (treeGrowth C).value := by
  classical
  obtain ⟨limit, matching, hlimit, hresult, hinvariant, hall⟩ :=
    treeGrowth_full_state C
  have hvalueDef : (treeGrowth C).value =
      (matchingValue C (leftVertices p q) matching).1 := by
    rw [hresult]
  by_cases hempty : p + q = 0
  · have hp : p = 0 := by omega
    have hq : q = 0 := by omega
    have hvalueZero : (treeGrowth C).value = 0 := by
      rw [hresult, matchingValue_fst_eq_fold]
      subst p
      subst q
      rfl
    have hlist : C.thresholdList = [0] := by
      subst p
      subst q
      rfl
    have hlimitZero : limit = 0 := by
      have hmem := (C.leastFeasibleThreshold_spec hlimit).1
      rw [hlist] at hmem
      simpa using hmem
    rw [hlimit, hvalueZero]
    exact congrArg some hlimitZero
  · have hupper : (treeGrowth C).value ≤ limit := by
      rw [hvalueDef]
      exact hinvariant.matchingValue_le hall hempty
    obtain ⟨l, cost, hl, hcosted⟩ :=
      MatchingInvariant.exists_costedEdgeValue hinvariant hall hempty
    obtain ⟨foldValue, hfold, _⟩ :=
      (matchingValueFold_summary C matching (leftVertices p q) none).2.1
        l hl cost hcosted
    have hvalueFold :
        (matchingValue C (leftVertices p q) matching).1 = foldValue := by
      rw [matchingValue_fst_eq_fold, hfold]
      rfl
    have hfoldCosted :=
      (matchingValueFold_summary C matching (leftVertices p q) none).2.2
        foldValue hfold
    have hfoldMem : foldValue ∈ C.thresholdList := by
      rcases hfoldCosted with hnone | ⟨x, hx, hcost⟩
      · cases hnone
      · exact costedEdgeValue_mem_thresholdList C matching hcost
    have hmemMatching :
        (matchingValue C (leftVertices p q) matching).1 ∈ C.thresholdList := by
      rw [hvalueFold]
      exact hfoldMem
    let valueInvariant := hinvariant.at_matchingValue
    let perfect := valueInvariant.toPerfect hall
    have hperfect :
        Nonempty (PerfectMatching C ((matchingValue C (leftVertices p q) matching).1)) :=
      ⟨perfect⟩
    have hlower : limit ≤ (treeGrowth C).value := by
      rw [hvalueDef]
      exact (C.leastFeasibleThreshold_spec hlimit).2.2 _ hmemMatching hperfect
    have hvalueEq : (treeGrowth C).value = limit := le_antisymm hupper hlower
    rw [hlimit, hvalueEq]

/-- Check the reached-set Hall obstruction returned by a threshold run. -/
def hallCertificateCheck {p q : ℕ} {κ : Type u} [LinearOrder κ]
    [DecidableLE κ] (C : CostTable p q κ) (t : κ)
    (H : HallCertificate p q) : Bool :=
  decide (
    H.leftReached.size = p + q ∧
    H.rightReached.size = p + q ∧
    (rightVertices p q).countP (fun r => hallReachedRight H r = true) <
      (leftVertices p q).countP (fun l => hallReachedLeft H l = true) ∧
    ∀ l, hallReachedLeft H l = true →
      ∀ r, edgeAtBool C t l r = true → hallReachedRight H r = true)

theorem hallCertificateCheck_sound {p q : ℕ} {κ : Type u}
    [LinearOrder κ] [DecidableLE κ] (C : CostTable p q κ) (t : κ)
    (H : HallCertificate p q) :
    hallCertificateCheck C t H = true → ¬ Nonempty (PerfectMatching C t) := by
  classical
  intro hcheck
  unfold hallCertificateCheck at hcheck
  rw [decide_eq_true_eq] at hcheck
  rcases hcheck with ⟨_, _, hcard, hneighbors⟩
  let S : Finset (Fin p ⊕ Fin q) :=
    (leftVertices p q).toFinset.filter fun l => hallReachedLeft H l = true
  let Rset : Finset (Fin q ⊕ Fin p) :=
    (rightVertices p q).toFinset.filter fun r => hallReachedRight H r = true
  have hScard : S.card =
      (leftVertices p q).countP (fun l => hallReachedLeft H l = true) := by
    dsimp [S]
    exact (leftVertices_nodup p q).card_eq_countP
  have hRcard : Rset.card =
      (rightVertices p q).countP (fun r => hallReachedRight H r = true) := by
    dsimp [Rset]
    exact (rightVertices_nodup p q).card_eq_countP
  have hsmall : Rset.card < S.card := by
    rw [hRcard, hScard]
    exact hcard
  have hneighborSet : ∀ l ∈ S, ∀ r, C.edgeAt t l r → r ∈ Rset := by
    intro l hl r hedge
    have hlReached : hallReachedLeft H l = true := (Finset.mem_filter.mp hl).2
    have hrReached := hneighbors l hlReached r
      ((edgeAtBool_eq_true_iff C t l r).2 hedge)
    have hrMem : r ∈ (rightVertices p q).toFinset := by
      cases r with
      | inl j => simp [rightVertices]
      | inr i => simp [rightVertices]
    exact Finset.mem_filter.mpr ⟨hrMem, hrReached⟩
  intro hperfect
  rcases hperfect with ⟨P⟩
  exact noPerfectMatching_of_small_neighborSet (C.edgeAt t) S Rset hsmall
    hneighborSet ⟨P.partner, P.edge⟩

private theorem hallCertificateCheck_of_valid {p q : ℕ} {κ : Type u}
    [LinearOrder κ] [DecidableLE κ] (C : CostTable p q κ) (t : κ)
    (H : HallCertificate p q)
    (hvalid : HallCertificateValid C t H) :
    hallCertificateCheck C t H = true := by
  unfold hallCertificateCheck
  exact decide_eq_true hvalid

/-- Every threshold run returns a checked matching or a checked Hall obstruction.

At the zero-size table the required value is zero, while the empty graph is perfect at
negative thresholds; the matching branch therefore allows `p + q = 0` when its value
exceeds the supplied threshold.
-/
theorem treeGrowthDecision_correct {p q : ℕ} {κ : Type u}
    [LinearOrder κ] [Zero κ] [DecidableLE κ]
    (C : CostTable p q κ) (t : κ) :
    match treeGrowthDecision C t with
    | .perfect M =>
        treeGrowthMatchingCheck C t M = true ∧
          (M.value ≤ t ∨ p + q = 0)
    | .hall H =>
        hallCertificateCheck C t H = true ∧
          ¬ Nonempty (PerfectMatching C t) := by
  classical
  obtain ⟨limit, hlimit⟩ := C.leastFeasibleThreshold_exists
  rcases C.leastFeasibleThreshold_spec hlimit with ⟨_, hperfect, _⟩
  let completion : GrowthCompletion p q :=
    (augmentAll C (some t) (leftVertices p q) (rightVertices p q)
      (leftVertices p q) (emptyMatching (p := p) (q := q))).1.down
  have hspec := augmentAll_spec (C := C) (some t) limit hperfect
    (leftVertices p q) [] (emptyMatching (p := p) (q := q))
    (emptyMatching_invariant C (t : WithBot κ)) (by simp [AllMatched])
  cases hcompletion : completion with
  | finished matching =>
      have hcompletionRun :
          (augmentAll C (some t) (leftVertices p q) (rightVertices p q)
            (leftVertices p q) (emptyMatching (p := p) (q := q))).1.down =
              .finished matching := by
        simpa [completion] using hcompletion
      have hcompletionRun' := hcompletionRun
      simp only [emptyMatching] at hcompletionRun'
      have hfinished :
          MatchingInvariant C (t : WithBot κ) matching ∧
            AllMatched matching (leftVertices p q) := by
        simpa [completion, hcompletion, GrowthCompletionSpec] using hspec
      have hall : ∀ l, leftMate matching l ≠ none := by
        intro l
        have hmatched := hfinished.2 l (leftVertices_complete l)
        simpa [leftMatched] using hmatched
      let result : TreeGrowthResult p q κ :=
        ⟨matching.left, (matchingValue C (leftVertices p q) matching).1⟩
      let perfect := hfinished.1.toPerfect hall
      have hpartner : ∀ x, leftMate matching x = some (perfect.partner x) := by
        intro x
        change leftMate matching x = some (matchingPartner matching hall x)
        exact matchingPartner_spec hall x
      have hcheck : treeGrowthMatchingCheck C t result = true := by
        apply (treeGrowthMatchingCheck_eq_true_iff C t result).2
        refine ⟨perfect, ?_⟩
        intro x
        simpa [TreeGrowthResult.candidate, leftMate, result] using hpartner x
      have hvalue : result.value ≤ t ∨ p + q = 0 := by
        by_cases hempty : p + q = 0
        · exact Or.inr hempty
        · exact Or.inl (by simpa [result] using
            hfinished.1.matchingValue_le hall hempty)
      have hdecision : treeGrowthDecision C t = .perfect result := by
        simp [treeGrowthDecision, treeGrowthCounted, runTreeGrowthM,
          packageOutput, emptyMatching, hcompletionRun', result,
          tickM_fst_bind, tickM_fst_pure] <;> rfl
      rw [hdecision]
      exact ⟨hcheck, hvalue⟩
  | hall matching certificate =>
      have hcompletionRun :
          (augmentAll C (some t) (leftVertices p q) (rightVertices p q)
            (leftVertices p q) (emptyMatching (p := p) (q := q))).1.down =
              .hall matching certificate := by
        simpa [completion] using hcompletion
      have hcompletionRun' := hcompletionRun
      simp only [emptyMatching] at hcompletionRun'
      have hhall :
          MatchingInvariant C (t : WithBot κ) matching ∧
            AllMatched matching [] ∧
            ∃ threshold, some t = some threshold ∧
              HallCertificateValid C threshold certificate := by
        simpa [completion, hcompletion, GrowthCompletionSpec] using hspec
      rcases hhall with ⟨_, _, ⟨threshold, hthreshold, hvalid⟩⟩
      have hthreshold' : threshold = t := (Option.some.inj hthreshold).symm
      subst threshold
      have hcheck := hallCertificateCheck_of_valid C t certificate hvalid
      have hno := hallCertificateCheck_sound C t certificate hcheck
      have hdecision : treeGrowthDecision C t = .hall certificate := by
        simp [treeGrowthDecision, treeGrowthCounted, runTreeGrowthM,
          packageOutput, emptyMatching, hcompletionRun',
          tickM_fst_bind, tickM_fst_pure] <;> rfl
      rw [hdecision]
      exact ⟨hcheck, hno⟩
  | stalled matching =>
      have hfalse : False := by
        simpa [completion, hcompletion, GrowthCompletionSpec] using hspec
      exact hfalse.elim

end TDA.Persistence.ThresholdMatching
