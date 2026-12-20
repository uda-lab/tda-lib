import TDA.Persistence.ThresholdMatching.TreeGrowth.GrowthStep

set_option autoImplicit false

namespace TDA.Persistence.ThresholdMatching

universe u v

/-!
# Counted threshold-free tree growth for dummy matching graphs

Each executable run returns its result and operation counter from one implementation. One tick
is charged for each loop iteration and cost comparison. Every `Array` read or write counts as one
operation, a model assumption about compiled code and not about kernel reduction. Stored tables
are arrays; the search does not use function-valued tables.
-/

/-- Grow one unmatched left root until it reaches a free right vertex or a threshold obstruction. -/
def growRoot {p q : ℕ} {κ : Type u} [LinearOrder κ]
    (C : CostTable p q κ) (threshold : Option κ)
    (rightVertices : List (Fin q ⊕ Fin p)) (root : Fin p ⊕ Fin q)
    (matching : MatchingState p q) :
    TickM κ (ULift.{u, 0} (GrowthOutcome p q)) := do
  let size := p + q
  let tree ← initializeGrowthTree C root matching
  growSteps C threshold rightVertices size tree

/-- Process left roots in order and accumulate the resulting matching or Hall obstruction. -/
def augmentAll {p q : ℕ} {κ : Type u} [LinearOrder κ]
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

/-- Combine optional edge costs by taking their maximum. -/
def mergeValue {κ : Type u} [LinearOrder κ] : Option κ → Option κ → Option κ
  | none, next => next
  | current, none => current
  | some old, some cost => some (if old < cost then cost else old)

/-- The cost of the matched edge at a left vertex, if it is costed. -/
def costedEdgeValue {p q : ℕ} {κ : Type u} [LinearOrder κ]
    (C : CostTable p q κ) (matching : MatchingState p q)
    (l : Fin p ⊕ Fin q) : Option κ :=
  match leftMate matching l with
  | none => none
  | some r =>
    match (readEdgeCost C l r).1 with
    | some (.some cost) => some cost
    | _ => none

/-- Fold the maximum cost over the edges of a stored matching. -/
def matchingValueFold {p q : ℕ} {κ : Type u} [LinearOrder κ]
    (C : CostTable p q κ) (matching : MatchingState p q) :
    List (Fin p ⊕ Fin q) → Option κ → Option κ
  | [], current => current
  | l :: rest, current =>
      matchingValueFold C matching rest
        (mergeValue current (costedEdgeValue C matching l))

/-- Read all left partners and return the largest costed edge value with its counter. -/
def matchingValueLoop {p q : ℕ} {κ : Type u} [LinearOrder κ]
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

/-- Return the largest costed edge value, or zero for an empty costed matching. -/
def matchingValue {p q : ℕ} {κ : Type u} [LinearOrder κ]
    [Zero κ] (C : CostTable p q κ) (leftVertices : List (Fin p ⊕ Fin q))
    (matching : MatchingState p q) : TickM κ κ := do
  let maximumCost ← matchingValueLoop C matching leftVertices none
  return maximumCost.getD 0

/-- Package a matching run and its threshold decision as the public result. -/
def packageOutput {p q : ℕ} {κ : Type u} [LinearOrder κ]
    (C : CostTable p q κ) (threshold : Option κ)
    (result : TreeGrowthResult p q κ)
    (decision : ∀ t, TreeGrowthDecision C t) : TreeGrowthOutput C threshold := by
  cases threshold with
  | none => exact result
  | some t => exact decision t

/-- Run tree growth and return its output and operation counter. -/
def runTreeGrowthM {p q : ℕ} {κ : Type u} [LinearOrder κ] [Zero κ]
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


end TDA.Persistence.ThresholdMatching
