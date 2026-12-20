import TDA.Persistence.RationalSlicePolynomialMemory

set_option autoImplicit false

namespace TDA.Persistence.RationalSliceMatching

open TDA.Persistence.ThresholdMatching
open TDA.Persistence.Reduction.Counted.PresentationBarcode

/-- The state passed to the recursive branch of `growSteps`. -/
private def growStepsMemoryNextState {p q : ℕ}
    (C : CostTable p q ℚ) (rights : List (Fin q ⊕ Fin p))
    (tree : GrowthState p q ℚ) (r : Fin q ⊕ Fin p)
    (l l' : Fin p ⊕ Fin q) : GrowthState p q ℚ :=
  { tree with
    reachedLeft := tree.reachedLeft.set! (leftIndex l') true
    reachedRight := tree.reachedRight.set! (rightIndex r) true
    pathLeft := tree.pathLeft.set! (leftIndex l') ((l, r) :: pathAt tree l)
    best := (updateBestForLeft C (tree.reachedRight.set! (rightIndex r) true)
      tree.best l' rights).1 }

/-- The recursive-call inputs in one `growSteps` invocation. The branch conditions and
updated state are the ones used by `growSteps`; a terminal branch contributes its input
state, and a recursive branch continues with the updated state. -/
def growStepsMemoryCallTrace {p q : ℕ}
    (C : CostTable p q ℚ) (threshold : Option ℚ)
    (rights : List (Fin q ⊕ Fin p)) : ℕ → GrowthState p q ℚ →
      List (GrowthState p q ℚ)
  | 0, tree => [tree]
  | fuel + 1, tree =>
      match (scanBest tree.reachedRight tree.best rights none).1 with
      | none => [tree]
      | some (r, (cost, l)) =>
          match threshold with
          | none =>
              match rightMate tree.matching r with
              | none => [tree]
              | some l' =>
                  tree :: growStepsMemoryCallTrace C threshold rights fuel
                    (growStepsMemoryNextState C rights tree r l l')
          | some t =>
              if decide ((t : WithBot ℚ) < cost) then [tree]
              else
                match rightMate tree.matching r with
                | none => [tree]
                | some l' =>
                    tree :: growStepsMemoryCallTrace C threshold rights fuel
                      (growStepsMemoryNextState C rights tree r l l')

theorem growStepsMemoryCallTrace_length_le {p q : ℕ}
    (C : CostTable p q ℚ) (threshold : Option ℚ)
    (rights : List (Fin q ⊕ Fin p)) :
    ∀ fuel (tree : GrowthState p q ℚ),
      (growStepsMemoryCallTrace C threshold rights fuel tree).length ≤ fuel + 1 := by
  intro fuel
  induction fuel with
  | zero => intro tree; simp [growStepsMemoryCallTrace]
  | succ fuel ih =>
      intro tree
      cases hscan : (scanBest tree.reachedRight tree.best rights none).1 with
      | none => simp [growStepsMemoryCallTrace, hscan]
      | some selected =>
          rcases selected with ⟨r, cost, l⟩
          cases threshold with
          | none =>
              cases hmate : rightMate tree.matching r with
              | none => simp [growStepsMemoryCallTrace, hscan, hmate]
              | some l' =>
                  simp [growStepsMemoryCallTrace, hscan, hmate]
                  have htail := ih (growStepsMemoryNextState C rights tree r l l')
                  omega
          | some t =>
              cases hcmp : decide ((t : WithBot ℚ) < cost) with
              | true => simp [growStepsMemoryCallTrace, hscan, hcmp]
              | false =>
                  cases hmate : rightMate tree.matching r with
                  | none => simp [growStepsMemoryCallTrace, hscan, hcmp, hmate]
                  | some l' =>
                      simp [growStepsMemoryCallTrace, hscan, hcmp, hmate]
                      have htail := ih (growStepsMemoryNextState C rights tree r l l')
                      omega

private theorem updateBestAt_arraySize {p q : ℕ}
    (C : CostTable p q ℚ) (reachedRight : Array Bool)
    (best : Array (Option (WithBot ℚ × (Fin p ⊕ Fin q))))
    (l : Fin p ⊕ Fin q) (r : Fin q ⊕ Fin p) :
    (updateBestAt C reachedRight best l r).1.size = best.size := by
  by_cases hseen : maskAt reachedRight (rightIndex r) = true
  · simp [updateBestAt, hseen]
  · cases hread : readEdgeCost C l r with
    | mk edge edgeTicks =>
        cases edge with
        | none => simp [updateBestAt, hseen, hread]
        | some cost =>
            cases hold : bestArrayAt best r with
            | none => simp [updateBestAt, hseen, hread, hold]
            | some old =>
                rcases old with ⟨oldCost, oldLeft⟩
                by_cases hlt : cost < oldCost
                · simp [updateBestAt, hseen, hread, hold, hlt]
                · simp [updateBestAt, hseen, hread, hold, hlt]

private theorem updateBestForLeft_arraySize {p q : ℕ}
    (C : CostTable p q ℚ) (reachedRight : Array Bool)
    (l : Fin p ⊕ Fin q) (rights : List (Fin q ⊕ Fin p)) :
    ∀ best : Array (Option (WithBot ℚ × (Fin p ⊕ Fin q))),
      (updateBestForLeft C reachedRight best l rights).1.size = best.size := by
  induction rights with
  | nil => intro best; rfl
  | cons r rs ih =>
      intro best
      let head := updateBestAt C reachedRight best l r
      have hhead := updateBestAt_arraySize C reachedRight best l r
      have htail := ih head.1
      simpa [updateBestForLeft, head] using htail.trans hhead

/-- Each occupied best slot stores the cost of its named edge. -/
def polynomialBestCosts {p q : ℕ} (C : CostTable p q ℚ)
    (best : Array (Option (WithBot ℚ × (Fin p ⊕ Fin q)))) : Prop :=
  ∀ r c l, bestArrayAt best r = some (c, l) → edgeCostSpec C l r = some c

private theorem polynomialBestCosts_set {p q : ℕ} (C : CostTable p q ℚ)
    (best : Array (Option (WithBot ℚ × (Fin p ⊕ Fin q))))
    (hbest : polynomialBestCosts C best) (hsize : best.size = p + q)
    (l : Fin p ⊕ Fin q) (r : Fin q ⊕ Fin p) (c : WithBot ℚ)
    (hc : edgeCostSpec C l r = some c) :
    polynomialBestCosts C (best.set! (rightIndex r) (some (c, l))) := by
  intro r' c' l' h
  by_cases hr : r = r'
  · subst r'
    have hread : bestArrayAt (best.set! (rightIndex r) (some (c, l))) r =
        some (c, l) := by simp [bestArrayAt, rightIndex_lt, hsize]
    rw [hread] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    exact hc
  · have hidx : rightIndex r ≠ rightIndex r' := fun he => hr (rightIndex_injective he)
    simp only [bestArrayAt, Array.set!_eq_setIfInBounds,
      Array.getElem?_setIfInBounds_ne hidx] at h
    exact hbest r' c' l' h

/-- One update preserves the origins of both compared costs and the written slot. -/
theorem polynomialBestCosts_update {p q : ℕ} (C : CostTable p q ℚ)
    (mask : Array Bool) (best : Array (Option (WithBot ℚ × (Fin p ⊕ Fin q))))
    (hbest : polynomialBestCosts C best) (hsize : best.size = p + q)
    (l : Fin p ⊕ Fin q) (r : Fin q ⊕ Fin p) :
    polynomialBestCosts C (updateBestAt C mask best l r).1 := by
  by_cases hseen : maskAt mask (rightIndex r) = true
  · simpa [updateBestAt, hseen] using hbest
  · cases hread : readEdgeCost C l r with
    | mk edge ticks =>
      cases edge with
      | none => simpa [updateBestAt, hseen, hread] using hbest
      | some c =>
        have hc : edgeCostSpec C l r = some c := by
          rw [← readEdgeCost_fst, hread]
        cases hold : bestArrayAt best r with
        | none =>
          simpa [updateBestAt, hseen, hread, hold] using
            polynomialBestCosts_set C best hbest hsize l r c hc
        | some old =>
          obtain ⟨oldCost, oldLeft⟩ := old
          by_cases hlt : c < oldCost
          · simpa [updateBestAt, hseen, hread, hold, hlt] using
              polynomialBestCosts_set C best hbest hsize l r c hc
          · simpa [updateBestAt, hseen, hread, hold, hlt] using hbest

/-- Each prefix of the best-edge update preserves edge-cost provenance. -/
theorem polynomialBestCosts_updateList {p q : ℕ} (C : CostTable p q ℚ)
    (mask : Array Bool) (l : Fin p ⊕ Fin q) (rights : List (Fin q ⊕ Fin p))
    (best : Array (Option (WithBot ℚ × (Fin p ⊕ Fin q))))
    (hbest : polynomialBestCosts C best) (hsize : best.size = p + q) :
    polynomialBestCosts C (updateBestForLeft C mask best l rights).1 := by
  induction rights generalizing best with
  | nil => exact hbest
  | cons r rs ih =>
    exact ih _ (polynomialBestCosts_update C mask best hbest hsize l r)
      ((updateBestAt_arraySize C mask best l r).trans hsize)

private def polynomialScanCost {p q : ℕ} (C : CostTable p q ℚ) :
    Option (ScanEntry (p := p) (q := q) ℚ) → Prop
  | none => True
  | some (r, c, l) => edgeCostSpec C l r = some c

private theorem polynomialScanCost_better {p q : ℕ} (C : CostTable p q ℚ)
    (a b : Option (ScanEntry (p := p) (q := q) ℚ))
    (ha : polynomialScanCost C a) (hb : polynomialScanCost C b) :
    polynomialScanCost C (betterEntry a b) := by
  cases b with
  | none => exact ha
  | some b =>
    cases a with
    | none => exact hb
    | some a =>
      change polynomialScanCost C (if b.2.1 < a.2.1 then some b else some a)
      split <;> assumption

private theorem polynomialScanCost_scanBest {p q : ℕ} (C : CostTable p q ℚ)
    (mask : Array Bool) (best : Array (Option (WithBot ℚ × (Fin p ⊕ Fin q))))
    (hb : polynomialBestCosts C best) (rights : List (Fin q ⊕ Fin p))
    (selected : Option (ScanEntry (p := p) (q := q) ℚ))
    (hs : polynomialScanCost C selected) :
    polynomialScanCost C (scanBest mask best rights selected).1 := by
  induction rights generalizing selected with
  | nil => exact hs
  | cons r rs ih =>
    by_cases hm : maskAt mask (rightIndex r) = true
    · simpa [scanBest, hm] using ih selected hs
    · cases hread : bestArrayAt best r with
      | none => simpa [scanBest, hm, hread] using ih selected hs
      | some entry =>
        obtain ⟨c, l⟩ := entry
        simpa [scanBest, hm, hread] using
          ih _ (polynomialScanCost_better C selected (some (r, c, l)) hs (hb r c l hread))

/-- A finite scan accumulator over well-sourced slots still names an edge of the input table. -/
theorem polynomialScanBest_edgeCost {p q : ℕ} (C : CostTable p q ℚ)
    (mask : Array Bool) (best : Array (Option (WithBot ℚ × (Fin p ⊕ Fin q))))
    (hb : polynomialBestCosts C best) (rights : List (Fin q ⊕ Fin p))
    (r : Fin q ⊕ Fin p) (c : WithBot ℚ) (l : Fin p ⊕ Fin q)
    (h : (scanBest mask best rights none).1 = some (r, c, l)) :
    edgeCostSpec C l r = some c := by
  have hs := polynomialScanCost_scanBest C mask best hb rights none trivial
  rw [h] at hs
  exact hs

private theorem initializeGrowthTree_bestCosts {p q : ℕ} (C : CostTable p q ℚ)
    (l : Fin p ⊕ Fin q) (M : MatchingState p q) :
    polynomialBestCosts C (initializeGrowthTree C l M).1.best := by
  change polynomialBestCosts C
    (updateBestForLeft C (Array.replicate (p + q) false)
      (Array.replicate (p + q) none) l (rightVertices p q)).1
  apply polynomialBestCosts_updateList
  · intro r c l h
    simp [bestArrayAt, rightIndex_lt] at h
  · simp

def polynomialGrowthStateArrayLengths {p q : ℕ} (tree : GrowthState p q ℚ) : Prop :=
  tree.matching.left.size = p + q ∧
  tree.matching.right.size = p + q ∧
  tree.reachedLeft.size = p + q ∧
  tree.reachedRight.size = p + q ∧
  tree.pathLeft.size = p + q ∧
  tree.best.size = p + q

/-- Both mate arrays have a slot for every vertex on their side of the dummy graph. -/
def polynomialMatchingArrayLengths {p q : ℕ} (matching : MatchingState p q) : Prop :=
  matching.left.size = p + q ∧ matching.right.size = p + q

private theorem matchingSetPair_arrayLengths {p q : ℕ} (matching : MatchingState p q)
    (l : Fin p ⊕ Fin q) (r : Fin q ⊕ Fin p)
    (hmatching : polynomialMatchingArrayLengths matching) :
    polynomialMatchingArrayLengths (matchingSetPair matching l r) := by
  simpa [polynomialMatchingArrayLengths, matchingSetPair] using hmatching

private theorem transferPair_arrayLengths {p q : ℕ} (matching : MatchingState p q)
    (l l' : Fin p ⊕ Fin q) (r : Fin q ⊕ Fin p)
    (hmatching : polynomialMatchingArrayLengths matching) :
    polynomialMatchingArrayLengths (transferPair matching l l' r) := by
  simpa [polynomialMatchingArrayLengths, transferPair] using hmatching

private theorem flipPath_arrayLengths {p q : ℕ} {κ : Type*}
    (path : List ((Fin p ⊕ Fin q) × (Fin q ⊕ Fin p))) :
    ∀ matching : MatchingState p q, polynomialMatchingArrayLengths matching →
      polynomialMatchingArrayLengths (@flipPath p q κ path matching).1.down := by
  induction path with
  | nil =>
      intro matching hmatching
      simpa [flipPath, polynomialMatchingArrayLengths] using hmatching
  | cons edge rest ih =>
      intro matching hmatching
      cases rest with
      | nil =>
          rcases edge with ⟨l, r⟩
          exact matchingSetPair_arrayLengths matching l r hmatching
      | cons next rest =>
          rcases edge with ⟨l, r⟩
          rcases next with ⟨l', r'⟩
          exact ih (transferPair matching l l' r)
            (transferPair_arrayLengths matching l l' r hmatching)

private theorem initializeGrowthTree_arrayLengths {p q : ℕ} {C : CostTable p q ℚ}
    (root : Fin p ⊕ Fin q) (matching : MatchingState p q)
    (hmatching : polynomialMatchingArrayLengths matching) :
    polynomialGrowthStateArrayLengths (initializeGrowthTree C root matching).1 := by
  rcases hmatching with ⟨hleft, hright⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hleft
  · exact hright
  · simp [initializeGrowthTree, writeBool, tickM_fst_bind, tickM_fst_pure,
      Array.size_setIfInBounds]
  · simp [initializeGrowthTree]
  · simp [initializeGrowthTree]
  · have hbest := updateBestForLeft_arraySize C
      (Array.replicate (p + q) false)
      root (rightVertices p q) (Array.replicate (p + q) none)
    simpa [initializeGrowthTree] using hbest

private theorem growStepsMemoryFst_succ {p q : ℕ}
    (C : CostTable p q ℚ) (threshold : Option ℚ)
    (rights : List (Fin q ⊕ Fin p)) (fuel : ℕ) (tree : GrowthState p q ℚ) :
    (growSteps C threshold rights (fuel + 1) tree).1.down =
      match (scanBest tree.reachedRight tree.best rights none).1 with
      | none => .stalled tree.matching
      | some (r, (cost, l)) =>
        match threshold with
        | none =>
          match rightMate tree.matching r with
          | none => .augmented
              (@flipPath p q ℚ
                (@reversePath p q ℚ ((l, r) :: pathAt tree l) []).1.down tree.matching).1.down
          | some l' =>
            (growSteps C threshold rights fuel
              { tree with
                reachedLeft := tree.reachedLeft.set! (leftIndex l') true
                reachedRight := tree.reachedRight.set! (rightIndex r) true
                pathLeft := tree.pathLeft.set! (leftIndex l') ((l, r) :: pathAt tree l)
                best := (updateBestForLeft C
                  (tree.reachedRight.set! (rightIndex r) true) tree.best l' rights).1 }).1.down
        | some t =>
          if decide ((t : WithBot ℚ) < cost) = true then
            .hall ⟨tree.reachedLeft, tree.reachedRight⟩
          else
            match rightMate tree.matching r with
            | none => .augmented
                (@flipPath p q ℚ
                  (@reversePath p q ℚ ((l, r) :: pathAt tree l) []).1.down tree.matching).1.down
            | some l' =>
              (growSteps C threshold rights fuel
                { tree with
                  reachedLeft := tree.reachedLeft.set! (leftIndex l') true
                  reachedRight := tree.reachedRight.set! (rightIndex r) true
                  pathLeft := tree.pathLeft.set! (leftIndex l') ((l, r) :: pathAt tree l)
                  best := (updateBestForLeft C
                    (tree.reachedRight.set! (rightIndex r) true)
                    tree.best l' rights).1 }).1.down := by
  cases hscan : (scanBest tree.reachedRight tree.best rights none).1 with
  | none =>
      simp [growSteps, hscan, tickM_fst_bind, tickM_fst_pure, ULift.down_up]
  | some selected =>
      rcases selected with ⟨r, cost, l⟩
      cases threshold with
      | none =>
          cases hm : (tree.matching.right[rightIndex r]?).getD none <;>
            simp [growSteps, hscan, hm, tickM_fst_bind, tickM_fst_pure,
              readRightMate, rightMate, readLeftPath, pathAt, writeBool, writeLeftPath,
              ULift.down_up]
      | some t =>
          cases hcmp : decide ((t : WithBot ℚ) < cost) <;>
            cases hm : (tree.matching.right[rightIndex r]?).getD none <;>
            simp [growSteps, hscan, hcmp, hm, tickM_fst_bind, tickM_fst_pure,
              readRightMate, rightMate, readLeftPath, pathAt, writeBool, writeLeftPath,
              ULift.down_up]

private theorem growStepsMemoryNextState_arrayLengths {p q : ℕ}
    (C : CostTable p q ℚ) (rights : List (Fin q ⊕ Fin p))
    (tree : GrowthState p q ℚ) (r : Fin q ⊕ Fin p) (l l' : Fin p ⊕ Fin q)
    (hsize : polynomialGrowthStateArrayLengths tree) :
    polynomialGrowthStateArrayLengths (growStepsMemoryNextState C rights tree r l l') := by
  rcases hsize with ⟨hl, hr, hleft, hright, hpath, hbest⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [growStepsMemoryNextState] using hl
  · simpa [growStepsMemoryNextState] using hr
  · simpa [growStepsMemoryNextState] using hleft
  · simpa [growStepsMemoryNextState] using hright
  · simpa [growStepsMemoryNextState] using hpath
  · change (updateBestForLeft C (tree.reachedRight.set! (rightIndex r) true)
      tree.best l' rights).1.size = p + q
    rw [updateBestForLeft_arraySize]
    exact hbest

private theorem growSteps_augmented_arrayLengths {p q : ℕ}
    (C : CostTable p q ℚ) (threshold : Option ℚ)
    (rights : List (Fin q ⊕ Fin p)) :
    ∀ fuel (tree : GrowthState p q ℚ),
      polynomialGrowthStateArrayLengths tree →
      ∀ matching, (growSteps C threshold rights fuel tree).1.down = .augmented matching →
        polynomialMatchingArrayLengths matching := by
  intro fuel
  induction fuel with
  | zero =>
      intro tree htree matching hrun
      simp [growSteps] at hrun
  | succ fuel ih =>
      intro tree htree matching hrun
      rw [growStepsMemoryFst_succ] at hrun
      cases hscan : (scanBest tree.reachedRight tree.best rights none).1 with
      | none => simp [hscan] at hrun
      | some selected =>
          rcases selected with ⟨r, cost, l⟩
          cases threshold with
          | none =>
              cases hmate : (tree.matching.right[rightIndex r]?).getD none with
              | none =>
                  have hflip : polynomialMatchingArrayLengths
                      ((@flipPath p q ℚ
                        ((@reversePath p q ℚ ((l, r) :: pathAt tree l) []).1.down)
                        tree.matching).1.down) :=
                    flipPath_arrayLengths
                      ((@reversePath p q ℚ ((l, r) :: pathAt tree l) []).1.down)
                      tree.matching ⟨htree.1, htree.2.1⟩
                  have hmatching :
                      (@flipPath p q ℚ
                        ((@reversePath p q ℚ ((l, r) :: pathAt tree l) []).1.down)
                        tree.matching).1.down = matching := by
                    simpa [hscan, rightMate, hmate] using hrun
                  exact hmatching ▸ hflip
              | some l' =>
                  have hnext := growStepsMemoryNextState_arrayLengths
                    C rights tree r l l' htree
                  exact ih (growStepsMemoryNextState C rights tree r l l') hnext
                    matching (by
                      simpa [growStepsMemoryNextState, rightMate, hscan, hmate] using hrun)
          | some t =>
              cases hcmp : decide ((t : WithBot ℚ) < cost) with
              | true => simp [hscan, hcmp] at hrun
              | false =>
                  cases hmate : (tree.matching.right[rightIndex r]?).getD none with
                  | none =>
                      have hflip : polynomialMatchingArrayLengths
                          ((@flipPath p q ℚ
                            ((@reversePath p q ℚ ((l, r) :: pathAt tree l) []).1.down)
                            tree.matching).1.down) :=
                        flipPath_arrayLengths
                          ((@reversePath p q ℚ ((l, r) :: pathAt tree l) []).1.down)
                          tree.matching ⟨htree.1, htree.2.1⟩
                      have hmatching :
                          (@flipPath p q ℚ
                            ((@reversePath p q ℚ ((l, r) :: pathAt tree l) []).1.down)
                            tree.matching).1.down = matching := by
                        simpa [hscan, rightMate, hcmp, hmate] using hrun
                      exact hmatching ▸ hflip
                  | some l' =>
                      have hnext := growStepsMemoryNextState_arrayLengths
                        C rights tree r l l' htree
                      exact ih (growStepsMemoryNextState C rights tree r l l') hnext
                        matching (by
                          simpa [growStepsMemoryNextState, rightMate, hscan, hcmp, hmate]
                            using hrun)

private theorem growStepsMemoryNextState_paths_le {p q : ℕ}
    (C : CostTable p q ℚ) (rights : List (Fin q ⊕ Fin p))
    (tree : GrowthState p q ℚ) (r : Fin q ⊕ Fin p) (l l' : Fin p ⊕ Fin q)
    (hsize : tree.pathLeft.size = p + q)
    (depth : ℕ) (hpaths : ∀ x, (pathAt tree x).length ≤ depth) :
    ∀ x, (pathAt (growStepsMemoryNextState C rights tree r l l') x).length ≤ depth + 1 := by
  intro x
  by_cases hx : x = l'
  · subst x
    have hpath : pathAt (growStepsMemoryNextState C rights tree r l l') l' =
        (l, r) :: pathAt tree l := by
      change pathAt { tree with
        pathLeft := tree.pathLeft.set! (leftIndex l') ((l, r) :: pathAt tree l) } l' = _
      exact pathAt_set_same tree l' hsize ((l, r) :: pathAt tree l)
    rw [hpath]
    simp only [List.length_cons]
    have hprevious := hpaths l
    omega
  · change (pathAt { tree with
      reachedLeft := tree.reachedLeft.set! (leftIndex l') true
      reachedRight := tree.reachedRight.set! (rightIndex r) true
      pathLeft := tree.pathLeft.set! (leftIndex l') ((l, r) :: pathAt tree l)
      best := (updateBestForLeft C (tree.reachedRight.set! (rightIndex r) true)
        tree.best l' rights).1 } x).length ≤ depth + 1
    have hpath : pathAt (growStepsMemoryNextState C rights tree r l l') x =
        pathAt tree x := by
      change pathAt { tree with
        pathLeft := tree.pathLeft.set! (leftIndex l') ((l, r) :: pathAt tree l) } x = _
      exact pathAt_set_ne tree l' x (Ne.symm hx) ((l, r) :: pathAt tree l)
    change (pathAt (growStepsMemoryNextState C rights tree r l l') x).length ≤ depth + 1
    rw [hpath]
    have hprevious := hpaths x
    omega

theorem growStepsMemoryCallTrace_state_lengths {p q : ℕ}
    (C : CostTable p q ℚ) (threshold : Option ℚ)
    (rights : List (Fin q ⊕ Fin p)) :
    ∀ fuel depth (tree : GrowthState p q ℚ),
      depth + fuel = p + q →
      polynomialGrowthStateArrayLengths tree →
      tree.pathLeft.size = p + q →
      (∀ l, (pathAt tree l).length ≤ depth) →
      polynomialBestCosts C tree.best →
      ∀ state ∈ growStepsMemoryCallTrace C threshold rights fuel tree,
        (polynomialGrowthStateArrayLengths state ∧
          (∀ l, (pathAt state l).length ≤ p + q)) ∧ polynomialBestCosts C state.best := by
  intro fuel
  induction fuel with
  | zero =>
      intro depth tree hsum harrays hpathSize hpaths hbest state hmem
      simp only [growStepsMemoryCallTrace, List.mem_singleton] at hmem
      subst state
      exact ⟨⟨harrays, fun l => (hpaths l).trans (by omega)⟩, hbest⟩
  | succ fuel ih =>
      intro depth tree hsum harrays hpathSize hpaths hbest state hmem
      cases hscan : (scanBest tree.reachedRight tree.best rights none).1 with
      | none =>
          simp [growStepsMemoryCallTrace, hscan] at hmem
          subst state
          exact ⟨⟨harrays, fun l => (hpaths l).trans (by omega)⟩, hbest⟩
      | some selected =>
          rcases selected with ⟨r, cost, l⟩
          cases threshold with
          | none =>
              cases hmate : rightMate tree.matching r with
              | none =>
                  simp [growStepsMemoryCallTrace, hscan, hmate] at hmem
                  subst state
                  exact ⟨⟨harrays, fun x => (hpaths x).trans (by omega)⟩, hbest⟩
              | some l' =>
                  simp [growStepsMemoryCallTrace, hscan, hmate] at hmem
                  rcases hmem with hhead | htail
                  · subst state
                    exact ⟨⟨harrays, fun x => (hpaths x).trans (by omega)⟩, hbest⟩
                  · have harrays' := growStepsMemoryNextState_arrayLengths
                      C rights tree r l l' harrays
                    have hpaths' := growStepsMemoryNextState_paths_le
                      C rights tree r l l' hpathSize depth hpaths
                    have hpathSize' := harrays'.2.2.2.2.1
                    have htail' := ih (depth + 1)
                      (growStepsMemoryNextState C rights tree r l l') (by omega)
                      harrays' hpathSize' hpaths'
                        (polynomialBestCosts_updateList C _ l' rights tree.best hbest
                          harrays.2.2.2.2.2)
                    exact htail' state htail
          | some t =>
              cases hcmp : decide ((t : WithBot ℚ) < cost) with
              | true =>
                  simp [growStepsMemoryCallTrace, hscan, hcmp] at hmem
                  subst state
                  exact ⟨⟨harrays, fun x => (hpaths x).trans (by omega)⟩, hbest⟩
              | false =>
                  cases hmate : rightMate tree.matching r with
                  | none =>
                      simp [growStepsMemoryCallTrace, hscan, hcmp, hmate] at hmem
                      subst state
                      exact ⟨⟨harrays, fun x => (hpaths x).trans (by omega)⟩, hbest⟩
                  | some l' =>
                      simp [growStepsMemoryCallTrace, hscan, hcmp, hmate] at hmem
                      rcases hmem with hhead | htail
                      · subst state
                        exact ⟨⟨harrays, fun x => (hpaths x).trans (by omega)⟩, hbest⟩
                      · have harrays' := growStepsMemoryNextState_arrayLengths
                          C rights tree r l l' harrays
                        have hpaths' := growStepsMemoryNextState_paths_le
                          C rights tree r l l' hpathSize depth hpaths
                        have hpathSize' := harrays'.2.2.2.2.1
                        have htail' := ih (depth + 1)
                          (growStepsMemoryNextState C rights tree r l l') (by omega)
                          harrays' hpathSize' hpaths'
                          (polynomialBestCosts_updateList C _ l' rights tree.best hbest
                            harrays.2.2.2.2.2)
                        exact htail' state htail

private theorem growthStateStorageEntries_le_of_arrayLengths {p q : ℕ}
    (tree : GrowthState p q ℚ) (harrays : polynomialGrowthStateArrayLengths tree)
    (hpaths : ∀ l, (pathAt tree l).length ≤ p + q) :
    growthStateStorageEntries tree ≤ (p + q) ^ 2 + 6 * (p + q) := by
  have hpathSum :
      (∑ l : Fin p ⊕ Fin q, (pathAt tree l).length) ≤ (p + q) ^ 2 := by
    calc
      (∑ l : Fin p ⊕ Fin q, (pathAt tree l).length) ≤
          ∑ _l : Fin p ⊕ Fin q, (p + q) := by
        apply Finset.sum_le_sum
        intro l _
        exact hpaths l
      _ = Fintype.card (Fin p ⊕ Fin q) * (p + q) := by simp
      _ = (p + q) ^ 2 := by simp [Fintype.card_sum, pow_two]
  rcases harrays with ⟨hleft, hright, hreachLeft, hreachRight, hpath, hbest⟩
  unfold growthStateStorageEntries
  rw [hleft, hright, hreachLeft, hreachRight, hpath, hbest]
  omega

private theorem list_sum_le_length_mul {xs : List ℕ} {bound : ℕ}
    (hbound : ∀ x ∈ xs, x ≤ bound) : xs.sum ≤ xs.length * bound := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      have hx := hbound x (by simp)
      have htail := ih (by
        intro y hy
        exact hbound y (by simp [hy]))
      simp only [List.sum_cons, List.length_cons]
      nlinarith

theorem growStepsMemoryCallTrace_entries_le {p q : ℕ}
    (C : CostTable p q ℚ) (threshold : Option ℚ)
    (rights : List (Fin q ⊕ Fin p))
    (fuel : ℕ) (tree : GrowthState p q ℚ)
    (hfuel : fuel = p + q)
    (harrays : polynomialGrowthStateArrayLengths tree)
    (hpathSize : tree.pathLeft.size = p + q)
    (hpaths : ∀ l, (pathAt tree l).length ≤ 0)
    (hbest : polynomialBestCosts C tree.best) :
    ((growStepsMemoryCallTrace C threshold rights fuel tree).map
        growthStateStorageEntries).sum ≤
      (fuel + 1) * ((p + q) ^ 2 + 6 * (p + q)) := by
  have hstates := growStepsMemoryCallTrace_state_lengths C threshold rights
    fuel 0 tree (by omega) harrays hpathSize hpaths hbest
  have hbound : ∀ state ∈ growStepsMemoryCallTrace C threshold rights fuel tree,
      growthStateStorageEntries state ≤ (p + q) ^ 2 + 6 * (p + q) := by
    intro state hmem
    have ⟨harray, hstatePaths⟩ := (hstates state hmem).1
    exact growthStateStorageEntries_le_of_arrayLengths state harray hstatePaths
  have hsum := list_sum_le_length_mul (xs :=
    (growStepsMemoryCallTrace C threshold rights fuel tree).map growthStateStorageEntries)
      (bound := (p + q) ^ 2 + 6 * (p + q)) (by
        intro entries hmem
        obtain ⟨state, hstate, rfl⟩ := List.mem_map.mp hmem
        exact hbound state hstate)
  have hlen := growStepsMemoryCallTrace_length_le C threshold rights fuel tree
  have hmappedLength :
      ((growStepsMemoryCallTrace C threshold rights fuel tree).map
        growthStateStorageEntries).length ≤ fuel + 1 := by
    simpa only [List.length_map] using hlen
  exact hsum.trans (Nat.mul_le_mul_right _ hmappedLength)

def polynomialTreeGrowthStackStorageBound (p q : ℕ) : ℕ :=
  (p + q + 1) * ((p + q) ^ 2 + 6 * (p + q))

theorem growRootMemoryCallTrace_entries_le {p q : ℕ}
    (C : CostTable p q ℚ) (threshold : Option ℚ)
    (root : Fin p ⊕ Fin q) (matching : MatchingState p q)
    {bound : WithBot ℚ} (hmatching : MatchingInvariant C bound matching)
    (hroot : leftMate matching root = none) :
    ((growStepsMemoryCallTrace C threshold (rightVertices p q) (p + q)
      (initializeGrowthTree C root matching).1).map growthStateStorageEntries).sum ≤
        polynomialTreeGrowthStackStorageBound p q := by
  have hinvariant := initializeGrowthTree_invariant root matching hmatching hroot
  rcases growthState_array_lengths_of_invariant hinvariant with
    ⟨hleft, hright, hreachLeft, hreachRight, hpath, hbest⟩
  rcases initializeGrowthTree_pathBound C root matching with ⟨hpathSize, hpaths⟩
  have htrace := growStepsMemoryCallTrace_entries_le C threshold
    (rightVertices p q) (p + q) (initializeGrowthTree C root matching).1 rfl
    ⟨hleft, hright, hreachLeft, hreachRight, hpath, hbest⟩ hpathSize hpaths
    (initializeGrowthTree_bestCosts C root matching)
  simpa [polynomialTreeGrowthStackStorageBound] using htrace

/-- The result and the recursive `growSteps` input states visited by `augmentAll`.
The first projection follows the same root skip, growth result, and recursive matching
as `augmentAll`; the second projection records the states passed to `growSteps` at each
unmatched root. -/
def polynomialAugmentAllMemoryRun {p q : ℕ}
    (C : CostTable p q ℚ) (threshold : Option ℚ)
    (leftVertices : List (Fin p ⊕ Fin q))
    (rightVertices : List (Fin q ⊕ Fin p)) :
    List (Fin p ⊕ Fin q) → MatchingState p q →
      GrowthCompletion p q × List (GrowthState p q ℚ)
  | [], matching => (.finished matching, [])
  | root :: roots, matching =>
      match leftMate matching root with
      | some _ => polynomialAugmentAllMemoryRun C threshold leftVertices rightVertices
          roots matching
      | none =>
          let tree := (initializeGrowthTree C root matching).1
          let outcome := (growRoot C threshold rightVertices root matching).1.down
          match outcome with
          | .augmented matching' =>
              let rest := polynomialAugmentAllMemoryRun C threshold leftVertices rightVertices
                roots matching'
              (rest.1, growStepsMemoryCallTrace C threshold rightVertices (p + q) tree ++ rest.2)
          | .hall certificate =>
              (.hall matching certificate,
                growStepsMemoryCallTrace C threshold rightVertices (p + q) tree)
          | .stalled matching' =>
              (.stalled matching',
                growStepsMemoryCallTrace C threshold rightVertices (p + q) tree)

private theorem augmentAll_firstValue {p q : ℕ}
    (C : CostTable p q ℚ) (threshold : Option ℚ)
    (leftVertices : List (Fin p ⊕ Fin q))
    (rightVertices : List (Fin q ⊕ Fin p))
    (root : Fin p ⊕ Fin q) (roots : List (Fin p ⊕ Fin q))
    (matching : MatchingState p q) :
    (augmentAll C threshold leftVertices rightVertices (root :: roots) matching).1.down =
      match leftMate matching root with
      | some _ => (augmentAll C threshold leftVertices rightVertices roots matching).1.down
      | none =>
          match (growRoot C threshold rightVertices root matching).1.down with
          | .augmented matching' =>
              (augmentAll C threshold leftVertices rightVertices roots matching').1.down
          | .hall certificate => .hall matching certificate
          | .stalled matching' => .stalled matching' := by
  cases hpartner : leftMate matching root with
  | none =>
      change (matching.left[leftIndex root]?).getD none = none at hpartner
      cases htree : (growRoot C threshold rightVertices root matching).1.down <;>
        simp [augmentAll, hpartner, htree, readLeftPartner,
          tickM_fst_bind, tickM_fst_pure]
  | some r =>
      change (matching.left[leftIndex root]?).getD none = some r at hpartner
      simp [augmentAll, hpartner, readLeftPartner,
        tickM_fst_bind, tickM_fst_pure]

/-- The run projection of the trace construction is exactly the value returned by
`augmentAll` from the same roots and matching. -/
theorem polynomialAugmentAllMemoryRun_fst {p q : ℕ}
    (C : CostTable p q ℚ) (threshold : Option ℚ)
    (leftVertices : List (Fin p ⊕ Fin q))
    (rightVertices : List (Fin q ⊕ Fin p)) :
    ∀ roots matching,
      (polynomialAugmentAllMemoryRun C threshold leftVertices rightVertices roots matching).1 =
        (augmentAll C threshold leftVertices rightVertices roots matching).1.down := by
  intro roots
  induction roots with
  | nil => intro matching; rfl
  | cons root roots ih =>
      intro matching
      rw [augmentAll_firstValue]
      cases hpartner : leftMate matching root with
      | some r =>
          simpa [polynomialAugmentAllMemoryRun, hpartner] using ih matching
      | none =>
          cases hout : (growRoot C threshold rightVertices root matching).1.down with
          | augmented matching' =>
              simpa [polynomialAugmentAllMemoryRun, hpartner, hout] using ih matching'
          | hall certificate =>
              simp [polynomialAugmentAllMemoryRun, hpartner, hout]
          | stalled matching' =>
              simp [polynomialAugmentAllMemoryRun, hpartner, hout]

/-- Every `growSteps` input state represented by the `augmentAll` trace has all six
arrays sized by the matching graph and every stored path has at most `p + q` edges. -/
theorem polynomialAugmentAllMemoryRun_state_lengths {p q : ℕ}
    (C : CostTable p q ℚ) (threshold : Option ℚ)
    (leftVertices : List (Fin p ⊕ Fin q))
    (rightVertices : List (Fin q ⊕ Fin p)) :
    ∀ roots matching, polynomialMatchingArrayLengths matching →
      ∀ state ∈ (polynomialAugmentAllMemoryRun C threshold leftVertices
        rightVertices roots matching).2,
        (polynomialGrowthStateArrayLengths state ∧
          (∀ l, (pathAt state l).length ≤ p + q)) ∧ polynomialBestCosts C state.best := by
  intro roots
  induction roots with
  | nil =>
      intro matching hmatching state hmem
      simp [polynomialAugmentAllMemoryRun] at hmem
  | cons root roots ih =>
      intro matching hmatching state hmem
      cases hpartner : leftMate matching root with
      | some _ =>
          have htail := ih matching hmatching state (by
            simpa [polynomialAugmentAllMemoryRun, hpartner] using hmem)
          exact htail
      | none =>
          let tree := (initializeGrowthTree C root matching).1
          have harrays : polynomialGrowthStateArrayLengths tree := by
            simpa [tree] using initializeGrowthTree_arrayLengths root matching hmatching
          have hpath := initializeGrowthTree_pathBound C root matching
          have htrace := growStepsMemoryCallTrace_state_lengths C threshold rightVertices
            (p + q) 0 tree (by omega) harrays (by simpa [tree] using hpath.1)
            (by simpa [tree] using hpath.2)
            (initializeGrowthTree_bestCosts C root matching)
          cases hout : (growRoot C threshold rightVertices root matching).1.down with
          | augmented matching' =>
              have hmatching' : polynomialMatchingArrayLengths matching' := by
                have hgrowth : (growSteps C threshold rightVertices (p + q) tree).1.down =
                    .augmented matching' := by
                  simpa [growRoot, tree, tickM_fst_bind, tickM_fst_pure] using hout
                exact growSteps_augmented_arrayLengths C threshold rightVertices (p + q)
                  tree harrays matching' hgrowth
              rcases List.mem_append.mp (by
                  simpa [polynomialAugmentAllMemoryRun, hpartner, hout, tree] using hmem) with
                hlocal | htail
              · exact htrace state hlocal
              · exact ih matching' hmatching' state htail
          | hall certificate =>
              have hlocal : state ∈ growStepsMemoryCallTrace C threshold rightVertices
                  (p + q) tree := by
                simpa [polynomialAugmentAllMemoryRun, hpartner, hout, tree] using hmem
              exact htrace state hlocal
          | stalled matching' =>
              have hlocal : state ∈ growStepsMemoryCallTrace C threshold rightVertices
                  (p + q) tree := by
                simpa [polynomialAugmentAllMemoryRun, hpartner, hout, tree] using hmem
              exact htrace state hlocal

/-- The combined `augmentAll` trace has at most one `(p + q + 1)`-state growth call per
root. This is a sum over the call inputs reached by the actual recursive run. -/
theorem polynomialAugmentAllMemoryRun_trace_length_le {p q : ℕ}
    (C : CostTable p q ℚ) (threshold : Option ℚ)
    (leftVertices : List (Fin p ⊕ Fin q))
    (rightVertices : List (Fin q ⊕ Fin p)) :
    ∀ roots matching,
      (polynomialAugmentAllMemoryRun C threshold leftVertices rightVertices
        roots matching).2.length ≤ roots.length * (p + q + 1) := by
  intro roots
  induction roots with
  | nil => intro matching; simp [polynomialAugmentAllMemoryRun]
  | cons root roots ih =>
      intro matching
      cases hpartner : leftMate matching root with
      | some _ =>
          have htail := ih matching
          simpa [polynomialAugmentAllMemoryRun, hpartner, List.length_cons] using
            le_trans htail (Nat.mul_le_mul_right (p + q + 1) (by omega))
      | none =>
          cases hout : (growRoot C threshold rightVertices root matching).1.down with
          | augmented matching' =>
              have hlocal := growStepsMemoryCallTrace_length_le C threshold rightVertices
                (p + q) ((initializeGrowthTree C root matching).1)
              have htail := ih matching'
              simp only [polynomialAugmentAllMemoryRun, hpartner, hout,
                List.length_append, List.length_cons]
              calc
                _ ≤ (p + q + 1) + roots.length * (p + q + 1) :=
                  Nat.add_le_add hlocal htail
                _ = (roots.length + 1) * (p + q + 1) := by ring
          | hall certificate =>
              have hlocal := growStepsMemoryCallTrace_length_le C threshold rightVertices
                (p + q) ((initializeGrowthTree C root matching).1)
              simp only [polynomialAugmentAllMemoryRun, hpartner, hout, List.length_cons]
              have hlocal' :
                  (growStepsMemoryCallTrace C threshold rightVertices (p + q)
                    ((initializeGrowthTree C root matching).1)).length ≤
                    1 * (p + q + 1) := by simpa using hlocal
              exact hlocal'.trans (Nat.mul_le_mul_right (p + q + 1) (by omega))
          | stalled matching' =>
              have hlocal := growStepsMemoryCallTrace_length_le C threshold rightVertices
                (p + q) ((initializeGrowthTree C root matching).1)
              simp only [polynomialAugmentAllMemoryRun, hpartner, hout, List.length_cons]
              have hlocal' :
                  (growStepsMemoryCallTrace C threshold rightVertices (p + q)
                    ((initializeGrowthTree C root matching).1)).length ≤
                    1 * (p + q + 1) := by simpa using hlocal
              exact hlocal'.trans (Nat.mul_le_mul_right (p + q + 1) (by omega))

/-- The total state entries in every recursive growth call reached by `augmentAll` are
bounded by the number of root calls, the call-depth bound, and the per-state array/path
bound. -/
theorem polynomialAugmentAllMemoryRun_trace_entries_le {p q : ℕ}
    (C : CostTable p q ℚ) (threshold : Option ℚ)
    (leftVertices : List (Fin p ⊕ Fin q))
    (rightVertices : List (Fin q ⊕ Fin p))
    (roots : List (Fin p ⊕ Fin q)) (matching : MatchingState p q)
    (hmatching : polynomialMatchingArrayLengths matching) :
    ((polynomialAugmentAllMemoryRun C threshold leftVertices rightVertices roots matching).2.map
      growthStateStorageEntries).sum ≤
      roots.length * (p + q + 1) * ((p + q) ^ 2 + 6 * (p + q)) := by
  have hstate := polynomialAugmentAllMemoryRun_state_lengths C threshold leftVertices
    rightVertices roots matching hmatching
  have hbound : ∀ state ∈
      (polynomialAugmentAllMemoryRun C threshold leftVertices rightVertices roots matching).2,
        growthStateStorageEntries state ≤ (p + q) ^ 2 + 6 * (p + q) := by
    intro state hmem
    obtain ⟨harrays, hpaths⟩ := (hstate state hmem).1
    exact growthStateStorageEntries_le_of_arrayLengths state harrays hpaths
  have hsum := list_sum_le_length_mul
    (xs := (polynomialAugmentAllMemoryRun C threshold leftVertices rightVertices roots matching).2
      |>.map growthStateStorageEntries)
    (bound := (p + q) ^ 2 + 6 * (p + q)) (by
      intro entries hmem
      obtain ⟨state, hstate, rfl⟩ := List.mem_map.mp hmem
      exact hbound state hstate)
  have hlength := polynomialAugmentAllMemoryRun_trace_length_le C threshold leftVertices
    rightVertices roots matching
  have hmapped :
      ((polynomialAugmentAllMemoryRun C threshold leftVertices rightVertices roots matching).2.map
        growthStateStorageEntries).length ≤ roots.length * (p + q + 1) := by
    simpa only [List.length_map] using hlength
  exact hsum.trans (Nat.mul_le_mul_right _ hmapped)

/-- The concrete threshold-free tree-growth run starts from `emptyMatching` and visits
one root list of length `p + q`. This bound therefore applies to the recursive states
recorded for the actual `treeGrowth` call. -/
theorem polynomialTreeGrowthMemoryTrace_entries_le {p q : ℕ}
    (C : CostTable p q ℚ) :
    ((polynomialAugmentAllMemoryRun C none (leftVertices p q) (rightVertices p q)
      (leftVertices p q) (emptyMatching (p := p) (q := q))).2.map
      growthStateStorageEntries).sum ≤
      (p + q) * (p + q + 1) * ((p + q) ^ 2 + 6 * (p + q)) := by
  have hmatching : polynomialMatchingArrayLengths
      (emptyMatching (p := p) (q := q)) := by
    simp [polynomialMatchingArrayLengths, emptyMatching]
  have htrace := polynomialAugmentAllMemoryRun_trace_entries_le C none
    (leftVertices p q) (rightVertices p q) (leftVertices p q)
    (emptyMatching (p := p) (q := q)) hmatching
  have hleft : (leftVertices p q).length = p + q := by
    simp [leftVertices]
  simpa [hleft] using htrace

/-- Sizes for temporary forms storage. Four copies of each source length cover the
input, partially constructed result, pending frames, and compiled reverse buffer.
The source lengths are those of grades, branches, differences, and raw forms. -/
def polynomialFormsConstructionStorageEntries (I : Stored.Input) : ℕ :=
  let n := polynomialInputSize I
  4 * (polynomialRawForms I).length + 4 * n + 4 * (2 * n) + 4 * (8 * n ^ 2)

/-- An envelope for transient barcode storage on one side. In the cancellation loop
each pending step can retain matrix and column versions, with the depth bounded by
the pivot-height fuel. Prefix reduction retains the column index and owner data while
returning the reduced prefix. The linear and square terms cover the ranges, event
and output lists, and insertion frames. -/
private def barcodeConstructionStorageEntries (m : ℕ) : ℕ :=
  (m + 1) * (4 * m ^ 2 + 12 * m + 8)

/-- Temporary candidate storage from the two barcode dimensions and the two
diagram sizes. The square term counts temporary filter and array copies, essential
sorting and pairing frames, and the finite matching's vertex lists and root frames. -/
def polynomialCandidateConstructionStorageEntries (I : Stored.Input) (z : Stored.Point) : ℕ :=
  let D := polynomialCountedStoredDiagram I.1 z
  let E := polynomialCountedStoredDiagram I.2 z
  let d := D.finiteBars.length + D.essentialBirths.length +
    E.finiteBars.length + E.essentialBirths.length
  barcodeConstructionStorageEntries (I.1.g + I.1.r) +
    barcodeConstructionStorageEntries (I.2.g + I.2.r) + 8 * (d + 1) ^ 2

/-- A reached tree state plus a conservative allowance for the arrays and path lists held
while its best-edge update and path flip run. The allowance has room for the old and new
matching arrays, the best-array fold, and the path-reversal/transfer frames. -/
def polynomialGrowthCallStorageEntries {p q : ℕ} {κ : Type*}
    (tree : GrowthState p q κ) : ℕ :=
  growthStateStorageEntries tree + (16 * (p + q) ^ 2 + 32 * (p + q))

/-- The weighted state-entry sum for all recursive growth calls reached by one actual
candidate's `augmentAll` recursion. The list is ghost accounting data; `augmentAll` itself
keeps streaming its root fold. -/
def polynomialCandidateGrowthMemoryTrace (I : Stored.Input) (z : Stored.Point) :
    List (GrowthState (polynomialCountedStoredDiagram I.1 z).offDiagonalBars.length
      (polynomialCountedStoredDiagram I.2 z).offDiagonalBars.length ℚ) :=
  let D := polynomialCountedStoredDiagram I.1 z
  let E := polynomialCountedStoredDiagram I.2 z
  (polynomialAugmentAllMemoryRun (polynomialFiniteCostTableArray D E) none
      (leftVertices D.offDiagonalBars.length E.offDiagonalBars.length)
      (rightVertices D.offDiagonalBars.length E.offDiagonalBars.length)
      (leftVertices D.offDiagonalBars.length E.offDiagonalBars.length)
      (emptyMatching (p := D.offDiagonalBars.length) (q := E.offDiagonalBars.length))).2

/-- Every best slot and path in an actual candidate’s recursive growth trace retains
the table’s edge costs and the matcher’s size bounds. -/
theorem polynomialCandidateGrowthMemoryTrace_state (I : Stored.Input) (z : Stored.Point)
    (state : GrowthState (polynomialCountedStoredDiagram I.1 z).offDiagonalBars.length
      (polynomialCountedStoredDiagram I.2 z).offDiagonalBars.length ℚ)
    (h : state ∈ polynomialCandidateGrowthMemoryTrace I z) :
    (polynomialGrowthStateArrayLengths state ∧
      (∀ l, (pathAt state l).length ≤
        (polynomialCountedStoredDiagram I.1 z).offDiagonalBars.length +
        (polynomialCountedStoredDiagram I.2 z).offDiagonalBars.length)) ∧
    polynomialBestCosts (polynomialFiniteCostTableArray
      (polynomialCountedStoredDiagram I.1 z) (polynomialCountedStoredDiagram I.2 z))
      state.best := by
  let D := polynomialCountedStoredDiagram I.1 z
  let E := polynomialCountedStoredDiagram I.2 z
  let p := D.offDiagonalBars.length
  let q := E.offDiagonalBars.length
  exact polynomialAugmentAllMemoryRun_state_lengths
    (polynomialFiniteCostTableArray D E) none (leftVertices p q) (rightVertices p q)
    (leftVertices p q) emptyMatching (by simp [polynomialMatchingArrayLengths, emptyMatching])
    state h

def polynomialCandidateGrowthMemoryTraceEntries (I : Stored.Input) (z : Stored.Point) : ℕ :=
  (polynomialCandidateGrowthMemoryTrace I z).map
    (polynomialGrowthCallStorageEntries
      (p := (polynomialCountedStoredDiagram I.1 z).offDiagonalBars.length)
      (q := (polynomialCountedStoredDiagram I.2 z).offDiagonalBars.length)) |>.sum

private theorem list_sum_map_add {α : Type*} (xs : List α) (f g : α → ℕ) :
    (xs.map (fun x => f x + g x)).sum = (xs.map f).sum + (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [ih]
      omega

private theorem list_sum_map_const {α : Type*} (xs : List α) (c : ℕ) :
    (xs.map fun _ => c).sum = xs.length * c := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      rw [ih]
      rw [Nat.add_mul]
      simp only [one_mul]
      omega

private theorem growthCallStorageEntries_map_sum {p q : ℕ}
    (xs : List (GrowthState p q ℚ)) :
    (xs.map (polynomialGrowthCallStorageEntries (p := p) (q := q))).sum =
      (xs.map growthStateStorageEntries).sum +
        xs.length * (16 * (p + q) ^ 2 + 32 * (p + q)) := by
  change (xs.map (fun tree => growthStateStorageEntries tree +
    (16 * (p + q) ^ 2 + 32 * (p + q)))).sum = _
  rw [list_sum_map_add xs growthStateStorageEntries
    (fun _ => 16 * (p + q) ^ 2 + 32 * (p + q))]
  rw [list_sum_map_const]

/-- The actual threshold-free matching trace for one polynomial candidate has a quartic
entry envelope, including intermediate storage within each reached growth step. -/
theorem polynomialCandidateGrowthMemoryTrace_entries_le (I : Stored.Input) (z : Stored.Point) :
    polynomialCandidateGrowthMemoryTraceEntries I z ≤
      512 * (polynomialInputSize I + 1) ^ 4 := by
  let D := polynomialCountedStoredDiagram I.1 z
  let E := polynomialCountedStoredDiagram I.2 z
  let p := D.offDiagonalBars.length
  let q := E.offDiagonalBars.length
  let n := polynomialInputSize I
  have hleft : D.finiteBars.length ≤ 2 * (I.1.g + I.1.r) := by
    have h := polynomialCountedBarcodeOutput_size (storeRectColumns I.1.coeff)
      (fun j => max (z.1 * I.1.gen j 0) ((1 - z.1) * I.1.gen j 1 - z.2))
      (fun i => max (z.1 * I.1.rel i 0) ((1 - z.1) * I.1.rel i 1 - z.2))
    have h' : D.finiteBars.length + D.essentialBirths.length ≤
        2 * (I.1.g + I.1.r) := by
      simpa [D, polynomialCountedStoredDiagram] using h
    omega
  have hright : E.finiteBars.length ≤ 2 * (I.2.g + I.2.r) := by
    have h := polynomialCountedBarcodeOutput_size (storeRectColumns I.2.coeff)
      (fun j => max (z.1 * I.2.gen j 0) ((1 - z.1) * I.2.gen j 1 - z.2))
      (fun i => max (z.1 * I.2.rel i 0) ((1 - z.1) * I.2.rel i 1 - z.2))
    have h' : E.finiteBars.length + E.essentialBirths.length ≤
        2 * (I.2.g + I.2.r) := by
      simpa [E, polynomialCountedStoredDiagram] using h
    omega
  have hp : p ≤ D.finiteBars.length := by
    dsimp [p, D, RationalBottleneck.RationalDiagram.offDiagonalBars]
    exact List.length_filter_le _ _
  have hq : q ≤ E.finiteBars.length := by
    dsimp [q, E, RationalBottleneck.RationalDiagram.offDiagonalBars]
    exact List.length_filter_le _ _
  have hs : p + q ≤ 2 * n := by
    dsimp [n, polynomialInputSize]
    omega
  have htree := polynomialTreeGrowthMemoryTrace_entries_le
    (polynomialFiniteCostTableArray D E)
  let trace := polynomialCandidateGrowthMemoryTrace I z
  have htraceLen : trace.length ≤ (p + q) * (p + q + 1) := by
    have h := polynomialAugmentAllMemoryRun_trace_length_le
      (polynomialFiniteCostTableArray D E) none (leftVertices p q) (rightVertices p q)
      (leftVertices p q) (emptyMatching (p := p) (q := q))
    have hleftLen : (leftVertices p q).length = p + q := by
      simp [leftVertices]
    simpa [trace, polynomialCandidateGrowthMemoryTrace, D, E, p, q, hleftLen] using h
  have hscale₁ : p + q + 1 ≤ 2 * (n + 1) := by omega
  have hscale₂ : (p + q) ^ 2 + 6 * (p + q) ≤ 8 * (n + 1) ^ 2 := by
    nlinarith [Nat.zero_le (p + q), Nat.zero_le ((p + q) ^ 2), Nat.zero_le n]
  have hproduct :
      (p + q) * (p + q + 1) * ((p + q) ^ 2 + 6 * (p + q)) ≤
        32 * n * (n + 1) ^ 3 := by
    calc
      _ ≤ (2 * n) * (2 * (n + 1)) * (8 * (n + 1) ^ 2) := by
        exact Nat.mul_le_mul (Nat.mul_le_mul hs hscale₁) hscale₂
      _ = 32 * n * (n + 1) ^ 3 := by ring
  have hsmall : 32 * n ≤ 64 * (n + 1) := by omega
  have hbound : 32 * n * (n + 1) ^ 3 ≤ 64 * (n + 1) ^ 4 := by
    calc
      32 * n * (n + 1) ^ 3 ≤ 64 * (n + 1) * (n + 1) ^ 3 :=
        Nat.mul_le_mul_right _ hsmall
      _ = 64 * (n + 1) ^ 4 := by ring
  have hsum :
      ((trace.map growthStateStorageEntries).sum) ≤
        (p + q) * (p + q + 1) * ((p + q) ^ 2 + 6 * (p + q)) := by
    simpa [trace, polynomialCandidateGrowthMemoryTrace, D, E, p, q] using htree
  have htraceDecomp : polynomialCandidateGrowthMemoryTraceEntries I z =
      (trace.map growthStateStorageEntries).sum +
        trace.length * (16 * (p + q) ^ 2 + 32 * (p + q)) := by
    simpa [polynomialCandidateGrowthMemoryTraceEntries, trace, D, E, p, q] using
      growthCallStorageEntries_map_sum
        (p := D.offDiagonalBars.length) (q := E.offDiagonalBars.length)
        (polynomialCandidateGrowthMemoryTrace I z)
  have hstates := hsum.trans (hproduct.trans hbound)
  have htraceLen' : trace.length ≤ 4 * (n + 1) ^ 2 := by
    have hfirst : p + q ≤ 2 * (n + 1) := by omega
    have hsecond : p + q + 1 ≤ 2 * (n + 1) := by omega
    calc
      trace.length ≤ (p + q) * (p + q + 1) := htraceLen
      _ ≤ 4 * (n + 1) ^ 2 := by
        calc
          (p + q) * (p + q + 1) ≤ (2 * (n + 1)) * (2 * (n + 1)) :=
            Nat.mul_le_mul hfirst hsecond
          _ = 4 * (n + 1) ^ 2 := by ring
  have hperTrace : 16 * (p + q) ^ 2 + 32 * (p + q) ≤
      64 * (n + 1) ^ 2 := by
    have hsquare' : (p + q) ^ 2 ≤ (2 * n) ^ 2 := Nat.pow_le_pow_left hs 2
    have hsquare : (p + q) ^ 2 ≤ 4 * n ^ 2 := by
      calc
        (p + q) ^ 2 ≤ (2 * n) ^ 2 := hsquare'
        _ = 4 * n ^ 2 := by ring
    nlinarith [hsquare, hs, Nat.zero_le n]
  have hoverhead : trace.length * (16 * (p + q) ^ 2 + 32 * (p + q)) ≤
      256 * (n + 1) ^ 4 := by
    calc
      _ ≤ (4 * (n + 1) ^ 2) * (64 * (n + 1) ^ 2) :=
        Nat.mul_le_mul htraceLen' hperTrace
      _ = 256 * (n + 1) ^ 4 := by ring
  rw [htraceDecomp]
  nlinarith [hstates, hoverhead]

theorem polynomialTreeGrowthStackStorageBound_le (p q n : ℕ)
    (hpq : p + q ≤ 2 * n) :
    polynomialTreeGrowthStackStorageBound p q ≤ 16 * (n + 1) ^ 3 := by
  have hfirst : p + q + 1 ≤ 2 * (n + 1) := by omega
  have hsecond : (p + q) ^ 2 + 6 * (p + q) ≤ 8 * (n + 1) ^ 2 := by
    nlinarith [Nat.zero_le (p + q), Nat.zero_le ((p + q) ^ 2), Nat.zero_le n]
  unfold polynomialTreeGrowthStackStorageBound
  calc
    (p + q + 1) * ((p + q) ^ 2 + 6 * (p + q)) ≤
        (2 * (n + 1)) * (8 * (n + 1) ^ 2) :=
      Nat.mul_le_mul hfirst hsecond
    _ = 16 * (n + 1) ^ 3 := by ring

/-- Count both the raw form list and its normalized copy, the nested pair-fold frames,
the counted barcode storage, the two matrix inputs, the off-diagonal cost arrays, the
growth-call stack envelope, and the matching tables. -/
def polynomialRunWorkingSetEntries (I : Stored.Input) (z : Stored.Point) : ℕ :=
  let leftDiagram := polynomialCountedStoredDiagram I.1 z
  let rightDiagram := polynomialCountedStoredDiagram I.2 z
  let forms := (polynomialFormsCounted I).1.2
  (polynomialRawForms I).length + forms.length + polynomialPairFoldFrameBound forms +
    polynomialRectColumnsStorageEntries I.1.coeff +
    polynomialRectColumnsStorageEntries I.2.coeff +
    polynomialCountedBarcodeStorageEntries (storeRectColumns I.1.coeff)
      (fun j => max (z.1 * I.1.gen j 0) ((1 - z.1) * I.1.gen j 1 - z.2))
      (fun i => max (z.1 * I.1.rel i 0) ((1 - z.1) * I.1.rel i 1 - z.2)) +
    polynomialCountedBarcodeStorageEntries (storeRectColumns I.2.coeff)
      (fun j => max (z.1 * I.2.gen j 0) ((1 - z.1) * I.2.gen j 1 - z.2))
      (fun i => max (z.1 * I.2.rel i 0) ((1 - z.1) * I.2.rel i 1 - z.2)) +
    leftDiagram.offDiagonalBars.toArray.size + rightDiagram.offDiagonalBars.toArray.size +
    polynomialFormsConstructionStorageEntries I +
    polynomialCandidateConstructionStorageEntries I z +
    polynomialCandidateGrowthMemoryTraceEntries I z +
    polynomialMatchingStorageEntries leftDiagram rightDiagram

theorem polynomialRunWorkingSetEntries_le (I : Stored.Input) (z : Stored.Point) :
    polynomialRunWorkingSetEntries I z ≤ 8192 * (polynomialInputSize I + 1) ^ 4 := by
  let n := polynomialInputSize I
  let D := polynomialCountedStoredDiagram I.1 z
  let E := polynomialCountedStoredDiagram I.2 z
  have hraw : (polynomialRawForms I).length ≤ 1024 * (n + 1) ^ 4 := by
    rw [polynomialRawForms_length]
    nlinarith [Nat.zero_le n, Nat.zero_le (n ^ 2), Nat.zero_le (n ^ 3),
      Nat.zero_le (n ^ 4)]
  have hforms : (polynomialFormsCounted I).1.2.length ≤ 1024 * (n + 1) ^ 4 := by
    simpa [n] using polynomialFormsStorage_length I
  have hframes := polynomialPairFold_pending_frames_le
    (polynomialFormsCounted I).1.2
  have hframes' : polynomialPairFoldFrameBound (polynomialFormsCounted I).1.2 ≤
      1024 * (n + 1) ^ 4 + 1 := by
    have h := hframes
    omega
  have hmatrix : polynomialRectColumnsStorageEntries I.1.coeff +
      polynomialRectColumnsStorageEntries I.2.coeff ≤ n ^ 2 + n := by
    rw [polynomialRectColumnsStorageEntries_eq, polynomialRectColumnsStorageEntries_eq]
    have hMatrix := polynomialMatrixEntries_le I
    have hGenerators : I.1.g + I.2.g ≤ n := by
      dsimp [n, polynomialInputSize]
      omega
    dsimp [polynomialMatrixEntries] at hMatrix
    dsimp [n]
    omega
  have hbarcode :
      polynomialCountedBarcodeStorageEntries (storeRectColumns I.1.coeff)
          (fun j => max (z.1 * I.1.gen j 0) ((1 - z.1) * I.1.gen j 1 - z.2))
          (fun i => max (z.1 * I.1.rel i 0) ((1 - z.1) * I.1.rel i 1 - z.2)) +
        polynomialCountedBarcodeStorageEntries (storeRectColumns I.2.coeff)
          (fun j => max (z.1 * I.2.gen j 0) ((1 - z.1) * I.2.gen j 1 - z.2))
          (fun i => max (z.1 * I.2.rel i 0) ((1 - z.1) * I.2.rel i 1 - z.2)) ≤
      2 * n ^ 2 + 9 * n := by
    have hleft := polynomialCountedBarcodeStorageEntries_le
      (storeRectColumns I.1.coeff)
      (fun j => max (z.1 * I.1.gen j 0) ((1 - z.1) * I.1.gen j 1 - z.2))
      (fun i => max (z.1 * I.1.rel i 0) ((1 - z.1) * I.1.rel i 1 - z.2))
    have hright := polynomialCountedBarcodeStorageEntries_le
      (storeRectColumns I.2.coeff)
      (fun j => max (z.1 * I.2.gen j 0) ((1 - z.1) * I.2.gen j 1 - z.2))
      (fun i => max (z.1 * I.2.rel i 0) ((1 - z.1) * I.2.rel i 1 - z.2))
    dsimp [n, polynomialInputSize]
    nlinarith [Nat.zero_le ((I.1.g + I.1.r) * (I.2.g + I.2.r))]
  have hp : D.offDiagonalBars.length ≤ D.finiteBars.length := by
    unfold RationalBottleneck.RationalDiagram.offDiagonalBars
    exact List.length_filter_le _ _
  have hq : E.offDiagonalBars.length ≤ E.finiteBars.length := by
    unfold RationalBottleneck.RationalDiagram.offDiagonalBars
    exact List.length_filter_le _ _
  have hleftOutput : D.finiteBars.length ≤ 2 * (I.1.g + I.1.r) := by
    have h := polynomialCountedBarcodeOutput_size (storeRectColumns I.1.coeff)
      (fun j => max (z.1 * I.1.gen j 0) ((1 - z.1) * I.1.gen j 1 - z.2))
      (fun i => max (z.1 * I.1.rel i 0) ((1 - z.1) * I.1.rel i 1 - z.2))
    have h' : D.finiteBars.length + D.essentialBirths.length ≤
        2 * (I.1.g + I.1.r) := by
      simpa [D, polynomialCountedStoredDiagram] using h
    omega
  have hrightOutput : E.finiteBars.length ≤ 2 * (I.2.g + I.2.r) := by
    have h := polynomialCountedBarcodeOutput_size (storeRectColumns I.2.coeff)
      (fun j => max (z.1 * I.2.gen j 0) ((1 - z.1) * I.2.gen j 1 - z.2))
      (fun i => max (z.1 * I.2.rel i 0) ((1 - z.1) * I.2.rel i 1 - z.2))
    have h' : E.finiteBars.length + E.essentialBirths.length ≤
        2 * (I.2.g + I.2.r) := by
      simpa [E, polynomialCountedStoredDiagram] using h
    omega
  have hpq : D.offDiagonalBars.length + E.offDiagonalBars.length ≤ 2 * n := by
    have hp' := hp.trans hleftOutput
    have hq' := hq.trans hrightOutput
    dsimp [n, polynomialInputSize]
    omega
  have harrays : D.offDiagonalBars.toArray.size + E.offDiagonalBars.toArray.size ≤
      2 * n := by
    rcases polynomialFiniteCostTableArray_storage_lengths D E with ⟨hD, hE⟩
    rw [hD, hE]
    have hfinite := Nat.add_le_add hleftOutput hrightOutput
    have hfinite' : D.finiteBars.length + E.finiteBars.length ≤ 2 * n := by
      dsimp [n, polynomialInputSize] at hfinite ⊢
      omega
    exact (Nat.add_le_add hp hq).trans hfinite'
  have htree : polynomialCandidateGrowthMemoryTraceEntries I z ≤
      512 * (n + 1) ^ 4 := polynomialCandidateGrowthMemoryTrace_entries_le I z
  have hformScratch : polynomialFormsConstructionStorageEntries I ≤
      512 * (n + 1) ^ 4 := by
    unfold polynomialFormsConstructionStorageEntries
    rw [polynomialRawForms_length]
    change 4 * (64 * n ^ 4 + n + 6) + 4 * n + 4 * (2 * n) + 4 * (8 * n ^ 2) ≤ _
    nlinarith [Nat.zero_le n, Nat.zero_le (n ^ 2), Nat.zero_le (n ^ 3),
      Nat.zero_le (n ^ 4)]
  have hcandidateScratch : polynomialCandidateConstructionStorageEntries I z ≤
      128 * (n + 1) ^ 4 := by
    let a := I.1.g + I.1.r
    let b := I.2.g + I.2.r
    let d := D.finiteBars.length + D.essentialBirths.length +
      E.finiteBars.length + E.essentialBirths.length
    have ha : a ≤ n := by dsimp [a, n, polynomialInputSize]; omega
    have hb : b ≤ n := by dsimp [b, n, polynomialInputSize]; omega
    have hleft := polynomialCountedBarcodeOutput_size (storeRectColumns I.1.coeff)
      (fun j => max (z.1 * I.1.gen j 0) ((1 - z.1) * I.1.gen j 1 - z.2))
      (fun i => max (z.1 * I.1.rel i 0) ((1 - z.1) * I.1.rel i 1 - z.2))
    have hright := polynomialCountedBarcodeOutput_size (storeRectColumns I.2.coeff)
      (fun j => max (z.1 * I.2.gen j 0) ((1 - z.1) * I.2.gen j 1 - z.2))
      (fun i => max (z.1 * I.2.rel i 0) ((1 - z.1) * I.2.rel i 1 - z.2))
    have hd : d ≤ 2 * n := by
      dsimp [d, D, E, polynomialCountedStoredDiagram, n, polynomialInputSize]
      omega
    have mono {m : ℕ} (hm : m ≤ n) :
        barcodeConstructionStorageEntries m ≤ barcodeConstructionStorageEntries n := by
      unfold barcodeConstructionStorageEntries
      have hsq := Nat.pow_le_pow_left hm 2
      exact Nat.mul_le_mul (by omega) (by omega)
    have hsq := Nat.pow_le_pow_left (show d + 1 ≤ 2 * n + 1 by omega) 2
    change barcodeConstructionStorageEntries a + barcodeConstructionStorageEntries b +
      8 * (d + 1) ^ 2 ≤ _
    have hma := mono ha
    have hmb := mono hb
    unfold barcodeConstructionStorageEntries at hma hmb
    unfold barcodeConstructionStorageEntries
    nlinarith [Nat.zero_le n, Nat.zero_le (n ^ 2), Nat.zero_le (n ^ 3),
      Nat.zero_le (n ^ 4)]
  have hmatch : polynomialMatchingStorageEntries D E ≤ 4 * n := by
    simpa [D, E, n] using polynomialCandidateMatchingTables_length I z
  have htotal : polynomialRunWorkingSetEntries I z ≤
      4224 * (n + 1) ^ 4 + 1 + 7 * n ^ 2 + 28 * n := by
    dsimp only [polynomialRunWorkingSetEntries]
    dsimp only [D, E] at harrays hmatch
    omega
  have hN : 1 ≤ n + 1 := by omega
  have hN3 : (n + 1) ^ 3 ≤ (n + 1) ^ 4 := by
    calc
      (n + 1) ^ 3 = (n + 1) ^ 3 * 1 := by simp
      _ ≤ (n + 1) ^ 3 * (n + 1) := Nat.mul_le_mul_left _ hN
      _ = (n + 1) ^ 4 := by ring
  nlinarith only [htotal, hN3, Nat.zero_le n, Nat.zero_le (n ^ 2),
    Nat.zero_le ((n + 1) ^ 4)]

/-- Each reached growth call's arrays and paths occur in the candidate working-set sum. -/
theorem polynomialReachedGrowthStorage_le (I : Stored.Input) (z : Stored.Point)
    {state : GrowthState (polynomialCountedStoredDiagram I.1 z).offDiagonalBars.length
      (polynomialCountedStoredDiagram I.2 z).offDiagonalBars.length ℚ}
    (hstate : state ∈ polynomialCandidateGrowthMemoryTrace I z) :
    polynomialGrowthCallStorageEntries state ≤ polynomialRunWorkingSetEntries I z := by
  have hmem : polynomialGrowthCallStorageEntries state ∈
      (polynomialCandidateGrowthMemoryTrace I z).map polynomialGrowthCallStorageEntries :=
    List.mem_map.mpr ⟨state, hstate, rfl⟩
  have aux (x : ℕ) (xs : List ℕ) (hx : x ∈ xs) : x ≤ xs.sum := by
    induction xs with
    | nil => simp at hx
    | cons a xs ih =>
      rcases List.mem_cons.mp hx with rfl | hx
      · simp
      · exact (ih hx).trans (by simp)
  have hentries : polynomialGrowthCallStorageEntries state ≤
      polynomialCandidateGrowthMemoryTraceEntries I z := aux _ _ hmem
  refine hentries.trans ?_
  dsimp only [polynomialRunWorkingSetEntries]
  omega

/-- The working-set bound applies at every accepted pair and every growth call it reaches. -/
theorem polynomialReachedGrowthStorage_bound (I : Stored.Input) (z : Stored.Point)
    {state : GrowthState (polynomialCountedStoredDiagram I.1 z).offDiagonalBars.length
      (polynomialCountedStoredDiagram I.2 z).offDiagonalBars.length ℚ}
    (hstate : state ∈ polynomialCandidateGrowthMemoryTrace I z) :
    polynomialGrowthCallStorageEntries state ≤ 8192 * (polynomialInputSize I + 1) ^ 4 :=
  (polynomialReachedGrowthStorage_le I z hstate).trans (polynomialRunWorkingSetEntries_le I z)

end TDA.Persistence.RationalSliceMatching
