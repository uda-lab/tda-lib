import TDA.Persistence.ThresholdMatching.TreeGrowth.Matching

set_option autoImplicit false

namespace TDA.Persistence.ThresholdMatching

universe u v

/-- The data of one alternating-tree growth on the dummy-completed graph: the matching, a root,
Boolean masks of reached left and right vertices (indexed by `leftIndex` and `rightIndex`), a
stored path for each left vertex, and a stored cheapest-edge entry for each right vertex. The
fields are not constrained; `GrowthInvariant` states the intended relations between them. -/
structure GrowthState (p q : ℕ) (κ : Type u) where
  matching : MatchingState p q
  root : Fin p ⊕ Fin q
  reachedLeft : Array Bool
  reachedRight : Array Bool
  pathLeft : Array (List ((Fin p ⊕ Fin q) × (Fin q ⊕ Fin p)))
  best : Array (Option (WithBot κ × (Fin p ⊕ Fin q)))

/-- Read a Boolean mask, treating an out-of-range index as false. -/
def maskAt (a : Array Bool) (i : ℕ) : Bool := (a[i]?).getD false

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

/-- The right vertices marked in a reached-vertex mask. -/
def rightMaskSet {p q : ℕ} (a : Array Bool) : Finset (Fin q ⊕ Fin p) :=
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

def pathAt {p q : ℕ} {κ : Type u}
    (tree : GrowthState p q κ) (l : Fin p ⊕ Fin q) :
    List ((Fin p ⊕ Fin q) × (Fin q ⊕ Fin p)) :=
  (tree.pathLeft[leftIndex l]?).getD []

/-- Updating the stored path of one left vertex leaves a different path unchanged. -/
theorem pathAt_set_ne {p q : ℕ} {κ : Type u}
    (tree : GrowthState p q κ) (l l' : Fin p ⊕ Fin q)
    (hne : l ≠ l')
    (path : List ((Fin p ⊕ Fin q) × (Fin q ⊕ Fin p))) :
    pathAt { tree with pathLeft := tree.pathLeft.set! (leftIndex l) path } l' =
      pathAt tree l' := by
  have hidx : leftIndex l ≠ leftIndex l' := fun he => hne (leftIndex_injective he)
  simp only [pathAt, Array.set!_eq_setIfInBounds]
  rw [Array.getElem?_setIfInBounds_ne hidx]

/-- Updating a left vertex's stored path makes that path readable at its index. -/
theorem pathAt_set_same {p q : ℕ} {κ : Type u}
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

/-- Read one vertex's current best known candidate from the stored array. -/
def bestArrayAt {p q : ℕ} {κ : Type u}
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

def BestMinimum {p q : ℕ} {κ : Type u} [LinearOrder κ]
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

def BestInvariant {p q : ℕ} {κ : Type u} [LinearOrder κ]
    (C : CostTable p q κ) (tree : GrowthState p q κ) : Prop :=
  ∀ r, ¬rightReached tree r →
    BestMinimum C (leftMaskSet tree.reachedLeft) r (bestAt tree r)

def GrowthInvariant {p q : ℕ} {κ : Type u} [LinearOrder κ]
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

inductive GrowthOutcome (p q : ℕ) where
  | augmented : MatchingState p q → GrowthOutcome p q
  | hall : HallCertificate p q → GrowthOutcome p q
  | stalled : MatchingState p q → GrowthOutcome p q

inductive GrowthCompletion (p q : ℕ) where
  | finished : MatchingState p q → GrowthCompletion p q
  | hall : MatchingState p q → HallCertificate p q → GrowthCompletion p q
  | stalled : MatchingState p q → GrowthCompletion p q

def tickN {κ : Type u} : ℕ → TickM κ (PUnit.{u + 1})
  | 0 => pure PUnit.unit
  | n + 1 => do
      tick
      tickN n

/-- Counted update of the stored entry of the right vertex `r` after the left vertex `l` is
reached: when `r` is not marked reached and `l r` is an edge whose cost is smaller than the
stored cost, or no cost is stored, `(cost, l)` is written with `Array.set!` (which leaves an
out-of-range array unchanged); otherwise the array is unchanged. -/
def updateBestAt {p q : ℕ} {κ : Type u} [LinearOrder κ]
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

def updateBestForLeft {p q : ℕ} {κ : Type u} [LinearOrder κ]
    (C : CostTable p q κ) (reachedRight : Array Bool)
    (best : Array (Option (WithBot κ × (Fin p ⊕ Fin q))))
    (l : Fin p ⊕ Fin q) :
    List (Fin q ⊕ Fin p) → TickM κ (Array (Option (WithBot κ × (Fin p ⊕ Fin q))))
  | [] => (best, 0)
  | r :: rs =>
      let head := updateBestAt C reachedRight best l r
      let tail := updateBestForLeft C reachedRight head.1 l rs
      (tail.1, tail.2 + head.2)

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

def initializeGrowthTree {p q : ℕ} {κ : Type u}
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

/-- Initialization allocates a full path table and leaves each stored path empty. -/
theorem initializeGrowthTree_pathBound {p q : ℕ} {κ : Type u}
    [LinearOrder κ] (C : CostTable p q κ)
    (root : Fin p ⊕ Fin q) (matching : MatchingState p q) :
    (initializeGrowthTree C root matching).1.pathLeft.size = p + q ∧
      ∀ l, (pathAt (initializeGrowthTree C root matching).1 l).length ≤ 0 := by
  constructor
  · simp [initializeGrowthTree]
  · intro l
    simp [initializeGrowthTree, pathAt, leftIndex_lt]

/-- A free root and invariant matching initialize a valid alternating-tree state. -/
theorem initializeGrowthTree_invariant {p q : ℕ} {κ : Type u}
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

abbrev ScanEntry {p q : ℕ} (κ : Type u) :=
  (Fin q ⊕ Fin p) × (WithBot κ × (Fin p ⊕ Fin q))

private def scanEntryCost {p q : ℕ} {κ : Type u} (entry : ScanEntry (p := p) (q := q) κ) :
    WithBot κ := entry.2.1

/-- Keep the lower-cost entry when extending the current scan minimum. -/
def betterEntry {p q : ℕ} {κ : Type u} [LinearOrder κ]
    (old candidate : Option (ScanEntry (p := p) (q := q) κ)) :
    Option (ScanEntry (p := p) (q := q) κ) :=
  match candidate with
  | none => old
  | some entry =>
      match old with
      | none => some entry
      | some oldEntry =>
          if scanEntryCost entry < scanEntryCost oldEntry then some entry else old

/-- Counted scan of the listed right vertices, starting from `selected`: vertices marked reached
and vertices without a stored entry are skipped, a stored entry replaces the current selection
when its cost is strictly smaller, and `selected` is returned unchanged on the empty list. -/
def scanBest {p q : ℕ} {κ : Type u} [LinearOrder κ]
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


/-- A growth tree with one more reached left than right vertex has a threshold-feasible
edge from the tree to an unreached right vertex whenever a perfect matching exists. -/
theorem growth_crossing_edge {p q : ℕ} {κ : Type u}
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

def hallReachedLeft {p q : ℕ} (H : HallCertificate p q)
    (l : Fin p ⊕ Fin q) : Bool :=
  (H.leftReached[leftIndex l]?).getD false

def hallReachedRight {p q : ℕ} (H : HallCertificate p q)
    (r : Fin q ⊕ Fin p) : Bool :=
  (H.rightReached[rightIndex r]?).getD false

/-- A Hall certificate at threshold `t` is valid when its masks have size `p + q`, it reaches
strictly more left than right vertices, and every edge of cost at most `t` from a reached left
vertex ends at a reached right vertex (a Hall obstruction at `t`). -/
def HallCertificateValid {p q : ℕ} {κ : Type u}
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

/-- Counted growth of the alternating tree with at most `fuel` steps. Each step selects a stored
entry with `scanBest` on the listed right vertices; it returns the current masks as a Hall
certificate when that cost exceeds the threshold, augments the matching along the stored path
when the right vertex is unmatched, and otherwise marks its mate reached and continues. With no
selectable entry or no fuel left it reports a stall. Augmentation and validity of the Hall
certificate are proved under the invariants of `growSteps_spec`. -/
def growSteps {p q : ℕ} {κ : Type u} [LinearOrder κ]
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
                    (tree.reachedRight.set! (rightIndex r) true) tree.best l' rights).1
                  }).1.down := by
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

def GrowthOutcomeSpec {p q : ℕ} {κ : Type u}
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

/-- With a perfect matching at `limit`, each structurally bounded growth run satisfies its
completion specification using the remaining unreached-right count as fuel. -/
theorem growSteps_spec {p q : ℕ} {κ : Type u}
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


end TDA.Persistence.ThresholdMatching
