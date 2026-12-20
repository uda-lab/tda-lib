import TDA.Persistence.RationalSlicePolynomial
import TDA.Persistence.Reduction.CountedPresentationBarcode
import TDA.Persistence.ThresholdMatching.TreeGrowth.Correctness
import TDA.Persistence.ThresholdMatching.EssentialBackend

set_option autoImplicit false

namespace TDA.Persistence.RationalSliceMatching

open TDA.Persistence.ThresholdMatching
open TDA.Persistence.Reduction.Counted.PresentationBarcode

def polynomialMatrixEntries (I : Stored.Input) : ℕ :=
  I.1.g * I.1.r + I.2.g * I.2.r

theorem polynomialMatrixEntries_le (I : Stored.Input) :
    polynomialMatrixEntries I ≤ polynomialInputSize I ^ 2 := by
  let a := I.1.g
  let b := I.1.r
  let c := I.2.g
  let d := I.2.r
  let n := a + b + c + d
  have ha : a ≤ n := by dsimp [n]; omega
  have hb : b ≤ n := by dsimp [n]; omega
  have hc : c ≤ n := by dsimp [n]; omega
  have hd : d ≤ n := by dsimp [n]; omega
  have hab := Nat.mul_le_mul ha hb
  have hcd := Nat.mul_le_mul hc hd
  have hcross : a * b + c * d ≤ n * n := by
    dsimp [n] at *
    nlinarith [Nat.zero_le (a * b), Nat.zero_le (a * c), Nat.zero_le (a * d),
      Nat.zero_le (b * c), Nat.zero_le (b * d), Nat.zero_le (c * d)]
  change a * b + c * d ≤ _
  simpa [n, polynomialInputSize, a, b, c, d, pow_two] using hcross

theorem polynomialTreeGrowthPartner_length {p q : ℕ} {κ : Type*}
    [LinearOrder κ] [Zero κ] [DecidableLE κ] (C : CostTable p q κ) :
    ((treeGrowthCounted C none).1.partner).size = p + q := by
  change (treeGrowth C).partner.size = p + q
  obtain ⟨limit, hlimit⟩ := C.leastFeasibleThreshold_exists
  rcases C.leastFeasibleThreshold_spec hlimit with ⟨_, hperfect, _⟩
  obtain ⟨matching, hrun, hinvariant, _⟩ := augmentAll_full_spec limit hperfect
  have hrun' := hrun
  simp only [emptyMatching] at hrun'
  have hresult : treeGrowth C =
      ({ partner := matching.left,
          value := (matchingValue C (leftVertices p q) matching).1 } :
        TreeGrowthResult p q κ) := by
    simp [treeGrowth, treeGrowthCounted, packageOutput, hrun', tickM_fst_bind]; rfl
  rw [hresult]
  exact hinvariant.1

def polynomialMatchingStorageEntries (D E : RationalBottleneck.RationalDiagram) : ℕ :=
  2 * (D.offDiagonalBars.length + E.offDiagonalBars.length) +
    D.essentialBirths.length + E.essentialBirths.length

theorem polynomialMatchingStorage_le (D E : RationalBottleneck.RationalDiagram) :
    polynomialMatchingStorageEntries D E ≤
      2 * (D.finiteBars.length + D.essentialBirths.length +
        E.finiteBars.length + E.essentialBirths.length) := by
  unfold polynomialMatchingStorageEntries RationalBottleneck.RationalDiagram.offDiagonalBars
  have hD : (D.finiteBars.filter fun p => p.1 ≠ p.2).length ≤ D.finiteBars.length :=
    List.length_filter_le _ _
  have hE : (E.finiteBars.filter fun p => p.1 ≠ p.2).length ≤ E.finiteBars.length :=
    List.length_filter_le _ _
  omega

theorem polynomialEssentialSorted_length (xs : List ℚ) :
    (xs.insertionSort (· ≤ ·)).length = xs.length := by
  simp

theorem polynomialFormsStorage_length (I : Stored.Input) :
    (polynomialFormsCounted I).1.2.length ≤
      1024 * (polynomialInputSize I + 1) ^ 4 := by
  rw [polynomialFormsCounted_forms_eq, List.length_map, polynomialRawForms_length]
  nlinarith [Nat.zero_le (polynomialInputSize I ^ 2),
    Nat.zero_le (polynomialInputSize I ^ 3), Nat.zero_le (polynomialInputSize I ^ 4)]

private theorem polynomialList_length_filterMap_le {α β : Type*} (f : α → Option β) :
    ∀ xs : List α, (xs.filterMap f).length ≤ xs.length := by
  intro xs
  induction xs with
  | nil => simp
  | cons x xs ih =>
      cases h : f x <;> simp [List.filterMap, h] <;> omega

private theorem polynomialPivotDataFromPivots_lengths {m : ℕ}
    (pivots : Vector (Option (Fin m)) m) :
    (TDA.Persistence.Reduction.Counted.pivotDataFromPivots pivots).1.length ≤ m ∧
      (TDA.Persistence.Reduction.Counted.pivotDataFromPivots pivots).2.length ≤ m := by
  unfold TDA.Persistence.Reduction.Counted.pivotDataFromPivots
  constructor
  · calc
      _ ≤ (List.finRange m).length := polynomialList_length_filterMap_le _ _
      _ = m := by simp
  · exact le_trans (List.length_filter_le _ _) (by simp)

private theorem polynomialCountedPivotData_lengths {m : ℕ} {k : Type*}
    [Field k] [DecidableEq k] (d : TDA.Persistence.Reduction.Counted.Columns m k) :
    (TDA.Persistence.Reduction.Counted.countedPivotData d).1.1.length ≤ m ∧
      (TDA.Persistence.Reduction.Counted.countedPivotData d).1.2.length ≤ m := by
  unfold TDA.Persistence.Reduction.Counted.countedPivotData
  dsimp only
  exact polynomialPivotDataFromPivots_lengths _

theorem polynomialCountedBarcodeOutput_size {g r : ℕ} {k : Type*}
    [Field k] [DecidableEq k] (A : RectColumns g r k)
    (hg : Fin g → ℚ) (hr : Fin r → ℚ) :
    (countedBarcodeOutput A hg hr).1.1.length +
        (countedBarcodeOutput A hg hr).1.2.length ≤ 2 * (g + r) := by
  let eventResult := countedEventOrder hg hr
  let blockResult := countedBlockTable A eventResult.1
  let dataResult := TDA.Persistence.Reduction.Counted.countedPivotData blockResult.1
  change
    (dataResult.1.1.filterMap (fun q =>
      match eventResult.1.get q.1, eventResult.1.get q.2 with
      | .inl j, .inr i => if hg j < hr i then some (hg j, hr i) else none
      | _, _ => none)).length +
      (dataResult.1.2.filterMap (fun p =>
        match eventResult.1.get p with
        | .inl j => some (hg j)
        | .inr _ => none)).length ≤ 2 * (g + r)
  have hpiv := polynomialCountedPivotData_lengths blockResult.1
  have hfinite :
      (dataResult.1.1.filterMap (fun q =>
        match eventResult.1.get q.1, eventResult.1.get q.2 with
        | .inl j, .inr i => if hg j < hr i then some (hg j, hr i) else none
        | _, _ => none)).length ≤ g + r := by
    exact (polynomialList_length_filterMap_le _ _).trans hpiv.1
  have hessential :
      (dataResult.1.2.filterMap (fun p =>
        match eventResult.1.get p with
        | .inl j => some (hg j)
        | .inr _ => none)).length ≤ g + r := by
    exact (polynomialList_length_filterMap_le _ _).trans hpiv.2
  omega

def polynomialCountedStoredDiagram (X : Stored.Presentation) (z : Stored.Point) :
    RationalBottleneck.RationalDiagram :=
  let bars := countedBarcodeOutput (storeRectColumns X.coeff)
    (fun j => max (z.1 * X.gen j 0) ((1 - z.1) * X.gen j 1 - z.2))
    (fun i => max (z.1 * X.rel i 0) ((1 - z.1) * X.rel i 1 - z.2))
  ⟨bars.1.1, bars.1.2⟩

theorem polynomialCandidateMatchingTables_length (I : Stored.Input) (z : Stored.Point) :
    polynomialMatchingStorageEntries (polynomialCountedStoredDiagram I.1 z)
        (polynomialCountedStoredDiagram I.2 z) ≤ 4 * polynomialInputSize I := by
  apply le_trans (polynomialMatchingStorage_le _ _)
  have hleft := polynomialCountedBarcodeOutput_size (storeRectColumns I.1.coeff)
    (fun j => max (z.1 * I.1.gen j 0) ((1 - z.1) * I.1.gen j 1 - z.2))
    (fun i => max (z.1 * I.1.rel i 0) ((1 - z.1) * I.1.rel i 1 - z.2))
  have hright := polynomialCountedBarcodeOutput_size (storeRectColumns I.2.coeff)
    (fun j => max (z.1 * I.2.gen j 0) ((1 - z.1) * I.2.gen j 1 - z.2))
    (fun i => max (z.1 * I.2.rel i 0) ((1 - z.1) * I.2.rel i 1 - z.2))
  have hsum : (polynomialCountedStoredDiagram I.1 z).finiteBars.length +
      (polynomialCountedStoredDiagram I.1 z).essentialBirths.length +
      (polynomialCountedStoredDiagram I.2 z).finiteBars.length +
      (polynomialCountedStoredDiagram I.2 z).essentialBirths.length ≤
    2 * polynomialInputSize I := by
    dsimp [polynomialCountedStoredDiagram, RationalBottleneck.RationalDiagram]
    have hsum := Nat.add_le_add hleft hright
    dsimp [polynomialInputSize] at hsum ⊢
    omega
  nlinarith

/-- The stored rectangular matrix has one outer slot per generator and `r` entries
in each concrete stored column. -/
theorem storeRectColumns_storage_lengths {g r : ℕ} {k : Type*}
    [Field k] [DecidableEq k] (A : Matrix (Fin r) (Fin g) k) :
    (storeRectColumns A).size = g ∧
      ∀ j : Fin g, ((storeRectColumns A).get j).size = r := by
  constructor <;> simp [storeRectColumns]

/-- Count the slots in the actual outer vector and its stored column vectors. -/
def polynomialRectColumnsStorageEntries {g r : ℕ} {k : Type*}
    [Field k] [DecidableEq k] (A : Matrix (Fin r) (Fin g) k) : ℕ :=
  (storeRectColumns A).size +
    ∑ j : Fin g, ((storeRectColumns A).get j).size

/-- The rectangular storage entry count is the outer vector plus all column entries. -/
theorem polynomialRectColumnsStorageEntries_eq {g r : ℕ} {k : Type*}
    [Field k] [DecidableEq k] (A : Matrix (Fin r) (Fin g) k) :
    polynomialRectColumnsStorageEntries A = g + g * r := by
  simp [polynomialRectColumnsStorageEntries, storeRectColumns]

/-- The counted presentation block table allocates an `(g+r)`-square vector table. -/
theorem countedBlockTable_storage_lengths {g r : ℕ} {k : Type*}
    [Field k] [DecidableEq k] (A : RectColumns g r k)
    (events : Vector (TDA.Persistence.Reduction.PresentationBarcode.Label g r) (g + r)) :
    (countedBlockTable A events).1.size = g + r ∧
      ∀ j : Fin (g + r), (((countedBlockTable A events).1).get j).size = g + r := by
  constructor <;> simp [countedBlockTable]

/-- The reduced matrix and the final pivot-owner table in counted reduction each have
the declared square dimension `m`. -/
theorem countedReduceColumns_storage_lengths {m : ℕ} {k : Type*}
    [Field k] [DecidableEq k]
    (d : TDA.Persistence.Reduction.Counted.Columns m k) :
    (TDA.Persistence.Reduction.Counted.countedReduceColumns d).1.size = m ∧
      (∀ j : Fin m,
        (((TDA.Persistence.Reduction.Counted.countedReduceColumns d).1).get j).size = m) ∧
      (let initialOwner : TDA.Persistence.Reduction.Counted.PivotOwners m :=
        Vector.replicate m none
       let state := TDA.Persistence.Reduction.Counted.reduceColumnsPrefix d initialOwner m
         (le_refl m)
       state.2.1.size = m) := by
  constructor
  · simp [TDA.Persistence.Reduction.Counted.countedReduceColumns]
  · constructor
    · intro j
      simp [TDA.Persistence.Reduction.Counted.countedReduceColumns,
        TDA.Persistence.Reduction.Counted.Columns]
    · simp

/-- The concrete event-order vector has one entry for each presentation event. -/
theorem countedEventOrder_storage_length {g r : ℕ}
    (hg : Fin g → ℚ) (hr : Fin r → ℚ) :
    (countedEventOrder hg hr).1.size = g + r := by
  simp [countedEventOrder]

/-- The `Vector.ofFn` pivot table built by `countedPivotData` has one slot per column. -/
theorem countedPivotData_pivotVector_length {m : ℕ} {k : Type*}
    [Field k] [DecidableEq k]
    (d : TDA.Persistence.Reduction.Counted.Columns m k) :
    (let reduction := TDA.Persistence.Reduction.Counted.countedReduceColumns d
     let reduced := reduction.1
     let pivots : Vector (Option (Fin m)) m :=
       Vector.ofFn fun j =>
         (TDA.Persistence.Reduction.Counted.scanColumnPivot reduced[j]).1
     pivots.size = m) := by
  simp

/-- Both pivot-data lists are filtered from `finRange m`, so each has at most `m` entries. -/
theorem countedPivotData_output_lengths {m : ℕ} {k : Type*}
    [Field k] [DecidableEq k]
    (d : TDA.Persistence.Reduction.Counted.Columns m k) :
    (TDA.Persistence.Reduction.Counted.countedPivotData d).1.1.length ≤ m ∧
      (TDA.Persistence.Reduction.Counted.countedPivotData d).1.2.length ≤ m :=
  polynomialCountedPivotData_lengths d

/-- The array copies used by the finite cost table preserve every off-diagonal bar
occurrence and have exactly the source-list lengths. -/
theorem polynomialFiniteCostTableArray_storage_lengths
    (D E : RationalBottleneck.RationalDiagram) :
    D.offDiagonalBars.toArray.size = D.offDiagonalBars.length ∧
      E.offDiagonalBars.toArray.size = E.offDiagonalBars.length := by
  simp

/-- The tree invariant fixes the actual matching and growth-array lengths. -/
theorem growthState_array_lengths_of_invariant {p q : ℕ} {κ : Type*}
    [LinearOrder κ] {C : CostTable p q κ} {bound : WithBot κ}
    {tree : GrowthState p q κ} (hInv : GrowthInvariant C bound tree) :
    tree.matching.left.size = p + q ∧
      tree.matching.right.size = p + q ∧
      tree.reachedLeft.size = p + q ∧
      tree.reachedRight.size = p + q ∧
      tree.pathLeft.size = p + q ∧
      tree.best.size = p + q := by
  rcases hInv with ⟨hleft, hright, hreachLeft, hreachRight, hpaths, hbest,
    _, _, _, _, _, _, _, _, _, _⟩
  exact ⟨hleft, hright, hreachLeft, hreachRight, hpaths, hbest⟩

/-- Actual tree states keep an unreached left slot's path empty. Initialization and
the recursive path update in `growSteps` satisfy this source-level property. -/
def growthStatePathSlotsEmptyWhenUnreached {p q : ℕ} {κ : Type*}
    (tree : GrowthState p q κ) : Prop :=
  ∀ l : Fin p ⊕ Fin q,
    maskAt tree.reachedLeft (leftIndex l) ≠ true → pathAt tree l = []

private theorem polynomialList_nodup_length_le_card {α : Type*}
    [Fintype α] [DecidableEq α] (xs : List α) (hnodup : xs.Nodup) :
    xs.length ≤ Fintype.card α := by
  calc
    xs.length = xs.toFinset.card := (List.toFinset_card_of_nodup hnodup).symm
    _ ≤ Finset.univ.card := Finset.card_le_univ _
    _ = Fintype.card α := by simp

/-- Each stored path is bounded by the finite number of right vertices. Reached paths
use `TreePath.rights_nodup`; unreached slots are empty by the path-slot property. -/
theorem growthState_pathAt_length_le_of_invariant {p q : ℕ} {κ : Type*}
    [LinearOrder κ] {C : CostTable p q κ} {bound : WithBot κ}
    {tree : GrowthState p q κ} (hInv : GrowthInvariant C bound tree)
    (hEmpty : growthStatePathSlotsEmptyWhenUnreached tree)
    (l : Fin p ⊕ Fin q) :
    (pathAt tree l).length ≤ p + q := by
  rcases hInv with ⟨_, _, _, _, _, _, _, _, _, _, _, _, hTreePath,
    _, _, _⟩
  by_cases hreach : maskAt tree.reachedLeft (leftIndex l) = true
  · have hpath := hTreePath l hreach
    have hlen := polynomialList_nodup_length_le_card
      ((pathAt tree l).map Prod.snd) (TreePath.rights_nodup hpath)
    calc
      (pathAt tree l).length = ((pathAt tree l).map Prod.snd).length := by simp
      _ ≤ Fintype.card (Fin q ⊕ Fin p) := hlen
      _ = p + q := by simp [Nat.add_comm]
  · have hnil := hEmpty l hreach
    simp [hnil]

/-- The sum of actual stored path payload entries is at most the square of the number
of vertices; the bound follows from invariant paths and the finite vertex type. -/
theorem growthState_pathEntries_le_of_invariant {p q : ℕ} {κ : Type*}
    [LinearOrder κ] {C : CostTable p q κ} {bound : WithBot κ}
    {tree : GrowthState p q κ} (hInv : GrowthInvariant C bound tree)
    (hEmpty : growthStatePathSlotsEmptyWhenUnreached tree) :
    (∑ l : Fin p ⊕ Fin q, (pathAt tree l).length) ≤ (p + q) ^ 2 := by
  calc
    (∑ l : Fin p ⊕ Fin q, (pathAt tree l).length) ≤
        ∑ _l : Fin p ⊕ Fin q, (p + q) := by
      apply Finset.sum_le_sum
      intro l hl
      exact growthState_pathAt_length_le_of_invariant hInv hEmpty l
    _ = Fintype.card (Fin p ⊕ Fin q) * (p + q) := by simp
    _ = (p + q) ^ 2 := by simp [Fintype.card_sum, pow_two]

/-- Count the slots in the matching arrays, all four tree arrays, and the path lists
stored in `pathLeft`. -/
def growthStateStorageEntries {p q : ℕ} {κ : Type*}
    (tree : GrowthState p q κ) : ℕ :=
  tree.matching.left.size + tree.matching.right.size +
    tree.reachedLeft.size + tree.reachedRight.size + tree.pathLeft.size +
    tree.best.size + ∑ l : Fin p ⊕ Fin q, (pathAt tree l).length

/-- For an invariant state whose unreached slots retain their initialized empty paths,
the actual stored entries are bounded by `(p+q)^2 + 6*(p+q)`. -/
theorem growthStateStorageEntries_le_of_invariant {p q : ℕ} {κ : Type*}
    [LinearOrder κ] {C : CostTable p q κ} {bound : WithBot κ}
    {tree : GrowthState p q κ} (hInv : GrowthInvariant C bound tree)
    (hEmpty : growthStatePathSlotsEmptyWhenUnreached tree) :
    growthStateStorageEntries tree ≤ (p + q) ^ 2 + 6 * (p + q) := by
  have hpaths := growthState_pathEntries_le_of_invariant hInv hEmpty
  rcases growthState_array_lengths_of_invariant hInv with
    ⟨hleft, hright, hreachLeft, hreachRight, hpathArray, hbest⟩
  unfold growthStateStorageEntries
  rw [hleft, hright, hreachLeft, hreachRight, hpathArray, hbest]
  omega

/-- The initialized growth state has empty path slots for every left vertex, including
unreached vertices. -/
theorem initializeGrowthTree_pathSlotsEmptyWhenUnreached {p q : ℕ} {κ : Type*}
    [LinearOrder κ] (C : CostTable p q κ) (root : Fin p ⊕ Fin q)
    (matching : MatchingState p q) :
    growthStatePathSlotsEmptyWhenUnreached
      (initializeGrowthTree C root matching).1 := by
  intro l _
  have hlen := (initializeGrowthTree_pathBound C root matching).2 l
  cases hpath : pathAt (initializeGrowthTree C root matching).1 l with
  | nil => rfl
  | cons edge rest => simp [hpath] at hlen

/-- The paired reached-mask/path update used in the recursive `growSteps` branch
preserves empty path slots for left vertices that remain unreached. -/
theorem growthStatePathSlotsEmptyWhenUnreached_update {p q : ℕ} {κ : Type*}
    {tree : GrowthState p q κ}
    (hsize : tree.reachedLeft.size = p + q)
    (hEmpty : growthStatePathSlotsEmptyWhenUnreached tree)
    (l' : Fin p ⊕ Fin q)
    (path : List ((Fin p ⊕ Fin q) × (Fin q ⊕ Fin p))) :
    growthStatePathSlotsEmptyWhenUnreached
      { tree with
        reachedLeft := tree.reachedLeft.set! (leftIndex l') true
        pathLeft := tree.pathLeft.set! (leftIndex l') path } := by
  intro l hnot
  by_cases heq : l = l'
  · subst l
    have hi : leftIndex l' < tree.reachedLeft.size := by
      rw [hsize]
      exact leftIndex_lt l'
    have hread :
        maskAt (tree.reachedLeft.set! (leftIndex l') true) (leftIndex l') = true := by
      simp [maskAt, Array.set!_eq_setIfInBounds, hi]
    exact (hnot hread).elim
  · have hindex : leftIndex l' ≠ leftIndex l := by
      intro he
      exact heq (leftIndex_injective he).symm
    have hmask :
        maskAt (tree.reachedLeft.set! (leftIndex l') true) (leftIndex l) =
          maskAt tree.reachedLeft (leftIndex l) := by
      simp only [maskAt, Array.set!_eq_setIfInBounds]
      rw [Array.getElem?_setIfInBounds_ne hindex]
    have hnotOld : maskAt tree.reachedLeft (leftIndex l) ≠ true := by
      intro h
      apply hnot
      rw [hmask]
      exact h
    have hpath : pathAt
        { tree with
          reachedLeft := tree.reachedLeft.set! (leftIndex l') true
          pathLeft := tree.pathLeft.set! (leftIndex l') path } l = pathAt tree l := by
      change pathAt {tree with pathLeft := tree.pathLeft.set! (leftIndex l') path} l = _
      exact pathAt_set_ne tree l' l (by intro h; exact heq h.symm) path
    rw [hpath]
    exact hEmpty l hnotOld

/-- Initialization used by `growRoot` has the closed source-level storage bound. -/
theorem initializeGrowthTree_storageEntries_le {p q : ℕ} {κ : Type*}
    [LinearOrder κ] {C : CostTable p q κ} {bound : WithBot κ}
    (root : Fin p ⊕ Fin q) (matching : MatchingState p q)
    (hmatching : MatchingInvariant C bound matching)
    (hroot : leftMate matching root = none) :
    growthStateStorageEntries (initializeGrowthTree C root matching).1 ≤
      (p + q) ^ 2 + 6 * (p + q) := by
  exact growthStateStorageEntries_le_of_invariant
    (initializeGrowthTree_invariant root matching hmatching hroot)
    (initializeGrowthTree_pathSlotsEmptyWhenUnreached C root matching)

/-- Count the actual vector and list slots materialized by one counted barcode stage.
The input rectangular columns are counted separately. -/
def polynomialCountedBarcodeStorageEntries {g r : ℕ} {k : Type*}
    [Field k] [DecidableEq k] (A : RectColumns g r k)
    (hg : Fin g → ℚ) (hr : Fin r → ℚ) : ℕ :=
  let m := g + r
  let eventResult := countedEventOrder hg hr
  let blockResult := countedBlockTable A eventResult.1
  let reductionResult := TDA.Persistence.Reduction.Counted.countedReduceColumns blockResult.1
  let initialOwner : TDA.Persistence.Reduction.Counted.PivotOwners m := Vector.replicate m none
  let pivots : Vector (Option (Fin m)) m := Vector.ofFn fun j =>
    (TDA.Persistence.Reduction.Counted.scanColumnPivot reductionResult.1[j]).1
  let dataResult := TDA.Persistence.Reduction.Counted.countedPivotData blockResult.1
  let output := countedBarcodeOutput A hg hr
  eventResult.1.size + blockResult.1.size +
    (∑ j : Fin m, (blockResult.1.get j).size) +
    reductionResult.1.size + (∑ j : Fin m, (reductionResult.1.get j).size) +
    initialOwner.size + pivots.size + dataResult.1.1.length + dataResult.1.2.length +
    output.1.1.length + output.1.2.length

/-- One counted barcode stage's concrete stored vectors and lists fit the closed square
envelope obtained from their exact lengths. -/
theorem polynomialCountedBarcodeStorageEntries_le {g r : ℕ} {k : Type*}
    [Field k] [DecidableEq k] (A : RectColumns g r k)
    (hg : Fin g → ℚ) (hr : Fin r → ℚ) :
    polynomialCountedBarcodeStorageEntries A hg hr ≤
      2 * (g + r) ^ 2 + 9 * (g + r) := by
  let m := g + r
  let eventResult := countedEventOrder hg hr
  let blockResult := countedBlockTable A eventResult.1
  let reductionResult := TDA.Persistence.Reduction.Counted.countedReduceColumns blockResult.1
  let initialOwner : TDA.Persistence.Reduction.Counted.PivotOwners m := Vector.replicate m none
  let pivots : Vector (Option (Fin m)) m := Vector.ofFn fun j =>
    (TDA.Persistence.Reduction.Counted.scanColumnPivot reductionResult.1[j]).1
  let dataResult := TDA.Persistence.Reduction.Counted.countedPivotData blockResult.1
  let output := countedBarcodeOutput A hg hr
  have hevent : eventResult.1.size = m := by
    simp [m, eventResult]
  have hblock := countedBlockTable_storage_lengths A eventResult.1
  have hred := countedReduceColumns_storage_lengths blockResult.1
  have hpivot : pivots.size = m := by
    simp [pivots]
  have hpdata := countedPivotData_output_lengths blockResult.1
  rcases hpdata with ⟨hpairs, hessential⟩
  have houtput : output.1.1.length + output.1.2.length ≤ 2 * m := by
    simpa [m, output] using polynomialCountedBarcodeOutput_size A hg hr
  have hblockInner : ∑ j : Fin m, (blockResult.1.get j).size = m * m := by
    simp [m]
  have hredInner : ∑ j : Fin m, (reductionResult.1.get j).size = m * m := by
    simp [m]
  have hblockOuter : blockResult.1.size = m := by
    change (countedBlockTable A eventResult.1).1.size = g + r
    exact hblock.1
  have hredOuter : reductionResult.1.size = m := by
    change (TDA.Persistence.Reduction.Counted.countedReduceColumns blockResult.1).1.size = g + r
    exact hred.1
  have hpairs' : dataResult.1.1.length ≤ m := by
    simpa [dataResult, m] using hpairs
  have hessential' : dataResult.1.2.length ≤ m := by
    simpa [dataResult, m] using hessential
  have howner : initialOwner.size = m := by
    simp [initialOwner]
  have hfixed :
      eventResult.1.size + blockResult.1.size +
          (∑ j : Fin m, (blockResult.1.get j).size) +
          reductionResult.1.size + (∑ j : Fin m, (reductionResult.1.get j).size) +
          initialOwner.size + pivots.size ≤ 2 * m ^ 2 + 5 * m := by
    simp [m, pow_two]
    omega
  have hdata : dataResult.1.1.length + dataResult.1.2.length ≤ 2 * m := by
    omega
  unfold polynomialCountedBarcodeStorageEntries
  change eventResult.1.size + blockResult.1.size +
      (∑ j : Fin m, (blockResult.1.get j).size) +
      reductionResult.1.size + (∑ j : Fin m, (reductionResult.1.get j).size) +
      initialOwner.size + pivots.size + dataResult.1.1.length + dataResult.1.2.length +
      output.1.1.length + output.1.2.length ≤ 2 * m ^ 2 + 9 * m
  omega

/-- A source-level recurrence for pending inner `foldPairsFirst` frames. -/
def polynomialPairFoldFirstFrameBound {α : Type*} : List α → ℕ
  | [] => 1
  | _ :: rest => 1 + polynomialPairFoldFirstFrameBound rest

/-- A source-level recurrence for pending `foldPairs` frames. At each outer form, the
definition first calls `foldPairsFirst` on the tail, then calls `foldPairs` on that tail. -/
def polynomialPairFoldFrameBound {α : Type*} : List α → ℕ
  | [] => 1
  | _ :: rest =>
      max (1 + polynomialPairFoldFirstFrameBound rest)
        (1 + polynomialPairFoldFrameBound rest)

private theorem polynomialPairFoldFirstFrameBound_eq {α : Type*} (forms : List α) :
    polynomialPairFoldFirstFrameBound forms = forms.length + 1 := by
  induction forms with
  | nil => rfl
  | cons _ rest ih =>
      simp only [polynomialPairFoldFirstFrameBound, List.length_cons]
      omega

/-- In the `foldPairs`/`foldPairsFirst` call shape, outer pending frames plus the
current inner tail are bounded by one plus the number of input forms. -/
theorem polynomialPairFold_pending_frames_le {α : Type*} (forms : List α) :
    polynomialPairFoldFrameBound forms ≤ forms.length + 1 := by
  induction forms with
  | nil => rfl
  | cons _ rest ih =>
      simp only [polynomialPairFoldFrameBound, List.length_cons]
      apply Nat.max_le.mpr
      constructor
      · rw [polynomialPairFoldFirstFrameBound_eq]
        omega
      · omega

/-- Count the concrete form list, rectangular vectors, counted barcode values, bar arrays,
growth-state arrays and paths, matching tables, and pending pair-fold frames. The tree-growth
result reuses `matching.left`, already included in the growth-state count. -/
def polynomialWorkingSetEntries (I : Stored.Input) (z : Stored.Point)
    (tree : GrowthState
      (polynomialCountedStoredDiagram I.1 z).offDiagonalBars.length
      (polynomialCountedStoredDiagram I.2 z).offDiagonalBars.length ℚ) : ℕ :=
  let leftDiagram := polynomialCountedStoredDiagram I.1 z
  let rightDiagram := polynomialCountedStoredDiagram I.2 z
  let forms := (polynomialFormsCounted I).1.2
  forms.length + polynomialPairFoldFrameBound forms +
    polynomialRectColumnsStorageEntries I.1.coeff +
    polynomialRectColumnsStorageEntries I.2.coeff +
    polynomialCountedBarcodeStorageEntries (storeRectColumns I.1.coeff)
      (fun j => max (z.1 * I.1.gen j 0) ((1 - z.1) * I.1.gen j 1 - z.2))
      (fun i => max (z.1 * I.1.rel i 0) ((1 - z.1) * I.1.rel i 1 - z.2)) +
    polynomialCountedBarcodeStorageEntries (storeRectColumns I.2.coeff)
      (fun j => max (z.1 * I.2.gen j 0) ((1 - z.1) * I.2.gen j 1 - z.2))
      (fun i => max (z.1 * I.2.rel i 0) ((1 - z.1) * I.2.rel i 1 - z.2)) +
    leftDiagram.offDiagonalBars.toArray.size + rightDiagram.offDiagonalBars.toArray.size +
    growthStateStorageEntries tree + polynomialMatchingStorageEntries leftDiagram rightDiagram

/-- The concrete source-level working-set count is bounded by an explicit quartic in
the stored input size, for invariant tree states with empty unreached path slots. -/
theorem polynomialWorkingSetEntries_le (I : Stored.Input) (z : Stored.Point)
    (tree : GrowthState
      (polynomialCountedStoredDiagram I.1 z).offDiagonalBars.length
      (polynomialCountedStoredDiagram I.2 z).offDiagonalBars.length ℚ)
    {bound : WithBot ℚ}
    (hInv : GrowthInvariant
      (polynomialFiniteCostTableArray (polynomialCountedStoredDiagram I.1 z)
        (polynomialCountedStoredDiagram I.2 z)) bound tree)
    (hEmpty : growthStatePathSlotsEmptyWhenUnreached tree) :
    polynomialWorkingSetEntries I z tree ≤
      4096 * (polynomialInputSize I + 1) ^ 4 := by
  let n := polynomialInputSize I
  let D := polynomialCountedStoredDiagram I.1 z
  let E := polynomialCountedStoredDiagram I.2 z
  let p := D.offDiagonalBars.length
  let q := E.offDiagonalBars.length
  have hforms := polynomialFormsStorage_length I
  have hmatrix :
      polynomialRectColumnsStorageEntries I.1.coeff +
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
    dsimp [n, polynomialInputSize] at *
    nlinarith [Nat.zero_le ((I.1.g + I.1.r) * (I.2.g + I.2.r))]
  have hp : p ≤ D.finiteBars.length := by
    dsimp [p, D, RationalBottleneck.RationalDiagram.offDiagonalBars]
    exact List.length_filter_le _ _
  have hq : q ≤ E.finiteBars.length := by
    dsimp [q, E, RationalBottleneck.RationalDiagram.offDiagonalBars]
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
  have hpq : p + q ≤ 2 * n := by
    dsimp [n, polynomialInputSize]
    omega
  have harrays : D.offDiagonalBars.toArray.size + E.offDiagonalBars.toArray.size ≤
      2 * n := by
    rcases polynomialFiniteCostTableArray_storage_lengths D E with ⟨hsizeL, hsizeR⟩
    have hleftOff : D.offDiagonalBars.length ≤ D.finiteBars.length := by
      unfold RationalBottleneck.RationalDiagram.offDiagonalBars
      exact List.length_filter_le _ _
    have hrightOff : E.offDiagonalBars.length ≤ E.finiteBars.length := by
      unfold RationalBottleneck.RationalDiagram.offDiagonalBars
      exact List.length_filter_le _ _
    rw [hsizeL, hsizeR]
    dsimp [n, polynomialInputSize]
    omega
  have htree := growthStateStorageEntries_le_of_invariant hInv hEmpty
  have htree' : growthStateStorageEntries tree ≤ 4 * n ^ 2 + 12 * n := by
    nlinarith [Nat.mul_le_mul hpq hpq]
  have hmatch : polynomialMatchingStorageEntries D E ≤ 4 * n := by
    simpa [D, E, n] using polynomialCandidateMatchingTables_length I z
  have hsmall : 1 + 7 * n ^ 2 + 28 * n ≤ 2048 * (n + 1) ^ 4 := by
    nlinarith [Nat.zero_le n, Nat.zero_le (n ^ 2), Nat.zero_le (n ^ 3),
      Nat.zero_le (n ^ 4)]
  have htotal :
      (polynomialFormsCounted I).1.2.length +
          polynomialPairFoldFrameBound (polynomialFormsCounted I).1.2 +
          polynomialRectColumnsStorageEntries I.1.coeff +
          polynomialRectColumnsStorageEntries I.2.coeff +
          polynomialCountedBarcodeStorageEntries (storeRectColumns I.1.coeff)
            (fun j => max (z.1 * I.1.gen j 0) ((1 - z.1) * I.1.gen j 1 - z.2))
            (fun i => max (z.1 * I.1.rel i 0) ((1 - z.1) * I.1.rel i 1 - z.2)) +
          polynomialCountedBarcodeStorageEntries (storeRectColumns I.2.coeff)
            (fun j => max (z.1 * I.2.gen j 0) ((1 - z.1) * I.2.gen j 1 - z.2))
            (fun i => max (z.1 * I.2.rel i 0) ((1 - z.1) * I.2.rel i 1 - z.2)) +
          D.offDiagonalBars.toArray.size + E.offDiagonalBars.toArray.size +
          growthStateStorageEntries tree + polynomialMatchingStorageEntries D E ≤
        2048 * (n + 1) ^ 4 + 1 + 7 * n ^ 2 + 28 * n := by
    have hformsFrames :
        (polynomialFormsCounted I).1.2.length +
            polynomialPairFoldFrameBound (polynomialFormsCounted I).1.2 ≤
          2048 * (n + 1) ^ 4 + 1 := by
      have hformSize : (polynomialFormsCounted I).1.2.length ≤
          1024 * (n + 1) ^ 4 := by simpa [n] using hforms
      have hpending := polynomialPairFold_pending_frames_le
        (polynomialFormsCounted I).1.2
      omega
    nlinarith [hformsFrames, hmatrix, hbarcode, harrays, htree', hmatch, hpq]
  have htotal' : polynomialWorkingSetEntries I z tree ≤
      2048 * (n + 1) ^ 4 + 1 + 7 * n ^ 2 + 28 * n := by
    simpa [polynomialWorkingSetEntries, D, E, n] using htotal
  nlinarith [htotal', hsmall]

end TDA.Persistence.RationalSliceMatching
