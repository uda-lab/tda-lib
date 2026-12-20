import TDA.Persistence.RationalSlicePolynomialBits
import TDA.Persistence.RationalSlicePolynomialMemoryRun

set_option autoImplicit false

namespace TDA.Persistence.RationalSliceMatching

open TDA.Persistence.RationalBottleneck
open TDA.Persistence.ThresholdMatching
open TDA.Persistence.Reduction.Counted.PresentationBarcode

private theorem countedStoredDiagram_eq (X : Stored.Presentation) (z : Stored.Point) :
    polynomialCountedStoredDiagram X z = polynomialStoredDiagram X z := by
  change (⟨(countedBarcodeOutput (storeRectColumns X.coeff)
    (fun j => max (z.1 * X.gen j 0) ((1 - z.1) * X.gen j 1 - z.2))
    (fun i => max (z.1 * X.rel i 0) ((1 - z.1) * X.rel i 1 - z.2))).1.1,
    (countedBarcodeOutput (storeRectColumns X.coeff)
    (fun j => max (z.1 * X.gen j 0) ((1 - z.1) * X.gen j 1 - z.2))
    (fun i => max (z.1 * X.rel i 0) ((1 - z.1) * X.rel i 1 - z.2))).1.2⟩ :
    RationalDiagram) = _
  rw [countedBarcodeOutput_eq_stored]
  simp [polynomialStoredDiagram, Stored.diagram, Vector.getElem_ofFn]

private theorem edgeCost_onPath (D E : RationalDiagram)
    (l : Fin D.offDiagonalBars.length ⊕ Fin E.offDiagonalBars.length)
    (r : Fin E.offDiagonalBars.length ⊕ Fin D.offDiagonalBars.length)
    (c : ℚ) (h : edgeCostSpec (polynomialFiniteCostTableArray D E) l r =
      some (c : WithBot ℚ)) : polynomialDiagramCostOnPath D E c := by
  rw [polynomialFiniteCostTableArray_eq] at h
  cases l with
  | inl i =>
    cases r with
    | inl j =>
      have hc : c = (rationalFiniteCostTable D E).pairCost i j := by
        simpa [edgeCostSpec, eq_comm] using h
      right; right; right; right; left
      exact ⟨i, j, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hc))))))⟩
    | inr i' =>
      by_cases heq : i = i'
      · have hc : c = (rationalFiniteCostTable D E).leftDeletionCost i := by
          simpa [edgeCostSpec, heq, eq_comm] using h
        right; right; right; right; right; left
        exact ⟨i, Or.inr (Or.inr (Or.inr (Or.inr hc)))⟩
      · simp [edgeCostSpec, heq] at h
  | inr j =>
    cases r with
    | inl j' =>
      by_cases heq : j = j'
      · have hc : c = (rationalFiniteCostTable D E).rightDeletionCost j := by
          simpa [edgeCostSpec, heq, eq_comm] using h
        right; right; right; right; right; right; left
        exact ⟨j, Or.inr (Or.inr (Or.inr (Or.inr hc)))⟩
      · simp [edgeCostSpec, heq] at h
    | inr j' => simp [edgeCostSpec] at h

/-- A costed edge read at a streamed candidate lies on the rational evaluation path. -/
theorem polynomialPath_covers_edgeRead (I : Stored.Input) (z : Stored.Point)
    (hz : polynomialCandidatePointOnPath I z)
    (l : Fin (polynomialCountedStoredDiagram I.1 z).offDiagonalBars.length ⊕
      Fin (polynomialCountedStoredDiagram I.2 z).offDiagonalBars.length)
    (r : Fin (polynomialCountedStoredDiagram I.2 z).offDiagonalBars.length ⊕
      Fin (polynomialCountedStoredDiagram I.1 z).offDiagonalBars.length)
    (c : ℚ) (h : edgeCostSpec (polynomialFiniteCostTableArray
      (polynomialCountedStoredDiagram I.1 z) (polynomialCountedStoredDiagram I.2 z)) l r =
      some (c : WithBot ℚ)) : polynomialRationalOnPath I c := by
  apply polynomialRationalOnPath_covers_candidateCosts I z c hz
  rw [← countedStoredDiagram_eq, ← countedStoredDiagram_eq]
  exact edgeCost_onPath _ _ l r c h

/-- A rational cost in a best slot at a reached growth call is on the evaluator path. -/
theorem polynomialPath_covers_reachedBest (I : Stored.Input) (z : Stored.Point)
    (hz : polynomialCandidatePointOnPath I z)
    {state : GrowthState (polynomialCountedStoredDiagram I.1 z).offDiagonalBars.length
      (polynomialCountedStoredDiagram I.2 z).offDiagonalBars.length ℚ}
    (hstate : state ∈ polynomialCandidateGrowthMemoryTrace I z)
    {r l} (c : ℚ) (h : bestArrayAt state.best r = some ((c : WithBot ℚ), l)) :
    polynomialRationalOnPath I c :=
  polynomialPath_covers_edgeRead I z hz l r c
    ((polynomialCandidateGrowthMemoryTrace_state I z state hstate).2 r c l h)

/-- If a scan prefix from a reached growth call returns a rational cost, it is on the path. -/
theorem polynomialPath_covers_reachedScan (I : Stored.Input) (z : Stored.Point)
    (hz : polynomialCandidatePointOnPath I z)
    {state : GrowthState (polynomialCountedStoredDiagram I.1 z).offDiagonalBars.length
      (polynomialCountedStoredDiagram I.2 z).offDiagonalBars.length ℚ}
    (hstate : state ∈ polynomialCandidateGrowthMemoryTrace I z)
    (rights : List (Fin (polynomialCountedStoredDiagram I.2 z).offDiagonalBars.length ⊕
      Fin (polynomialCountedStoredDiagram I.1 z).offDiagonalBars.length))
    {r l} (c : ℚ)
    (h : (scanBest state.reachedRight state.best rights none).1 =
      some (r, (c : WithBot ℚ), l)) : polynomialRationalOnPath I c :=
  polynomialPath_covers_edgeRead I z hz l r c
    (polynomialScanBest_edgeCost _ _ _
      (polynomialCandidateGrowthMemoryTrace_state I z state hstate).2 rights r c l h)

/-- A rational cost in a best slot after a reached update prefix is on the path. -/
theorem polynomialPath_covers_reachedUpdate (I : Stored.Input) (z : Stored.Point)
    (hz : polynomialCandidatePointOnPath I z)
    {state : GrowthState (polynomialCountedStoredDiagram I.1 z).offDiagonalBars.length
      (polynomialCountedStoredDiagram I.2 z).offDiagonalBars.length ℚ}
    (hstate : state ∈ polynomialCandidateGrowthMemoryTrace I z) (mask : Array Bool)
    (next : Fin (polynomialCountedStoredDiagram I.1 z).offDiagonalBars.length ⊕
      Fin (polynomialCountedStoredDiagram I.2 z).offDiagonalBars.length)
    (rights : List (Fin (polynomialCountedStoredDiagram I.2 z).offDiagonalBars.length ⊕
      Fin (polynomialCountedStoredDiagram I.1 z).offDiagonalBars.length))
    {r l} (c : ℚ)
    (h : bestArrayAt (updateBestForLeft (polynomialFiniteCostTableArray
      (polynomialCountedStoredDiagram I.1 z) (polynomialCountedStoredDiagram I.2 z))
        mask state.best next rights).1 r = some ((c : WithBot ℚ), l)) :
    polynomialRationalOnPath I c := by
  obtain ⟨⟨harrays, _⟩, hbest⟩ :=
    polynomialCandidateGrowthMemoryTrace_state I z state hstate
  exact polynomialPath_covers_edgeRead I z hz l r c
    (polynomialBestCosts_updateList _ mask next rights state.best hbest
      harrays.2.2.2.2.2 r c l h)

private def finiteCostOrigin {p q : ℕ} (C : CostTable p q ℚ) : Option ℚ → Prop
  | none => True
  | some c => ∃ l r, edgeCostSpec C l r = some (c : WithBot ℚ)

private theorem finiteCostOrigin_merge {p q : ℕ} (C : CostTable p q ℚ)
    (a b : Option ℚ) (ha : finiteCostOrigin C a) (hb : finiteCostOrigin C b) :
    finiteCostOrigin C (mergeValue a b) := by
  cases a with
  | none => exact hb
  | some a =>
    cases b with
    | none => exact ha
    | some b =>
      change finiteCostOrigin C (some (if a < b then b else a))
      split <;> assumption

/-- Every prefix of the final matching scan retains an edge cost when it has a value. -/
theorem polynomialMatchingValueLoop_edgeCost {p q : ℕ} (C : CostTable p q ℚ)
    (M : MatchingState p q) (lefts : List (Fin p ⊕ Fin q)) (c : ℚ)
    (h : (matchingValueLoop C M lefts none).1 = some c) :
    ∃ l r, edgeCostSpec C l r = some (c : WithBot ℚ) := by
  have hloop (a : Option ℚ) (ha : finiteCostOrigin C a) :
      finiteCostOrigin C (matchingValueLoop C M lefts a).1 := by
    clear h c
    induction lefts generalizing a with
    | nil => exact ha
    | cons l rest ih =>
      cases hr : (M.left[leftIndex l]?).getD none with
      | none => simpa [matchingValueLoop, hr] using ih a ha
      | some r =>
        cases hc : (readEdgeCost C l r).1 with
        | none => simpa [matchingValueLoop, hr, hc] using ih a ha
        | some v =>
          cases v with
          | bot => simpa [matchingValueLoop, hr, hc] using ih a ha
          | coe v =>
            have hv : finiteCostOrigin C (some v) :=
              ⟨l, r, (readEdgeCost_fst C l r).symm.trans hc⟩
            simpa [matchingValueLoop, hr, hc] using
              ih _ (finiteCostOrigin_merge C a _ ha hv)
  have hv := hloop none trivial
  rw [h] at hv
  exact hv

private theorem essentialPairRun_origin (xs ys : List ℚ) :
    (sortedPairMaximumCounted xs ys).1 = 0 ∨
      ∃ x ∈ xs, ∃ y ∈ ys, (sortedPairMaximumCounted xs ys).1 = |x - y| := by
  induction xs generalizing ys with
  | nil => exact Or.inl rfl
  | cons x xs ih =>
    cases ys with
    | nil => exact Or.inl rfl
    | cons y ys =>
      simp only [sortedPairMaximumCounted]
      by_cases h : (sortedPairMaximumCounted xs ys).1 ≤ |x - y|
      · exact Or.inr ⟨x, List.mem_cons_self, y, List.mem_cons_self, max_eq_left h⟩
      · rw [max_eq_right (le_of_lt (lt_of_not_ge h))]
        rcases ih ys with hh | ⟨a, ha, b, hb, heq⟩
        · exact Or.inl hh
        · exact Or.inr ⟨a, List.mem_cons_of_mem _ ha, b, List.mem_cons_of_mem _ hb, heq⟩

/-- The essential comparison after removing any paired prefix selects zero or the cost of
two original birth occurrences. For equal birth-list lengths, the case `k = 0` gives the
evaluated essential maximum. -/
theorem polynomialEssentialSuffix_origin (D E : RationalDiagram) (k : ℕ) :
    let xs := (insertionSortRationalCounted D.essentialBirths).1
    let ys := (insertionSortRationalCounted E.essentialBirths).1
    let v := (sortedPairMaximumCounted (xs.drop k) (ys.drop k)).1
    v = 0 ∨ ∃ x ∈ D.essentialBirths, ∃ y ∈ E.essentialBirths, v = |x - y| := by
  dsimp only
  rcases essentialPairRun_origin
    ((insertionSortRationalCounted D.essentialBirths).1.drop k)
    ((insertionSortRationalCounted E.essentialBirths).1.drop k) with h | ⟨x, hx, y, hy, h⟩
  · exact Or.inl h
  · rw [insertionSortRationalCounted_value] at hx hy
    exact Or.inr ⟨x, (List.mem_insertionSort (r := (· ≤ ·))).mp (List.mem_of_mem_drop hx),
      y, (List.mem_insertionSort (r := (· ≤ ·))).mp (List.mem_of_mem_drop hy), h⟩

/-- At equal essential lengths, the zero-prefix call is the evaluated essential maximum. -/
theorem polynomialEssentialPairRun_value (D E : RationalDiagram)
    (hlen : D.essentialBirths.length = E.essentialBirths.length) :
    (rationalEssentialBottleneckCounted D E).1 =
      (sortedPairMaximumCounted (insertionSortRationalCounted D.essentialBirths).1
        (insertionSortRationalCounted E.essentialBirths).1).1 := by
  simp only [rationalEssentialBottleneckCounted, dite_eq_left hlen]

/-- An intermediate maximum of the counted finite scan is a covered rational. -/
theorem polynomialPath_covers_matchingScan (I : Stored.Input) (z : Stored.Point)
    (hz : polynomialCandidatePointOnPath I z)
    (M : MatchingState (polynomialCountedStoredDiagram I.1 z).offDiagonalBars.length
      (polynomialCountedStoredDiagram I.2 z).offDiagonalBars.length)
    (lefts : List (Fin (polynomialCountedStoredDiagram I.1 z).offDiagonalBars.length ⊕
      Fin (polynomialCountedStoredDiagram I.2 z).offDiagonalBars.length))
    (c : ℚ) (h : (matchingValueLoop (polynomialFiniteCostTableArray
      (polynomialCountedStoredDiagram I.1 z) (polynomialCountedStoredDiagram I.2 z))
        M lefts none).1 = some c) :
    polynomialRationalOnPath I c := by
  obtain ⟨l, r, hc⟩ := polynomialMatchingValueLoop_edgeCost _ M lefts c h
  exact polynomialPath_covers_edgeRead I z hz l r c hc

/-- The value of every paired essential suffix lies on the rational evaluation path. -/
theorem polynomialPath_covers_essentialSuffix (I : Stored.Input) (z : Stored.Point)
    (hz : polynomialCandidatePointOnPath I z) (k : ℕ) :
    let D := polynomialCountedStoredDiagram I.1 z
    let E := polynomialCountedStoredDiagram I.2 z
    polynomialRationalOnPath I (sortedPairMaximumCounted
      ((insertionSortRationalCounted D.essentialBirths).1.drop k)
      ((insertionSortRationalCounted E.essentialBirths).1.drop k)).1 := by
  dsimp only
  rw [countedStoredDiagram_eq, countedStoredDiagram_eq]
  let D := polynomialStoredDiagram I.1 z
  let E := polynomialStoredDiagram I.2 z
  rcases polynomialEssentialSuffix_origin D E k with h | ⟨x, hx, y, hy, h⟩
  · rw [h]
    right; right; right; right; right; right; right; right; right; right; right; right; left
    exact Or.inl rfl
  · obtain ⟨i, rfl⟩ := List.get_of_mem hx
    obtain ⟨j, rfl⟩ := List.get_of_mem hy
    apply polynomialRationalOnPath_covers_candidateCosts I z _ hz
    right; right; right; right; right; right; right
    exact ⟨i, j, Or.inr (Or.inr (Or.inl h))⟩

end TDA.Persistence.RationalSliceMatching
