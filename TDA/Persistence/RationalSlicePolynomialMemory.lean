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

end TDA.Persistence.RationalSliceMatching
