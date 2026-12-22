import TDA.Persistence.ThresholdMatching.RationalSpecification

/-!
# Counted sorted-birth bottleneck for essential occurrences

The counter charges one tick for each insertion-sort list cell and insertion step,
each rational comparison, each paired sorted-birth comparison, and each cell read while
checking the essential-list lengths. It is a counter for the stated list algorithm, not
a claim about Lean kernel reduction or wall time.
-/

set_option autoImplicit false

namespace TDA.Persistence.ThresholdMatching

open TDA.Persistence.RationalBottleneck

private def insertRationalCounted (x : ℚ) : List ℚ → List ℚ × ℕ
  | [] => ([x], 2)
  | y :: ys =>
      if x ≤ y then (x :: y :: ys, 5)
      else
        let tail := insertRationalCounted x ys
        (y :: tail.1, tail.2 + 4)

private theorem insertRationalCounted_value (x : ℚ) (xs : List ℚ) :
    (insertRationalCounted x xs).1 = List.orderedInsert (· ≤ ·) x xs := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
      by_cases h : x ≤ y
      · simp [insertRationalCounted, h, List.orderedInsert_cons_of_le]
      · simp [insertRationalCounted, h, ih, List.orderedInsert_of_not_le]

private theorem insertRationalCounted_count_le (x : ℚ) (xs : List ℚ) :
    (insertRationalCounted x xs).2 ≤ 4 * xs.length + 2 := by
  induction xs with
  | nil => simp [insertRationalCounted]
  | cons y ys ih =>
      by_cases h : x ≤ y
      · simp [insertRationalCounted, h]
        omega
      · simp [insertRationalCounted, h, ih]
        omega

/-- Insertion sort of rational birth occurrences with its operation count. -/
def insertionSortRationalCounted : List ℚ → List ℚ × ℕ
  | [] => ([], 0)
  | x :: xs =>
      let sorted := insertionSortRationalCounted xs
      let inserted := insertRationalCounted x sorted.1
      (inserted.1, sorted.2 + inserted.2 + 1)

/-- The counted insertion sort has the standard sorted list as its value. -/
theorem insertionSortRationalCounted_value (xs : List ℚ) :
    (insertionSortRationalCounted xs).1 = xs.insertionSort (· ≤ ·) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      simp only [insertionSortRationalCounted, Prod.fst, ih,
        List.insertionSort_cons]
      exact insertRationalCounted_value x (xs.insertionSort (· ≤ ·))

private theorem insertionSortRationalCounted_count_le (xs : List ℚ) :
    (insertionSortRationalCounted xs).2 ≤ 5 * (xs.length * (xs.length + 1)) := by
  induction xs with
  | nil => simp [insertionSortRationalCounted]
  | cons x xs ih =>
      let n := xs.length
      have hinsert := insertRationalCounted_count_le x
        (insertionSortRationalCounted xs).1
      have hsortedLength : (insertionSortRationalCounted xs).1.length = xs.length := by
        rw [insertionSortRationalCounted_value, List.length_insertionSort]
      have hinsert' : (insertRationalCounted x
          (insertionSortRationalCounted xs).1).2 ≤ 4 * n + 2 := by
        simpa [n, hsortedLength] using hinsert
      have hprod : n * (n + 1) ≤ (n + 1) * (n + 1) :=
        Nat.mul_le_mul (by omega) le_rfl
      have hsum : 5 * (n * (n + 1)) + (4 * n + 3) ≤
          5 * ((n + 1) * (n + 1)) + 5 * (n + 1) := by
        exact Nat.add_le_add (Nat.mul_le_mul_left 5 hprod) (by omega)
      have hnext : (n + 1) * (n + 2) =
          (n + 1) * (n + 1) + (n + 1) := by
        rw [show n + 2 = Nat.succ (n + 1) by omega, Nat.mul_succ]
      have htarget : 5 * ((n + 1) * (n + 1)) + 5 * (n + 1) =
          5 * ((n + 1) * (n + 2)) := by
        rw [← Nat.mul_add, ← hnext]
      have hbound : 5 * (n * (n + 1)) + (4 * n + 3) ≤
          5 * ((n + 1) * (n + 2)) := hsum.trans_eq htarget
      simp only [insertionSortRationalCounted, Prod.snd, List.length_cons]
      dsimp [n] at *
      calc
        _ ≤ 5 * (xs.length * (xs.length + 1)) + (4 * xs.length + 3) := by omega
        _ ≤ 5 * ((xs.length + 1) * (xs.length + 2)) := hbound

private def sortedPairMaximum (xs ys : List ℚ) : ℚ :=
  match xs, ys with
  | [], _ => 0
  | _, [] => 0
  | x :: xs, y :: ys => max |x - y| (sortedPairMaximum xs ys)

private theorem sortedPairMaximum_nonneg (xs ys : List ℚ) :
    0 ≤ sortedPairMaximum xs ys := by
  cases xs <;> cases ys <;> simp [sortedPairMaximum, abs_nonneg]

private theorem sortedPairMaximum_spec (xs ys : List ℚ) (hlen : xs.length = ys.length) :
    (∀ i : Fin xs.length,
      |xs.get i - ys.get (Fin.cast hlen i)| ≤ sortedPairMaximum xs ys) ∧
    ∀ t, 0 ≤ t →
      (∀ i : Fin xs.length,
        |xs.get i - ys.get (Fin.cast hlen i)| ≤ t) →
      sortedPairMaximum xs ys ≤ t := by
  induction xs generalizing ys with
  | nil =>
      cases ys with
      | nil =>
          simp [sortedPairMaximum]
      | cons y ys =>
          simp at hlen
  | cons x xs ih =>
      cases ys with
      | nil => simp at hlen
      | cons y ys =>
          have htail : xs.length = ys.length := by simpa using hlen
          obtain ⟨hbound, hminimum⟩ := ih ys htail
          constructor
          · intro i
            refine Fin.cases ?_ ?_ i
            · simp [sortedPairMaximum]
            · intro j
              have hcast : Fin.cast hlen (Fin.succ j) = Fin.succ (Fin.cast htail j) := by
                apply Fin.ext
                rfl
              have htailBound := hbound j
              rw [hcast]
              change |xs.get j - ys.get (Fin.cast htail j)| ≤
                max |x - y| (sortedPairMaximum xs ys)
              exact le_trans htailBound (le_max_right (|x - y|) (sortedPairMaximum xs ys))
          · intro t ht hcost
            have hhead : |x - y| ≤ t := by
              have hzero := hcost 0
              simpa using hzero
            have htailCost : ∀ i : Fin xs.length,
                |xs.get i - ys.get (Fin.cast htail i)| ≤ t := by
              intro i
              have hsucc := hcost i.succ
              have hcast : Fin.cast hlen i.succ = Fin.succ (Fin.cast htail i) := by
                apply Fin.ext
                rfl
              simpa [hcast] using hsucc
            exact max_le hhead (hminimum t ht htailCost)

/-- The counted maximum of the absolute differences of paired sorted births. -/
def sortedPairMaximumCounted : List ℚ → List ℚ → ℚ × ℕ
  | [], _ => (0, 1)
  | _, [] => (0, 1)
  | x :: xs, y :: ys =>
      let tail := sortedPairMaximumCounted xs ys
      (max |x - y| tail.1, tail.2 + 7)

private theorem sortedPairMaximumCounted_value (xs ys : List ℚ) :
    (sortedPairMaximumCounted xs ys).1 = sortedPairMaximum xs ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> rfl
  | cons x xs ih =>
      cases ys with
      | nil => rfl
      | cons y ys => simp [sortedPairMaximumCounted, sortedPairMaximum, ih]

private theorem sortedPairMaximumCounted_count_le (xs ys : List ℚ) :
    (sortedPairMaximumCounted xs ys).2 ≤ 7 * xs.length + 1 := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [sortedPairMaximumCounted]
  | cons x xs ih =>
      cases ys with
      | nil => simp [sortedPairMaximumCounted]
      | cons y ys =>
          simp only [sortedPairMaximumCounted, Prod.snd, List.length_cons]
          have h := ih ys
          omega

/-- Return the sorted essential-birth bottleneck and the counter for its insertion sorts. -/
def rationalEssentialBottleneckCounted (D E : RationalDiagram) : ℚ × ℕ :=
  if hlen : D.essentialBirths.length = E.essentialBirths.length then
    let leftSorted := insertionSortRationalCounted D.essentialBirths
    let rightSorted := insertionSortRationalCounted E.essentialBirths
    let paired := sortedPairMaximumCounted leftSorted.1 rightSorted.1
    (paired.1, leftSorted.2 + rightSorted.2 + paired.2 +
      D.essentialBirths.length + E.essentialBirths.length + 3)
  else (0, D.essentialBirths.length + E.essentialBirths.length + 1)

private theorem rationalEssentialBottleneck_value (D E : RationalDiagram)
    (hlen : D.essentialBirths.length = E.essentialBirths.length) :
    (rationalEssentialBottleneckCounted D E).1 =
      sortedPairMaximum (D.essentialBirths.insertionSort (· ≤ ·))
        (E.essentialBirths.insertionSort (· ≤ ·)) := by
  simp [rationalEssentialBottleneckCounted, hlen,
    insertionSortRationalCounted_value, sortedPairMaximumCounted_value]

/-- The insertion-sort counter is quadratic in the two essential-list lengths. -/
theorem rationalEssentialBottleneckCounted_count_le (D E : RationalDiagram) :
    (rationalEssentialBottleneckCounted D E).2 ≤
      20 * (D.essentialBirths.length + E.essentialBirths.length + 1) ^ 2 := by
  by_cases hlen : D.essentialBirths.length = E.essentialBirths.length
  · have hleft := insertionSortRationalCounted_count_le D.essentialBirths
    have hright := insertionSortRationalCounted_count_le E.essentialBirths
    have hpair := sortedPairMaximumCounted_count_le
      (D.essentialBirths.insertionSort (· ≤ ·))
      (E.essentialBirths.insertionSort (· ≤ ·))
    have hleft' : D.essentialBirths.length ≤
        D.essentialBirths.length + E.essentialBirths.length := by omega
    have hright' : E.essentialBirths.length ≤
        D.essentialBirths.length + E.essentialBirths.length := by omega
    have hsortLeft : D.essentialBirths.length * (D.essentialBirths.length + 1) ≤
        (D.essentialBirths.length + E.essentialBirths.length) *
          (D.essentialBirths.length + E.essentialBirths.length + 1) :=
      Nat.mul_le_mul hleft' (by omega)
    have hsortRight : E.essentialBirths.length * (E.essentialBirths.length + 1) ≤
        (D.essentialBirths.length + E.essentialBirths.length) *
          (D.essentialBirths.length + E.essentialBirths.length + 1) :=
      Nat.mul_le_mul hright' (by omega)
    have hsort :
        5 * (D.essentialBirths.length * (D.essentialBirths.length + 1)) +
          5 * (E.essentialBirths.length * (E.essentialBirths.length + 1)) ≤
        10 * ((D.essentialBirths.length + E.essentialBirths.length) *
          (D.essentialBirths.length + E.essentialBirths.length + 1)) := by
      calc
        _ ≤ 5 * ((D.essentialBirths.length + E.essentialBirths.length) *
            (D.essentialBirths.length + E.essentialBirths.length + 1)) +
            5 * ((D.essentialBirths.length + E.essentialBirths.length) *
            (D.essentialBirths.length + E.essentialBirths.length + 1)) :=
          Nat.add_le_add (Nat.mul_le_mul_left 5 hsortLeft)
            (Nat.mul_le_mul_left 5 hsortRight)
        _ = 10 * ((D.essentialBirths.length + E.essentialBirths.length) *
            (D.essentialBirths.length + E.essentialBirths.length + 1)) := by omega
    have hlarge : D.essentialBirths.length + E.essentialBirths.length + 1 ≤
        (D.essentialBirths.length + E.essentialBirths.length + 1) ^ 2 := by
      have hpos : 1 ≤ D.essentialBirths.length + E.essentialBirths.length + 1 := by omega
      simpa [pow_two] using Nat.mul_le_mul_left
        (D.essentialBirths.length + E.essentialBirths.length + 1) hpos
    have hpair' : 9 * D.essentialBirths.length + 4 ≤
        10 * (D.essentialBirths.length + E.essentialBirths.length + 1) ^ 2 := by
      have hlin : 9 * D.essentialBirths.length + 4 ≤
          10 * (D.essentialBirths.length + E.essentialBirths.length + 1) := by omega
      exact le_trans hlin (Nat.mul_le_mul_left 10 hlarge)
    have htotal :
        5 * (D.essentialBirths.length * (D.essentialBirths.length + 1)) +
          5 * (E.essentialBirths.length * (E.essentialBirths.length + 1)) +
          (9 * D.essentialBirths.length + 4) ≤
        20 * (D.essentialBirths.length + E.essentialBirths.length + 1) ^ 2 := by
      have hsort' := hsort
      have hsort'' : 10 * ((D.essentialBirths.length + E.essentialBirths.length) *
          (D.essentialBirths.length + E.essentialBirths.length + 1)) ≤
          10 * (D.essentialBirths.length + E.essentialBirths.length + 1) ^ 2 := by
        have hmul := Nat.mul_le_mul_left
          (D.essentialBirths.length + E.essentialBirths.length + 1)
          (by omega : D.essentialBirths.length + E.essentialBirths.length ≤
            D.essentialBirths.length + E.essentialBirths.length + 1)
        simpa [pow_two, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using
          Nat.mul_le_mul_left 10 hmul
      have hsortFinal := hsort.trans hsort''
      omega
    simp only [rationalEssentialBottleneckCounted, dif_pos hlen]
    have hlenSorted :
        (D.essentialBirths.insertionSort (· ≤ ·)).length = D.essentialBirths.length := by
      simp
    have hpairBound : (sortedPairMaximumCounted
        (insertionSortRationalCounted D.essentialBirths).1
        (insertionSortRationalCounted E.essentialBirths).1).2 ≤
        7 * D.essentialBirths.length + 1 := by
      simpa [insertionSortRationalCounted_value] using hpair
    have hlengths : D.essentialBirths.length = E.essentialBirths.length := hlen
    omega
  · simp only [rationalEssentialBottleneckCounted, dif_neg hlen]
    have hpos : 1 ≤ D.essentialBirths.length + E.essentialBirths.length + 1 := by omega
    have hpow' : D.essentialBirths.length + E.essentialBirths.length + 1 ≤
        (D.essentialBirths.length + E.essentialBirths.length + 1) ^ 2 := by
      simpa [pow_two] using Nat.mul_le_mul_left
        (D.essentialBirths.length + E.essentialBirths.length + 1) hpos
    have hscale := Nat.mul_le_mul_left 20 hpow'
    have hleft : D.essentialBirths.length + E.essentialBirths.length + 1 ≤
        20 * (D.essentialBirths.length + E.essentialBirths.length + 1) := by omega
    simpa [pow_two] using hleft.trans hscale

/-- The essential sorted-birth value is nonnegative, including the empty case. -/
theorem rationalEssentialBottleneck_nonneg (D E : RationalDiagram) :
    0 ≤ (rationalEssentialBottleneckCounted D E).1 := by
  by_cases hlen : D.essentialBirths.length = E.essentialBirths.length
  · rw [rationalEssentialBottleneck_value D E hlen]
    exact sortedPairMaximum_nonneg _ _
  · simp [rationalEssentialBottleneckCounted, hlen]

/-- The sorted-birth value is attained by a bijection and is minimal among
nonnegative thresholds admitting an essential bijection. -/
theorem rationalEssentialBottleneck_spec (D E : RationalDiagram)
    (hlen : D.essentialBirths.length = E.essentialBirths.length) :
    (∃ e : Fin D.essentialBirths.length ≃ Fin E.essentialBirths.length,
      ∀ i, rationalEssentialCost D E i (e i) ≤
        (rationalEssentialBottleneckCounted D E).1) ∧
    ∀ t, 0 ≤ t →
      (∃ e : Fin D.essentialBirths.length ≃ Fin E.essentialBirths.length,
        ∀ i, rationalEssentialCost D E i (e i) ≤ t) →
      (rationalEssentialBottleneckCounted D E).1 ≤ t := by
  let xs := D.essentialBirths.insertionSort (· ≤ ·)
  let ys := E.essentialBirths.insertionSort (· ≤ ·)
  have hxs : xs.length = D.essentialBirths.length := by simp [xs]
  have hys : ys.length = E.essentialBirths.length := by simp [ys]
  have hsorted : xs.length = ys.length := by simpa [hxs, hys] using hlen
  have hmax := sortedPairMaximum_spec xs ys hsorted
  have hvalue : (rationalEssentialBottleneckCounted D E).1 = sortedPairMaximum xs ys := by
    simpa [xs, ys] using rationalEssentialBottleneck_value D E hlen
  have hsortedValue (i : Fin D.essentialBirths.length) :
      sortedValue D.essentialBirths i = xs.get (Fin.cast hxs.symm i) := by
    simp [sortedValue, xs]
  have hsortedValueRight (i : Fin D.essentialBirths.length) :
      sortedValue E.essentialBirths (Fin.cast hlen i) =
        ys.get (Fin.cast hys.symm (Fin.cast hlen i)) := by
    simp [sortedValue, ys]
  constructor
  · apply (sorted_bijection_threshold_iff D.essentialBirths E.essentialBirths
      (rationalEssentialBottleneckCounted D E).1 hlen).2
    intro i
    rw [hsortedValue, hsortedValueRight, hvalue]
    exact hmax.1 (Fin.cast hxs.symm i)
  · intro t ht ⟨e, he⟩
    have hsortedBound :=
      (sorted_bijection_threshold_iff D.essentialBirths E.essentialBirths t hlen).1
        ⟨e, he⟩
    rw [hvalue]
    apply hmax.2 t ht
    intro i
    have hi := hsortedBound (Fin.cast hxs i)
    have hcast : Fin.cast hys.symm (Fin.cast hlen (Fin.cast hxs i)) =
        Fin.cast hsorted i := by
      apply Fin.ext
      rfl
    have hcastLeft : Fin.cast hxs.symm (Fin.cast hxs i) = i := by
      apply Fin.ext
      rfl
    rw [hsortedValue, hsortedValueRight, hcastLeft, hcast] at hi
    exact hi

end TDA.Persistence.ThresholdMatching
