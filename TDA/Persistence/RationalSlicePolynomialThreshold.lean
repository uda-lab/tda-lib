import TDA.Persistence.ThresholdBottleneck.Algorithm
import TDA.Persistence.ThresholdMatching.TreeGrowth.Count

/-!
# Array-backed rational finite-cost threshold stage

Each tick covers a list visit, loop step, rational operation or comparison, or array access.
A tree-growth tick is charged seven times. The real-pair callback takes at most nine
operations, covered by its scaled edge tick and the slack in its caller’s scaled loop
and read ticks, both in the best-edge update and in the final maximum scan. The two
private deletion branches fit in their scaled edge ticks. The scaled setup and root
initialization ticks cover vertex list assembly and array fills.
-/

set_option autoImplicit false

namespace TDA.Persistence.RationalSliceMatching

open TDA.Persistence.RationalBottleneck
open TDA.Persistence.ThresholdMatching

private def arrayBarRead (bars : List (ℚ × ℚ)) (values : Array (ℚ × ℚ))
    (i : Fin bars.length) : ℚ × ℚ :=
  values[i.val]!

private theorem arrayBarRead_toArray (bars : List (ℚ × ℚ))
    (i : Fin bars.length) : arrayBarRead bars bars.toArray i = bars.get i := by
  simp [arrayBarRead]

private theorem offDiagonalBarsArray_size (D : RationalBottleneck.RationalDiagram) :
    D.offDiagonalBars.toArray.size = D.offDiagonalBars.length := by
  simp

private theorem offDiagonalBarsArray_get (D : RationalBottleneck.RationalDiagram)
    (i : Fin D.offDiagonalBars.length) :
    D.offDiagonalBars.toArray[i.val]! = D.offDiagonalBars.get i := by
  simp

private theorem costTable_ext {p q : ℕ}
    {C D : ThresholdMatching.CostTable p q ℚ}
    (hpair : C.pairCost = D.pairCost)
    (hleft : C.leftDeletionCost = D.leftDeletionCost)
    (hright : C.rightDeletionCost = D.rightDeletionCost) : C = D := by
  cases C with
  | mk cPair cLeft cRight =>
    cases D with
    | mk dPair dLeft dRight =>
      cases hpair
      cases hleft
      cases hright
      rfl

private def finiteCostTableOfBars (leftBars rightBars : List (ℚ × ℚ)) :
    CostTable leftBars.length rightBars.length ℚ := by
  let leftArray := leftBars.toArray
  let rightArray := rightBars.toArray
  exact
    { pairCost := fun i j =>
        let p := arrayBarRead leftBars leftArray i
        let q := arrayBarRead rightBars rightArray j
        max |p.1 - q.1| |p.2 - q.2|
      leftDeletionCost := fun i =>
        let p := arrayBarRead leftBars leftArray i
        |p.2 - p.1| / 2
      rightDeletionCost := fun j =>
        let p := arrayBarRead rightBars rightArray j
        |p.2 - p.1| / 2 }

/-- Finite costs read occurrence-preserving array copies of the off-diagonal bar lists. -/
def polynomialFiniteCostTableArray (D E : RationalBottleneck.RationalDiagram) :
    CostTable D.offDiagonalBars.length E.offDiagonalBars.length ℚ :=
  finiteCostTableOfBars D.offDiagonalBars E.offDiagonalBars

/-- The array-backed table preserves every finite cost occurrence and indexed read. -/
theorem polynomialFiniteCostTableArray_eq (D E : RationalBottleneck.RationalDiagram) :
    polynomialFiniteCostTableArray D E = ThresholdMatching.rationalFiniteCostTable D E := by
  apply costTable_ext
  · funext i j
    simp [polynomialFiniteCostTableArray, finiteCostTableOfBars,
      ThresholdMatching.rationalFiniteCostTable,
      arrayBarRead_toArray]
  · funext i
    simp [polynomialFiniteCostTableArray, finiteCostTableOfBars,
      ThresholdMatching.rationalFiniteCostTable,
      ThresholdMatching.rationalDeletionCost, arrayBarRead_toArray]
  · funext j
    simp [polynomialFiniteCostTableArray, finiteCostTableOfBars,
      ThresholdMatching.rationalFiniteCostTable,
      ThresholdMatching.rationalDeletionCost, arrayBarRead_toArray]

/-- Run the array-backed finite stage with the existing counted essential stage. -/
def polynomialThresholdBottleneckCounted
    (D E : RationalBottleneck.RationalDiagram) :
    ThresholdMatching.ThresholdBottleneckResult D E × ℕ :=
  let leftBars := D.offDiagonalBars
  let rightBars := E.offDiagonalBars
  let finiteTable := finiteCostTableOfBars leftBars rightBars
  -- Per original bar: filter visit, equality test and reverse-buffer visit.
  -- Per surviving bar: dimension length, toArray length, loop step and write.
  -- The remaining visit counts the original length used to compute the charge.
  let finiteTableTicks := 8 * D.finiteBars.length + 8 * E.finiteBars.length
  let finiteRun := treeGrowthCounted finiteTable none
  let leftEssentialCount := D.essentialBirths.length
  let rightEssentialCount := E.essentialBirths.length
  let essentialRun := rationalEssentialBottleneckCounted D E
  -- The backend uses the lengths for its decision and again in its counter.
  let essentialTicks := essentialRun.2 + leftEssentialCount + rightEssentialCount
  let result : ThresholdBottleneckResult D E :=
    { finite := finiteRun.1
      essentialValue := essentialRun.1
      value := if leftEssentialCount = rightEssentialCount then
        ((max finiteRun.1.value essentialRun.1 : ℚ) : WithTop ℚ)
      else ⊤ }
  (result, finiteTableTicks + finiteRun.2 * 7 + essentialTicks +
    leftEssentialCount + rightEssentialCount + 2)

/-- The array-backed counted procedure returns the existing threshold bottleneck value. -/
theorem polynomialThresholdBottleneck_value_eq (D E : RationalBottleneck.RationalDiagram) :
    (polynomialThresholdBottleneckCounted D E).1.value =
      (ThresholdMatching.thresholdBottleneck D E).value := by
  simp only [polynomialThresholdBottleneckCounted, ThresholdMatching.thresholdBottleneck,
    ThresholdMatching.thresholdBottleneckCounted]
  change (if D.essentialBirths.length = E.essentialBirths.length then
      (↑(max (treeGrowthCounted (polynomialFiniteCostTableArray D E) none).1.value
        (rationalEssentialBottleneckCounted D E).1) : WithTop ℚ) else ⊤) = _
  rw [polynomialFiniteCostTableArray_eq]
  split_ifs <;> rfl

private theorem natSquare_le {a b : ℕ} (h : a ≤ b) : a ^ 2 ≤ b ^ 2 := by
  rw [pow_two, pow_two]
  exact Nat.mul_le_mul h h

private theorem natCube_le {a b : ℕ} (h : a ≤ b) : a ^ 3 ≤ b ^ 3 := by
  rw [pow_succ, pow_succ]
  exact Nat.mul_le_mul (natSquare_le h) h

private theorem nat_le_cube {n : ℕ} (h : 1 ≤ n) : n ≤ n ^ 3 := by
  have h₁ : n ≤ n * n := by
    simpa using Nat.mul_le_mul_left n h
  have h₂ : n * n ≤ (n * n) * n := by
    exact Nat.mul_le_mul_right n h₁
  simpa [pow_succ, pow_two, Nat.mul_assoc] using h₁.trans h₂

/-- The full counter is cubic in the finite and essential input occurrence counts. -/
theorem polynomialThresholdBottleneck_count_le (D E : RationalBottleneck.RationalDiagram) :
    (polynomialThresholdBottleneckCounted D E).2 ≤
      16777216 * (D.finiteBars.length + D.essentialBirths.length +
        E.finiteBars.length + E.essentialBirths.length + 1) ^ 3 := by
  let p := D.offDiagonalBars.length
  let q := E.offDiagonalBars.length
  let f := D.finiteBars.length + E.finiteBars.length
  let e := D.essentialBirths.length + E.essentialBirths.length
  let n := D.finiteBars.length + D.essentialBirths.length +
    E.finiteBars.length + E.essentialBirths.length + 1
  have hp : p ≤ D.finiteBars.length := by
    dsimp [p, RationalBottleneck.RationalDiagram.offDiagonalBars]
    exact List.length_filter_le _ _
  have hq : q ≤ E.finiteBars.length := by
    dsimp [q, RationalBottleneck.RationalDiagram.offDiagonalBars]
    exact List.length_filter_le _ _
  have hpq : p + q + 1 ≤ n := by
    dsimp [p, q, n, f, e]
    omega
  have hess : e + 1 ≤ n := by
    dsimp [n]
    omega
  have htree := treeGrowthCounted_count_le
    (polynomialFiniteCostTableArray D E) none
  have htreeScaled :
      (treeGrowthCounted (polynomialFiniteCostTableArray D E) none).2 * 7 ≤
        448 * n ^ 3 := by
    calc
      _ = 7 * (treeGrowthCounted (polynomialFiniteCostTableArray D E) none).2 := by omega
      _ ≤ 7 * (64 * (p + q + 1) ^ 3) := Nat.mul_le_mul_left 7 htree
      _ = 448 * (p + q + 1) ^ 3 := by omega
      _ ≤ 448 * n ^ 3 := Nat.mul_le_mul_left 448 (natCube_le hpq)
  have hessential := rationalEssentialBottleneckCounted_count_le D E
  have hnSquareCube : n ^ 2 ≤ n ^ 3 := by
    have hmul : n ^ 2 * 1 ≤ n ^ 2 * n := Nat.mul_le_mul_left (n ^ 2) (by omega)
    simpa [pow_succ] using hmul
  have hessentialScaled :
      (rationalEssentialBottleneckCounted D E).2 ≤ 20 * n ^ 3 := by
    calc
      _ ≤ 20 * (e + 1) ^ 2 := by simpa [e] using hessential
      _ ≤ 20 * n ^ 2 := Nat.mul_le_mul_left 20 (natSquare_le hess)
      _ ≤ 20 * n ^ 3 := Nat.mul_le_mul_left 20 hnSquareCube
  have hpreprocessing : 8 * f + 2 * e + 2 ≤ 8 * n := by
    dsimp [f, e, n]
    omega
  have hpreprocessingScaled : 8 * f + 2 * e + 2 ≤ 8 * n ^ 3 :=
    hpreprocessing.trans (Nat.mul_le_mul_left 8 (nat_le_cube (by dsimp [n]; omega)))
  change 8 * D.finiteBars.length + 8 * E.finiteBars.length +
      (treeGrowthCounted (polynomialFiniteCostTableArray D E) none).2 * 7 +
      ((rationalEssentialBottleneckCounted D E).2 +
        D.essentialBirths.length + E.essentialBirths.length) +
      D.essentialBirths.length + E.essentialBirths.length + 2 ≤
        16777216 * n ^ 3
  dsimp [f, e] at hpreprocessingScaled
  calc
    _ ≤ 476 * n ^ 3 := by omega
    _ ≤ 16777216 * n ^ 3 := Nat.mul_le_mul_right (n ^ 3) (by omega)

end TDA.Persistence.RationalSliceMatching
