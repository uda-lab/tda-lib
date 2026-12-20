import TDA.Persistence.RationalSliceHeightCosts
import Mathlib.Tactic.NormNum

set_option autoImplicit false

namespace TDA.Persistence.RationalSliceMatching

open TDA.Persistence
open TDA.Persistence.RationalBottleneck

private theorem fixtureHalf_height_le : rationalHeight ((1 : ℚ) / 2) ≤ 5 := by
  calc
    rationalHeight ((1 : ℚ) / 2) ≤ rationalHeight (1 : ℚ) * rationalHeight (2 : ℚ) :=
      rationalHeight_div_le _ _
    _ = 2 := by rw [rationalHeight_one]; change 1 * max 2 1 = 2; norm_num
    _ ≤ 5 := by norm_num

private theorem fixtureThird_height_le : rationalHeight ((1 : ℚ) / 3) ≤ 5 := by
  calc
    rationalHeight ((1 : ℚ) / 3) ≤ rationalHeight (1 : ℚ) * rationalHeight (3 : ℚ) :=
      rationalHeight_div_le _ _
    _ = 3 := by rw [rationalHeight_one]; change 1 * max 3 1 = 3; norm_num
    _ ≤ 5 := by norm_num

private theorem fixtureFifth_height_le : rationalHeight ((1 : ℚ) / 5) ≤ 5 := by
  calc
    rationalHeight ((1 : ℚ) / 5) ≤ rationalHeight (1 : ℚ) * rationalHeight (5 : ℚ) :=
      rationalHeight_div_le _ _
    _ = 5 := by rw [rationalHeight_one]; change 1 * max 5 1 = 5; norm_num

private theorem fixtureTwoThirds_height_le : rationalHeight ((2 : ℚ) / 3) ≤ 5 := by
  norm_num [rationalHeight]

private theorem fixtureQuarter_height_le : rationalHeight ((1 : ℚ) / 4) ≤ 5 := by
  norm_num [rationalHeight]

private theorem fixtureThreeQuarters_height_le : rationalHeight ((3 : ℚ) / 4) ≤ 5 := by
  norm_num [rationalHeight]

private theorem fixtureLiftHeight {q : ℚ} (hq : rationalHeight q ≤ 5) (c : ℕ)
    (hc : 1 ≤ c) :
    rationalHeight q ≤ 5 ^ c := by
  have hq' : rationalHeight q ≤ 5 ^ 1 := by simpa [Nat.pow_one] using hq
  exact hq'.trans (pow_le_pow_right' (by omega) hc)

private def oneCostLeft : RationalDiagram where
  finiteBars := [((1 : ℚ) / 2, (2 : ℚ) / 3)]
  essentialBirths := []

private def oneCostRight : RationalDiagram where
  finiteBars := [((1 : ℚ) / 5, (1 : ℚ) / 2)]
  essentialBirths := []

private theorem oneCostLeft_height : rationalDiagramHeightBound oneCostLeft 5 616 := by
  constructor
  · intro p hp
    simp [oneCostLeft] at hp
    subst p
    constructor
    · simpa using fixtureLiftHeight fixtureHalf_height_le 616 (by omega)
    · simpa using fixtureLiftHeight fixtureTwoThirds_height_le 616 (by omega)
  · simp [oneCostLeft]

private theorem oneCostRight_height : rationalDiagramHeightBound oneCostRight 5 616 := by
  constructor
  · intro p hp
    simp [oneCostRight] at hp
    subst p
    constructor
    · simpa using fixtureLiftHeight fixtureFifth_height_le 616 (by omega)
    · simpa using fixtureLiftHeight fixtureHalf_height_le 616 (by omega)
  · simp [oneCostRight]

private def oneCostLeftIndex : Fin oneCostLeft.offDiagonalBars.length :=
  ⟨0, by norm_num [oneCostLeft, RationalDiagram.offDiagonalBars]⟩

private def oneCostRightIndex : Fin oneCostRight.offDiagonalBars.length :=
  ⟨0, by norm_num [oneCostRight, RationalDiagram.offDiagonalBars]⟩

example :
    (ThresholdMatching.rationalFiniteCostTable oneCostLeft oneCostRight).pairCost
      oneCostLeftIndex oneCostRightIndex = (3 : ℚ) / 10 := by
  norm_num [ThresholdMatching.rationalFiniteCostTable, RationalDiagram.offDiagonalBars,
    oneCostLeft, oneCostRight, oneCostLeftIndex, oneCostRightIndex]

example : rationalHeight
    ((ThresholdMatching.rationalFiniteCostTable oneCostLeft oneCostRight).pairCost
      oneCostLeftIndex oneCostRightIndex) ≤ 5 ^ 1234 :=
  (rationalThresholdCosts_height_le oneCostLeft oneCostRight 5 (by omega)
    oneCostLeft_height oneCostRight_height).1 oneCostLeftIndex oneCostRightIndex

private def cycleGrades : List (ℚ × ℚ) :=
  [((1 : ℚ) / 5, (1 : ℚ) / 2), ((1 : ℚ) / 3, (2 : ℚ) / 3),
    ((1 : ℚ) / 4, (3 : ℚ) / 4)]

private def repeatedCycleGrades : ℕ → List (ℚ × ℚ)
  | 0 => []
  | k + 1 => cycleGrades ++ repeatedCycleGrades k

private theorem repeatedCycle_mem_cycle (k : ℕ) {p : ℚ × ℚ}
    (hp : p ∈ repeatedCycleGrades k) : p ∈ cycleGrades := by
  induction k with
  | zero => simp [repeatedCycleGrades] at hp
  | succ k ih =>
      change p ∈ cycleGrades ++ repeatedCycleGrades k at hp
      rcases List.mem_append.mp hp with h | h
      · exact h
      · exact ih h

private theorem cycleGrade_height_le (p : ℚ × ℚ) (hp : p ∈ cycleGrades) :
    rationalHeight p.1 ≤ 5 ∧ rationalHeight p.2 ≤ 5 := by
  simp [cycleGrades] at hp
  rcases hp with h | h | h | h <;> try subst p
  · exact ⟨by simpa using fixtureFifth_height_le, by simpa using fixtureHalf_height_le⟩
  · exact ⟨by simpa using fixtureThird_height_le, by simpa using fixtureTwoThirds_height_le⟩
  · exact ⟨by simpa using fixtureQuarter_height_le,
      by simpa using fixtureThreeQuarters_height_le⟩

private def growingDiagram (k : ℕ) : RationalDiagram where
  finiteBars := repeatedCycleGrades k
  essentialBirths := []

private theorem growingDiagram_height (k : ℕ) :
    rationalDiagramHeightBound (growingDiagram k) 5 616 := by
  constructor
  · intro p hp
    have hcoords := cycleGrade_height_le p (repeatedCycle_mem_cycle k hp)
    constructor
    · simpa using fixtureLiftHeight hcoords.1 616 (by omega)
    · simpa using fixtureLiftHeight hcoords.2 616 (by omega)
  · simp [growingDiagram]

private theorem absDifference_height_le_50 {x y : ℚ}
    (hx : rationalHeight x ≤ 5) (hy : rationalHeight y ≤ 5) :
    rationalHeight |x - y| ≤ 50 := by
  rw [rationalHeight_abs]
  calc
    rationalHeight (x - y) ≤ 2 * rationalHeight x * rationalHeight y :=
      rationalHeight_sub_le x y
    _ ≤ 2 * 5 * 5 := by
      simpa [Nat.mul_assoc] using Nat.mul_le_mul_left 2 (Nat.mul_le_mul hx hy)
    _ = 50 := by norm_num

/-- Every direct finite pair cost among the repeated grade cycle stays under one fixed
height bound as the number of repeated grades grows. -/
private theorem repeatedCycle_pairCosts_height_le_50 (k : ℕ) :
    ∀ i : Fin (growingDiagram k).offDiagonalBars.length,
      ∀ j : Fin (growingDiagram k).offDiagonalBars.length,
        rationalHeight
          ((ThresholdMatching.rationalFiniteCostTable
              (growingDiagram k) (growingDiagram k)).pairCost i j) ≤ 50 := by
  intro i j
  have hp : (growingDiagram k).offDiagonalBars.get i ∈ repeatedCycleGrades k := by
    have hmem := List.get_mem (growingDiagram k).offDiagonalBars i
    have hfinite : (growingDiagram k).offDiagonalBars.get i ∈ (growingDiagram k).finiteBars :=
      (List.mem_filter.mp hmem).1
    exact hfinite
  have hq : (growingDiagram k).offDiagonalBars.get j ∈ repeatedCycleGrades k := by
    have hmem := List.get_mem (growingDiagram k).offDiagonalBars j
    have hfinite : (growingDiagram k).offDiagonalBars.get j ∈ (growingDiagram k).finiteBars :=
      (List.mem_filter.mp hmem).1
    exact hfinite
  have hpc := cycleGrade_height_le _ (repeatedCycle_mem_cycle k hp)
  have hqc := cycleGrade_height_le _ (repeatedCycle_mem_cycle k hq)
  have hbirth := absDifference_height_le_50 hpc.1 hqc.1
  have hdeath := absDifference_height_le_50 hpc.2 hqc.2
  change rationalHeight
    (max |((growingDiagram k).offDiagonalBars.get i).1 -
        ((growingDiagram k).offDiagonalBars.get j).1|
      |((growingDiagram k).offDiagonalBars.get i).2 -
        ((growingDiagram k).offDiagonalBars.get j).2|) ≤ 50
  exact (rationalHeight_max_le _ _).trans (Nat.max_le.mpr ⟨hbirth, hdeath⟩)

private def gradeCoordinateDenominators (xs : List (ℚ × ℚ)) : List ℕ :=
  xs.flatMap fun p => [p.1.den, p.2.den]

private def gradeCoordinateDenominatorProduct (xs : List (ℚ × ℚ)) : ℕ :=
  RationalBottleneck.denominatorProduct (gradeCoordinateDenominators xs)

private theorem denominatorProduct_append (xs ys : List ℕ) :
    RationalBottleneck.denominatorProduct (xs ++ ys) =
      RationalBottleneck.denominatorProduct xs * RationalBottleneck.denominatorProduct ys := by
  induction xs with
  | nil => simp [RationalBottleneck.denominatorProduct]
  | cons x xs ih =>
      simp [RationalBottleneck.denominatorProduct, ih, Nat.mul_assoc]

private theorem gradeCoordinateDenominatorProduct_append
    (xs ys : List (ℚ × ℚ)) :
    gradeCoordinateDenominatorProduct (xs ++ ys) =
      gradeCoordinateDenominatorProduct xs * gradeCoordinateDenominatorProduct ys := by
  simp [gradeCoordinateDenominatorProduct, gradeCoordinateDenominators,
    List.flatMap_append, denominatorProduct_append]

private theorem cycleGradeDenominatorProduct :
    gradeCoordinateDenominatorProduct cycleGrades = 1440 := by
  norm_num [gradeCoordinateDenominatorProduct, gradeCoordinateDenominators,
    cycleGrades, RationalBottleneck.denominatorProduct]

private theorem repeatedCycleDenominatorProduct (k : ℕ) :
    gradeCoordinateDenominatorProduct (repeatedCycleGrades k) = 1440 ^ k := by
  induction k with
  | zero => norm_num [gradeCoordinateDenominatorProduct, gradeCoordinateDenominators,
      repeatedCycleGrades, RationalBottleneck.denominatorProduct]
  | succ k ih =>
      rw [repeatedCycleGrades, gradeCoordinateDenominatorProduct_append,
        cycleGradeDenominatorProduct, ih]
      calc
        1440 * 1440 ^ k = 1440 ^ k * 1440 := Nat.mul_comm _ _
        _ = 1440 ^ (k + 1) := (Nat.pow_succ 1440 k).symm

/-- The product of all coordinate denominators in the repeated grade cycle exceeds every
fixed power of the input height `5`, although every direct pair cost remains bounded by `50`. -/
private theorem repeatedCycle_denominatorProduct_exceeds_fixed_power (e : ℕ) :
    5 ^ e < gradeCoordinateDenominatorProduct (repeatedCycleGrades (e + 1)) := by
  rw [repeatedCycleDenominatorProduct]
  have hbase : 5 ≤ 1440 := by omega
  have hpow : 5 ^ e ≤ 1440 ^ e := Nat.pow_le_pow_left hbase e
  have hpos : 0 < 1440 ^ e := by positivity
  calc
    5 ^ e ≤ 1440 ^ e := hpow
    _ < 1440 ^ e * 1440 := by omega
    _ = 1440 ^ (e + 1) := (Nat.pow_succ 1440 e).symm

end TDA.Persistence.RationalSliceMatching
