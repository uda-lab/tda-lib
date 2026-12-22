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

private def chartFixtureLeft : Stored.Presentation where
  g := 1
  r := 0
  gen := fun _ c => if c = 0 then 1 else 0
  rel := fun i _ => Fin.elim0 i
  coeff := fun i _ => Fin.elim0 i

private def chartFixtureRight : Stored.Presentation where
  g := 1
  r := 0
  gen := fun _ c => if c = 1 then 1 else 0
  rel := fun i _ => Fin.elim0 i
  coeff := fun i _ => Fin.elim0 i

private def chartFixtureInput : Stored.Input := (chartFixtureLeft, chartFixtureRight)

private theorem chartFixtureGrades :
    Stored.grades chartFixtureInput.1 ++ Stored.grades chartFixtureInput.2 =
      [(1, 0), (0, 1)] := by
  change Stored.grades chartFixtureLeft ++ Stored.grades chartFixtureRight = _
  simp [Stored.grades, chartFixtureLeft, chartFixtureRight, List.finRange]

private theorem chartFixtureGradeBound : storedGradeHeightBound chartFixtureInput 5 := by
  intro a ha
  rw [chartFixtureGrades] at ha
  rcases List.mem_cons.mp ha with ha | ha
  · subst a
    norm_num [rationalHeight]
  · rcases List.mem_cons.mp ha with ha | ha
    · subst a
      norm_num [rationalHeight]
    · simp at ha

private def chartFixtureCut : Stored.Cut := ⟨1, 0, -(1 / 2 : ℚ)⟩
private def chartFixtureBox : ℚ := 2
private def chartFixtureSecondCut : Stored.Cut := ⟨0, 1, chartFixtureBox⟩

private theorem chartFixtureRadiusLeft : Stored.radius chartFixtureLeft = 1 := by
  decide

private theorem chartFixtureRadiusRight : Stored.radius chartFixtureRight = 1 := by
  decide

private theorem chartFixtureBox_eq :
    1 + max (Stored.radius chartFixtureInput.1) (Stored.radius chartFixtureInput.2) =
      chartFixtureBox := by
  change 1 + max (Stored.radius chartFixtureLeft) (Stored.radius chartFixtureRight) = 2
  rw [chartFixtureRadiusLeft, chartFixtureRadiusRight]
  norm_num [chartFixtureBox]

private theorem chartFixtureCut_mem :
    chartFixtureCut ∈ Stored.formsAt chartFixtureBox
      (Stored.grades chartFixtureInput.1 ++ Stored.grades chartFixtureInput.2).dedup := by
  rw [chartFixtureGrades]
  change chartFixtureCut ∈ Stored.distinctForms _
  apply ((Stored.distinctForms_spec _).2 chartFixtureCut).mpr
  simp [chartFixtureCut]

private theorem chartFixtureSecondCut_mem :
    chartFixtureSecondCut ∈ Stored.formsAt chartFixtureBox
      (Stored.grades chartFixtureInput.1 ++ Stored.grades chartFixtureInput.2).dedup := by
  rw [chartFixtureGrades, chartFixtureBox]
  change (⟨0, 1, (2 : ℚ)⟩ : Stored.Cut) ∈ Stored.distinctForms _
  apply ((Stored.distinctForms_spec _).2 _).mpr
  simp

private theorem chartFixtureCut_height : rationalCutHeightBound chartFixtureCut 5 38 := by
  have hmem : chartFixtureCut ∈ Stored.formsAt
      (1 + max (Stored.radius chartFixtureInput.1) (Stored.radius chartFixtureInput.2))
      (Stored.grades chartFixtureInput.1 ++ Stored.grades chartFixtureInput.2).dedup := by
    simpa only [chartFixtureBox_eq] using chartFixtureCut_mem
  have h := storedNormalizeCutDedup_height_le chartFixtureInput 5 (by omega)
    chartFixtureGradeBound
    chartFixtureCut hmem
  simpa [chartFixtureCut, Stored.normalizeCut, Stored.factor] using h

private theorem chartFixtureSecondCut_height :
    rationalCutHeightBound chartFixtureSecondCut 5 38 := by
  have hmem : chartFixtureSecondCut ∈ Stored.formsAt
      (1 + max (Stored.radius chartFixtureInput.1) (Stored.radius chartFixtureInput.2))
      (Stored.grades chartFixtureInput.1 ++ Stored.grades chartFixtureInput.2).dedup := by
    simpa only [chartFixtureBox_eq] using chartFixtureSecondCut_mem
  have h := storedNormalizeCutDedup_height_le chartFixtureInput 5 (by omega)
    chartFixtureGradeBound
    chartFixtureSecondCut hmem
  simpa [chartFixtureSecondCut, chartFixtureBox, Stored.normalizeCut, Stored.factor] using h

private theorem chartFixtureMeet_eq :
    Stored.meet chartFixtureBox chartFixtureCut chartFixtureSecondCut =
      some ((1 : ℚ) / 2, -chartFixtureBox) := by
  norm_num [Stored.meet, StoredRational.withRat_eq, chartFixtureCut,
    chartFixtureSecondCut, chartFixtureBox]

private def chartFixturePoint : Stored.Point := ((1 : ℚ) / 2, -chartFixtureBox)

private theorem chartFixturePoint_height :
    rationalPointHeightBound chartFixturePoint 5 306 := by
  apply storedMeet_height_le 5 (by omega) chartFixtureBox chartFixtureCut
    chartFixtureSecondCut chartFixtureCut_height chartFixtureSecondCut_height
  exact chartFixtureMeet_eq

private def chartFixtureLeftGenerator : Fin chartFixtureLeft.g :=
  ⟨0, by simp [chartFixtureLeft]⟩

private def chartFixtureRightGenerator : Fin chartFixtureRight.g :=
  ⟨0, by simp [chartFixtureRight]⟩

private def chartFixtureLeftHeight : ℚ :=
  max (chartFixturePoint.1 * chartFixtureLeft.gen chartFixtureLeftGenerator 0)
    ((1 - chartFixturePoint.1) * chartFixtureLeft.gen chartFixtureLeftGenerator 1 -
      chartFixturePoint.2)

private def chartFixtureRightHeight : ℚ :=
  max (chartFixturePoint.1 * chartFixtureRight.gen chartFixtureRightGenerator 0)
    ((1 - chartFixturePoint.1) * chartFixtureRight.gen chartFixtureRightGenerator 1 -
      chartFixturePoint.2)

private theorem chartFixtureLeftHeight_eq : chartFixtureLeftHeight = 2 := by
  have h0 : chartFixtureLeft.gen chartFixtureLeftGenerator 0 = 1 := by
    simp [chartFixtureLeft, chartFixtureLeftGenerator]
  have h1 : chartFixtureLeft.gen chartFixtureLeftGenerator 1 = 0 := by
    simp [chartFixtureLeft, chartFixtureLeftGenerator]
  norm_num [chartFixtureLeftHeight, h0, h1, chartFixturePoint, chartFixtureBox]

private theorem chartFixtureRightHeight_eq :
    chartFixtureRightHeight = (5 : ℚ) / 2 := by
  have h0 : chartFixtureRight.gen chartFixtureRightGenerator 0 = 0 := by
    simp [chartFixtureRight, chartFixtureRightGenerator]
  have h1 : chartFixtureRight.gen chartFixtureRightGenerator 1 = 1 := by
    simp [chartFixtureRight, chartFixtureRightGenerator]
  norm_num [chartFixtureRightHeight, h0, h1, chartFixturePoint, chartFixtureBox]

private def chartFixtureLeftDiagram : RationalDiagram where
  finiteBars := []
  essentialBirths := [chartFixtureLeftHeight]

private def chartFixtureRightDiagram : RationalDiagram where
  finiteBars := []
  essentialBirths := [chartFixtureRightHeight]

private theorem chartFixtureLeftDiagram_height :
    rationalDiagramHeightBound chartFixtureLeftDiagram 5 616 := by
  have h := storedChartHeight_height_le chartFixtureInput 5 (by omega) chartFixtureGradeBound
    chartFixturePoint chartFixturePoint_height (1, 0) (by rw [chartFixtureGrades]; simp)
  constructor
  · simp [chartFixtureLeftDiagram]
  · intro x hx
    simp only [chartFixtureLeftDiagram, List.mem_singleton] at hx
    subst x
    simpa [chartFixtureLeftHeight, chartFixtureLeft, chartFixtureLeftGenerator,
      chartFixtureInput, chartFixturePoint, chartFixtureBox] using h

private theorem chartFixtureRightDiagram_height :
    rationalDiagramHeightBound chartFixtureRightDiagram 5 616 := by
  have h := storedChartHeight_height_le chartFixtureInput 5 (by omega) chartFixtureGradeBound
    chartFixturePoint chartFixturePoint_height (0, 1) (by rw [chartFixtureGrades]; simp)
  constructor
  · simp [chartFixtureRightDiagram]
  · intro x hx
    simp only [chartFixtureRightDiagram, List.mem_singleton] at hx
    subst x
    simpa [chartFixtureRightHeight, chartFixtureRight, chartFixtureRightGenerator,
      chartFixtureInput, chartFixturePoint, chartFixtureBox] using h

private def chartFixtureLeftEssential : Fin chartFixtureLeftDiagram.essentialBirths.length :=
  ⟨0, by simp [chartFixtureLeftDiagram]⟩

private def chartFixtureRightEssential : Fin chartFixtureRightDiagram.essentialBirths.length :=
  ⟨0, by simp [chartFixtureRightDiagram]⟩

example :
    ThresholdMatching.rationalEssentialCost chartFixtureLeftDiagram chartFixtureRightDiagram
      chartFixtureLeftEssential chartFixtureRightEssential = (1 : ℚ) / 2 := by
  norm_num [chartFixtureLeftDiagram, chartFixtureRightDiagram,
    chartFixtureLeftEssential, chartFixtureRightEssential,
    chartFixtureLeftHeight_eq, chartFixtureRightHeight_eq,
    ThresholdMatching.rationalEssentialCost]

example : rationalHeight
    (ThresholdMatching.rationalEssentialCost chartFixtureLeftDiagram chartFixtureRightDiagram
      chartFixtureLeftEssential chartFixtureRightEssential) ≤ 5 ^ 1234 :=
  (rationalThresholdCosts_height_le chartFixtureLeftDiagram chartFixtureRightDiagram 5
    (by omega) chartFixtureLeftDiagram_height chartFixtureRightDiagram_height).2.2.2
    chartFixtureLeftEssential chartFixtureRightEssential

private def reciprocalGrades : List (ℚ × ℚ) :=
  [((1 : ℚ) / 2, 0), ((1 : ℚ) / 3, 0), ((1 : ℚ) / 5, 0)]

private def growingReciprocalGrades (k : ℕ) : List (ℚ × ℚ) :=
  reciprocalGrades ++ List.replicate k ((1 : ℚ) / 5, 0)

private theorem reciprocalGrade_height_le (p : ℚ × ℚ) (hp : p ∈ reciprocalGrades) :
    rationalHeight p.1 ≤ 5 ∧ rationalHeight p.2 ≤ 5 := by
  simp [reciprocalGrades] at hp
  rcases hp with hp | hp | hp <;> subst p <;> norm_num [rationalHeight]

private theorem growingReciprocal_mem (k : ℕ) {p : ℚ × ℚ}
    (hp : p ∈ growingReciprocalGrades k) : p ∈ reciprocalGrades := by
  rcases List.mem_append.mp hp with hseed | hrepeat
  · exact hseed
  · obtain ⟨_, rfl⟩ := List.mem_replicate.mp hrepeat
    simp [reciprocalGrades]

private def reciprocalChartHeight (p : ℚ × ℚ) : ℚ :=
  max ((0 : ℚ) * p.1) ((1 : ℚ) * p.2 - 0)

private def growingDiagram (k : ℕ) : RationalDiagram where
  finiteBars := (growingReciprocalGrades k).map fun p =>
    (reciprocalChartHeight p, reciprocalChartHeight (p.1, 1))
  essentialBirths := []

private theorem reciprocalChartHeight_birth (k : ℕ) (p : ℚ × ℚ)
    (hp : p ∈ growingReciprocalGrades k) : reciprocalChartHeight p = 0 := by
  have hseed := growingReciprocal_mem k hp
  simp [reciprocalGrades] at hseed
  rcases hseed with h | h | h <;> subst p <;> norm_num [reciprocalChartHeight]

private theorem reciprocalChartHeight_death (p : ℚ × ℚ) :
    reciprocalChartHeight (p.1, 1) = 1 := by
  norm_num [reciprocalChartHeight]

/-- Every finite pair cost between these reciprocal grade charts is zero. -/
private theorem growingReciprocal_pairCosts_height_le_50 (k : ℕ) :
    ∀ i : Fin (growingDiagram k).offDiagonalBars.length,
      ∀ j : Fin (growingDiagram k).offDiagonalBars.length,
        rationalHeight
          ((ThresholdMatching.rationalFiniteCostTable
              (growingDiagram k) (growingDiagram k)).pairCost i j) ≤ 50 := by
  intro i j
  have hi : (growingDiagram k).offDiagonalBars.get i = (0, 1) := by
    have hfinite := (List.mem_filter.mp (List.get_mem _ i)).1
    rcases List.mem_map.mp hfinite with ⟨p, hp, hEq⟩
    calc
      (growingDiagram k).offDiagonalBars.get i =
          (reciprocalChartHeight p, reciprocalChartHeight (p.1, 1)) := hEq.symm
      _ = (0, 1) :=
        Prod.ext (reciprocalChartHeight_birth k p hp) (reciprocalChartHeight_death p)
  have hj : (growingDiagram k).offDiagonalBars.get j = (0, 1) := by
    have hfinite := (List.mem_filter.mp (List.get_mem _ j)).1
    rcases List.mem_map.mp hfinite with ⟨p, hp, hEq⟩
    calc
      (growingDiagram k).offDiagonalBars.get j =
          (reciprocalChartHeight p, reciprocalChartHeight (p.1, 1)) := hEq.symm
      _ = (0, 1) :=
        Prod.ext (reciprocalChartHeight_birth k p hp) (reciprocalChartHeight_death p)
  change rationalHeight
    (max |((growingDiagram k).offDiagonalBars.get i).1 -
        ((growingDiagram k).offDiagonalBars.get j).1|
      |((growingDiagram k).offDiagonalBars.get i).2 -
        ((growingDiagram k).offDiagonalBars.get j).2|) ≤ 50
  rw [hi, hj]
  norm_num [rationalHeight]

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

private theorem reciprocalGradeDenominatorProduct :
    gradeCoordinateDenominatorProduct reciprocalGrades = 30 := by
  norm_num [gradeCoordinateDenominatorProduct, gradeCoordinateDenominators,
    reciprocalGrades, RationalBottleneck.denominatorProduct]

private theorem gradeCoordinateDenominatorProduct_cons
    (p : ℚ × ℚ) (xs : List (ℚ × ℚ)) :
    gradeCoordinateDenominatorProduct (p :: xs) =
      p.1.den * p.2.den * gradeCoordinateDenominatorProduct xs := by
  simp [gradeCoordinateDenominatorProduct, gradeCoordinateDenominators,
    RationalBottleneck.denominatorProduct, Nat.mul_assoc]

private theorem gradeCoordinateDenominatorProduct_fifth_replicate (k : ℕ) :
    gradeCoordinateDenominatorProduct (List.replicate k ((1 : ℚ) / 5, 0)) = 5 ^ k := by
  induction k with
  | zero => norm_num [gradeCoordinateDenominatorProduct, gradeCoordinateDenominators,
      RationalBottleneck.denominatorProduct]
  | succ k ih =>
      rw [List.replicate_succ, gradeCoordinateDenominatorProduct_cons, ih]
      norm_num
      rw [Nat.pow_succ]
      exact Nat.mul_comm 5 (5 ^ k)

private theorem growingReciprocalDenominatorProduct (k : ℕ) :
    gradeCoordinateDenominatorProduct (growingReciprocalGrades k) = 30 * 5 ^ k := by
  rw [growingReciprocalGrades, gradeCoordinateDenominatorProduct_append,
    reciprocalGradeDenominatorProduct, gradeCoordinateDenominatorProduct_fifth_replicate]

private def growingGradeCoordinates (k : ℕ) : List (ℚ × ℚ) :=
  growingReciprocalGrades k ++ (growingReciprocalGrades k).map fun p => (p.1, 1)

private theorem growingGradeCoordinates_height_bound (k : ℕ) :
    ∀ a ∈ growingGradeCoordinates k,
      rationalHeight a.1 ≤ 5 ∧ rationalHeight a.2 ≤ 5 := by
  intro a ha
  unfold growingGradeCoordinates at ha
  rcases List.mem_append.mp ha with hgrade | hrelation
  · exact reciprocalGrade_height_le a (growingReciprocal_mem k hgrade)
  · rcases List.mem_map.mp hrelation with ⟨p, hp, rfl⟩
    have hp' := reciprocalGrade_height_le p (growingReciprocal_mem k hp)
    exact ⟨hp'.1, by norm_num [rationalHeight]⟩

private theorem growingReciprocal_second_eq_zero (k : ℕ) (p : ℚ × ℚ)
    (hp : p ∈ growingReciprocalGrades k) : p.2 = 0 := by
  have hseed := growingReciprocal_mem k hp
  simp [reciprocalGrades] at hseed
  rcases hseed with h | h | h <;> subst p <;> rfl

private theorem gradeCoordinateDenominatorProduct_relation_map
    (xs : List (ℚ × ℚ)) (hxs : ∀ p ∈ xs, p.2 = 0) :
    gradeCoordinateDenominatorProduct (xs.map fun p => (p.1, 1)) =
      gradeCoordinateDenominatorProduct xs := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
      have hp := hxs p (by simp)
      have htail : ∀ q ∈ xs, q.2 = 0 := by
        intro q hq
        exact hxs q (by simp [hq])
      rw [List.map_cons, gradeCoordinateDenominatorProduct_cons,
        gradeCoordinateDenominatorProduct_cons, ih htail]
      simp [hp]

private theorem growingGradeCoordinates_denominatorProduct (k : ℕ) :
    gradeCoordinateDenominatorProduct (growingGradeCoordinates k) =
      (30 * 5 ^ k) * (30 * 5 ^ k) := by
  unfold growingGradeCoordinates
  rw [gradeCoordinateDenominatorProduct_append]
  have hrelation := gradeCoordinateDenominatorProduct_relation_map
    (growingReciprocalGrades k) (growingReciprocal_second_eq_zero k)
  rw [hrelation]
  simp [growingReciprocalDenominatorProduct]

/-- Adding chart relation grades for the reciprocal family makes the denominator product exceed
every fixed power of `5`, while all finite chart pair costs stay bounded by `50`. -/
private theorem growingReciprocal_denominatorProduct_exceeds_fixed_power (e : ℕ) :
    5 ^ e < gradeCoordinateDenominatorProduct (growingGradeCoordinates (e + 1)) := by
  rw [growingGradeCoordinates_denominatorProduct]
  have hlarge : 5 ^ e < 30 * 5 ^ (e + 1) := by
    rw [Nat.pow_succ]
    have hpos : 0 < 5 ^ e := by positivity
    omega
  have hpos : 0 < 30 * 5 ^ (e + 1) := by positivity
  have hlargeOne : 1 ≤ 30 * 5 ^ (e + 1) := by omega
  calc
    5 ^ e < 30 * 5 ^ (e + 1) := hlarge
    _ ≤ (30 * 5 ^ (e + 1)) * (30 * 5 ^ (e + 1)) := by
      calc
        30 * 5 ^ (e + 1) = (30 * 5 ^ (e + 1)) * 1 := by omega
        _ ≤ (30 * 5 ^ (e + 1)) * (30 * 5 ^ (e + 1)) :=
          Nat.mul_le_mul_left _ hlargeOne

end TDA.Persistence.RationalSliceMatching
