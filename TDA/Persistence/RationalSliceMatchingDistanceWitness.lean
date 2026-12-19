import TDA.Persistence.RationalSliceMatchingDistance
import TDA.Persistence.CompactSliceCandidateSemantics

set_option autoImplicit false

namespace TDA.Persistence.RationalSliceMatching

open TDA.Persistence.RationalPresentationInput
open TDA.Persistence.RationalBottleneck
open AffineRatioArrangement
open scoped ENNReal

private theorem candidatePoint_box_bounds (X : ValidatedInput) (z : ℚ × ℚ)
    (hz : z ∈ RationalSliceMatching.candidatePoints ⟨X.left.raw, X.right.raw⟩) :
    ((z.1 : ℝ), (z.2 : ℝ)) ∈
      (compactSliceCandidateBox X.left.toMatrixPresentation
        X.right.toMatrixPresentation).contains := by
  have hcandidate :
      ((z.1 : ℝ), (z.2 : ℝ)) ∈
        compactSliceCandidatePoints X.left.toMatrixPresentation
          X.right.toMatrixPresentation :=
    (candidatePoints_cast_iff X ((z.1 : ℝ), (z.2 : ℝ))).2 ⟨z, hz, rfl⟩
  exact (AffineRatioArrangement.mem_candidatePoints_iff
    (compactSliceCandidateBox X.left.toMatrixPresentation
      X.right.toMatrixPresentation)
    (fun i : {f : AffineForm //
      f ∈ compactSliceCandidateForms X.left.toMatrixPresentation
        X.right.toMatrixPresentation} => i.1)).mp hcandidate |>.1

/-- The selected chart point is an interior positive line or one of the two slope-axis
limits of the compactified chart. -/
theorem run_chartPoint_classification (X : ValidatedInput) :
    ((run X).chartKind = .positiveLine ∧
      0 < (run X).chartPoint.1 ∧ (run X).chartPoint.1 < 1) ∨
    ((run X).chartKind = .lowerSlopeLimit ∧ (run X).chartPoint.1 = 0) ∨
    ((run X).chartKind = .upperSlopeLimit ∧ (run X).chartPoint.1 = 1) := by
  obtain ⟨z, hz, hspec⟩ := run_winner_spec X
  have hbox := candidatePoint_box_bounds X z hz
  have hbox' : 0 ≤ (z.1 : ℝ) ∧ (z.1 : ℝ) ≤ 1 := by
    simpa [compactSliceCandidateBox] using And.intro hbox.1 hbox.2.1
  have hp : 0 ≤ z.1 := by exact_mod_cast hbox'.1
  have hp1 : z.1 ≤ 1 := by exact_mod_cast hbox'.2
  have hpoint : (run X).chartPoint = z := by
    change (run X).winner.chartPoint = z
    rw [hspec]
    rfl
  have hkind : (run X).chartKind = classifyChartPoint z.1 := by
    change (run X).winner.chartKind = classifyChartPoint z.1
    rw [hspec]
    rfl
  rcases lt_or_eq_of_le hp with hpPos | hpZero
  · rcases lt_or_eq_of_le hp1 with hpLtOne | hpOne
    · left
      have hpositive : classifyChartPoint z.1 = .positiveLine := by
        have houter : ¬ (z.1 < 0 ∨ 1 < z.1) := by
          intro h
          rcases h with h | h
          · exact (not_lt_of_ge (le_of_lt hpPos)) h
          · exact (not_lt_of_ge (le_of_lt hpLtOne)) h
        simp [classifyChartPoint, houter, ne_of_gt hpPos, ne_of_lt hpLtOne]
      constructor
      · rw [hkind, hpositive]
      · constructor
        · simpa [hpoint] using hpPos
        · simpa [hpoint] using hpLtOne
    · right
      right
      have hupper : classifyChartPoint z.1 = .upperSlopeLimit := by
        simp [classifyChartPoint, hpOne]
      constructor
      · rw [hkind, hupper]
      · simpa [hpoint] using hpOne
  · right
    left
    have hpZero' : z.1 = 0 := hpZero.symm
    have hlower : classifyChartPoint z.1 = .lowerSlopeLimit := by
      simp [classifyChartPoint, hpZero']
    constructor
    · rw [hkind, hlower]
    · simpa [hpoint] using hpZero'

/-- The winning occurrence matching has exactly the reported normalized rational cost. -/
theorem run_witness_cost (X : ValidatedInput)
    (a : RationalBottleneck.Candidate
      (run X).winner.leftDiagram (run X).winner.rightDiagram)
    (h : (run X).winner.matching = some a) :
    (ENNReal.ofReal
      (compactSliceNormalization ((run X).chartPoint.1 : ℝ)))⁻¹ *
        a.toMatching.cost
          (fun i => rationalFiniteAt
            (commonDenominator (run X).winner.leftDiagram
              (run X).winner.rightDiagram) (run X).winner.leftDiagram i)
          (fun j => rationalFiniteAt
            (commonDenominator (run X).winner.leftDiagram
              (run X).winner.rightDiagram) (run X).winner.rightDiagram j)
          (rationalEssentialAt
            (commonDenominator (run X).winner.leftDiagram
              (run X).winner.rightDiagram) (run X).winner.leftDiagram)
          (rationalEssentialAt
            (commonDenominator (run X).winner.leftDiagram
              (run X).winner.rightDiagram) (run X).winner.rightDiagram) =
      RationalBottleneck.embedValue (run X).value := by
  let I : RawInput := ⟨X.left.raw, X.right.raw⟩
  let D : RationalDiagram := (run X).winner.leftDiagram
  let E : RationalDiagram := (run X).winner.rightDiagram
  let p : ℚ := (run X).chartPoint.1
  have hcost := (run X).winner.matching_cost a h
  obtain ⟨z, hz, hspec⟩ := run_winner_spec X
  have hpoint : (run X).chartPoint = z := by
    change (run X).winner.chartPoint = z
    rw [hspec]
    rfl
  have hD : D = chartDiagram I.left (run X).chartPoint := by
    change (run X).winner.leftDiagram = chartDiagram I.left (run X).chartPoint
    rw [hspec, ← hpoint]
    rfl
  have hE : E = chartDiagram I.right (run X).chartPoint := by
    change (run X).winner.rightDiagram = chartDiagram I.right (run X).chartPoint
    rw [hspec, ← hpoint]
    rfl
  have hvalue : (run X).value =
      (RationalBottleneck.exactBottleneck D E).map (fun q => q / max p (1 - p)) := by
    rw [run_winner_value X]
    simp [candidateValue, I, D, E, p, hD, hE]
  have hbox := candidatePoint_box_bounds X z hz
  have hbox' : 0 ≤ (z.1 : ℝ) ∧ (z.1 : ℝ) ≤ 1 := by
    simpa [compactSliceCandidateBox] using And.intro hbox.1 hbox.2.1
  have hp0 : 0 ≤ z.1 := by exact_mod_cast hbox'.1
  have hp1 : z.1 ≤ 1 := by exact_mod_cast hbox'.2
  have hp : 0 ≤ p ∧ p ≤ 1 := by
    simpa [p, hpoint] using And.intro hp0 hp1
  have hnormCast :
      ((max p (1 - p) : ℚ) : ℝ) = compactSliceNormalization (p : ℝ) := by
    simp [p, compactSliceNormalization]
  have hnorm : 0 < max p (1 - p) := by
    have hhalf : (1 / 2 : ℚ) ≤ max p (1 - p) := by
      rcases le_total p (1 - p) with h | h
      · rw [max_eq_right h]
        linarith [hp.1]
      · rw [max_eq_left h]
        linarith [hp.2]
    exact lt_of_lt_of_le (by norm_num) hhalf
  change (ENNReal.ofReal (compactSliceNormalization (p : ℝ)))⁻¹ *
      a.toMatching.cost
        (fun i => rationalFiniteAt (commonDenominator D E) D i)
        (fun j => rationalFiniteAt (commonDenominator D E) E j)
        (rationalEssentialAt (commonDenominator D E) D)
        (rationalEssentialAt (commonDenominator D E) E) =
      RationalBottleneck.embedValue (run X).value
  calc
    _ = (ENNReal.ofReal ((max p (1 - p) : ℚ) : ℝ))⁻¹ *
        RationalBottleneck.embedValue (RationalBottleneck.exactBottleneck D E) := by
          rw [← hnormCast, hcost]
    _ = RationalBottleneck.embedValue
        ((RationalBottleneck.exactBottleneck D E).map (fun q => q / max p (1 - p))) := by
          symm
          exact embedValue_div hnorm
    _ = RationalBottleneck.embedValue (run X).value := by rw [hvalue]

/-- The reported value is top exactly when the two coefficient cokernels have different
dimensions. -/
theorem run_value_top_iff (X : ValidatedInput) :
    (run X).value = ⊤ ↔
      Module.finrank (ZMod 2) X.left.toMatrixPresentation.coefficientCokernel ≠
        Module.finrank (ZMod 2) X.right.toMatrixPresentation.coefficientCokernel := by
  obtain ⟨z, hz, hspec⟩ := run_winner_spec X
  let I : RawInput := ⟨X.left.raw, X.right.raw⟩
  have hbox := candidatePoint_box_bounds X z hz
  have hbox' : 0 ≤ (z.1 : ℝ) ∧ (z.1 : ℝ) ≤ 1 := by
    simpa [compactSliceCandidateBox] using And.intro hbox.1 hbox.2.1
  have hp : 0 ≤ z.1 := by exact_mod_cast hbox'.1
  have hp1 : z.1 ≤ 1 := by exact_mod_cast hbox'.2
  have hleft := chartDiagram_essentialBirths_length X.left z hp hp1
  have hright := chartDiagram_essentialBirths_length X.right z hp hp1
  have hleft' : (chartDiagram I.left z).essentialBirths.length =
      Module.finrank (ZMod 2) X.left.toMatrixPresentation.coefficientCokernel := by
    simpa [I] using hleft
  have hright' : (chartDiagram I.right z).essentialBirths.length =
      Module.finrank (ZMod 2) X.right.toMatrixPresentation.coefficientCokernel := by
    simpa [I] using hright
  have hvalue : (run X).value = candidateValue I z := by
    have hpoint : (run X).chartPoint = z := by
      change (run X).winner.chartPoint = z
      rw [hspec]
      rfl
    rw [run_winner_value X, hpoint]
  rw [hvalue]
  unfold candidateValue
  simp only [WithTop.map_eq_top_iff, RationalBottleneck.exactBottleneck_top_iff]
  rw [hleft', hright']

/-- A run returns no occurrence matching exactly when its result is infinite. -/
theorem run_matching_eq_none_iff_value_top (X : ValidatedInput) :
    (run X).matching = none ↔ (run X).value = ⊤ := by
  obtain ⟨z, hz, hspec⟩ := run_winner_spec X
  let I : RawInput := ⟨X.left.raw, X.right.raw⟩
  let D : RationalDiagram := chartDiagram I.left z
  let E : RationalDiagram := chartDiagram I.right z
  have hbox := candidatePoint_box_bounds X z hz
  have hbox' : 0 ≤ (z.1 : ℝ) ∧ (z.1 : ℝ) ≤ 1 := by
    simpa [compactSliceCandidateBox] using And.intro hbox.1 hbox.2.1
  have hp : 0 ≤ z.1 := by exact_mod_cast hbox'.1
  have hp1 : z.1 ≤ 1 := by exact_mod_cast hbox'.2
  have hleft := chartDiagram_essentialBirths_length X.left z hp hp1
  have hright := chartDiagram_essentialBirths_length X.right z hp hp1
  have hleft' : D.essentialBirths.length =
      Module.finrank (ZMod 2) X.left.toMatrixPresentation.coefficientCokernel := by
    simpa [D, I] using hleft
  have hright' : E.essentialBirths.length =
      Module.finrank (ZMod 2) X.right.toMatrixPresentation.coefficientCokernel := by
    simpa [E, I] using hright
  have hmatch : (run X).matching = none ↔
      Module.finrank (ZMod 2) X.left.toMatrixPresentation.coefficientCokernel ≠
        Module.finrank (ZMod 2) X.right.toMatrixPresentation.coefficientCokernel := by
    change (run X).winner.matching = none ↔ _
    rw [hspec]
    change (RationalBottleneck.run D E).matching = none ↔ _
    rw [RationalBottleneck.run, IntegerBottleneck.run_matching,
      IntegerBottleneck.solve_eq_none_iff,
      RationalBottleneck.integerPresentation_essential_length,
      RationalBottleneck.integerPresentation_essential_length, hleft', hright']
  exact hmatch.trans (run_value_top_iff X).symm

end TDA.Persistence.RationalSliceMatching
