import TDA.Persistence.ThresholdBottleneck
import TDA.Persistence.ThresholdMatching.TreeGrowth.Decision

set_option autoImplicit false

namespace TDA.Persistence.ThresholdMatchingClientExamples

open TDA.Persistence.RationalBottleneck
open TDA.Persistence.ThresholdMatching

private theorem exactBound_of_perfectDecision
    (D E : RationalDiagram) (t : ℚ)
    (M : TreeGrowthResult D.offDiagonalBars.length E.offDiagonalBars.length ℚ)
    (hdecision : treeGrowthDecision (rationalFiniteCostTable D E) t = .perfect M)
    (ht : 0 ≤ t)
    (hessential : ∃ e : Fin D.essentialBirths.length ≃ Fin E.essentialBirths.length,
      ∀ i, rationalEssentialCost D E i (e i) ≤ t) :
    RationalBottleneck.exactBottleneck D E ≤ (t : WithTop ℚ) := by
  have hcorrect := treeGrowthDecision_correct (rationalFiniteCostTable D E) t
  rw [hdecision] at hcorrect
  rcases hcorrect with ⟨hcheck, _⟩
  obtain ⟨P, _⟩ :=
    (treeGrowthMatchingCheck_eq_true_iff (rationalFiniteCostTable D E) t M).mp hcheck
  obtain ⟨e, he⟩ := hessential
  exact (feasibleAt_iff_exactBottleneck_le D E t).mp ⟨ht, ⟨P⟩, e, he⟩

private theorem strictBound_of_hallDecision
    (D E : RationalDiagram) (t : ℚ) (H : HallCertificate
      D.offDiagonalBars.length E.offDiagonalBars.length)
    (hdecision : treeGrowthDecision (rationalFiniteCostTable D E) t = .hall H) :
    (t : WithTop ℚ) < RationalBottleneck.exactBottleneck D E := by
  have hcorrect := treeGrowthDecision_correct (rationalFiniteCostTable D E) t
  rw [hdecision] at hcorrect
  rcases hcorrect with ⟨hcheck, _⟩
  have hnotPerfect := hallCertificateCheck_sound (rationalFiniteCostTable D E) t H hcheck
  have hnotFeasible : ¬ feasibleAt D E t := by
    rintro ⟨_, hperfect, _⟩
    exact hnotPerfect hperfect
  have hnotLe : ¬ RationalBottleneck.exactBottleneck D E ≤ (t : WithTop ℚ) := by
    intro hle
    exact hnotFeasible ((feasibleAt_iff_exactBottleneck_le D E t).mpr hle)
  exact lt_of_not_ge hnotLe

private theorem decision_gives_bound_or_obstruction
    (D E : RationalDiagram) (t : ℚ) (ht : 0 ≤ t)
    (hessential : ∃ e : Fin D.essentialBirths.length ≃ Fin E.essentialBirths.length,
      ∀ i, rationalEssentialCost D E i (e i) ≤ t) :
    match treeGrowthDecision (rationalFiniteCostTable D E) t with
    | .perfect _ => RationalBottleneck.exactBottleneck D E ≤ (t : WithTop ℚ)
    | .hall _ => (t : WithTop ℚ) < RationalBottleneck.exactBottleneck D E := by
  cases hdecision : treeGrowthDecision (rationalFiniteCostTable D E) t with
  | perfect M =>
      exact exactBound_of_perfectDecision D E t M hdecision ht hessential
  | hall H =>
      exact strictBound_of_hallDecision D E t H hdecision

private theorem combinedWitness_and_exactValue
    (D E : RationalDiagram)
    (hlen : D.essentialBirths.length = E.essentialBirths.length) :
    (thresholdBottleneck D E).value =
        ((max (thresholdBottleneck D E).finite.value
          (thresholdBottleneck D E).essentialValue : ℚ) : WithTop ℚ) ∧
      (thresholdBottleneck D E).value = RationalBottleneck.exactBottleneck D E ∧
      treeGrowthMatchingCheck (rationalFiniteCostTable D E)
        (max (thresholdBottleneck D E).finite.value
          (thresholdBottleneck D E).essentialValue)
        (thresholdBottleneck D E).finite = true ∧
      (∃ P : PerfectMatching (rationalFiniteCostTable D E)
          (max (thresholdBottleneck D E).finite.value
            (thresholdBottleneck D E).essentialValue),
        (∀ x, (thresholdBottleneck D E).finite.candidate x = some (P.partner x)) ∧
        ∃ e : Fin D.essentialBirths.length ≃ Fin E.essentialBirths.length,
          ∀ i, rationalEssentialCost D E i (e i) ≤
            max (thresholdBottleneck D E).finite.value
              (thresholdBottleneck D E).essentialValue) ∧
      Function.Injective D.offDiagonalBarPosition ∧
      (∀ i, D.finiteBars.get (D.offDiagonalBarPosition i) = D.offDiagonalBars.get i) ∧
      Function.Injective E.offDiagonalBarPosition ∧
      (∀ i, E.finiteBars.get (E.offDiagonalBarPosition i) = E.offDiagonalBars.get i) := by
  exact ⟨thresholdBottleneck_value_eq_max_of_len_eq D E hlen,
    thresholdBottleneck_value_eq_exactBottleneck D E,
    (thresholdBottleneck_witness_cost D E hlen).1,
    (thresholdBottleneck_witness_cost D E hlen).2,
    D.offDiagonalBarPosition_injective, D.offDiagonalBarPosition_get,
    E.offDiagonalBarPosition_injective, E.offDiagonalBarPosition_get⟩

private def hallLeft : RationalDiagram := ⟨[(0, 2)], []⟩
private def hallRight : RationalDiagram := ⟨[], []⟩
private def emptyFiniteLeft : RationalDiagram := ⟨[], []⟩
private def emptyFiniteRight : RationalDiagram := ⟨[(0, 2)], []⟩
private def unequalEssentialLeft : RationalDiagram := ⟨[], [0]⟩
private def unequalEssentialRight : RationalDiagram := ⟨[], []⟩
private def repeatedPositionedLeft : RationalDiagram := ⟨[(4, 4), (0, 2), (0, 2)], [1, 1]⟩
private def repeatedPositionedRight : RationalDiagram := ⟨[(5, 5), (0, 2), (0, 2)], [1, 1]⟩

private def clientCosts : CostTable 1 1 ℚ where
  pairCost _ _ := 0
  leftDeletionCost _ := 1
  rightDeletionCost _ := 1

private def acceptedCandidate : (Fin 1 ⊕ Fin 1) → Option (Fin 1 ⊕ Fin 1)
  | .inl _ => some (.inl 0)
  | .inr _ => some (.inr 0)

private def rejectedCandidate (_ : Fin 1 ⊕ Fin 1) : Option (Fin 1 ⊕ Fin 1) :=
  some (.inl 0)

private def validTreeGrowthResult : TreeGrowthResult 1 1 ℚ :=
  ⟨#[some (.inl 0), some (.inr 0)], 0⟩

private def invalidTreeGrowthResult : TreeGrowthResult 1 1 ℚ :=
  ⟨#[], 0⟩

private def invalidHallCertificate : HallCertificate 1 0 :=
  ⟨#[false], #[false]⟩

example : perfectMatchingCheck clientCosts 0 acceptedCandidate = true := by
  decide

example : perfectMatchingCheck clientCosts 0 rejectedCandidate = false := by
  decide

example : ¬ feasibleAt unequalEssentialLeft unequalEssentialRight 0 :=
  not_feasibleAt_of_unequal_essential_lengths unequalEssentialLeft unequalEssentialRight 0
    (by simp [unequalEssentialLeft, unequalEssentialRight])

example :
    (thresholdBottleneck unequalEssentialLeft unequalEssentialRight).value = ⊤ :=
  (thresholdBottleneck_top_iff unequalEssentialLeft unequalEssentialRight).2
    (by simp [unequalEssentialLeft, unequalEssentialRight])

#eval match treeGrowthDecision (rationalFiniteCostTable hallLeft hallRight) (0 : ℚ) with
  | .perfect _ => "perfect"
  | .hall _ => "hall"
#eval match treeGrowthDecision (rationalFiniteCostTable hallLeft hallRight) (1 : ℚ) with
  | .perfect _ => "perfect"
  | .hall _ => "hall"
#eval match
    treeGrowthDecision (rationalFiniteCostTable emptyFiniteLeft emptyFiniteRight) (1 : ℚ) with
  | .perfect _ => "perfect"
  | .hall _ => "hall"
#eval decide ((thresholdBottleneck emptyFiniteLeft emptyFiniteRight).value =
  (1 : WithTop ℚ))
#eval decide ((thresholdBottleneck unequalEssentialLeft unequalEssentialRight).value = ⊤)
#eval decide ((thresholdBottleneck repeatedPositionedLeft repeatedPositionedRight).value =
  (0 : WithTop ℚ))
#eval perfectMatchingCheck clientCosts 0 acceptedCandidate
#eval perfectMatchingCheck clientCosts 0 rejectedCandidate
#eval treeGrowthMatchingCheck clientCosts 0 validTreeGrowthResult
#eval treeGrowthMatchingCheck clientCosts 0 invalidTreeGrowthResult
#eval match treeGrowthDecision (rationalFiniteCostTable hallLeft hallRight) (0 : ℚ) with
  | .perfect _ => false
  | .hall H => hallCertificateCheck (rationalFiniteCostTable hallLeft hallRight) 0 H
#eval hallCertificateCheck (rationalFiniteCostTable hallLeft hallRight) 0 invalidHallCertificate
#eval (repeatedPositionedLeft.offDiagonalBarPosition ⟨0, by decide⟩).val
#eval (repeatedPositionedLeft.offDiagonalBarPosition ⟨1, by decide⟩).val
#eval (repeatedPositionedRight.offDiagonalBarPosition ⟨0, by decide⟩).val
#eval (repeatedPositionedRight.offDiagonalBarPosition ⟨1, by decide⟩).val

end TDA.Persistence.ThresholdMatchingClientExamples
