import TDA.Persistence.ThresholdMatching.Counting
import TDA.Persistence.ThresholdMatching.RationalExactBridge

set_option autoImplicit false

namespace TDA.Persistence.ThresholdMatching

open TDA.Persistence.RationalBottleneck

/-- The finite bars in the greedy threshold example from Issue #1577. -/
def greedyLeft : RationalDiagram :=
  ⟨[(0, 20), (3, 23)], []⟩

/-- The second finite-bar list in the greedy threshold example from Issue #1577. -/
def greedyRight : RationalDiagram :=
  ⟨[(2, 22), (5, 25)], []⟩

theorem rational_greedy_example_least_threshold_eq_two :
    leastFeasibleThreshold greedyLeft greedyRight = (2 : WithTop ℚ) := by
  have hperfect :
      Nonempty (PerfectMatching (rationalFiniteCostTable greedyLeft greedyRight) 2) := by
    let M : PartialMatching (rationalFiniteCostTable greedyLeft greedyRight) 2 := {
      pair := fun i => some i
      injective := by
        intro i j k hi hj
        exact (Option.some.inj hi).trans (Option.some.inj hj).symm
      pair_le := by
        intro i j hij
        fin_cases i
        · fin_cases j
          · norm_num [rationalFiniteCostTable, greedyLeft, greedyRight,
              RationalDiagram.offDiagonalBars]
          · have hval := congrArg Fin.val (Option.some.inj hij)
            norm_num at hval
        · fin_cases j
          · have hval := congrArg Fin.val (Option.some.inj hij)
            norm_num at hval
          · norm_num [rationalFiniteCostTable, greedyLeft, greedyRight,
              RationalDiagram.offDiagonalBars]
      leftDeletion_le := by intro i hi; cases hi
      rightDeletion_le := by
        intro j hmiss
        exact (hmiss j rfl).elim }
    exact ⟨M.toPerfect⟩
  have hfeasible : feasibleAt greedyLeft greedyRight 2 := by
    refine ⟨by norm_num, hperfect, Equiv.refl _, ?_⟩
    intro i
    exact Fin.elim0 i
  have hno (t : ℚ) (ht : t < 2) :
      ¬ feasibleAt greedyLeft greedyRight t := by
    rintro ⟨_, ⟨P⟩, _, _⟩
    let l0 : Fin greedyLeft.offDiagonalBars.length :=
      ⟨0, by norm_num [greedyLeft, RationalDiagram.offDiagonalBars]⟩
    let l1 : Fin greedyLeft.offDiagonalBars.length :=
      ⟨1, by norm_num [greedyLeft, RationalDiagram.offDiagonalBars]⟩
    let r0 : Fin greedyRight.offDiagonalBars.length :=
      ⟨0, by norm_num [greedyRight, RationalDiagram.offDiagonalBars]⟩
    let S : Finset (Fin greedyLeft.offDiagonalBars.length ⊕
        Fin greedyRight.offDiagonalBars.length) := {Sum.inl l0, Sum.inl l1}
    let R : Finset (Fin greedyRight.offDiagonalBars.length ⊕
        Fin greedyLeft.offDiagonalBars.length) := {Sum.inl r0}
    have hcard : R.card < S.card := by
      norm_num [S, R, l0, l1, r0, greedyLeft, greedyRight,
        RationalDiagram.offDiagonalBars]
    have hneighbors : ∀ x ∈ S, ∀ y,
        (rationalFiniteCostTable greedyLeft greedyRight).edgeAt t x y → y ∈ R := by
      intro x hx y hxy
      have hx' : x = Sum.inl l0 ∨ x = Sum.inl l1 := by
        simpa [S] using hx
      rcases hx' with rfl | rfl
      · cases y with
        | inl j =>
            fin_cases j <;>
              simp [CostTable.edgeAt, rationalFiniteCostTable, greedyLeft, greedyRight,
                RationalDiagram.offDiagonalBars, l0, l1, r0] at hxy <;>
                norm_num at hxy <;> linarith
        | inr j =>
            fin_cases j <;>
              simp [CostTable.edgeAt, rationalFiniteCostTable, rationalDeletionCost,
                greedyLeft, greedyRight, RationalDiagram.offDiagonalBars, l0, l1, r0] at hxy <;>
                norm_num at hxy <;> linarith
      · cases y with
        | inl j =>
            fin_cases j
            · simp [R, r0]
            · simp [CostTable.edgeAt, rationalFiniteCostTable, greedyLeft, greedyRight,
                RationalDiagram.offDiagonalBars, l0, l1, r0] at hxy
              have hbound : (2 : ℚ) ≤ t := by
                have h := hxy.1
                rw [abs_of_nonpos (by norm_num : (3 : ℚ) - 5 ≤ 0)] at h
                norm_num at h
                exact h
              linarith
        | inr j =>
            fin_cases j <;>
              simp [CostTable.edgeAt, rationalFiniteCostTable, rationalDeletionCost,
                greedyLeft, greedyRight, RationalDiagram.offDiagonalBars, l0, l1, r0] at hxy <;>
                norm_num at hxy <;> linarith
    have hnot : ¬ ∃ e : (Fin greedyLeft.offDiagonalBars.length ⊕
        Fin greedyRight.offDiagonalBars.length) ≃
        (Fin greedyRight.offDiagonalBars.length ⊕ Fin greedyLeft.offDiagonalBars.length),
        ∀ x, (rationalFiniteCostTable greedyLeft greedyRight).edgeAt t x (e x) :=
      noPerfectMatching_of_small_neighborSet _ S R hcard hneighbors
    exact hnot ⟨P.partner, P.edge⟩
  have hexact : exactBottleneck greedyLeft greedyRight = (2 : WithTop ℚ) := by
    apply le_antisymm
    · exact (feasibleAt_iff_exactBottleneck_le greedyLeft greedyRight 2).1 hfeasible
    · cases hv : exactBottleneck greedyLeft greedyRight using WithTop.recTopCoe with
      | top => simp [hv]
      | coe q =>
          have hqfeasible : feasibleAt greedyLeft greedyRight q :=
            (feasibleAt_iff_exactBottleneck_le greedyLeft greedyRight q).2 (by simp [hv])
          have hqnot : ¬ q < 2 := fun hq => hno q hq hqfeasible
          exact WithTop.coe_le_coe.mpr (le_of_not_gt hqnot)
  rw [leastFeasibleThreshold_eq_exactBottleneck, hexact]

theorem greedy_cheapest_pair_cost_is_one :
    (rationalFiniteCostTable greedyLeft greedyRight).pairCost
      ⟨1, by norm_num [greedyLeft, RationalDiagram.offDiagonalBars]⟩
      ⟨0, by norm_num [greedyRight, RationalDiagram.offDiagonalBars]⟩ = 1 := by
  norm_num [rationalFiniteCostTable, greedyLeft, greedyRight,
    RationalDiagram.offDiagonalBars]

theorem greedy_cheapest_pair_cannot_extend_to_threshold_two :
    ¬ ∃ M : PartialMatching (rationalFiniteCostTable greedyLeft greedyRight) 2,
      M.pair
        ⟨1, by norm_num [greedyLeft, RationalDiagram.offDiagonalBars]⟩ =
        some ⟨0, by norm_num [greedyRight, RationalDiagram.offDiagonalBars]⟩ := by
  let l0 : Fin greedyLeft.offDiagonalBars.length :=
    ⟨0, by norm_num [greedyLeft, RationalDiagram.offDiagonalBars]⟩
  let l1 : Fin greedyLeft.offDiagonalBars.length :=
    ⟨1, by norm_num [greedyLeft, RationalDiagram.offDiagonalBars]⟩
  let r0 : Fin greedyRight.offDiagonalBars.length :=
    ⟨0, by norm_num [greedyRight, RationalDiagram.offDiagonalBars]⟩
  let r1 : Fin greedyRight.offDiagonalBars.length :=
    ⟨1, by norm_num [greedyRight, RationalDiagram.offDiagonalBars]⟩
  rintro ⟨M, hcheap⟩
  by_cases hdeleted : M.pair l0 = none
  · have hcost := M.leftDeletion_le l0 hdeleted
    norm_num [rationalFiniteCostTable, rationalDeletionCost, greedyLeft,
      RationalDiagram.offDiagonalBars, l0] at hcost
  · cases hother : M.pair l0 with
    | none => exact (hdeleted hother).elim
    | some r =>
        have hr0 : r ≠ r0 := by
          intro h
          have hsame := M.injective l1 l0 r0 hcheap (by rw [hother, h])
          have hne : l1 ≠ l0 := by
            norm_num [l1, l0, greedyLeft, RationalDiagram.offDiagonalBars]
          exact hne hsame
        have hr1 : r = r1 := by
          fin_cases r
          · exact (hr0 rfl).elim
          · rfl
        have hcost := M.pair_le l0 r1 (by rw [hother, hr1])
        norm_num [rationalFiniteCostTable, greedyLeft, greedyRight,
          RationalDiagram.offDiagonalBars, l0, r1] at hcost

private def diagonalAndReversed : RationalDiagram :=
  ⟨[(0, 0), (4, 1)], []⟩

theorem diagonal_bar_is_dropped_and_reversed_bar_is_costed :
    (⟨[(0, 0), (4, 1)], []⟩ : RationalDiagram).offDiagonalBars = [(4, 1)] ∧
      rationalDeletionCost (⟨[(0, 0), (4, 1)], []⟩ : RationalDiagram)
        ⟨0, by norm_num [RationalDiagram.offDiagonalBars]⟩ =
          (3 / 2 : ℚ) := by
  norm_num [diagonalAndReversed, RationalDiagram.offDiagonalBars, rationalDeletionCost]

def deletionLeft : RationalDiagram :=
  ⟨[(0, 2), (5, 6)], []⟩

def deletionRight : RationalDiagram :=
  ⟨[(0, 2), (9, 10)], []⟩

private def deletionLeft0 : Fin deletionLeft.offDiagonalBars.length :=
  ⟨0, by norm_num [deletionLeft, RationalDiagram.offDiagonalBars]⟩

private def deletionLeft1 : Fin deletionLeft.offDiagonalBars.length :=
  ⟨1, by norm_num [deletionLeft, RationalDiagram.offDiagonalBars]⟩

private def deletionRight0 : Fin deletionRight.offDiagonalBars.length :=
  ⟨0, by norm_num [deletionRight, RationalDiagram.offDiagonalBars]⟩

private def deletionRight1 : Fin deletionRight.offDiagonalBars.length :=
  ⟨1, by norm_num [deletionRight, RationalDiagram.offDiagonalBars]⟩

private def deletionWitness :
    PartialMatching (rationalFiniteCostTable deletionLeft deletionRight) (1 / 2 : ℚ) where
  pair i := if i.val = 0 then some deletionRight0 else none
  injective := by
    intro i i' j hi hi'
    have hi0 : i.val = 0 := by
      by_contra h
      simp [h, deletionRight0] at hi
    have hi'0 : i'.val = 0 := by
      by_contra h
      simp [h, deletionRight0] at hi'
    apply Fin.ext
    omega
  pair_le := by
    intro i j hij
    by_cases hi : i.val = 0
    · have hleft : i = deletionLeft0 := Fin.ext hi
      subst i
      have hright : j = deletionRight0 := by
        simp [deletionRight0] at hij
        exact hij.2.symm
      subst j
      norm_num [rationalFiniteCostTable, deletionLeft, deletionRight,
        deletionLeft0, deletionRight0, RationalDiagram.offDiagonalBars]
    · simp [hi] at hij
  leftDeletion_le := by
    intro i hi
    fin_cases i
    · simp [deletionRight0] at hi
    · norm_num [rationalFiniteCostTable, rationalDeletionCost, deletionLeft, deletionRight,
        RationalDiagram.offDiagonalBars]
  rightDeletion_le := by
    intro j hmiss
    fin_cases j
    · have hpair := hmiss deletionLeft0
        (by simp [deletionRight0, deletionLeft0])
      exact hpair.elim
    · norm_num [rationalFiniteCostTable, rationalDeletionCost, deletionLeft, deletionRight,
        RationalDiagram.offDiagonalBars]

theorem rational_deletion_on_both_sides :
    ∃ M : PartialMatching (rationalFiniteCostTable deletionLeft deletionRight) (1 / 2 : ℚ),
      M.pair ⟨0, by norm_num [deletionLeft, RationalDiagram.offDiagonalBars]⟩ =
        some ⟨0, by norm_num [deletionRight, RationalDiagram.offDiagonalBars]⟩ ∧
      M.pair ⟨1, by norm_num [deletionLeft, RationalDiagram.offDiagonalBars]⟩ = none ∧
      (∀ i, M.pair i ≠
        some ⟨1, by norm_num [deletionRight, RationalDiagram.offDiagonalBars]⟩) ∧
      rationalDeletionCost deletionLeft
        ⟨1, by norm_num [deletionLeft, RationalDiagram.offDiagonalBars]⟩ = (1 / 2 : ℚ) ∧
      rationalDeletionCost deletionRight
        ⟨1, by norm_num [deletionRight, RationalDiagram.offDiagonalBars]⟩ = (1 / 2 : ℚ) := by
  refine ⟨deletionWitness, ?_⟩
  norm_num [deletionWitness, rationalDeletionCost, deletionLeft, deletionRight,
    deletionLeft0, deletionLeft1, deletionRight0, deletionRight1,
    RationalDiagram.offDiagonalBars]

theorem rational_deletion_fixture_is_feasible :
    feasibleAt deletionLeft deletionRight (1 / 2 : ℚ) := by
  have hperfect :
      Nonempty (PerfectMatching (rationalFiniteCostTable deletionLeft deletionRight)
        (1 / 2 : ℚ)) := ⟨deletionWitness.toPerfect⟩
  refine ⟨by norm_num, hperfect, Equiv.refl _, ?_⟩
  intro i
  exact Fin.elim0 i

def essentialLeft : RationalDiagram := ⟨[], [0]⟩

def essentialRight : RationalDiagram := ⟨[], [0, 1]⟩

theorem rational_essential_mismatch_is_top :
    leastFeasibleThreshold essentialLeft essentialRight = ⊤ := by
  rw [leastFeasibleThreshold_eq_exactBottleneck]
  apply (exactBottleneck_top_iff _ _).2
  simp [essentialLeft, essentialRight]

theorem rational_essential_mismatch_never_feasible (t : ℚ) :
    ¬ feasibleAt essentialLeft essentialRight t := by
  apply not_feasibleAt_of_unequal_essential_lengths
  simp [essentialLeft, essentialRight]

def tiedEssentialLeft : RationalDiagram := ⟨[], [0, 0]⟩

def tiedEssentialRight : RationalDiagram := ⟨[], [0, 1]⟩

theorem rational_tied_essential_births_are_feasible :
    feasibleAt tiedEssentialLeft tiedEssentialRight 1 := by
  have hsorted : ∀ i : Fin 2,
      |sortedValue ([0, 0] : List ℚ) i - sortedValue ([0, 1] : List ℚ) i| ≤ 1 := by
    intro i
    fin_cases i <;> norm_num [sortedValue]
  obtain ⟨e, _he⟩ :=
    (sorted_bijection_threshold_iff ([0, 0] : List ℚ) [0, 1] 1 rfl).2 hsorted
  refine ⟨by norm_num, ?_, e, ?_⟩
  · refine ⟨{ partner := Equiv.refl _, edge := ?_ }⟩
    intro x
    cases x with
    | inl i => exact Fin.elim0 i
    | inr j => exact Fin.elim0 j
  · have hcost : ∀ i j : Fin 2,
        rationalEssentialCost tiedEssentialLeft tiedEssentialRight i j ≤ 1 := by
      intro i j
      fin_cases i <;> fin_cases j <;>
        simp [rationalEssentialCost, tiedEssentialLeft, tiedEssentialRight]
    intro i
    exact hcost i (e i)

def repeatedLeft : RationalDiagram := ⟨[(0, 2), (0, 2)], []⟩

def repeatedRight : RationalDiagram := ⟨[(0, 2), (0, 2)], []⟩

theorem rational_repeated_bars_match_at_zero :
    feasibleAt repeatedLeft repeatedRight 0 := by
  refine ⟨le_rfl, ?_, Equiv.refl _, ?_⟩
  · let M : PartialMatching (rationalFiniteCostTable repeatedLeft repeatedRight) 0 := {
      pair := fun i => some i
      injective := by
        intro i i' j hi hi'
        exact (Option.some.inj hi).trans (Option.some.inj hi').symm
      pair_le := by
        intro i j _
        fin_cases i <;> fin_cases j <;>
          norm_num [rationalFiniteCostTable, repeatedLeft, repeatedRight,
            RationalDiagram.offDiagonalBars]
      leftDeletion_le := by intro i h; cases h
      rightDeletion_le := by intro j hmiss; exact (hmiss j rfl).elim }
    exact ⟨M.toPerfect⟩
  · intro i
    exact Fin.elim0 i

def emptyDiagram : RationalDiagram := ⟨[], []⟩

theorem rational_empty_diagrams_have_value_zero :
    leastFeasibleThreshold emptyDiagram emptyDiagram = 0 := by
  have hempty : feasibleAt emptyDiagram emptyDiagram 0 := by
    refine ⟨le_rfl, ?_, Equiv.refl _, ?_⟩
    · refine ⟨{ partner := Equiv.refl _, edge := ?_ }⟩
      intro x
      cases x with
      | inl i => exact Fin.elim0 i
      | inr j => exact Fin.elim0 j
    · intro i
      exact Fin.elim0 i
  obtain ⟨t, ht⟩ := leastFeasibleThreshold_exists_of_feasible
    emptyDiagram emptyDiagram ⟨0, zero_mem_rationalThresholdList _ _, hempty⟩
  obtain ⟨_, hfeasible, hleast⟩ := leastFeasibleThreshold_spec _ _ ht
  have hupper : t ≤ 0 :=
    hleast 0 (zero_mem_rationalThresholdList _ _) hempty
  have hlower : 0 ≤ t := hfeasible.1
  have hvalue : t = 0 := le_antisymm hupper hlower
  rw [ht, hvalue]
  rfl

end TDA.Persistence.ThresholdMatching
