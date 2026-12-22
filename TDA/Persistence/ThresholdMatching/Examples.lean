import TDA.Persistence.ThresholdMatching.Graph

set_option autoImplicit false

namespace TDA.Persistence.ThresholdMatching

/-- Two equal finite occurrences on each side retain separate indices. -/
def repeatedBarCosts : CostTable 2 2 ℕ where
  pairCost _ _ := 0
  leftDeletionCost _ := 1
  rightDeletionCost _ := 1

private def repeatedBarMatching : PartialMatching repeatedBarCosts 0 where
  pair i := some i
  injective := by
    intro i i' j hi hi'
    exact (Option.some.inj hi).trans (Option.some.inj hi').symm
  pair_le := by intro i j _; rfl
  leftDeletion_le := by intro i h; cases h
  rightDeletion_le := by
    intro j hmiss
    exact (hmiss j rfl).elim

/-- Repeated occurrences have a perfect matching at zero cost. -/
theorem repeated_bars_match_at_zero :
    Nonempty (PerfectMatching repeatedBarCosts 0) :=
  ⟨repeatedBarMatching.toPerfect⟩

theorem repeated_identity_candidate_passes_checker :
    perfectMatchingCheck repeatedBarCosts 0
      (fun x : Fin 2 ⊕ Fin 2 =>
        some (match x with
          | .inl i => Sum.inl i
          | .inr j => Sum.inr j)) = true := by
  decide

theorem repeated_duplicate_candidate_fails_checker :
    perfectMatchingCheck repeatedBarCosts 0
      (fun x : Fin 2 ⊕ Fin 2 =>
        some (match x with
          | .inl _ => Sum.inl (0 : Fin 2)
          | .inr j => Sum.inr j)) = false := by
  decide

/-- A table where the first pair is matched and the second occurrence is deleted on each side. -/
def deletionCosts : CostTable 2 2 ℕ where
  pairCost i j := if i = 0 ∧ j = 0 then 0 else 10
  leftDeletionCost i := if i = 0 then 10 else 1
  rightDeletionCost j := if j = 0 then 10 else 1

private def deletionMatching : PartialMatching deletionCosts 1 where
  pair i := if i = 0 then some 0 else none
  injective := by
    intro i i' j hi hi'
    have hi0 : i = 0 := by
      by_contra h
      simp [h] at hi
    have hi'0 : i' = 0 := by
      by_contra h
      simp [h] at hi'
    exact hi0.trans hi'0.symm
  pair_le := by
    intro i j hij
    by_cases hi : i = 0
    · have hj : (0 : Fin 2) = j := by simpa [hi] using hij
      subst j
      simp [deletionCosts, hi]
    · simp [hi] at hij
  leftDeletion_le := by
    intro i hnone
    by_cases hi : i = 0
    · simp [hi] at hnone
    · simp [deletionCosts, hi]
  rightDeletion_le := by
    intro j hmiss
    by_cases hj : j = 0
    · subst j
      exact (hmiss 0 (by decide)).elim
    · simp [deletionCosts, hj]

/-- A partial matching can retain one pair and delete both other occurrences. -/
theorem both_sides_can_delete_and_match :
    ∃ M : PartialMatching deletionCosts 1,
      M.pair 0 = some 0 ∧ M.pair 1 = none ∧
        (∀ i, M.pair i ≠ some 1) := by
  refine ⟨deletionMatching, ?_, ?_, ?_⟩
  · simp [deletionMatching]
  · simp [deletionMatching]
  · intro i hi
    cases i using Fin.cases with
    | zero => simp [deletionMatching] at hi
    | succ i => simp [deletionMatching] at hi

/-- A zero-cost pair witness with positive deletion costs. -/
def zeroCosts : CostTable 1 1 ℕ where
  pairCost _ _ := 0
  leftDeletionCost _ := 1
  rightDeletionCost _ := 1

private def zeroMatching : PartialMatching zeroCosts 0 where
  pair _ := some 0
  injective := by
    intro i i' j hi hi'
    exact Subsingleton.elim i i'
  pair_le := by intro i j _; rfl
  leftDeletion_le := by intro i h; cases h
  rightDeletion_le := by
    intro j hmiss
    have hj : j = 0 := Subsingleton.elim _ _
    subst j
    exact (hmiss 0 rfl).elim

/-- A matching exists at the threshold value zero. -/
theorem zero_cost_matching_exists :
    Nonempty (PerfectMatching zeroCosts 0) :=
  ⟨zeroMatching.toPerfect⟩

end TDA.Persistence.ThresholdMatching
