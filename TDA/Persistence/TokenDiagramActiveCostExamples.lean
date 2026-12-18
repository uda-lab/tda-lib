import TDA.Persistence.TokenDiagramActiveCost
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

set_option autoImplicit false

open scoped ENNReal

namespace TDA.Persistence

private def crossingCost (i : Fin 2) (p : ℝ) : ℝ≥0∞ :=
  if i = 0 then ENNReal.ofReal |p| else ENNReal.ofReal |p - 3|

private theorem crossing_costs_on_unit_interval (p : ℝ)
    (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    crossingCost 0 p = ENNReal.ofReal p ∧
      crossingCost 1 p = ENNReal.ofReal (3 - p) := by
  constructor
  · simp [crossingCost, abs_of_nonneg hp.1]
  · have hsub : p - 3 ≤ 0 := by linarith [hp.2]
    simp [crossingCost, abs_of_nonpos hsub]

/-- Two costs reverse order outside the cell, while a fixed minimum term represents their
minimum on the whole closed unit interval. -/
private theorem crossing_costs_select_one_term_on_cell :
    (∃ i : Fin 2, ∀ p ∈ Set.Icc (0 : ℝ) 1,
      Finset.univ.inf (fun j : Fin 2 => crossingCost j p) = crossingCost i p) ∧
      crossingCost 0 2 > crossingCost 1 2 := by
  have hcmp : ∀ i ∈ (Finset.univ : Finset (Fin 2)),
      ∀ j ∈ (Finset.univ : Finset (Fin 2)), ∀ p q,
      p ∈ Set.Icc (0 : ℝ) 1 → q ∈ Set.Icc (0 : ℝ) 1 →
      (crossingCost i p ≤ crossingCost j p ↔ crossingCost i q ≤ crossingCost j q) := by
    intro i _hi j _hj p q hp hq
    obtain ⟨hp0, hp1⟩ := crossing_costs_on_unit_interval p hp
    obtain ⟨hq0, hq1⟩ := crossing_costs_on_unit_interval q hq
    have hltp : ENNReal.ofReal p < ENNReal.ofReal (3 - p) := by
      apply (ENNReal.ofReal_lt_ofReal_iff (by linarith [hp.2])).2
      linarith [hp.2]
    have hltq : ENNReal.ofReal q < ENNReal.ofReal (3 - q) := by
      apply (ENNReal.ofReal_lt_ofReal_iff (by linarith [hq.2])).2
      linarith [hq.2]
    have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    have hj : j = 0 ∨ j = 1 := by fin_cases j <;> simp
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
    · simp
    · rw [hp0, hp1, hq0, hq1]
      exact iff_of_true (le_of_lt hltp) (le_of_lt hltq)
    · rw [hp1, hp0, hq1, hq0]
      exact iff_of_false (not_le_of_gt hltp) (not_le_of_gt hltq)
    · simp
  obtain ⟨i, -, hselect⟩ :=
    FiniteCostSelection.exists_inf_eq_of_constant_le
      (C := Set.Icc (0 : ℝ) 1) Finset.univ crossingCost hcmp (by simp)
  constructor
  · exact ⟨i, hselect⟩
  · norm_num [crossingCost]

private def oneFiniteToken : TokenDiagramData Unit (Fin 1) (Fin 0) where
  finiteTokens := {0}
  essentialTokens := 0
  birth := fun _ _ => 1
  death := fun _ _ => 5
  essentialBirth := fun _ i => Fin.elim0 i

private def oneEssentialToken : TokenDiagramData Unit (Fin 0) (Fin 1) where
  finiteTokens := 0
  essentialTokens := {0}
  birth := fun _ i => Fin.elim0 i
  death := fun _ i => Fin.elim0 i
  essentialBirth := fun _ _ => 2

private def noTokens : TokenDiagramData Unit (Fin 0) (Fin 0) where
  finiteTokens := 0
  essentialTokens := 0
  birth := fun _ i => Fin.elim0 i
  death := fun _ i => Fin.elim0 i
  essentialBirth := fun _ i => Fin.elim0 i

private def repeatedFiniteTokens : TokenDiagramData Unit (Fin 1) (Fin 0) where
  finiteTokens := {0, 0}
  essentialTokens := 0
  birth := fun _ _ => 1
  death := fun _ _ => 3
  essentialBirth := fun _ i => Fin.elim0 i

private theorem repeatedFiniteTokens_strict : repeatedFiniteTokens.strictAt () := by
  intro x hx
  simp [repeatedFiniteTokens] at hx
  subst x
  simp [repeatedFiniteTokens]

private theorem repeated_finite_token_occurrences_are_retained :
    finitePart (repeatedFiniteTokens.toDiagram () repeatedFiniteTokens_strict).points =
      ({(1, 3), (1, 3)} : Multiset (ℝ × ℝ)) := by
  rw [TokenDiagramData.finitePart_toDiagram repeatedFiniteTokens ()
    repeatedFiniteTokens_strict]
  simp [repeatedFiniteTokens]

private theorem one_finite_matching_cost
    (M : OccurrenceMatching oneFiniteToken.finiteTokens noTokens.finiteTokens
      oneFiniteToken.essentialTokens noTokens.essentialTokens) :
    M.cost (oneFiniteToken.finiteCoordinates ()) (noTokens.finiteCoordinates ())
      (oneFiniteToken.essentialCoordinates ()) (noTokens.essentialCoordinates ()) = 2 := by
  classical
  let i : oneFiniteToken.finiteTokens := ⟨0, ⟨0, by simp [oneFiniteToken]⟩⟩
  have hdiag (i : oneFiniteToken.finiteTokens) :
      diagonalCost (oneFiniteToken.finiteCoordinates () i) = 2 := by
    norm_num [diagonalCost, TokenDiagramData.finiteCoordinates, oneFiniteToken]
  have hupper :
      M.cost (oneFiniteToken.finiteCoordinates ()) (noTokens.finiteCoordinates ())
        (oneFiniteToken.essentialCoordinates ()) (noTokens.essentialCoordinates ()) ≤ 2 := by
    apply M.cost_le_of_cases
    · intro i j hj
      exact Fin.elim0 j.1
    · intro i _hdelete
      rw [hdiag i]
    · intro j
      exact Fin.elim0 j.1
    · intro k
      exact Fin.elim0 k.1
  have hfi : M.finite i = none := by
    cases h : M.finite i with
    | none => rfl
    | some j =>
      exact Fin.elim0 j.1
  have hlow : 2 ≤
      M.cost (oneFiniteToken.finiteCoordinates ()) (noTokens.finiteCoordinates ())
        (oneFiniteToken.essentialCoordinates ()) (noTokens.essentialCoordinates ()) := by
    have hsource := M.source_le_cost (oneFiniteToken.finiteCoordinates ())
      (noTokens.finiteCoordinates ()) (oneFiniteToken.essentialCoordinates ())
      (noTokens.essentialCoordinates ()) i
    simpa [hfi, hdiag i] using hsource
  exact le_antisymm hupper hlow

/-- A lifetime-four unmatched token contributes exactly its half-length to the diagram
bottleneck. -/
private theorem one_unmatched_finite_token_pays_half_lifetime :
    bottleneck
        (oneFiniteToken.toDiagram () (by
          intro x hx
          simp [oneFiniteToken] at hx
          subst x
          norm_num [oneFiniteToken]))
        (noTokens.toDiagram () (by simp [TokenDiagramData.strictAt, noTokens])) = 2 := by
  obtain ⟨M, hM⟩ := (TokenDiagramData.exists_attaining_token_matching_iff
    oneFiniteToken noTokens () (by
      intro x hx
      simp [oneFiniteToken] at hx
      subst x
      norm_num [oneFiniteToken])
    (by simp [TokenDiagramData.strictAt, noTokens])).2 (by simp [oneFiniteToken, noTokens])
  rw [← hM]
  exact one_finite_matching_cost M

/-- Unequal essential occurrence counts give infinite distance by the token theorem. -/
private theorem unequal_essential_token_counts_give_top :
    bottleneck (oneEssentialToken.toDiagram () (by simp [TokenDiagramData.strictAt,
      oneEssentialToken]))
      (noTokens.toDiagram () (by simp [TokenDiagramData.strictAt, noTokens])) = ⊤ := by
  apply (TokenDiagramData.bottleneck_eq_top_iff_essential_card_ne
    oneEssentialToken noTokens () (by simp [TokenDiagramData.strictAt, oneEssentialToken])
    (by simp [TokenDiagramData.strictAt, noTokens])).2
  simp [oneEssentialToken, noTokens]

/-- The active-cost theorem applies to empty token diagrams and returns the zero branch. -/
private theorem empty_token_diagrams_have_zero_active_cost :
    ∃ M : OccurrenceMatching noTokens.finiteTokens noTokens.finiteTokens
      noTokens.essentialTokens noTokens.essentialTokens,
      (∀ p (_hp : p ∈ (Set.univ : Set Unit)),
        M.cost (noTokens.finiteCoordinates p) (noTokens.finiteCoordinates p)
          (noTokens.essentialCoordinates p) (noTokens.essentialCoordinates p) =
            bottleneck (noTokens.toDiagram p (by simp [TokenDiagramData.strictAt, noTokens]))
              (noTokens.toDiagram p (by simp [TokenDiagramData.strictAt, noTokens]))) ∧
      ∀ p (_hp : p ∈ (Set.univ : Set Unit)),
        bottleneck (noTokens.toDiagram p (by simp [TokenDiagramData.strictAt, noTokens]))
          (noTokens.toDiagram p (by simp [TokenDiagramData.strictAt, noTokens])) = 0 := by
  have hresult := TokenDiagramData.exists_fixed_cost_and_matching_on
    (A := noTokens) (B := noTokens) (C := Set.univ) (w := fun _ => 1)
    (by simp [TokenDiagramData.strictAt, noTokens])
    (by simp [TokenDiagramData.strictAt, noTokens])
    (by intro p hp; norm_num)
    (by simp [noTokens])
    (by intro t u p q hp hq; simp [TokenCostTerm.weightedValue,
      TokenCostTerm.baseValue, noTokens])
  obtain ⟨M, hM, hz | hcost⟩ := hresult
  · exact ⟨M, hM, hz⟩
  · obtain ⟨t, _, _, _⟩ := hcost
    cases t with
    | finiteBirth i j =>
      exact Fin.elim0 i.1
    | finiteDeath i j =>
      exact Fin.elim0 i.1
    | deleteLeft i =>
      exact Fin.elim0 i.1
    | deleteRight j =>
      exact Fin.elim0 j.1
    | essentialBirth i j =>
      exact Fin.elim0 i.1

end TDA.Persistence
