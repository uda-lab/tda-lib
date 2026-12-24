import TDA.Persistence.DiagramBottleneckLaws

/-!
# Partners of isolated points under a bottleneck bound

Let `ρ` bound from below the cost of sending the finite occurrence `x i` to the diagonal, and its
cost to every other finite occurrence of the same diagram. A matching of cost at most `ε < ρ`
matches `x i`, and every target occurrence other than its partner costs at least `ρ - ε` from
`x i`. If `ε + ε < ρ`, exactly one target occurrence lies within `ε`.

Labels are occurrences, so equal pairs with different labels count separately. Essential births are
matched among themselves and enter through the matching cost.
-/

namespace TDA.Persistence

open scoped ENNReal

/-- A matching of cost at most `ε < ρ` pairs an isolated finite occurrence `i` with a target
occurrence `j` within `ε`. Isolation means that `ρ` is at most the diagonal cost of `x i` and at
most its cost to every other finite source occurrence. Every target occurrence `j' ≠ j` satisfies
`ρ ≤ finitePairCost (x i) (y j') + ε`. -/
theorem OccurrenceMatching.exists_partner_of_isolated {F₁ F₂ E₁ E₂ : Type*}
    [Fintype F₁] [Fintype F₂] [Fintype E₁] [Fintype E₂]
    (M : OccurrenceMatching F₁ F₂ E₁ E₂)
    (x : F₁ → ℝ × ℝ) (y : F₂ → ℝ × ℝ) (b : E₁ → ℝ) (c : E₂ → ℝ)
    {ε ρ : ℝ≥0∞} (hM : M.cost x y b c ≤ ε) (hερ : ε < ρ) (i : F₁)
    (hdiag : ρ ≤ diagonalCost (x i))
    (hsep : ∀ i', i' ≠ i → ρ ≤ finitePairCost (x i) (x i')) :
    ∃ j, M.finite i = some j ∧ finitePairCost (x i) (y j) ≤ ε ∧
      ∀ j', j' ≠ j → ρ ≤ finitePairCost (x i) (y j') + ε := by
  classical
  have hsource := fun k => (M.source_le_cost x y b c k).trans hM
  have hi := hsource i
  cases hm : M.finite i with
  | none =>
    simp only [hm] at hi
    exact absurd (hdiag.trans hi) hερ.not_ge
  | some j =>
    simp only [hm] at hi
    refine ⟨j, rfl, hi, fun j' hj' => ?_⟩
    by_cases h : ∃ i', M.finite i' = some j'
    · obtain ⟨i', hi'⟩ := h
      have hne : i' ≠ i := by
        rintro rfl
        exact hj' (Option.some.inj (hi'.symm.trans hm))
      have hcost := hsource i'
      simp only [hi'] at hcost
      rw [finitePairCost_comm] at hcost
      calc ρ ≤ finitePairCost (x i) (x i') := hsep i' hne
        _ ≤ finitePairCost (x i) (y j') + finitePairCost (y j') (x i') :=
          finitePairCost_triangle _ _ _
        _ ≤ finitePairCost (x i) (y j') + ε := by gcongr
    · have htarget := (M.target_le_cost_decidable x y b c j').trans hM
      rw [ite_eq_right h] at htarget
      calc ρ ≤ diagonalCost (x i) := hdiag
        _ ≤ finitePairCost (x i) (y j') + diagonalCost (y j') := diagonalCost_le_pair_add _ _
        _ ≤ finitePairCost (x i) (y j') + ε := by gcongr

/-- Under `bottleneck D E ≤ ε < ρ`, an isolated finite occurrence `x i` of `D` has a finite
occurrence `y j` of `E` within `ε`, and every other finite occurrence `y j'` of `E` satisfies
`ρ ≤ finitePairCost (x i) (y j') + ε`. The families `x` and `y` list the finite parts of `D` and
`E`; `hdiag` and `hsep` state that `x i` is `ρ`-isolated in `D`. -/
theorem exists_partner_of_bottleneck_le {D E : Diagram ℝ} {F₁ F₂ : Type*}
    [Fintype F₁] [Fintype F₂] {x : F₁ → ℝ × ℝ} {y : F₂ → ℝ × ℝ}
    (hx : (Finset.univ : Finset F₁).val.map x = finitePart D.points)
    (hy : (Finset.univ : Finset F₂).val.map y = finitePart E.points)
    {ε ρ : ℝ≥0∞} (h : bottleneck D E ≤ ε) (hερ : ε < ρ) (i : F₁)
    (hdiag : ρ ≤ diagonalCost (x i))
    (hsep : ∀ i', i' ≠ i → ρ ≤ finitePairCost (x i) (x i')) :
    ∃ j, finitePairCost (x i) (y j) ≤ ε ∧
      ∀ j', j' ≠ j → ρ ≤ finitePairCost (x i) (y j') + ε := by
  rw [bottleneck_eq_presentation D E x y (fun p : D.essentialOccurrences => p.1)
    (fun p : E.essentialOccurrences => p.1) hx hy
    (Multiset.map_univ_coe _) (Multiset.map_univ_coe _)] at h
  have hfinite := (h.trans_lt hερ).trans_le le_top
  obtain ⟨M, hM⟩ := (presentationBottleneck_optimal_iff x y _ _).2
    ((presentationBottleneck_lt_top_iff x y _ _).1 hfinite)
  obtain ⟨j, -, hj⟩ :=
    M.exists_partner_of_isolated x y _ _ (hM.trans_le h) hερ i hdiag hsep
  exact ⟨j, hj⟩

/-- Under `bottleneck D E ≤ ε` and `ε + ε < ρ`, exactly one finite occurrence label of `E` lies
within `ε` of an isolated finite occurrence `x i` of `D`. The families `x` and `y` list the finite
parts of `D` and `E`; `hdiag` and `hsep` state that `x i` is `ρ`-isolated in `D`. -/
theorem existsUnique_partner_of_bottleneck_le {D E : Diagram ℝ} {F₁ F₂ : Type*}
    [Fintype F₁] [Fintype F₂] {x : F₁ → ℝ × ℝ} {y : F₂ → ℝ × ℝ}
    (hx : (Finset.univ : Finset F₁).val.map x = finitePart D.points)
    (hy : (Finset.univ : Finset F₂).val.map y = finitePart E.points)
    {ε ρ : ℝ≥0∞} (h : bottleneck D E ≤ ε) (hερ : ε + ε < ρ) (i : F₁)
    (hdiag : ρ ≤ diagonalCost (x i))
    (hsep : ∀ i', i' ≠ i → ρ ≤ finitePairCost (x i) (x i')) :
    ∃! j, finitePairCost (x i) (y j) ≤ ε := by
  obtain ⟨j, hj, hothers⟩ := exists_partner_of_bottleneck_le hx hy h
    (le_self_add.trans_lt hερ) i hdiag hsep
  refine ⟨j, hj, fun j' hj' => ?_⟩
  by_contra hne
  have htwice : ρ ≤ ε + ε := (hothers j' hne).trans (by gcongr)
  exact htwice.not_gt hερ

end TDA.Persistence
