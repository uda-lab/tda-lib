import TDA.Persistence.DiagramBottleneckIsolated

/-!
# Examples for partners of isolated points

One fixture applies the uniqueness theorem. The other three show that `ε + ε < ρ`, the separation
hypothesis and `ε < ρ` are each needed: every one of them satisfies the remaining hypotheses.
-/

namespace TDA.Persistence

open scoped ENNReal

private theorem finite_points {m n : ℕ} (x : Fin m → ℝ × ℝ) (b : Fin n → ℝ)
    (h : ∀ i, (x i).1 ≠ (x i).2) :
    (Finset.univ : Finset (Fin m)).val.map x = finitePart (orderedQ m n (x, b)).points := by
  rw [finitePart_orderedQ, Multiset.filter_eq_self.2, Fin.univ_val_map]
  intro p hp
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp (Multiset.mem_coe.mp hp)
  exact h i

private theorem bottleneck_le_of_cost {m n k : ℕ} {x : Fin m → ℝ × ℝ} {y : Fin k → ℝ × ℝ}
    {b c : Fin n → ℝ}
    (hx : (Finset.univ : Finset (Fin m)).val.map x = finitePart (orderedQ m n (x, b)).points)
    (hy : (Finset.univ : Finset (Fin k)).val.map y = finitePart (orderedQ k n (y, c)).points)
    (M : OccurrenceMatching (Fin m) (Fin k) (Fin n) (Fin n)) {r : ℝ≥0∞}
    (hM : M.cost x y b c ≤ r) :
    bottleneck (orderedQ m n (x, b)) (orderedQ k n (y, c)) ≤ r := by
  rw [bottleneck_eq_presentation _ _ x y b c hx hy
    (orderedQ_essential_occurrences m n (x, b)) (orderedQ_essential_occurrences k n (y, c))]
  exact (presentationBottleneck_le_cost x y b c M).trans hM

/-- A unique partner: the finite cardinalities differ, one target pair is repeated, points are
deleted on both sides and the essential births differ by `1`. -/
example :
    let x : Fin 2 → ℝ × ℝ := ![(0, 6), (10, 11)]
    let y : Fin 3 → ℝ × ℝ := ![(0, 7), (20, 21), (20, 21)]
    bottleneck (orderedQ 2 1 (x, ![0])) (orderedQ 3 1 (y, ![1])) ≤ 1 ∧
      ∃! j : Fin 3, finitePairCost (0, 6) (y j) ≤ 1 := by
  intro x y
  have hx : (Finset.univ : Finset (Fin 2)).val.map x =
      finitePart (orderedQ 2 1 (x, ![0])).points :=
    finite_points _ _ fun i => by fin_cases i <;> norm_num [x]
  have hy : (Finset.univ : Finset (Fin 3)).val.map y =
      finitePart (orderedQ 3 1 (y, ![1])).points :=
    finite_points _ _ fun j => by fin_cases j <;> norm_num [y]
  let M : OccurrenceMatching (Fin 2) (Fin 3) (Fin 1) (Fin 1) :=
    ⟨![some 0, none], by decide, Equiv.refl _⟩
  have hb : bottleneck (orderedQ 2 1 (x, ![0])) (orderedQ 3 1 (y, ![1])) ≤ 1 := by
    refine bottleneck_le_of_cost hx hy M ?_
    classical
    apply M.cost_le_of_decidable
    · intro i
      fin_cases i <;> norm_num [M, x, y, finitePairCost, diagonalCost]
    · intro j
      split_ifs with h
      · exact zero_le_one
      · fin_cases j
        · exact absurd ⟨0, rfl⟩ h
        · norm_num [y, diagonalCost]
        · norm_num [y, diagonalCost]
    · intro k
      fin_cases k
      norm_num [M, essentialPairCost]
  have hdiag : (3 : ℝ≥0∞) ≤ diagonalCost (x 0) := by norm_num [x, diagonalCost]
  have hsep : ∀ i', i' ≠ 0 → (3 : ℝ≥0∞) ≤ finitePairCost (x 0) (x i') := by
    intro i' hi'
    fin_cases i'
    · exact absurd rfl hi'
    · norm_num [x, finitePairCost]
  exact ⟨hb, existsUnique_partner_of_bottleneck_le hx hy hb (by norm_num) 0 hdiag hsep⟩

/-- `ε + ε < ρ` cannot be weakened to `ε + ε ≤ ρ`: here `ε = 1`, `ρ = 2`, and both target labels
lie within `ε`. The second theorem applies, and its lower bound is attained at the label `1`.
There are no essential births. -/
example :
    let x : Fin 1 → ℝ × ℝ := ![(0, 4)]
    let y : Fin 2 → ℝ × ℝ := ![(0, 4), (1, 3)]
    bottleneck (orderedQ 1 0 (x, ![])) (orderedQ 2 0 (y, ![])) ≤ 1 ∧
      diagonalCost (0, 4) = 1 + 1 ∧
      (∃ j : Fin 2, finitePairCost (0, 4) (y j) ≤ 1 ∧
        ∀ j', j' ≠ j → diagonalCost (0, 4) ≤ finitePairCost (0, 4) (y j') + 1) ∧
      (¬ ∃! j : Fin 2, finitePairCost (0, 4) (y j) ≤ 1) ∧
      finitePairCost (0, 4) (1, 3) + 1 = diagonalCost (0, 4) := by
  intro x y
  have hx : (Finset.univ : Finset (Fin 1)).val.map x =
      finitePart (orderedQ 1 0 (x, ![])).points :=
    finite_points _ _ fun i => by fin_cases i; norm_num [x]
  have hy : (Finset.univ : Finset (Fin 2)).val.map y =
      finitePart (orderedQ 2 0 (y, ![])).points :=
    finite_points _ _ fun j => by fin_cases j <;> norm_num [y]
  let M : OccurrenceMatching (Fin 1) (Fin 2) (Fin 0) (Fin 0) :=
    ⟨![some 0], by decide, Equiv.refl _⟩
  have hb : bottleneck (orderedQ 1 0 (x, ![])) (orderedQ 2 0 (y, ![])) ≤ 1 := by
    refine bottleneck_le_of_cost hx hy M ?_
    classical
    apply M.cost_le_of_decidable
    · intro i
      fin_cases i
      norm_num [M, x, y, finitePairCost]
    · intro j
      split_ifs with h
      · exact zero_le_one
      · fin_cases j
        · exact absurd ⟨0, rfl⟩ h
        · norm_num [y, diagonalCost]
    · exact fun k => k.elim0
  have hdiag : diagonalCost (0, 4) = 1 + 1 := by
    rw [one_add_one_eq_two]
    norm_num [diagonalCost]
  have hfirst : finitePairCost (0, 4) (y 0) ≤ 1 := by norm_num [y, finitePairCost]
  have hattained : finitePairCost (0, 4) (1, 3) = 1 := by norm_num [finitePairCost]
  have hsecond : finitePairCost (0, 4) (y 1) ≤ 1 := hattained.le
  refine ⟨hb, hdiag, ?_, ?_, by rw [hattained, hdiag]⟩
  · exact exists_partner_of_bottleneck_le hx hy hb
      (show (1 : ℝ≥0∞) < diagonalCost (x 0) by norm_num [x, diagonalCost]) 0 le_rfl
      fun i' hi' => absurd (Subsingleton.elim i' 0) hi'
  · rintro ⟨j, -, hunique⟩
    exact absurd ((hunique 0 hfirst).trans (hunique 1 hsecond).symm) (by decide : (0 : Fin 2) ≠ 1)

/-- The separation hypothesis is needed: two equal pairs have different labels, so `ε = 0` and
`ρ = 4` satisfy every other hypothesis while both labels lie within `ε`. There are no essential
births. -/
example :
    let x : Fin 2 → ℝ × ℝ := ![(0, 8), (0, 8)]
    (Finset.univ : Finset (Fin 2)).val.map x = finitePart (orderedQ 2 0 (x, ![])).points ∧
      bottleneck (orderedQ 2 0 (x, ![])) (orderedQ 2 0 (x, ![])) ≤ 0 ∧
      diagonalCost (0, 8) = 4 ∧
      finitePairCost (x 0) (x 1) = 0 ∧
      ¬ ∃! j : Fin 2, finitePairCost (0, 8) (x j) ≤ 0 := by
  intro x
  have hx : (Finset.univ : Finset (Fin 2)).val.map x =
      finitePart (orderedQ 2 0 (x, ![])).points :=
    finite_points _ _ fun i => by fin_cases i <;> norm_num [x]
  have hwithin : ∀ j, finitePairCost (0, 8) (x j) ≤ 0 := by
    intro j
    fin_cases j <;> exact (finitePairCost_self _).le
  refine ⟨hx, (bottleneck_self _).le, by norm_num [diagonalCost], finitePairCost_self _, ?_⟩
  rintro ⟨j, -, hunique⟩
  exact absurd ((hunique 0 (hwithin 0)).trans (hunique 1 (hwithin 1)).symm)
    (by decide : (0 : Fin 2) ≠ 1)

/-- `ε < ρ` cannot be weakened to `ε ≤ ρ`: with `ε = ρ = 1` the point is deleted, and there is no
target label. There are no essential births. -/
example :
    let x : Fin 1 → ℝ × ℝ := ![(0, 2)]
    let y : Fin 0 → ℝ × ℝ := ![]
    (Finset.univ : Finset (Fin 1)).val.map x = finitePart (orderedQ 1 0 (x, ![])).points ∧
      (Finset.univ : Finset (Fin 0)).val.map y = finitePart (orderedQ 0 0 (y, ![])).points ∧
      bottleneck (orderedQ 1 0 (x, ![])) (orderedQ 0 0 (y, ![])) ≤ 1 ∧
      diagonalCost (0, 2) = 1 ∧
      ¬ ∃ j : Fin 0, finitePairCost (0, 2) (y j) ≤ 1 := by
  intro x y
  have hx : (Finset.univ : Finset (Fin 1)).val.map x =
      finitePart (orderedQ 1 0 (x, ![])).points :=
    finite_points _ _ fun i => by fin_cases i; norm_num [x]
  have hy : (Finset.univ : Finset (Fin 0)).val.map y =
      finitePart (orderedQ 0 0 (y, ![])).points :=
    finite_points _ _ fun j => j.elim0
  have hdiag : diagonalCost (0, 2) = 1 := by norm_num [diagonalCost]
  let M : OccurrenceMatching (Fin 1) (Fin 0) (Fin 0) (Fin 0) :=
    ⟨fun _ => none, by simp, Equiv.refl _⟩
  have hb : bottleneck (orderedQ 1 0 (x, ![])) (orderedQ 0 0 (y, ![])) ≤ 1 := by
    refine bottleneck_le_of_cost hx hy M ?_
    classical
    apply M.cost_le_of_decidable
    · intro i
      fin_cases i
      exact hdiag.le
    · exact fun j => j.elim0
    · exact fun k => k.elim0
  exact ⟨hx, hy, hb, hdiag, fun ⟨j, _⟩ => j.elim0⟩

end TDA.Persistence
