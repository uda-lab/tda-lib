import TDA.Persistence.ScalarSingletonRank

/-!
# Singleton occurrence count from four local ranks: a fixture

The direct sum of the rational interval modules supported on `{0}`, `[-1,0]`, `[0,1]` and
`[-1,1]` has the ranks `r(0,0) = 4`, `r(-1/2,0) = 2`, `r(0,1/2) = 2`, `r(-1/2,1/2) = 1`, and
exactly one occurrence of its selected scalar decomposition has support `{0}`. These five numbers
satisfy the four-rank formula, and the formula would fail without its diagonal or singleton
term. The theorem `persistenceImage_finrank_add_eq_add_card_singleton` alone, with the ranks of
the fixture on `[-1/2,0) × (0,1/2]`, recovers the singleton count. At `t = 2` no summand is
active, and the theorem gives `m({2}) = 0` from the vanishing ranks.
-/

set_option autoImplicit false

namespace TDA.Persistence.ScalarSingletonRankExamples

open TDA.Persistence.RealIntervalDecomposition

private def familySupport : Fin 4 → Set ℝ
  | 0 => {0}
  | 1 => Set.Icc (-1) 0
  | 2 => Set.Icc 0 1
  | 3 => Set.Icc (-1) 1

private theorem familySupport_ordConnected (j : Fin 4) : (familySupport j).OrdConnected := by
  fin_cases j <;> simp only [familySupport] <;> infer_instance

private theorem familySupport_nonempty (j : Fin 4) : (familySupport j).Nonempty := by
  fin_cases j <;> norm_num [familySupport]

/-- The direct sum of the interval modules on `{0}`, `[-1,0]`, `[0,1]` and `[-1,1]` over `ℚ`. -/
private noncomputable def fixtureModule : PModule ℚ ℝ :=
  AlgebraicFamily.familyModule (fun j =>
    SupportInterval.module (k := ℚ) (familySupport j) (familySupport_ordConnected j))

private local instance fixtureModule_finiteDimensional (t : ℝ) :
    FiniteDimensional ℚ (fixtureModule.obj t) :=
  FiniteObservation.locallyFinite_family_finiteDimensional familySupport
    familySupport_ordConnected (fun _ => Set.toFinite _) t

/-- Uniqueness of interval decompositions counts occurrences of the selected scalar
decomposition with a property of their support by the summands of the fixture with it. -/
private theorem scalar_card_eq_family (P : Set ℝ → Prop) :
    Nat.card {j : ScalarIndex fixtureModule // P (scalarSupport fixtureModule j)} =
      Nat.card {j : Fin 4 // P (familySupport j)} := by
  obtain ⟨σ, hσ⟩ := AlgebraicFamily.exists_equiv_support_of_iso familySupport
    familySupport_ordConnected familySupport_nonempty (scalarSupport fixtureModule)
    (scalarSupport_ordConnected fixtureModule) (scalarSupport_nonempty fixtureModule)
    (scalarIso fixtureModule).symm
  exact (Nat.card_congr (σ.subtypeEquiv fun j => by rw [hσ j])).symm

open scoped Classical in
private theorem fixture_rank (a b : ℝ) (hab : a ≤ b) :
    Module.finrank ℚ (persistenceImage fixtureModule hab) =
      ∑ j : Fin 4, if a ∈ familySupport j ∧ b ∈ familySupport j then 1 else 0 := by
  rw [persistenceImage_finrank_eq_scalar_crossing_of_le fixtureModule a b hab,
    scalar_card_eq_family (fun S => a ∈ S ∧ b ∈ S), Nat.card_eq_fintype_card,
    Fintype.card_subtype, Finset.card_filter]

private theorem rank_diagonal :
    Module.finrank ℚ (persistenceImage fixtureModule (le_refl (0 : ℝ))) = 4 := by
  rw [fixture_rank, Fin.sum_univ_four]
  norm_num [familySupport]

private theorem rank_left {s : ℝ} (h₁ : -1 ≤ s) (h₂ : s < 0) :
    Module.finrank ℚ (persistenceImage fixtureModule h₂.le) = 2 := by
  rw [fixture_rank]
  have h₃ : s ≤ 1 := by linarith
  simp [Fin.sum_univ_four, familySupport, h₁, h₂.le, h₂.ne, not_le.mpr h₂, h₃]

private theorem rank_right {u : ℝ} (h₁ : 0 < u) (h₂ : u ≤ 1) :
    Module.finrank ℚ (persistenceImage fixtureModule h₁.le) = 2 := by
  rw [fixture_rank]
  have h₃ : -1 ≤ u := by linarith
  simp [Fin.sum_univ_four, familySupport, h₁.le, h₂, h₁.ne', not_le.mpr h₁, h₃]

private theorem rank_across {s u : ℝ} (hs₁ : -1 ≤ s) (hs₂ : s < 0) (hu₁ : 0 < u) (hu₂ : u ≤ 1)
    (hsu : s ≤ u) :
    Module.finrank ℚ (persistenceImage fixtureModule hsu) = 1 := by
  rw [fixture_rank]
  have hs₃ : s ≤ 1 := by linarith
  have hu₃ : -1 ≤ u := by linarith
  simp [Fin.sum_univ_four, familySupport, hs₁, hs₂.ne, not_le.mpr hs₂, hs₃, hu₂, hu₁.ne',
    not_le.mpr hu₁, hu₃]

/-- Exactly one occurrence of the selected scalar decomposition of the fixture has
support `{0}`. -/
private theorem singleton_card :
    Nat.card {j : ScalarIndex fixtureModule // scalarSupport fixtureModule j = {0}} = 1 := by
  rw [scalar_card_eq_family (· = {0}), Nat.card_eq_one_iff_exists]
  refine ⟨⟨0, rfl⟩, fun j => Subtype.ext ?_⟩
  obtain ⟨j, hj⟩ := j
  have hmem (x : ℝ) (hx : x ∈ familySupport j) : x = 0 := by
    rw [hj] at hx
    exact hx
  fin_cases j
  · rfl
  · exact absurd (hmem (-1) (by norm_num [familySupport])) (by norm_num)
  · exact absurd (hmem 1 (by norm_num [familySupport])) (by norm_num)
  · exact absurd (hmem 1 (by norm_num [familySupport])) (by norm_num)

example : Module.finrank ℚ (persistenceImage fixtureModule (le_refl (0 : ℝ))) = 4 :=
  rank_diagonal

example : Module.finrank ℚ
    (persistenceImage fixtureModule (show (-1 / 2 : ℝ) ≤ 0 by norm_num)) = 2 :=
  rank_left (by norm_num) (by norm_num)

example : Module.finrank ℚ
    (persistenceImage fixtureModule (show (0 : ℝ) ≤ 1 / 2 by norm_num)) = 2 :=
  rank_right (by norm_num) (by norm_num)

example : Module.finrank ℚ
    (persistenceImage fixtureModule (show (-1 / 2 : ℝ) ≤ 1 / 2 by norm_num)) = 1 :=
  rank_across (by norm_num) (by norm_num) (by norm_num) (by norm_num) _

example : Nat.card {j : ScalarIndex fixtureModule // scalarSupport fixtureModule j = {0}} = 1 :=
  singleton_card

/-- The four-rank formula at `t = 0`, `s = -1/2`, `u = 1/2`: `4 + 1 = 2 + 2 + 1`. -/
example :
    Module.finrank ℚ (persistenceImage fixtureModule (le_refl (0 : ℝ))) +
        Module.finrank ℚ (persistenceImage fixtureModule (show (-1 / 2 : ℝ) ≤ 1 / 2 by norm_num)) =
      Module.finrank ℚ (persistenceImage fixtureModule (show (-1 / 2 : ℝ) ≤ 0 by norm_num)) +
        Module.finrank ℚ (persistenceImage fixtureModule (show (0 : ℝ) ≤ 1 / 2 by norm_num)) +
        Nat.card {j : ScalarIndex fixtureModule // scalarSupport fixtureModule j = {0}} := by
  rw [rank_diagonal, rank_left (by norm_num) (by norm_num), rank_right (by norm_num) (by norm_num),
    rank_across (by norm_num) (by norm_num) (by norm_num) (by norm_num), singleton_card]

/-- Without the singleton term the formula fails at `t = 0`, `s = -1/2`, `u = 1/2`. -/
example :
    Module.finrank ℚ (persistenceImage fixtureModule (le_refl (0 : ℝ))) +
        Module.finrank ℚ (persistenceImage fixtureModule (show (-1 / 2 : ℝ) ≤ 1 / 2 by norm_num)) ≠
      Module.finrank ℚ (persistenceImage fixtureModule (show (-1 / 2 : ℝ) ≤ 0 by norm_num)) +
        Module.finrank ℚ (persistenceImage fixtureModule (show (0 : ℝ) ≤ 1 / 2 by norm_num)) := by
  rw [rank_diagonal, rank_left (by norm_num) (by norm_num), rank_right (by norm_num) (by norm_num),
    rank_across (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  decide

/-- Without the diagonal term the formula fails at `t = 0`, `s = -1/2`, `u = 1/2`. -/
example :
    Module.finrank ℚ (persistenceImage fixtureModule (show (-1 / 2 : ℝ) ≤ 1 / 2 by norm_num)) ≠
      Module.finrank ℚ (persistenceImage fixtureModule (show (-1 / 2 : ℝ) ≤ 0 by norm_num)) +
        Module.finrank ℚ (persistenceImage fixtureModule (show (0 : ℝ) ≤ 1 / 2 by norm_num)) +
        Nat.card {j : ScalarIndex fixtureModule // scalarSupport fixtureModule j = {0}} := by
  rw [rank_left (by norm_num) (by norm_num), rank_right (by norm_num) (by norm_num),
    rank_across (by norm_num) (by norm_num) (by norm_num) (by norm_num), singleton_card]
  decide

/-- The four-rank theorem recovers the singleton count of the fixture from its ranks alone:
inside the neighbourhood it supplies, the ranks are those on `[-1/2,0) × (0,1/2]`. -/
example : Nat.card {j : ScalarIndex fixtureModule // scalarSupport fixtureModule j = {0}} = 1 := by
  obtain ⟨s₀, u₀, hs₀, hu₀, h⟩ :=
    persistenceImage_finrank_add_eq_add_card_singleton fixtureModule 0
  have hs : max s₀ (-1 / 2) < 0 := max_lt hs₀ (by norm_num)
  have hu : 0 < min u₀ (1 / 2) := lt_min hu₀ (by norm_num)
  have hs₁ : -1 ≤ max s₀ (-1 / 2) := (show (-1 : ℝ) ≤ -1 / 2 by norm_num).trans (le_max_right _ _)
  have hu₁ : min u₀ (1 / 2) ≤ 1 := (min_le_right _ _).trans (by norm_num)
  have key := h (max s₀ (-1 / 2)) (min u₀ (1 / 2)) (le_max_left _ _) hs hu (min_le_left _ _)
  rw [rank_diagonal, rank_left hs₁ hs, rank_right hu hu₁, rank_across hs₁ hs hu hu₁] at key
  omega

/-- Every rank from a parameter `a > 1` vanishes: no summand of the fixture meets `a`. -/
private theorem rank_beyond {a b : ℝ} (ha : 1 < a) (hab : a ≤ b) :
    Module.finrank ℚ (persistenceImage fixtureModule hab) = 0 := by
  rw [fixture_rank]
  have ha₀ : a ≠ 0 := by linarith
  have ha₁ : ¬ a ≤ 0 := by linarith
  simp [Fin.sum_univ_four, familySupport, ha₀, ha₁, not_le.mpr ha]

/-- At `t = 2` the active fibre of the fixture is empty, and the four-rank theorem gives
`m({2}) = 0` from the vanishing ranks. -/
example : Nat.card {j : ScalarIndex fixtureModule // scalarSupport fixtureModule j = {2}} = 0 := by
  obtain ⟨s₀, u₀, hs₀, hu₀, h⟩ :=
    persistenceImage_finrank_add_eq_add_card_singleton fixtureModule 2
  have hs : max s₀ (3 / 2) < 2 := max_lt hs₀ (by norm_num)
  have hu : 2 < min u₀ 3 := lt_min hu₀ (by norm_num)
  have hs₁ : 1 < max s₀ (3 / 2) := (show (1 : ℝ) < 3 / 2 by norm_num).trans_le (le_max_right _ _)
  have key := h (max s₀ (3 / 2)) (min u₀ 3) (le_max_left _ _) hs hu (min_le_left _ _)
  rw [rank_beyond (by norm_num), rank_beyond hs₁, rank_beyond hs₁,
    rank_beyond (by norm_num)] at key
  omega

end TDA.Persistence.ScalarSingletonRankExamples
