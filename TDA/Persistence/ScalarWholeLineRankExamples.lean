import TDA.Persistence.ScalarWholeLineRank
import TDA.Persistence.IntervalDecompositionUniqueness

/-!
# Whole-line multiplicity from two-tail ranks: a fixture

The direct sum of two copies of the constant rational interval module on `ℝ` and the rational
interval modules supported on `(-∞,0]`, `[0,∞)` and `[-1,1]` has `r(s,u) = 2` for all `s ≤ -2`
and `u ≥ 2`, in particular at `s = -2`, `u = 2`. All five occurrences of its selected scalar
decomposition are active at `t = 0`, four of them have unbounded support, and exactly two have
support all of `ℝ`. The theorem `persistenceImage_finrank_eq_card_support_univ` at `t = 0`,
together with these ranks, recovers the whole-line count `2`; the active count `5` and the
unbounded count `4` differ from the rank `r(-2,2)`.
-/

set_option autoImplicit false

namespace TDA.Persistence.ScalarWholeLineRankExamples

open TDA.Persistence.RealIntervalDecomposition

private def familySupport : Fin 5 → Set ℝ
  | 0 => Set.univ
  | 1 => Set.univ
  | 2 => Set.Iic 0
  | 3 => Set.Ici 0
  | 4 => Set.Icc (-1) 1

private theorem familySupport_ordConnected (j : Fin 5) : (familySupport j).OrdConnected := by
  fin_cases j <;> simp only [familySupport] <;> infer_instance

private theorem familySupport_nonempty (j : Fin 5) : (familySupport j).Nonempty := by
  fin_cases j <;> norm_num [familySupport]

/-- The direct sum over `ℚ` of two copies of the constant interval module on `ℝ` and the interval
modules on `(-∞,0]`, `[0,∞)` and `[-1,1]`. -/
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
      Nat.card {j : Fin 5 // P (familySupport j)} := by
  obtain ⟨σ, hσ⟩ := AlgebraicFamily.exists_equiv_support_of_iso familySupport
    familySupport_ordConnected familySupport_nonempty (scalarSupport fixtureModule)
    (scalarSupport_ordConnected fixtureModule) (scalarSupport_nonempty fixtureModule)
    (scalarIso fixtureModule).symm
  exact (Nat.card_congr (σ.subtypeEquiv fun j => by rw [hσ j])).symm

open scoped Classical in
private theorem family_card (P : Set ℝ → Prop) :
    Nat.card {j : Fin 5 // P (familySupport j)} =
      ∑ j : Fin 5, if P (familySupport j) then 1 else 0 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]

private theorem fixture_rank (a b : ℝ) (hab : a ≤ b) :
    Module.finrank ℚ (persistenceImage fixtureModule hab) =
      Nat.card {j : Fin 5 // a ∈ familySupport j ∧ b ∈ familySupport j} := by
  rw [persistenceImage_finrank_eq_scalar_crossing_of_le fixtureModule a b hab,
    scalar_card_eq_family (fun S => a ∈ S ∧ b ∈ S)]

/-- For all `s ≤ -2` and `u ≥ 2` only the two whole-line summands cross from `s` to `u`. -/
private theorem rank_tails {s u : ℝ} (hs : s ≤ -2) (hu : 2 ≤ u) (hsu : s ≤ u) :
    Module.finrank ℚ (persistenceImage fixtureModule hsu) = 2 := by
  classical
  rw [fixture_rank, family_card (fun S => s ∈ S ∧ u ∈ S), Fin.sum_univ_five]
  have hs₁ : ¬ -1 ≤ s := by linarith
  have hs₀ : s ≤ 0 := by linarith
  have hs₂ : ¬ 0 ≤ s := by linarith
  have hu₁ : ¬ u ≤ 1 := by linarith
  have hu₀ : ¬ u ≤ 0 := by linarith
  simp [familySupport, hs₁, hs₀, hs₂, hu₁, hu₀]

/-- All five summands of the fixture are active at `0`. -/
private theorem active_card :
    Nat.card {j : ScalarIndex fixtureModule // (0 : ℝ) ∈ scalarSupport fixtureModule j} = 5 := by
  classical
  rw [scalar_card_eq_family (fun S => (0 : ℝ) ∈ S), family_card (fun S => (0 : ℝ) ∈ S),
    Fin.sum_univ_five]
  norm_num [familySupport]

private theorem Iic_zero_ne_univ : Set.Iic (0 : ℝ) ≠ Set.univ := fun h =>
  absurd (h ▸ Set.mem_univ (1 : ℝ) : (1 : ℝ) ∈ Set.Iic 0) (by norm_num)

private theorem Ici_zero_ne_univ : Set.Ici (0 : ℝ) ≠ Set.univ := fun h =>
  absurd (h ▸ Set.mem_univ (-1 : ℝ) : (-1 : ℝ) ∈ Set.Ici 0) (by norm_num)

private theorem Icc_ne_univ : Set.Icc (-1 : ℝ) 1 ≠ Set.univ := fun h =>
  absurd (h ▸ Set.mem_univ (2 : ℝ) : (2 : ℝ) ∈ Set.Icc (-1) 1) (by norm_num)

/-- Exactly two occurrences of the selected scalar decomposition of the fixture have support
all of `ℝ`. -/
private theorem univ_card :
    Nat.card {j : ScalarIndex fixtureModule // scalarSupport fixtureModule j = Set.univ} = 2 := by
  classical
  rw [scalar_card_eq_family (· = Set.univ), family_card (· = Set.univ), Fin.sum_univ_five]
  simp [familySupport, Iic_zero_ne_univ, Ici_zero_ne_univ, Icc_ne_univ]

/-- Four occurrences of the selected scalar decomposition of the fixture have support unbounded
below or above: the two whole-line ones and the two one-sided rays. -/
private theorem unbounded_card :
    Nat.card {j : ScalarIndex fixtureModule //
      ¬ BddBelow (scalarSupport fixtureModule j) ∨ ¬ BddAbove (scalarSupport fixtureModule j)} =
      4 := by
  classical
  rw [scalar_card_eq_family (fun S => ¬ BddBelow S ∨ ¬ BddAbove S),
    family_card (fun S => ¬ BddBelow S ∨ ¬ BddAbove S), Fin.sum_univ_five]
  simp [familySupport, not_bddBelow_Iic, not_bddAbove_Ici, bddBelow_Ici, bddAbove_Iic,
    bddBelow_Icc, bddAbove_Icc]

example : Module.finrank ℚ
    (persistenceImage fixtureModule (show (-2 : ℝ) ≤ 2 by norm_num)) = 2 :=
  rank_tails (by norm_num) (by norm_num) _

example :
    Nat.card {j : ScalarIndex fixtureModule // (0 : ℝ) ∈ scalarSupport fixtureModule j} = 5 :=
  active_card

example :
    Nat.card {j : ScalarIndex fixtureModule // scalarSupport fixtureModule j = Set.univ} = 2 :=
  univ_card

/-- The theorem at `t = 0` recovers the whole-line count of the fixture from its ranks alone:
beyond the bounds it supplies and beyond `-2` and `2`, the rank is `2`. -/
example :
    Nat.card {j : ScalarIndex fixtureModule // scalarSupport fixtureModule j = Set.univ} = 2 := by
  obtain ⟨s₀, u₀, _, _, h⟩ := persistenceImage_finrank_eq_card_support_univ fixtureModule 0
  have hsu : min s₀ (-2) ≤ max u₀ 2 := (min_le_right _ _).trans
    ((show (-2 : ℝ) ≤ 2 by norm_num).trans (le_max_right _ _))
  rw [← h (min s₀ (-2)) (max u₀ 2) (min_le_left _ _) (le_max_left _ _) hsu]
  exact rank_tails (min_le_right _ _) (le_max_right _ _) hsu

/-- Counting the occurrences active at `t = 0` instead of the whole-line ones gives `5`, not the
rank `r(-2,2) = 2`. -/
example :
    Nat.card {j : ScalarIndex fixtureModule // (0 : ℝ) ∈ scalarSupport fixtureModule j} ≠
      Module.finrank ℚ (persistenceImage fixtureModule (show (-2 : ℝ) ≤ 2 by norm_num)) := by
  rw [active_card, rank_tails (by norm_num) (by norm_num)]
  decide

/-- Support unbounded in just one direction is not enough: counting the occurrences with support
unbounded below or above gives `4`, not the rank `r(-2,2) = 2`. -/
example :
    Nat.card {j : ScalarIndex fixtureModule //
      ¬ BddBelow (scalarSupport fixtureModule j) ∨ ¬ BddAbove (scalarSupport fixtureModule j)} ≠
      Module.finrank ℚ (persistenceImage fixtureModule (show (-2 : ℝ) ≤ 2 by norm_num)) := by
  rw [unbounded_card, rank_tails (by norm_num) (by norm_num)]
  decide

end TDA.Persistence.ScalarWholeLineRankExamples
