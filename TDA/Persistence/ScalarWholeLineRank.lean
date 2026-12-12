import TDA.Persistence.PositiveScalarOccurrences

/-!
# Whole-line occurrences from two-tail ranks

For a pointwise finite-dimensional real persistence module `M` over a field and a parameter
`t : ℝ`, the occurrences of the selected scalar decomposition of `M` whose support is all of
`ℝ` are finitely many. There are `s₀ < t < u₀`, depending on `M` and `t`, such that for all
`s ≤ s₀` and `u ≥ u₀` the rank of the structure map of `M` from `s` to `u` is their number.

Every occurrence whose support contains `s` and `u` contains `t`, so it lies in the finite active
fibre at `t`. Each support in that fibre that is not all of `ℝ` misses a point on one side of
`t`, and by order convexity it then misses the whole ray beyond that point; parameters `s`, `u`
beyond all these points leave only the whole-line occurrences crossing from `s` to `u`.
-/

set_option autoImplicit false

universe u

namespace TDA.Persistence

open RealIntervalDecomposition
open Filter

variable {k : Type u} [Field k] (M : PModule.{u,0,u} k ℝ) [∀ t, FiniteDimensional k (M.obj t)]

/-- Only finitely many occurrences of the selected scalar decomposition have support all
of `ℝ`. -/
theorem scalarSupport_eq_univ_finite :
    {j : ScalarIndex M | scalarSupport M j = Set.univ}.Finite :=
  (scalar_finite_active M 0).subset fun j hj => by
    change scalarSupport M j = Set.univ at hj
    change (0 : ℝ) ∈ scalarSupport M j
    rw [hj]
    exact Set.mem_univ 0

/-- For every `t : ℝ` there are `s₀ < t < u₀` such that for all `s ≤ s₀` and `u ≥ u₀` the
occurrences of the selected scalar decomposition whose support contains `s` and `u` are exactly
those whose support is all of `ℝ`. -/
theorem exists_scalarCrossing_eq_support_univ (t : ℝ) :
    ∃ s₀ u₀ : ℝ, s₀ < t ∧ t < u₀ ∧
      ∀ s u : ℝ, s ≤ s₀ → u₀ ≤ u →
        scalarCrossing M s u = {j : ScalarIndex M | scalarSupport M j = Set.univ} := by
  have hA := scalar_finite_active M t
  have hleft : ∀ᶠ s in atBot, ∀ j ∈ {j : ScalarIndex M | t ∈ scalarSupport M j},
      (∃ x < t, x ∉ scalarSupport M j) → s ∉ scalarSupport M j := by
    rw [eventually_all_finite hA]
    intro j hj
    by_cases hw : ∃ x < t, x ∉ scalarSupport M j
    · obtain ⟨x, hxt, hx⟩ := hw
      filter_upwards [Iic_mem_atBot x] with s hs _ hsj
      exact hx ((scalarSupport_ordConnected M j).out hsj hj ⟨hs, hxt.le⟩)
    · exact Eventually.of_forall fun _ h => absurd h hw
  have hright : ∀ᶠ u in atTop, ∀ j ∈ {j : ScalarIndex M | t ∈ scalarSupport M j},
      (∃ y, t < y ∧ y ∉ scalarSupport M j) → u ∉ scalarSupport M j := by
    rw [eventually_all_finite hA]
    intro j hj
    by_cases hw : ∃ y, t < y ∧ y ∉ scalarSupport M j
    · obtain ⟨y, hty, hy⟩ := hw
      filter_upwards [Ici_mem_atTop y] with u hu _ huj
      exact hy ((scalarSupport_ordConnected M j).out hj huj ⟨hty.le, hu⟩)
    · exact Eventually.of_forall fun _ h => absurd h hw
  obtain ⟨a, ha⟩ := eventually_atBot.mp hleft
  obtain ⟨b, hb⟩ := eventually_atTop.mp hright
  refine ⟨min a (t - 1), max b (t + 1), by linarith [min_le_right a (t - 1)],
    by linarith [le_max_right b (t + 1)], ?_⟩
  intro s u hs hu
  ext j
  simp only [mem_scalarCrossing, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hsj, huj⟩
    have hst : s ≤ t := by linarith [min_le_right a (t - 1)]
    have htu : t ≤ u := by linarith [le_max_right b (t + 1)]
    have htj : t ∈ scalarSupport M j :=
      (scalarSupport_ordConnected M j).out hsj huj ⟨hst, htu⟩
    refine Set.eq_univ_of_forall fun x => ?_
    by_contra hx
    rcases lt_or_ge x t with hxt | hxt
    · exact ha s (hs.trans (min_le_left a _)) j htj ⟨x, hxt, hx⟩ hsj
    · have hxt' : t < x := lt_of_le_of_ne hxt fun h => hx (h ▸ htj)
      exact hb u ((le_max_left b _).trans hu) j htj ⟨x, hxt', hx⟩ huj
  · intro hj
    rw [hj]
    exact ⟨Set.mem_univ s, Set.mem_univ u⟩

/-- **Whole-line multiplicity from two-tail ranks.** For a pointwise finite-dimensional real
module `M` over a field and `t : ℝ`, there are `s₀ < t < u₀` such that for all `s ≤ s₀` and
`u ≥ u₀` the rank `Module.finrank k (persistenceImage M _)` of the structure map of `M` from `s`
to `u` is `Nat.card {j : ScalarIndex M // scalarSupport M j = Set.univ}`, the number of
occurrences of the selected scalar decomposition whose support is all of `ℝ`; that number is
finite by `scalarSupport_eq_univ_finite`. The tail inequalities determine the proof of
`s ≤ u` for the structure map. -/
theorem persistenceImage_finrank_eq_card_support_univ (t : ℝ) :
    ∃ (s₀ u₀ : ℝ) (hs₀ : s₀ < t) (hu₀ : t < u₀),
      ∀ (s u : ℝ) (hs : s ≤ s₀) (hu : u₀ ≤ u),
        Module.finrank k (persistenceImage M (hs.trans ((hs₀.trans hu₀).le.trans hu))) =
          Nat.card {j : ScalarIndex M // scalarSupport M j = Set.univ} := by
  obtain ⟨s₀, u₀, hs₀, hu₀, h⟩ := exists_scalarCrossing_eq_support_univ M t
  refine ⟨s₀, u₀, hs₀, hu₀, fun s u hs hu => ?_⟩
  rw [persistenceImage_finrank_eq_scalar_crossing_of_le]
  have hsu' := h s u hs hu
  exact Nat.card_congr (Equiv.subtypeEquivRight fun j => by
    change j ∈ scalarCrossing M s u ↔ j ∈ {j : ScalarIndex M | scalarSupport M j = Set.univ}
    rw [hsu'])

end TDA.Persistence
