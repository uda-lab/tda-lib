import TDA.Persistence.ScalarOccurrencePresentation

/-!
# Singleton occurrences from four local ranks

For a pointwise finite-dimensional real persistence module `M` over a field and a parameter
`t : ℝ`, write `r(a,b)` for the rank of the structure map of `M` from `a` to `b`, for `a ≤ b`.
The occurrences of the selected scalar decomposition of `M` whose support is exactly `{t}` are
finitely many, and their number `m({t})` satisfies
`r(t,t) + r(s,u) = r(s,t) + r(t,u) + m({t})` in `ℕ` for all `s₀ ≤ s < t < u ≤ u₀`, for some
`s₀ < t < u₀` depending on `M` and `t`.

Among the finitely many occurrences active at `t`, those that also contain `s` are exactly
those extending to the left of `t`, and those that contain `u` are exactly those extending to the
right; the occurrences containing `s` and `u` are those extending to both sides, and the
remaining occurrences active at `t` are those supported exactly at `t`.
-/

set_option autoImplicit false

universe u

namespace TDA.Persistence

open RealIntervalDecomposition
open TDA.Persistence.Cut
open TDA.Persistence.CutDecomposition
open RectangleMeasure
open Filter Topology

variable {k : Type u} [Field k] (M : PModule.{u,0,u} k ℝ)

/-- An occurrence of the selected scalar decomposition has support `{t}` exactly when its
decorated cut pair is `(minusCut t, plusCut t)`. -/
theorem scalarSupport_eq_singleton_iff (j : ScalarIndex M) (t : ℝ) :
    scalarSupport M j = {t} ↔ j.1.val = (minusCut t, plusCut t) := by
  have hsingle : Cut.support (minusCut t) (plusCut t) = {t} := by
    simp [Cut.support, minusCut, plusCut, Set.Ici_inter_Iic, Set.Icc_self]
  constructor
  · intro h
    exact cutPair_eq_of_support_eq (p := j.1.val) (q := (minusCut t, plusCut t))
      (h.trans hsingle.symm) (by
        change t ∈ scalarSupport M j
        rw [h]
        exact Set.mem_singleton t)
  · intro h
    change Cut.support j.1.val.1 j.1.val.2 = {t}
    rw [h]
    exact hsingle

section

variable [∀ t, FiniteDimensional k (M.obj t)]

/-- Only finitely many occurrences of the selected scalar decomposition have support `{t}`. -/
theorem scalarSupport_eq_singleton_finite (t : ℝ) :
    {j : ScalarIndex M | scalarSupport M j = {t}}.Finite :=
  (scalar_finite_active M t).subset fun j hj => by
    change scalarSupport M j = {t} at hj
    change t ∈ scalarSupport M j
    rw [hj]
    exact Set.mem_singleton t

/-- Near `t`, every occurrence active at `t` that contains a parameter `< t` contains every
parameter between the left bound and `t`, and every occurrence active at `t` that contains a
parameter `> t` contains every parameter between `t` and the right bound. -/
private theorem exists_local_bounds (t : ℝ) :
    ∃ s₀ u₀ : ℝ, s₀ < t ∧ t < u₀ ∧
      (∀ s, s₀ ≤ s → s < t → ∀ j : ScalarIndex M, t ∈ scalarSupport M j →
        (∃ x < t, x ∈ scalarSupport M j) → s ∈ scalarSupport M j) ∧
      (∀ u, t < u → u ≤ u₀ → ∀ j : ScalarIndex M, t ∈ scalarSupport M j →
        (∃ y, t < y ∧ y ∈ scalarSupport M j) → u ∈ scalarSupport M j) := by
  have hA := scalar_finite_active M t
  have hleft : ∀ᶠ s in 𝓝[<] t, ∀ j ∈ {j : ScalarIndex M | t ∈ scalarSupport M j},
      (∃ x < t, x ∈ scalarSupport M j) → s ∈ scalarSupport M j := by
    rw [eventually_all_finite hA]
    intro j hj
    by_cases hw : ∃ x < t, x ∈ scalarSupport M j
    · obtain ⟨x, hxt, hx⟩ := hw
      filter_upwards [Ioo_mem_nhdsLT hxt] with s hs _
      exact (scalarSupport_ordConnected M j).out hx hj ⟨hs.1.le, hs.2.le⟩
    · exact Eventually.of_forall fun _ h => absurd h hw
  have hright : ∀ᶠ u in 𝓝[>] t, ∀ j ∈ {j : ScalarIndex M | t ∈ scalarSupport M j},
      (∃ y, t < y ∧ y ∈ scalarSupport M j) → u ∈ scalarSupport M j := by
    rw [eventually_all_finite hA]
    intro j hj
    by_cases hw : ∃ y, t < y ∧ y ∈ scalarSupport M j
    · obtain ⟨y, hty, hy⟩ := hw
      filter_upwards [Ioo_mem_nhdsGT hty] with u hu _
      exact (scalarSupport_ordConnected M j).out hj hy ⟨hu.1.le, hu.2.le⟩
    · exact Eventually.of_forall fun _ h => absurd h hw
  obtain ⟨a, hat, ha⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp hleft
  obtain ⟨b, htb, hb⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hright
  have hat' : a < t := hat
  have htb' : t < b := htb
  refine ⟨(a + t) / 2, (t + b) / 2, by linarith, by linarith, ?_, ?_⟩
  · intro s hs hst j hj hw
    exact ha ⟨by linarith, hst⟩ j hj hw
  · intro u htu hu j hj hw
    exact hb ⟨htu, by linarith⟩ j hj hw

/-- **Singleton multiplicity from four local ranks.** For a pointwise finite-dimensional real
module `M` over a field and `t : ℝ`, there are `s₀ < t < u₀` such that for all
`s₀ ≤ s < t < u ≤ u₀` the ranks of the structure maps of `M` satisfy
`r(t,t) + r(s,u) = r(s,t) + r(t,u) + m({t})`, an equality of natural numbers, where `r(a,b)` is
`Module.finrank k (persistenceImage M _)` for `a ≤ b` and `m({t})` is the number of occurrences
of the selected scalar decomposition whose support is exactly `{t}`; that number is finite by
`scalarSupport_eq_singleton_finite`. The diagonal rank `r(t,t)` is the dimension of `M` at `t`. -/
theorem persistenceImage_finrank_add_eq_add_card_singleton (t : ℝ) :
    ∃ s₀ u₀ : ℝ, s₀ < t ∧ t < u₀ ∧
      ∀ s u : ℝ, s₀ ≤ s → ∀ (hst : s < t) (htu : t < u), u ≤ u₀ →
        Module.finrank k (persistenceImage M (le_refl t)) +
            Module.finrank k (persistenceImage M (hst.trans htu).le) =
          Module.finrank k (persistenceImage M hst.le) +
            Module.finrank k (persistenceImage M htu.le) +
            Nat.card {j : ScalarIndex M // scalarSupport M j = {t}} := by
  obtain ⟨s₀, u₀, hs₀, hu₀, hleft, hright⟩ := exists_local_bounds M t
  refine ⟨s₀, u₀, hs₀, hu₀, ?_⟩
  intro s u hs hst htu hu
  rw [persistenceImage_finrank_eq_scalar_crossing_of_le M t t le_rfl,
    persistenceImage_finrank_eq_scalar_crossing_of_le M s u (hst.trans htu).le,
    persistenceImage_finrank_eq_scalar_crossing_of_le M s t hst.le,
    persistenceImage_finrank_eq_scalar_crossing_of_le M t u htu.le]
  change (scalarCrossing M t t).ncard + (scalarCrossing M s u).ncard =
    (scalarCrossing M s t).ncard + (scalarCrossing M t u).ncard +
      {j : ScalarIndex M | scalarSupport M j = {t}}.ncard
  set X := scalarCrossing M s t
  set Y := scalarCrossing M t u
  set T := {j : ScalarIndex M | scalarSupport M j = {t}}
  have hX : X.Finite := scalarCrossing_finite M s t
  have hY : Y.Finite := scalarCrossing_finite M t u
  have hT : T.Finite := scalarSupport_eq_singleton_finite M t
  have hinter : scalarCrossing M s u = X ∩ Y := by
    ext j
    simp only [X, Y, mem_scalarCrossing, Set.mem_inter_iff]
    constructor
    · rintro ⟨hsj, huj⟩
      have htj := (scalarSupport_ordConnected M j).out hsj huj ⟨hst.le, htu.le⟩
      exact ⟨⟨hsj, htj⟩, htj, huj⟩
    · rintro ⟨⟨hsj, _⟩, _, huj⟩
      exact ⟨hsj, huj⟩
  have hdisj : Disjoint (X ∪ Y) T := by
    rw [Set.disjoint_left]
    rintro j hj (hjT : scalarSupport M j = {t})
    rcases hj with ⟨hsj, _⟩ | ⟨_, huj⟩
    · rw [hjT] at hsj
      exact hst.ne hsj
    · rw [hjT] at huj
      exact htu.ne' huj
  have hunion : scalarCrossing M t t = (X ∪ Y) ∪ T := by
    ext j
    simp only [X, Y, T, mem_scalarCrossing, Set.mem_union, Set.mem_ofPred_eq, and_self]
    constructor
    · intro htj
      by_cases hl : ∃ x < t, x ∈ scalarSupport M j
      · exact Or.inl (Or.inl ⟨hleft s hs hst j htj hl, htj⟩)
      by_cases hr : ∃ y, t < y ∧ y ∈ scalarSupport M j
      · exact Or.inl (Or.inr ⟨htj, hright u htu hu j htj hr⟩)
      refine Or.inr (Set.eq_singleton_iff_unique_mem.mpr ⟨htj, fun x hx => ?_⟩)
      rcases lt_trichotomy x t with hxt | hxt | hxt
      · exact absurd ⟨x, hxt, hx⟩ hl
      · exact hxt
      · exact absurd ⟨x, hxt, hx⟩ hr
    · rintro ((⟨_, htj⟩ | ⟨htj, _⟩) | hjT)
      · exact htj
      · exact htj
      · rw [hjT]
        exact Set.mem_singleton t
  rw [hunion, hinter, Set.ncard_union_eq hdisj (hX.union hY) hT, add_right_comm,
    Set.ncard_union_add_ncard_inter X Y hX hY]

end

end TDA.Persistence
