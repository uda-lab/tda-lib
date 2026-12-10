import TDA.Persistence.PositiveScalarOccurrences
import TDA.Persistence.IntervalDecompositionUniqueness

/-!
# Positive-width occurrence counts in an arbitrary interval presentation

A nonempty support determines its decorated cut pair. With uniqueness of interval
decompositions, the positive-width occurrences of the selected scalar decomposition at an
exact decorated cut pair are counted by the summands with that support in any presentation
of the module as a direct sum of nonempty interval modules. Naturally isomorphic pointwise
finite-dimensional real modules therefore have equally many such occurrences at every exact
decorated cut pair.
-/

set_option autoImplicit false

universe u

namespace TDA.Persistence

open CategoryTheory RealIntervalDecomposition RectangleMeasure

/-- Two decorated cut pairs with the same nonempty support are equal. -/
theorem cutPair_eq_of_support_eq {p q : Cut ℝ × Cut ℝ}
    (h : Cut.support p.1 p.2 = Cut.support q.1 q.2) {t : ℝ} (ht : t ∈ Cut.support p.1 p.2) :
    p = q := by
  have upper (l r : Cut ℝ) (htr : t ∈ Cut.support l r) :
      l.upper = Cut.support l r ∪ Set.Ici t := by
    ext x
    constructor
    · intro hx
      rcases le_total x t with hxt | htx
      · exact Or.inl ⟨hx, Cut.lower_of_le hxt htr.2⟩
      · exact Or.inr htx
    · rintro (hx | hx)
      · exact hx.1
      · exact Cut.upper_of_le hx htr.1
  have lower (l r : Cut ℝ) (htr : t ∈ Cut.support l r) :
      r.lower = Cut.support l r ∪ Set.Iic t := by
    ext x
    constructor
    · intro hx
      rcases le_total t x with htx | hxt
      · exact Or.inl ⟨Cut.upper_of_le htx htr.1, hx⟩
      · exact Or.inr hxt
    · rintro (hx | hx)
      · exact hx.2
      · exact Cut.lower_of_le hx htr.2
  have ht' : t ∈ Cut.support q.1 q.2 := h ▸ ht
  apply Prod.ext <;> apply cut_eq_of_lower_eq
  · have hu : p.1.upper = q.1.upper := by rw [upper p.1 p.2 ht, upper q.1 q.2 ht', h]
    rwa [cut_upper_eq_compl, cut_upper_eq_compl, compl_inj_iff] at hu
  · rw [lower p.1 p.2 ht, lower q.1 q.2 ht', h]

variable {k : Type u} [Field k] (M : PModule.{u,0,u} k ℝ) [∀ t, FiniteDimensional k (M.obj t)]

/-- In any presentation of a pointwise finite-dimensional real module as a direct sum of
nonempty interval modules, the positive-width occurrences of the selected scalar
decomposition at an exact decorated cut pair `p` are as numerous as the summands whose
support is the support of `p` and contains two parameters `s < t`. -/
theorem positiveScalarOccurrence_card_eq_card_family {J : Type} (I : J → Set ℝ)
    (hI : ∀ j, (I j).OrdConnected) (hne : ∀ j, (I j).Nonempty)
    (e : M ≅ AlgebraicFamily.familyModule
      (fun j => SupportInterval.module (k := k) (I j) (hI j)))
    (p : Cut ℝ × Cut ℝ) :
    Nat.card (PositiveScalarOccurrence M p) =
      Nat.card {j : J // I j = Cut.support p.1 p.2 ∧
        ∃ s t : ℝ, s < t ∧ s ∈ I j ∧ t ∈ I j} := by
  obtain ⟨σ, hσ⟩ := AlgebraicFamily.exists_equiv_support_of_iso_of_iso I hI hne
    (scalarSupport M) (scalarSupport_ordConnected M) (scalarSupport_nonempty M)
    e (scalarIso M).symm
  refine Nat.card_congr
    { toFun := fun o => ⟨σ.symm o.val, ?_, ?_⟩
      invFun := fun j => ⟨σ j.val, ?_, ?_⟩
      left_inv := fun o => Subtype.ext (σ.apply_symm_apply o.val)
      right_inv := fun j => Subtype.ext (σ.symm_apply_apply j.val) }
  · have h := hσ (σ.symm o.val)
    rw [σ.apply_symm_apply] at h
    rw [← h]
    exact congrArg (fun q : Cut ℝ × Cut ℝ => Cut.support q.1 q.2) o.property.1
  · have h := hσ (σ.symm o.val)
    rw [σ.apply_symm_apply] at h
    rw [← h]
    exact o.property.2
  · obtain ⟨s, t, _, hs, _⟩ := j.property.2
    have h : Cut.support (σ j.val).1.val.1 (σ j.val).1.val.2 = Cut.support p.1 p.2 :=
      (hσ j.val).trans j.property.1
    exact cutPair_eq_of_support_eq h (h ▸ j.property.1 ▸ hs)
  · obtain ⟨s, t, hst, hs, ht⟩ := j.property.2
    exact ⟨s, t, hst, (hσ j.val).symm ▸ hs, (hσ j.val).symm ▸ ht⟩

/-- Naturally isomorphic pointwise finite-dimensional real modules have equally many
positive-width occurrences of their selected scalar decompositions at every exact decorated
cut pair, although their selected index types may differ. Both counts equal the number of
summands with that support and positive width in the selected scalar decomposition of `N`,
by uniqueness of interval decompositions. -/
theorem positiveScalarOccurrence_card_eq_of_iso {N : PModule.{u,0,u} k ℝ}
    [∀ t, FiniteDimensional k (N.obj t)] (e : M ≅ N) (p : Cut ℝ × Cut ℝ) :
    Nat.card (PositiveScalarOccurrence M p) = Nat.card (PositiveScalarOccurrence N p) :=
  (positiveScalarOccurrence_card_eq_card_family M (scalarSupport N)
      (scalarSupport_ordConnected N) (scalarSupport_nonempty N) (e ≪≫ (scalarIso N).symm) p).trans
    (positiveScalarOccurrence_card_eq_card_family N (scalarSupport N)
      (scalarSupport_ordConnected N) (scalarSupport_nonempty N) (scalarIso N).symm p).symm

end TDA.Persistence
