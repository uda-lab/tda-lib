import TDA.Persistence.PositiveScalarOccurrences
import TDA.Persistence.IntervalDecompositionUniqueness

/-!
# Occurrence counts in an arbitrary interval presentation

A nonempty support determines its decorated cut pair. For a pointwise finite-dimensional real
module presented as a direct sum of nonempty interval modules indexed by `J : Type`, the selected
occurrences and the supplied summands satisfying any given support predicate have equal
`Nat.card`, which is zero on infinite types. For a support-preserving bijection, use
`AlgebraicFamily.exists_equiv_support_of_iso_of_iso`.

At each exact decorated cut pair, the selected positive-width occurrences form a finite type
by `PositiveScalarOccurrence.finite`. Their number is the number of supplied summands with that
support containing two parameters `s < t`. Naturally isomorphic pointwise finite-dimensional
real modules have equal counts at each such pair.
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

/-- For a pointwise finite-dimensional real module presented as a direct sum of nonempty
interval modules indexed by `J : Type`, the subtypes of selected occurrences and supplied
summands satisfying any support predicate `P` have equal `Nat.card`. This cardinality function
returns zero on infinite types. For a support-preserving bijection, use
`AlgebraicFamily.exists_equiv_support_of_iso_of_iso`. -/
theorem scalarIndex_card_eq_card_family {J : Type} (I : J → Set ℝ)
    (hI : ∀ j, (I j).OrdConnected) (hne : ∀ j, (I j).Nonempty)
    (e : M ≅ AlgebraicFamily.familyModule
      (fun j => SupportInterval.module (k := k) (I j) (hI j)))
    (P : Set ℝ → Prop) :
    Nat.card {j : ScalarIndex M // P (scalarSupport M j)} = Nat.card {j : J // P (I j)} := by
  obtain ⟨σ, hσ⟩ := AlgebraicFamily.exists_equiv_support_of_iso_of_iso I hI hne
    (scalarSupport M) (scalarSupport_ordConnected M) (scalarSupport_nonempty M)
    e (scalarIso M).symm
  exact (Nat.card_congr (σ.subtypeEquiv fun j => by rw [hσ j])).symm

/-- For a pointwise finite-dimensional real module presented as a direct sum of nonempty
interval modules indexed by `J : Type`, the `Nat.card` of the selected positive-width
occurrences at an exact decorated cut pair `p` equals the `Nat.card` of the supplied summands
whose support equals the support of `p` and contains two parameters `s < t`.
`PositiveScalarOccurrence.finite` gives finiteness of the selected fibre. -/
theorem positiveScalarOccurrence_card_eq_card_family {J : Type} (I : J → Set ℝ)
    (hI : ∀ j, (I j).OrdConnected) (hne : ∀ j, (I j).Nonempty)
    (e : M ≅ AlgebraicFamily.familyModule
      (fun j => SupportInterval.module (k := k) (I j) (hI j)))
    (p : Cut ℝ × Cut ℝ) :
    Nat.card (PositiveScalarOccurrence M p) =
      Nat.card {j : J // I j = Cut.support p.1 p.2 ∧
        ∃ s t : ℝ, s < t ∧ s ∈ I j ∧ t ∈ I j} := by
  rw [← scalarIndex_card_eq_card_family M I hI hne e
    (fun S => S = Cut.support p.1 p.2 ∧ ∃ s t : ℝ, s < t ∧ s ∈ S ∧ t ∈ S)]
  refine Nat.card_congr (Equiv.subtypeEquivRight fun j =>
    ⟨fun h => ⟨by rw [← h.1]; rfl, h.2⟩, fun h => ⟨?_, h.2⟩⟩)
  obtain ⟨s, -, -, hs, -⟩ := h.2
  exact cutPair_eq_of_support_eq h.1 hs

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
