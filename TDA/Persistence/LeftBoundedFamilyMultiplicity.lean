import TDA.Persistence.LeftBoundedMultiplicity
import TDA.Persistence.ScalarOccurrencePresentation

/-!
# Canonical multiplicities of interval-family modules

For a left-bounded pointwise finite-dimensional algebraic sum of nonempty support interval
modules, the finite-birth diagram multiplicity at a decorated cut pair is the number of
summands with that support and positive width. The index type may be infinite; the selected
cut-pair fibre is finite by pointwise finite-dimensionality.
-/

set_option autoImplicit false

universe u

namespace TDA.Persistence

open CategoryTheory RectangleMeasure

/-- The canonical finite-birth multiplicity of an algebraic family of nonempty support
interval modules equals the number of summands with the specified decorated cut support and
positive width. The family index type can be infinite. -/
theorem leftBounded_pfd_multiplicity_eq_card_family
    {k : Type u} [Field k] {J : Type}
    (M : PModule.{u,0,u} k ℝ) [hFD : ∀ t, FiniteDimensional k (M.obj t)]
    (I : J → Set ℝ) (hI : ∀ j, (I j).OrdConnected)
    (hne : ∀ j, (I j).Nonempty)
    (e : M ≅ AlgebraicFamily.familyModule
      (fun j : J => SupportInterval.module (k := k) (I j) (hI j)))
    (hL : M.IsLeftBounded)
    (p : Cut ℝ × Cut ℝ) :
    moduleExtendedDiagramMultiplicity M
      (PModule.qTame_of_finiteDimensional M hFD) p =
      Nat.card {j : J // I j = Cut.support p.1 p.2 ∧
        ∃ s t : ℝ, s < t ∧ s ∈ I j ∧ t ∈ I j} := by
  calc
    _ = Nat.card (PositiveScalarOccurrence M p) :=
      leftBounded_pfd_multiplicity_eq_card M hL p
    _ = Nat.card {j : J // I j = Cut.support p.1 p.2 ∧
          ∃ s t : ℝ, s < t ∧ s ∈ I j ∧ t ∈ I j} :=
      positiveScalarOccurrence_card_eq_card_family M I hI hne e p

end TDA.Persistence
