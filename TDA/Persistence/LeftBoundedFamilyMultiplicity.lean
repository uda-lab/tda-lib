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

/-- A support interval module is left bounded when its support has a lower bound. -/
theorem supportInterval_module_isLeftBounded_of_lowerBound {k : Type u} [Field k]
    (S : Set ℝ) (hS : S.OrdConnected) (a : ℝ)
    (hlower : ∀ x ∈ S, a ≤ x) :
    (SupportInterval.module (k := k) S hS).IsLeftBounded := by
  refine ⟨a, fun t ht => ?_⟩
  have hnot : t ∉ S := by
    intro hmem
    exact (not_le_of_gt ht) (hlower t hmem)
  refine ModuleCat.isZero_iff_subsingleton.mpr ?_
  change Subsingleton (SupportInterval.fiber (k := k) S t)
  refine ⟨fun x y => ?_⟩
  apply Subtype.ext
  calc
    (x : k) = 0 := SupportInterval.val_eq_zero S hnot x
    _ = (y : k) := (SupportInterval.val_eq_zero S hnot y).symm

/-- An algebraic family of support interval modules whose supports all lie in `[a, ∞)` is
left bounded. The family index type can be infinite. -/
theorem familyModule_isLeftBounded {k : Type u} [Field k] {J : Type}
    (I : J → Set ℝ) (hI : ∀ j, (I j).OrdConnected) (a : ℝ)
    (hlower : ∀ j x, x ∈ I j → a ≤ x) :
    (AlgebraicFamily.familyModule
      (fun j => SupportInterval.module (k := k) (I j) (hI j))).IsLeftBounded := by
  refine ⟨a, fun t ht => ?_⟩
  have hnot (j : J) : t ∉ I j := fun hx => not_le_of_gt ht (hlower j t hx)
  refine ModuleCat.isZero_iff_subsingleton.mpr ⟨fun x y => ?_⟩
  apply DFinsupp.ext
  intro j
  apply Subtype.ext
  exact (SupportInterval.val_eq_zero (I j) (hnot j) _).trans
    (SupportInterval.val_eq_zero (I j) (hnot j) _).symm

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
