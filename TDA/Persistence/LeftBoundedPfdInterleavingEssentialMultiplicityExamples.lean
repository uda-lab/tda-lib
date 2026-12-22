import TDA.Persistence.LeftBoundedFamilyMultiplicity
import TDA.Persistence.LeftBoundedPfdInterleavingOccurrenceExamples
import TDA.Persistence.FiniteObservation

/-!
# Unequal essential multiplicity on canonical diagrams
-/

set_option autoImplicit false
set_option linter.style.haveILetI false

namespace TDA.Persistence.LeftBoundedPfdInterleavingEssentialMultiplicityExamples

open CategoryTheory RectangleMeasure
open TDA.Persistence.LeftBoundedPfdInterleavingOccurrenceExamples

private def essentialSupport {J : Type} (_ : J) : Set ℝ := Set.Ici 0

private theorem essentialSupport_ordConnected {J : Type} (i : J) :
    (essentialSupport i).OrdConnected := Set.ordConnected_Ici

private theorem essentialSupport_nonempty {J : Type} (i : J) :
    (essentialSupport i).Nonempty := ⟨0, by simp [essentialSupport]⟩

noncomputable def essentialOne : PModule ℚ ℝ :=
  AlgebraicFamily.familyModule (fun _ : Fin 1 =>
    SupportInterval.module (k := ℚ) (Set.Ici 0) Set.ordConnected_Ici)

noncomputable def essentialTwo : PModule ℚ ℝ :=
  AlgebraicFamily.familyModule (fun _ : Fin 2 =>
    SupportInterval.module (k := ℚ) (Set.Ici 0) Set.ordConnected_Ici)

private theorem finiteFamily_finiteDimensional {J : Type} [Fintype J]
    (S : J → Set ℝ) (hS : ∀ j, (S j).OrdConnected) (t : ℝ) :
    FiniteDimensional ℚ ((AlgebraicFamily.familyModule
      (fun j => SupportInterval.module (k := ℚ) (S j) (hS j))).obj t) :=
  FiniteObservation.locallyFinite_family_finiteDimensional S hS
    (fun _ => Set.toFinite _) t

instance essentialOne_finiteDimensional (t : ℝ) :
    FiniteDimensional ℚ (essentialOne.obj t) := by
  change FiniteDimensional ℚ ((AlgebraicFamily.familyModule
    (fun i : Fin 1 => SupportInterval.module (k := ℚ) (essentialSupport i)
      (essentialSupport_ordConnected i))).obj t)
  exact finiteFamily_finiteDimensional essentialSupport essentialSupport_ordConnected t

instance essentialTwo_finiteDimensional (t : ℝ) :
    FiniteDimensional ℚ (essentialTwo.obj t) := by
  change FiniteDimensional ℚ ((AlgebraicFamily.familyModule
    (fun i : Fin 2 => SupportInterval.module (k := ℚ) (essentialSupport i)
      (essentialSupport_ordConnected i))).obj t)
  exact finiteFamily_finiteDimensional essentialSupport essentialSupport_ordConnected t

private theorem familyModule_isLeftBounded {J : Type}
    (S : J → Set ℝ) (hS : ∀ j, (S j).OrdConnected)
    (hlower : ∀ j x, x ∈ S j → 0 ≤ x) :
    (AlgebraicFamily.familyModule
      (fun j => SupportInterval.module (k := ℚ) (S j) (hS j))).IsLeftBounded := by
  refine ⟨0, fun t ht => ?_⟩
  have hnot (j : J) : t ∉ S j := fun hx => not_le_of_gt ht (hlower j t hx)
  refine ModuleCat.isZero_iff_subsingleton.mpr ⟨fun x y => ?_⟩
  apply DFinsupp.ext
  intro j
  apply Subtype.ext
  exact (SupportInterval.val_eq_zero (S j) (hnot j) _).trans
    (SupportInterval.val_eq_zero (S j) (hnot j) _).symm

private theorem essentialOne_isLeftBounded : essentialOne.IsLeftBounded := by
  change (AlgebraicFamily.familyModule (fun i : Fin 1 =>
    SupportInterval.module (k := ℚ) (essentialSupport i)
      (essentialSupport_ordConnected i))).IsLeftBounded
  exact familyModule_isLeftBounded essentialSupport essentialSupport_ordConnected
    (fun _ _ hx => Set.mem_Ici.mp hx)

private theorem essentialTwo_isLeftBounded : essentialTwo.IsLeftBounded := by
  change (AlgebraicFamily.familyModule (fun i : Fin 2 =>
    SupportInterval.module (k := ℚ) (essentialSupport i)
      (essentialSupport_ordConnected i))).IsLeftBounded
  exact familyModule_isLeftBounded essentialSupport essentialSupport_ordConnected
    (fun _ _ hx => Set.mem_Ici.mp hx)

noncomputable abbrev essentialOneDiagram : LocallyFiniteDecoratedDiagram :=
  canonicalLeftBoundedPfdDiagram essentialOne

noncomputable abbrev essentialTwoDiagram : LocallyFiniteDecoratedDiagram :=
  canonicalLeftBoundedPfdDiagram essentialTwo

private theorem cutSupport_minus_infinity (a : ℝ) :
    Cut.support (minusCut a) infinityCut = Set.Ici a := by
  ext x
  exact ⟨fun h => h.1, fun h => ⟨h, mem_lower_infinityCut x⟩⟩

private theorem essential_cut_support {J : Type} (i : J) :
    essentialSupport i = Cut.support (minusCut 0) infinityCut := by
  rw [cutSupport_minus_infinity]
  rfl

private theorem essential_cut_width :
    ∃ s t : ℝ, s < t ∧ s ∈ Cut.support (minusCut 0) infinityCut ∧
      t ∈ Cut.support (minusCut 0) infinityCut := by
  refine ⟨0, 1, by norm_num, ?_, ?_⟩
  · rw [cutSupport_minus_infinity]
    norm_num
  · rw [cutSupport_minus_infinity]
    norm_num

private noncomputable def essentialOne_tokens : essentialOneDiagram.essentialOccurrences ≃ Fin 1 :=
  essentialOccurrenceEquivOfUniformSupport essentialOne essentialOne_isLeftBounded
    essentialSupport essentialSupport_ordConnected essentialSupport_nonempty (Iso.refl _)
    (minusCut 0) essential_cut_support essential_cut_width

private noncomputable def essentialTwo_tokens : essentialTwoDiagram.essentialOccurrences ≃ Fin 2 :=
  essentialOccurrenceEquivOfUniformSupport essentialTwo essentialTwo_isLeftBounded
    essentialSupport essentialSupport_ordConnected essentialSupport_nonempty (Iso.refl _)
    (minusCut 0) essential_cut_support essential_cut_width

private noncomputable def essentialOne_finite_empty : essentialOneDiagram.finiteOccurrences ≃ Empty :=
  finiteOccurrenceEquivOfUniformEssentialSupport essentialOne essentialOne_isLeftBounded
    essentialSupport essentialSupport_ordConnected essentialSupport_nonempty (Iso.refl _)
    (minusCut 0) essential_cut_support essential_cut_width

private noncomputable def essentialTwo_finite_empty : essentialTwoDiagram.finiteOccurrences ≃ Empty :=
  finiteOccurrenceEquivOfUniformEssentialSupport essentialTwo essentialTwo_isLeftBounded
    essentialSupport essentialSupport_ordConnected essentialSupport_nonempty (Iso.refl _)
    (minusCut 0) essential_cut_support essential_cut_width

private theorem natCard_subtype_fin {n : ℕ} (P : Fin n → Prop) (hP : ∀ i, P i) :
    Nat.card {i : Fin n // P i} = n := by
  let e : {i : Fin n // P i} ≃ Fin n :=
    (Equiv.subtypeEquivRight fun i => ⟨fun _ => trivial, fun _ => hP i⟩).trans
      (Equiv.subtypeUnivEquiv fun _ : Fin n => trivial)
  exact (Nat.card_congr e).trans (by simp)

/-- The two canonical essential multiplicities are computed from the summand families. -/
theorem unequalEssentialMultiplicity :
    essentialOneDiagram.multiplicity (minusCut 0, infinityCut) = 1 ∧
    essentialTwoDiagram.multiplicity (minusCut 0, infinityCut) = 2 := by
  constructor
  · change moduleExtendedDiagramMultiplicity essentialOne
      (PModule.qTame_of_finiteDimensional essentialOne (fun _ => inferInstance)) _ = 1
    rw [leftBounded_pfd_multiplicity_eq_card_family essentialOne essentialSupport
      essentialSupport_ordConnected essentialSupport_nonempty (Iso.refl _)
      essentialOne_isLeftBounded]
    apply natCard_subtype_fin
    intro i
    exact ⟨essential_cut_support i, 0, 1, by norm_num,
      by norm_num [essentialSupport], by norm_num [essentialSupport]⟩
  · change moduleExtendedDiagramMultiplicity essentialTwo
      (PModule.qTame_of_finiteDimensional essentialTwo (fun _ => inferInstance)) _ = 2
    rw [leftBounded_pfd_multiplicity_eq_card_family essentialTwo essentialSupport
      essentialSupport_ordConnected essentialSupport_nonempty (Iso.refl _)
      essentialTwo_isLeftBounded]
    apply natCard_subtype_fin
    intro i
    exact ⟨essential_cut_support i, 0, 1, by norm_num,
      by norm_num [essentialSupport], by norm_num [essentialSupport]⟩

def essentialOccurrenceMatchingType : Type := OccurrenceMatching
  essentialOneDiagram.finiteOccurrences essentialTwoDiagram.finiteOccurrences
  essentialOneDiagram.essentialOccurrences essentialTwoDiagram.essentialOccurrences

private theorem finOne_not_equiv_finTwo : IsEmpty (Fin 1 ≃ Fin 2) := by
  refine ⟨fun e => ?_⟩
  have hcard : Nat.card (Fin 1) = Nat.card (Fin 2) := Nat.card_congr e
  norm_num at hcard

/-- No occurrence matching exists because it would biject essential multiplicities one and two. -/
theorem unequalEssentialMatchingType_empty : IsEmpty essentialOccurrenceMatchingType := by
  refine ⟨fun μ => ?_⟩
  have e : Fin 1 ≃ Fin 2 :=
    essentialOne_tokens.symm.trans (μ.essential.trans essentialTwo_tokens)
  exact finOne_not_equiv_finTwo.false e

/-- Unequal essential multiplicity makes the canonical bottleneck exactly top. -/
theorem unequalEssential_bottleneck_top :
    LocallyFiniteDecoratedDiagram.bottleneck essentialOneDiagram essentialTwoDiagram = ⊤ := by
  letI : IsEmpty essentialOccurrenceMatchingType := unequalEssentialMatchingType_empty
  change (⨅ μ : essentialOccurrenceMatchingType,
    LocallyFiniteDecoratedDiagram.matchingCost μ) = ⊤
  simp

end TDA.Persistence.LeftBoundedPfdInterleavingEssentialMultiplicityExamples
