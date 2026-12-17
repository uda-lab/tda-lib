import TDA.Persistence.LeftBoundedPfdInterleaving
import TDA.Persistence.LeftBoundedFamilyMultiplicity
import TDA.Persistence.LeftBoundedPfdInterleavingOccurrenceExamples
import TDA.Persistence.FiniteObservation
import TDA.Persistence.LocallyFiniteDiagramBottleneckLaws

/-!
# Finite canonical-diagram fixtures for left-bounded interleavings
-/

set_option autoImplicit false

namespace TDA.Persistence.LeftBoundedPfdInterleavingAcceptanceExamples

open CategoryTheory RectangleMeasure
open RealIntervalDecomposition
open TDA.Persistence.LeftBoundedPfdInterleavingOccurrenceExamples
open scoped NNReal ENNReal

def repeatedSupport (_ : Fin 2) : Set ℝ := Set.Ico (0 : ℝ) 1

theorem repeatedSupport_ordConnected (i : Fin 2) : (repeatedSupport i).OrdConnected :=
  Set.ordConnected_Ico

theorem repeatedSupport_nonempty (i : Fin 2) : (repeatedSupport i).Nonempty :=
  ⟨0, by simp [repeatedSupport]⟩

private theorem finiteFamily_finiteDimensional {J : Type} [Fintype J]
    (S : J → Set ℝ) (hS : ∀ j, (S j).OrdConnected) (t : ℝ) :
    FiniteDimensional ℚ ((AlgebraicFamily.familyModule
      (fun j => SupportInterval.module (k := ℚ) (S j) (hS j))).obj t) :=
  FiniteObservation.locallyFinite_family_finiteDimensional S hS
    (fun _ => Set.toFinite _) t

private theorem natCard_subtype_fin {n : ℕ} (P : Fin n → Prop) (hP : ∀ i, P i) :
    Nat.card {i : Fin n // P i} = n := by
  let e : {i : Fin n // P i} ≃ Fin n :=
    (Equiv.subtypeEquivRight fun i => ⟨fun _ => trivial, fun _ => hP i⟩).trans
      (Equiv.subtypeUnivEquiv fun _ : Fin n => trivial)
  exact (Nat.card_congr e).trans (by simp)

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

noncomputable def repeatedLeft : PModule ℚ ℝ :=
  AlgebraicFamily.familyModule (fun i : Fin 2 =>
    SupportInterval.module (k := ℚ) (repeatedSupport i) (repeatedSupport_ordConnected i))

instance repeatedLeft_finiteDimensional (t : ℝ) :
    FiniteDimensional ℚ (repeatedLeft.obj t) := by
  change FiniteDimensional ℚ ((AlgebraicFamily.familyModule
    (fun i : Fin 2 => SupportInterval.module (k := ℚ) (repeatedSupport i)
      (repeatedSupport_ordConnected i))).obj t)
  exact finiteFamily_finiteDimensional repeatedSupport repeatedSupport_ordConnected t

theorem repeatedLeft_isLeftBounded : repeatedLeft.IsLeftBounded := by
  change (AlgebraicFamily.familyModule
    (fun i : Fin 2 => SupportInterval.module (k := ℚ) (repeatedSupport i)
      (repeatedSupport_ordConnected i))).IsLeftBounded
  exact familyModule_isLeftBounded repeatedSupport repeatedSupport_ordConnected
    (fun _ _ hx => (Set.mem_Ico.mp hx).1)

noncomputable abbrev repeatedLeftDiagram : LocallyFiniteDecoratedDiagram :=
  canonicalLeftBoundedPfdDiagram repeatedLeft

noncomputable abbrev repeatedRight : PModule ℚ ℝ := repeatedLeft

noncomputable abbrev repeatedRightDiagram : LocallyFiniteDecoratedDiagram :=
  canonicalLeftBoundedPfdDiagram repeatedRight

private theorem repeated_cut_support (i : Fin 2) :
    repeatedSupport i = Cut.support (minusCut 0) (minusCut 1) := rfl

private theorem repeated_cut_width :
    ∃ s t : ℝ, s < t ∧ s ∈ Cut.support (minusCut 0) (minusCut 1) ∧
      t ∈ Cut.support (minusCut 0) (minusCut 1) :=
  ⟨0, 1 / 2, by norm_num, by norm_num [Cut.support, minusCut], by norm_num [Cut.support, minusCut]⟩

private theorem repeated_family_count :
    Nat.card {i : Fin 2 // repeatedSupport i =
      Cut.support (minusCut 0) (minusCut 1) ∧
      ∃ s t : ℝ, s < t ∧ s ∈ repeatedSupport i ∧ t ∈ repeatedSupport i} = 2 := by
  let P (i : Fin 2) := repeatedSupport i = Cut.support (minusCut 0) (minusCut 1) ∧
    ∃ s t : ℝ, s < t ∧ s ∈ repeatedSupport i ∧ t ∈ repeatedSupport i
  have hP (i : Fin 2) : P i := by
    refine ⟨repeated_cut_support i, 0, 1 / 2, by norm_num, ?_, ?_⟩
    · simp [repeatedSupport]
    · norm_num [repeatedSupport]
  exact natCard_subtype_fin P hP

/-- Both canonical diagrams record two copies of the same decorated finite bar. -/
theorem repeatedDecoratedBars_multiplicity :
    repeatedLeftDiagram.multiplicity (minusCut 0, minusCut 1) = 2 ∧
    repeatedRightDiagram.multiplicity (minusCut 0, minusCut 1) = 2 := by
  constructor
  · change moduleExtendedDiagramMultiplicity repeatedLeft
      (PModule.qTame_of_finiteDimensional repeatedLeft (fun _ => inferInstance))
      (minusCut 0, minusCut 1) = 2
    rw [leftBounded_pfd_multiplicity_eq_card_family repeatedLeft repeatedSupport
      repeatedSupport_ordConnected repeatedSupport_nonempty (Iso.refl _)
      repeatedLeft_isLeftBounded]
    exact repeated_family_count
  · change moduleExtendedDiagramMultiplicity repeatedRight
      (PModule.qTame_of_finiteDimensional repeatedRight (fun _ => inferInstance))
      (minusCut 0, minusCut 1) = 2
    rw [leftBounded_pfd_multiplicity_eq_card_family repeatedRight repeatedSupport
      repeatedSupport_ordConnected repeatedSupport_nonempty (Iso.refl _)
      repeatedLeft_isLeftBounded]
    exact repeated_family_count

def unmatchedLeftSupport (_ : Fin 1) : Set ℝ := Set.Ico (0 : ℝ) 1

theorem unmatchedLeftSupport_ordConnected (i : Fin 1) :
    (unmatchedLeftSupport i).OrdConnected := Set.ordConnected_Ico

theorem unmatchedLeftSupport_nonempty (i : Fin 1) :
    (unmatchedLeftSupport i).Nonempty := ⟨0, by simp [unmatchedLeftSupport]⟩

noncomputable def unmatchedLeft : PModule ℚ ℝ :=
  AlgebraicFamily.familyModule (fun i : Fin 1 =>
    SupportInterval.module (k := ℚ) (unmatchedLeftSupport i)
      (unmatchedLeftSupport_ordConnected i))

instance unmatchedLeft_finiteDimensional (t : ℝ) :
    FiniteDimensional ℚ (unmatchedLeft.obj t) := by
  change FiniteDimensional ℚ ((AlgebraicFamily.familyModule
    (fun i : Fin 1 => SupportInterval.module (k := ℚ) (unmatchedLeftSupport i)
      (unmatchedLeftSupport_ordConnected i))).obj t)
  exact finiteFamily_finiteDimensional unmatchedLeftSupport unmatchedLeftSupport_ordConnected t

theorem unmatchedLeft_isLeftBounded : unmatchedLeft.IsLeftBounded := by
  change (AlgebraicFamily.familyModule
    (fun i : Fin 1 => SupportInterval.module (k := ℚ) (unmatchedLeftSupport i)
      (unmatchedLeftSupport_ordConnected i))).IsLeftBounded
  exact familyModule_isLeftBounded unmatchedLeftSupport unmatchedLeftSupport_ordConnected
    (fun _ _ hx => (Set.mem_Ico.mp hx).1)

noncomputable abbrev unmatchedLeftDiagram : LocallyFiniteDecoratedDiagram :=
  canonicalLeftBoundedPfdDiagram unmatchedLeft

def unmatchedRightSupport (_ : Fin 1) : Set ℝ := Set.Ioc (2 : ℝ) 3

theorem unmatchedRightSupport_ordConnected (i : Fin 1) :
    (unmatchedRightSupport i).OrdConnected := Set.ordConnected_Ioc

theorem unmatchedRightSupport_nonempty (i : Fin 1) :
    (unmatchedRightSupport i).Nonempty := ⟨3, by norm_num [unmatchedRightSupport]⟩

noncomputable def unmatchedRight : PModule ℚ ℝ :=
  AlgebraicFamily.familyModule (fun i : Fin 1 =>
    SupportInterval.module (k := ℚ) (unmatchedRightSupport i)
      (unmatchedRightSupport_ordConnected i))

instance unmatchedRight_finiteDimensional (t : ℝ) :
    FiniteDimensional ℚ (unmatchedRight.obj t) := by
  change FiniteDimensional ℚ ((AlgebraicFamily.familyModule
    (fun i : Fin 1 => SupportInterval.module (k := ℚ) (unmatchedRightSupport i)
      (unmatchedRightSupport_ordConnected i))).obj t)
  exact finiteFamily_finiteDimensional unmatchedRightSupport unmatchedRightSupport_ordConnected t

theorem unmatchedRight_isLeftBounded : unmatchedRight.IsLeftBounded := by
  change (AlgebraicFamily.familyModule
    (fun i : Fin 1 => SupportInterval.module (k := ℚ) (unmatchedRightSupport i)
      (unmatchedRightSupport_ordConnected i))).IsLeftBounded
  exact familyModule_isLeftBounded unmatchedRightSupport unmatchedRightSupport_ordConnected
    (fun _ _ hx => le_trans (by norm_num) (Set.mem_Ioc.mp hx).1.le)

noncomputable abbrev unmatchedRightDiagram : LocallyFiniteDecoratedDiagram :=
  canonicalLeftBoundedPfdDiagram unmatchedRight

private theorem unmatchedLeft_cut_support (i : Fin 1) :
    unmatchedLeftSupport i = Cut.support (minusCut 0) (minusCut 1) := rfl

private theorem unmatchedRight_cut_support (i : Fin 1) :
    unmatchedRightSupport i = Cut.support (plusCut 2) (plusCut 3) := rfl

private theorem unmatchedLeft_cut_width :
    ∃ s t : ℝ, s < t ∧ s ∈ Cut.support (minusCut 0) (minusCut 1) ∧
      t ∈ Cut.support (minusCut 0) (minusCut 1) :=
  ⟨0, 1 / 2, by norm_num, by norm_num [Cut.support, minusCut], by norm_num [Cut.support, minusCut]⟩

private theorem unmatchedRight_cut_width :
    ∃ s t : ℝ, s < t ∧ s ∈ Cut.support (plusCut 2) (plusCut 3) ∧
      t ∈ Cut.support (plusCut 2) (plusCut 3) :=
  ⟨5 / 2, 11 / 4, by norm_num, by norm_num [Cut.support, plusCut],
    by norm_num [Cut.support, plusCut]⟩

private theorem unmatchedLeft_death_finite : minusCut (1 : ℝ) ≠ infinityCut := by
  intro h
  have hm : minusCut (1 : ℝ) ∈ cutCell 0 1 := by simp [cutCell, minusCut]
  exact infinityCut_not_mem_cutCell 0 1 (h ▸ hm)

private theorem unmatchedRight_death_finite : plusCut (3 : ℝ) ≠ infinityCut := by
  intro h
  have hm : plusCut (3 : ℝ) ∈ cutCell 2 4 := by norm_num [cutCell, plusCut]
  exact infinityCut_not_mem_cutCell 2 4 (h ▸ hm)

private noncomputable def unmatchedLeft_finite :
    unmatchedLeftDiagram.finiteOccurrences ≃ Fin 1 :=
  finiteOccurrenceEquivOfUniformSupport unmatchedLeft unmatchedLeft_isLeftBounded
    unmatchedLeftSupport unmatchedLeftSupport_ordConnected unmatchedLeftSupport_nonempty
    (Iso.refl _) (minusCut 0, minusCut 1) unmatchedLeft_cut_support unmatchedLeft_cut_width
    unmatchedLeft_death_finite

private noncomputable def unmatchedRight_finite :
    unmatchedRightDiagram.finiteOccurrences ≃ Fin 1 :=
  finiteOccurrenceEquivOfUniformSupport unmatchedRight unmatchedRight_isLeftBounded
    unmatchedRightSupport unmatchedRightSupport_ordConnected unmatchedRightSupport_nonempty
    (Iso.refl _) (plusCut 2, plusCut 3) unmatchedRight_cut_support unmatchedRight_cut_width
    unmatchedRight_death_finite

private noncomputable def unmatchedLeft_essential_empty :
    unmatchedLeftDiagram.essentialOccurrences ≃ Empty :=
  essentialOccurrenceEquivOfUniformFiniteSupport unmatchedLeft unmatchedLeft_isLeftBounded
    unmatchedLeftSupport unmatchedLeftSupport_ordConnected unmatchedLeftSupport_nonempty
    (Iso.refl _) (minusCut 0, minusCut 1) unmatchedLeft_cut_support unmatchedLeft_cut_width
    unmatchedLeft_death_finite

private noncomputable def unmatchedRight_essential_empty :
    unmatchedRightDiagram.essentialOccurrences ≃ Empty :=
  essentialOccurrenceEquivOfUniformFiniteSupport unmatchedRight unmatchedRight_isLeftBounded
    unmatchedRightSupport unmatchedRightSupport_ordConnected unmatchedRightSupport_nonempty
    (Iso.refl _) (plusCut 2, plusCut 3) unmatchedRight_cut_support unmatchedRight_cut_width
    unmatchedRight_death_finite

/-- This fixture leaves its one actual finite bar unmatched on each side. -/
noncomputable def unmatchedFiniteOccurrenceMatching :
    OccurrenceMatching unmatchedLeftDiagram.finiteOccurrences
      unmatchedRightDiagram.finiteOccurrences unmatchedLeftDiagram.essentialOccurrences
      unmatchedRightDiagram.essentialOccurrences where
  finite := fun _ => none
  finite_injective := by simp
  essential := unmatchedLeft_essential_empty.trans unmatchedRight_essential_empty.symm

/-- The named matching leaves one canonical finite occurrence on each side. -/
theorem unmatchedFinite_tokens :
    (∃ i, unmatchedFiniteOccurrenceMatching.finite i = none) ∧
    (∃ j, ∀ i, unmatchedFiniteOccurrenceMatching.finite i ≠ some j) := by
  constructor
  · exact ⟨unmatchedLeft_finite.symm 0, rfl⟩
  · exact ⟨unmatchedRight_finite.symm 0, fun _ => by simp [unmatchedFiniteOccurrenceMatching]⟩

private theorem unmatchedLeft_family_count :
    Nat.card {i : Fin 1 // unmatchedLeftSupport i =
      Cut.support (minusCut 0) (minusCut 1) ∧
      ∃ s t : ℝ, s < t ∧ s ∈ unmatchedLeftSupport i ∧ t ∈ unmatchedLeftSupport i} = 1 := by
  let P (i : Fin 1) := unmatchedLeftSupport i = Cut.support (minusCut 0) (minusCut 1) ∧
    ∃ s t : ℝ, s < t ∧ s ∈ unmatchedLeftSupport i ∧ t ∈ unmatchedLeftSupport i
  have hP (i : Fin 1) : P i := by
    refine ⟨unmatchedLeft_cut_support i, 0, 1 / 2, by norm_num, ?_, ?_⟩
    · norm_num [unmatchedLeftSupport]
    · norm_num [unmatchedLeftSupport]
  exact natCard_subtype_fin P hP

private theorem unmatchedRight_family_count :
    Nat.card {i : Fin 1 // unmatchedRightSupport i =
      Cut.support (plusCut 2) (plusCut 3) ∧
      ∃ s t : ℝ, s < t ∧ s ∈ unmatchedRightSupport i ∧ t ∈ unmatchedRightSupport i} = 1 := by
  let P (i : Fin 1) := unmatchedRightSupport i = Cut.support (plusCut 2) (plusCut 3) ∧
    ∃ s t : ℝ, s < t ∧ s ∈ unmatchedRightSupport i ∧ t ∈ unmatchedRightSupport i
  have hP (i : Fin 1) : P i := by
    refine ⟨unmatchedRight_cut_support i, 5 / 2, 3, by norm_num, ?_, ?_⟩
    · norm_num [unmatchedRightSupport]
    · norm_num [unmatchedRightSupport]
  exact natCard_subtype_fin P hP

private theorem unmatchedLeft_multiplicity :
    unmatchedLeftDiagram.multiplicity (minusCut 0, minusCut 1) = 1 := by
  change moduleExtendedDiagramMultiplicity unmatchedLeft
    (PModule.qTame_of_finiteDimensional unmatchedLeft (fun _ => inferInstance)) _ = 1
  rw [leftBounded_pfd_multiplicity_eq_card_family unmatchedLeft unmatchedLeftSupport
    unmatchedLeftSupport_ordConnected unmatchedLeftSupport_nonempty (Iso.refl _)
    unmatchedLeft_isLeftBounded]
  exact unmatchedLeft_family_count

private theorem unmatchedRight_multiplicity :
    unmatchedRightDiagram.multiplicity (plusCut 2, plusCut 3) = 1 := by
  change moduleExtendedDiagramMultiplicity unmatchedRight
    (PModule.qTame_of_finiteDimensional unmatchedRight (fun _ => inferInstance)) _ = 1
  rw [leftBounded_pfd_multiplicity_eq_card_family unmatchedRight unmatchedRightSupport
    unmatchedRightSupport_ordConnected unmatchedRightSupport_nonempty (Iso.refl _)
    unmatchedRight_isLeftBounded]
  exact unmatchedRight_family_count

private theorem unmatchedFinite_matchingCost_le_one :
    LocallyFiniteDecoratedDiagram.matchingCost unmatchedFiniteOccurrenceMatching ≤ 1 := by
  apply LocallyFiniteDecoratedDiagram.matchingCost_le_of_pointwise_bounds
    unmatchedFiniteOccurrenceMatching 1
  · intro i
    have hp := finiteOccurrenceEquivOfUniformSupport_preserves_cut unmatchedLeft
      unmatchedLeft_isLeftBounded unmatchedLeftSupport unmatchedLeftSupport_ordConnected
      unmatchedLeftSupport_nonempty (Iso.refl _) (minusCut 0, minusCut 1)
      unmatchedLeft_cut_support unmatchedLeft_cut_width i
    rw [unmatchedFiniteOccurrenceMatching]
    norm_num [LocallyFiniteDecoratedDiagram.finitePoint, hp, diagonalCost]
  · intro j
    have hp := finiteOccurrenceEquivOfUniformSupport_preserves_cut unmatchedRight
      unmatchedRight_isLeftBounded unmatchedRightSupport unmatchedRightSupport_ordConnected
      unmatchedRightSupport_nonempty (Iso.refl _) (plusCut 2, plusCut 3)
      unmatchedRight_cut_support unmatchedRight_cut_width j
    have hnone : ∀ i, unmatchedFiniteOccurrenceMatching.finite i ≠ some j := by
      intro i
      simp [unmatchedFiniteOccurrenceMatching]
    rw [ite_eq_right (not_exists.mpr hnone)]
    norm_num [LocallyFiniteDecoratedDiagram.finitePoint, hp, diagonalCost]
  · intro b
    exact (unmatchedLeft_essential_empty b).elim

private theorem unmatchedFinite_termCost_bounds :
    (diagonalCost (unmatchedLeftDiagram.finitePoint (unmatchedLeft_finite.symm 0)) ≤
      LocallyFiniteDecoratedDiagram.matchingCost unmatchedFiniteOccurrenceMatching) ∧
    (diagonalCost (unmatchedRightDiagram.finitePoint (unmatchedRight_finite.symm 0)) ≤
      LocallyFiniteDecoratedDiagram.matchingCost unmatchedFiniteOccurrenceMatching) := by
  constructor
  · apply LocallyFiniteDecoratedDiagram.unmatchedSourceDiagonal_le_matchingCost
      unmatchedFiniteOccurrenceMatching
    simp [unmatchedFiniteOccurrenceMatching]
  · apply LocallyFiniteDecoratedDiagram.unmatchedTargetDiagonal_le_matchingCost
      unmatchedFiniteOccurrenceMatching
    intro i
    simp [unmatchedFiniteOccurrenceMatching]

/-- A cost below radius two for the supplied occurrence matching yields an interleaving. -/
noncomputable def unmatchedFinite_interleaving :
    RealInterleaving 2 unmatchedLeft unmatchedRight := by
  apply realInterleaving_of_occurrenceMatching unmatchedLeft unmatchedRight
    unmatchedLeft_isLeftBounded unmatchedRight_isLeftBounded 2
    unmatchedFiniteOccurrenceMatching
  exact (unmatchedFinite_matchingCost_le_one).trans_lt (by norm_num)

def singletonLeftSupport (i : Fin 3) : Set ℝ :=
  if i.val < 2 then Set.Ico (0 : ℝ) 1 else ({4} : Set ℝ)

theorem singletonLeftSupport_ordConnected (i : Fin 3) :
    (singletonLeftSupport i).OrdConnected := by
  unfold singletonLeftSupport
  split_ifs <;> first | exact Set.ordConnected_Ico | exact Set.ordConnected_singleton

theorem singletonLeftSupport_nonempty (i : Fin 3) :
    (singletonLeftSupport i).Nonempty := by
  unfold singletonLeftSupport
  split_ifs with h
  · exact ⟨0, by simp⟩
  · exact ⟨4, Set.mem_singleton 4⟩

noncomputable def singletonLeft : PModule ℚ ℝ :=
  AlgebraicFamily.familyModule (fun i : Fin 3 =>
    SupportInterval.module (k := ℚ) (singletonLeftSupport i)
      (singletonLeftSupport_ordConnected i))

instance singletonLeft_finiteDimensional (t : ℝ) :
    FiniteDimensional ℚ (singletonLeft.obj t) := by
  change FiniteDimensional ℚ ((AlgebraicFamily.familyModule
    (fun i : Fin 3 => SupportInterval.module (k := ℚ) (singletonLeftSupport i)
      (singletonLeftSupport_ordConnected i))).obj t)
  exact finiteFamily_finiteDimensional singletonLeftSupport singletonLeftSupport_ordConnected t

theorem singletonLeft_isLeftBounded : singletonLeft.IsLeftBounded := by
  change (AlgebraicFamily.familyModule
    (fun i : Fin 3 => SupportInterval.module (k := ℚ) (singletonLeftSupport i)
      (singletonLeftSupport_ordConnected i))).IsLeftBounded
  exact familyModule_isLeftBounded singletonLeftSupport singletonLeftSupport_ordConnected
    (by
      intro i x hx
      by_cases hi : i.val < 2
      · have hx' : x ∈ Set.Ico (0 : ℝ) 1 := by
          simpa [singletonLeftSupport, hi] using hx
        exact (Set.mem_Ico.mp hx').1
      · have hx' : x = 4 := by
          simpa [singletonLeftSupport, hi] using hx
        rw [hx']
        norm_num)

noncomputable abbrev singletonLeftDiagram : LocallyFiniteDecoratedDiagram :=
  canonicalLeftBoundedPfdDiagram singletonLeft

noncomputable abbrev singletonRight : PModule ℚ ℝ := repeatedRight

noncomputable abbrev singletonRightDiagram : LocallyFiniteDecoratedDiagram :=
  canonicalLeftBoundedPfdDiagram singletonRight

private theorem cutSupport_minus_plus (a : ℝ) :
    Cut.support (minusCut a) (plusCut a) = {a} := by
  ext x
  simp [Cut.support, minusCut, plusCut, Set.Ici_inter_Iic, Set.Icc_self]

private noncomputable def singletonLeftScalarFamilyData :
    {σ : Fin 3 ≃ ScalarIndex singletonLeft //
      ∀ i, scalarSupport singletonLeft (σ i) = singletonLeftSupport i} := by
  let h := AlgebraicFamily.exists_equiv_support_of_iso_of_iso singletonLeftSupport
    singletonLeftSupport_ordConnected singletonLeftSupport_nonempty
    (scalarSupport singletonLeft) (scalarSupport_ordConnected singletonLeft)
    (scalarSupport_nonempty singletonLeft) (Iso.refl _)
    (scalarIso singletonLeft).symm
  exact ⟨Classical.choose h, Classical.choose_spec h⟩

private theorem singletonLeft_width_iff (i : Fin 3) :
    i.val < 2 ↔ PositiveScalarWidth singletonLeft (singletonLeftScalarFamilyData.1 i) := by
  change i.val < 2 ↔ ∃ s t : ℝ, s < t ∧
    s ∈ scalarSupport singletonLeft (singletonLeftScalarFamilyData.1 i) ∧
    t ∈ scalarSupport singletonLeft (singletonLeftScalarFamilyData.1 i)
  rw [singletonLeftScalarFamilyData.2 i]
  by_cases hi : i.val < 2
  · constructor
    · intro _
      exact ⟨0, 1 / 2, by norm_num, by simp [singletonLeftSupport, hi],
        by norm_num [singletonLeftSupport, hi]⟩
    · intro _
      exact hi
  · constructor
    · exact fun h => (hi h).elim
    · rintro ⟨s, t, hst, hs, ht⟩
      have hs' : s = 4 := by simpa [singletonLeftSupport, hi] using hs
      have ht' : t = 4 := by simpa [singletonLeftSupport, hi] using ht
      rw [hs', ht'] at hst
      exact False.elim ((lt_irrefl (4 : ℝ)) hst)

private theorem singletonLeft_scalar_cut_pair (i : Fin 3) (hi : i.val < 2) :
    (singletonLeftScalarFamilyData.1 i).1.val = (minusCut 0, minusCut 1) := by
  have hsupp : scalarSupport singletonLeft (singletonLeftScalarFamilyData.1 i) =
      Cut.support (minusCut 0) (minusCut 1) := by
    calc
      scalarSupport singletonLeft (singletonLeftScalarFamilyData.1 i) =
          singletonLeftSupport i := singletonLeftScalarFamilyData.2 i
      _ = Cut.support (minusCut 0) (minusCut 1) := by
        simpa [singletonLeftSupport, hi] using
          (show Set.Ico (0 : ℝ) 1 = Cut.support (minusCut 0) (minusCut 1) by rfl)
  obtain ⟨s, t, hst, hs, _⟩ := (singletonLeft_width_iff i).mp hi
  exact cutPair_eq_of_support_eq hsupp hs

private theorem singletonLeft_scalar_death_finite (i : Fin 3) (hi : i.val < 2) :
    (singletonLeftScalarFamilyData.1 i).1.val.2 ≠ infinityCut := by
  have hcut := singletonLeft_scalar_cut_pair i hi
  have hdeath : (singletonLeftScalarFamilyData.1 i).1.val.2 = minusCut 1 :=
    congrArg Prod.snd hcut
  intro hinf
  exact unmatchedLeft_death_finite (hdeath.symm.trans hinf)

private noncomputable def singletonLeft_finiteFamilyEquiv :
    singletonLeftDiagram.finiteOccurrences ≃ {i : Fin 3 // i.val < 2} := by
  classical
  let σ := singletonLeftScalarFamilyData.1
  let eScalar : FiniteScalarOccurrences singletonLeft ≃ {i : Fin 3 // i.val < 2} :=
    { toFun := fun o => ⟨σ.symm o.1,
        (singletonLeft_width_iff (σ.symm o.1)).mpr (by
          have hindex : σ (σ.symm o.1) = o.1 := σ.apply_symm_apply _
          change PositiveScalarWidth singletonLeft
            (singletonLeftScalarFamilyData.1 (σ.symm o.1))
          change PositiveScalarWidth singletonLeft (σ (σ.symm o.1))
          rw [hindex]
          exact o.2.1)⟩
      invFun := fun i => ⟨σ i.1, (singletonLeft_width_iff i.1).mp i.2,
        singletonLeft_scalar_death_finite i.1 i.2⟩
      left_inv := by
        intro o
        apply Subtype.ext
        exact σ.apply_symm_apply o.1
      right_inv := by
        intro i
        apply Subtype.ext
        exact σ.symm_apply_apply i.1 }
  exact (finiteOccurrenceScalarEquiv singletonLeft singletonLeft_isLeftBounded).trans eScalar

private noncomputable def singletonLeft_finiteEquiv :
    singletonLeftDiagram.finiteOccurrences ≃ Fin 2 := by
  let e : {i : Fin 3 // i.val < 2} ≃ Fin 2 :=
    { toFun := fun i => ⟨i.1.val, i.2⟩
      invFun := fun j => ⟨⟨j.val, by omega⟩, j.isLt⟩
      left_inv := by
        intro i
        apply Subtype.ext
        apply Fin.ext
        rfl
      right_inv := by
        intro j
        apply Fin.ext
        rfl }
  exact singletonLeft_finiteFamilyEquiv.trans e

private theorem singletonLeft_finite_preserves_cut
    (o : singletonLeftDiagram.finiteOccurrences) :
    o.1.1 = (minusCut 0, minusCut 1) := by
  let σ := singletonLeftScalarFamilyData.1
  let token := finiteOccurrenceScalarEquiv singletonLeft singletonLeft_isLeftBounded o
  let i : {i : Fin 3 // i.val < 2} :=
    ⟨σ.symm token.1, (singletonLeft_width_iff (σ.symm token.1)).mpr (by
      have hindex : σ (σ.symm token.1) = token.1 := σ.apply_symm_apply _
      change PositiveScalarWidth singletonLeft
        (singletonLeftScalarFamilyData.1 (σ.symm token.1))
      change PositiveScalarWidth singletonLeft (σ (σ.symm token.1))
      rw [hindex]
      exact token.2.1)⟩
  have hindex : σ i.1 = token.1 := σ.apply_symm_apply token.1
  calc
    o.1.1 = token.1.1.val :=
      (finiteOccurrenceScalarEquiv_preserves_cuts singletonLeft singletonLeft_isLeftBounded o).symm
    _ = (σ i.1).1.val := by rw [hindex]
    _ = (minusCut 0, minusCut 1) := singletonLeft_scalar_cut_pair i.1 i.2

private noncomputable def singletonLeft_essentialEmpty :
    singletonLeftDiagram.essentialOccurrences ≃ Empty := by
  classical
  let σ := singletonLeftScalarFamilyData.1
  have hEmpty : IsEmpty (EssentialScalarOccurrences singletonLeft) := ⟨fun o => by
    let i := σ.symm o.1
    have hindex : σ i = o.1 := σ.apply_symm_apply o.1
    have hwidth : PositiveScalarWidth singletonLeft
        (singletonLeftScalarFamilyData.1 i) := by
      change PositiveScalarWidth singletonLeft (σ i)
      rw [hindex]
      exact o.2.1
    have hi : i.val < 2 := (singletonLeft_width_iff i).mpr hwidth
    have hdeath : (σ i).1.val.2 = infinityCut := by
      rw [hindex]
      exact o.2.2
    exact singletonLeft_scalar_death_finite i hi hdeath⟩
  let eScalar : EssentialScalarOccurrences singletonLeft ≃ Empty :=
    { toFun := fun o => False.elim (hEmpty.false o)
      invFun := Empty.elim
      left_inv := fun o => False.elim (hEmpty.false o)
      right_inv := by intro x; cases x }
  exact (essentialOccurrenceScalarEquiv singletonLeft singletonLeft_isLeftBounded).trans eScalar

private noncomputable def repeatedRight_finiteEquiv :
    repeatedRightDiagram.finiteOccurrences ≃ Fin 2 :=
  finiteOccurrenceEquivOfUniformSupport repeatedRight repeatedLeft_isLeftBounded
    repeatedSupport repeatedSupport_ordConnected repeatedSupport_nonempty (Iso.refl _)
    (minusCut 0, minusCut 1) repeated_cut_support repeated_cut_width unmatchedLeft_death_finite

private noncomputable def repeatedRight_essentialEmpty :
    repeatedRightDiagram.essentialOccurrences ≃ Empty :=
  essentialOccurrenceEquivOfUniformFiniteSupport repeatedRight repeatedLeft_isLeftBounded
    repeatedSupport repeatedSupport_ordConnected repeatedSupport_nonempty (Iso.refl _)
    (minusCut 0, minusCut 1) repeated_cut_support repeated_cut_width unmatchedLeft_death_finite

/-- The supplied matching pairs both repeated canonical tokens and leaves only the
one-point summand outside the occurrence diagram. -/
noncomputable def repeatedSingletonOccurrenceMatching :
    OccurrenceMatching singletonLeftDiagram.finiteOccurrences repeatedRightDiagram.finiteOccurrences
      singletonLeftDiagram.essentialOccurrences repeatedRightDiagram.essentialOccurrences where
  finite := fun i => some (repeatedRight_finiteEquiv.symm (singletonLeft_finiteEquiv i))
  finite_injective := by
    intro i i' j h h'
    have hR : repeatedRight_finiteEquiv.symm (singletonLeft_finiteEquiv i) =
        repeatedRight_finiteEquiv.symm (singletonLeft_finiteEquiv i') :=
      (Option.some.inj h).trans (Option.some.inj h').symm
    exact singletonLeft_finiteEquiv.injective (repeatedRight_finiteEquiv.symm.injective hR)
  essential := singletonLeft_essentialEmpty.trans repeatedRight_essentialEmpty.symm

/-- Every finite token on either side is paired by the named occurrence matching. -/
theorem repeatedSingleton_tokens_matched :
    (∀ i, ∃ j, repeatedSingletonOccurrenceMatching.finite i = some j) ∧
    (∀ j, ∃ i, repeatedSingletonOccurrenceMatching.finite i = some j) := by
  constructor
  · intro i
    exact ⟨repeatedRight_finiteEquiv.symm (singletonLeft_finiteEquiv i), rfl⟩
  · intro j
    refine ⟨singletonLeft_finiteEquiv.symm (repeatedRight_finiteEquiv j), ?_⟩
    simp [repeatedSingletonOccurrenceMatching]

private theorem repeatedSingleton_matchingCost_le_zero :
    LocallyFiniteDecoratedDiagram.matchingCost repeatedSingletonOccurrenceMatching ≤ 0 := by
  apply LocallyFiniteDecoratedDiagram.matchingCost_le_of_pointwise_bounds
    repeatedSingletonOccurrenceMatching 0
  · intro i
    let j := repeatedRight_finiteEquiv.symm (singletonLeft_finiteEquiv i)
    have hs := singletonLeft_finite_preserves_cut i
    have ht := finiteOccurrenceEquivOfUniformSupport_preserves_cut repeatedRight
      repeatedLeft_isLeftBounded repeatedSupport repeatedSupport_ordConnected
      repeatedSupport_nonempty (Iso.refl _) (minusCut 0, minusCut 1)
      repeated_cut_support repeated_cut_width j
    have hsb : cutEndpoint i.1.1.1 = 0 := by
      simpa [cutEndpoint_minusCut] using congrArg
        (fun p : Cut ℝ × Cut ℝ => cutEndpoint p.1) hs
    have hsd : cutEndpoint i.1.1.2 = 1 := by
      simpa [cutEndpoint_minusCut] using congrArg
        (fun p : Cut ℝ × Cut ℝ => cutEndpoint p.2) hs
    have htb : cutEndpoint j.1.1.1 = 0 := by
      simpa [cutEndpoint_minusCut] using congrArg
        (fun p : Cut ℝ × Cut ℝ => cutEndpoint p.1) ht
    have htd : cutEndpoint j.1.1.2 = 1 := by
      simpa [cutEndpoint_minusCut] using congrArg
        (fun p : Cut ℝ × Cut ℝ => cutEndpoint p.2) ht
    change finitePairCost (singletonLeftDiagram.finitePoint i)
      (repeatedRightDiagram.finitePoint j) ≤ 0
    simp [finitePairCost, LocallyFiniteDecoratedDiagram.finitePoint, hsb, hsd, htb, htd]
  · intro j
    obtain ⟨i, hmatched⟩ := repeatedSingleton_tokens_matched.2 j
    have hpred : ∃ x, repeatedSingletonOccurrenceMatching.finite x = some j := ⟨i, hmatched⟩
    simp only [if_pos hpred]
    exact le_rfl
  · intro b
    exact (singletonLeft_essentialEmpty b).elim

/-- The public occurrence theorem gives a same-radius interleaving for the actual module
with its one-point summand and the module with the same two repeated bars. -/
noncomputable def repeatedSingleton_interleaving :
    RealInterleaving 1 singletonLeft repeatedRight := by
  apply realInterleaving_of_occurrenceMatching singletonLeft repeatedRight
    singletonLeft_isLeftBounded repeatedLeft_isLeftBounded 1
    repeatedSingletonOccurrenceMatching
  exact repeatedSingleton_matchingCost_le_zero.trans_lt (by norm_num)

/-- The one-point summand at four is counted with multiplicity zero in the canonical diagram. -/
theorem singletonSummand_multiplicity_zero :
    singletonLeftDiagram.multiplicity (minusCut 4, plusCut 4) = 0 := by
  change moduleExtendedDiagramMultiplicity singletonLeft
    (PModule.qTame_of_finiteDimensional singletonLeft (fun _ => inferInstance)) _ = 0
  rw [leftBounded_pfd_multiplicity_eq_card_family singletonLeft singletonLeftSupport
    singletonLeftSupport_ordConnected singletonLeftSupport_nonempty (Iso.refl _)
    singletonLeft_isLeftBounded, cutSupport_minus_plus]
  have hEmpty : IsEmpty {i : Fin 3 // singletonLeftSupport i = {4} ∧
      ∃ s t : ℝ, s < t ∧ s ∈ singletonLeftSupport i ∧ t ∈ singletonLeftSupport i} :=
    ⟨fun ⟨i, hi, s, t, hst, hs, ht⟩ => by
      rw [hi] at hs ht
      have hs' : s = 4 := Set.mem_singleton_iff.mp hs
      have ht' : t = 4 := Set.mem_singleton_iff.mp ht
      rw [hs', ht'] at hst
      exact (lt_irrefl 4 hst)⟩
  exact Nat.card_eq_zero.mpr (Or.inl hEmpty)

/-- The bottleneck capstone applies to the actual canonical diagrams of the two modules. -/
theorem repeatedAndSingleton_capstone :
    realInterleavingDistance singletonLeft singletonRight ≤
      LocallyFiniteDecoratedDiagram.bottleneck singletonLeftDiagram singletonRightDiagram := by
  exact realInterleavingDistance_le_bottleneck_of_leftBounded_pfd singletonLeft singletonRight
    singletonLeft_isLeftBounded repeatedLeft_isLeftBounded

def essentialClosedSupport (_ : Fin 1) : Set ℝ := Set.Ici (6 : ℝ)

theorem essentialClosedSupport_ordConnected (i : Fin 1) :
    (essentialClosedSupport i).OrdConnected := Set.ordConnected_Ici

theorem essentialClosedSupport_nonempty (i : Fin 1) :
    (essentialClosedSupport i).Nonempty := ⟨6, by simp [essentialClosedSupport]⟩

noncomputable def essentialClosedBirth : PModule ℚ ℝ :=
  AlgebraicFamily.familyModule (fun i : Fin 1 =>
    SupportInterval.module (k := ℚ) (essentialClosedSupport i)
      (essentialClosedSupport_ordConnected i))

instance essentialClosedBirth_finiteDimensional (t : ℝ) :
    FiniteDimensional ℚ (essentialClosedBirth.obj t) := by
  change FiniteDimensional ℚ ((AlgebraicFamily.familyModule
    (fun i : Fin 1 => SupportInterval.module (k := ℚ) (essentialClosedSupport i)
      (essentialClosedSupport_ordConnected i))).obj t)
  exact finiteFamily_finiteDimensional essentialClosedSupport essentialClosedSupport_ordConnected t

theorem essentialClosedBirth_isLeftBounded : essentialClosedBirth.IsLeftBounded := by
  change (AlgebraicFamily.familyModule
    (fun i : Fin 1 => SupportInterval.module (k := ℚ) (essentialClosedSupport i)
      (essentialClosedSupport_ordConnected i))).IsLeftBounded
  exact familyModule_isLeftBounded essentialClosedSupport essentialClosedSupport_ordConnected
    (fun _ _ hx => le_trans (by norm_num) (Set.mem_Ici.mp hx))

noncomputable abbrev essentialClosedBirthDiagram : LocallyFiniteDecoratedDiagram :=
  canonicalLeftBoundedPfdDiagram essentialClosedBirth

def essentialOpenSupport (_ : Fin 1) : Set ℝ := Set.Ioi (6 : ℝ)

theorem essentialOpenSupport_ordConnected (i : Fin 1) :
    (essentialOpenSupport i).OrdConnected := Set.ordConnected_Ioi

theorem essentialOpenSupport_nonempty (i : Fin 1) :
    (essentialOpenSupport i).Nonempty := ⟨7, by norm_num [essentialOpenSupport]⟩

noncomputable def essentialOpenBirth : PModule ℚ ℝ :=
  AlgebraicFamily.familyModule (fun i : Fin 1 =>
    SupportInterval.module (k := ℚ) (essentialOpenSupport i)
      (essentialOpenSupport_ordConnected i))

instance essentialOpenBirth_finiteDimensional (t : ℝ) :
    FiniteDimensional ℚ (essentialOpenBirth.obj t) := by
  change FiniteDimensional ℚ ((AlgebraicFamily.familyModule
    (fun i : Fin 1 => SupportInterval.module (k := ℚ) (essentialOpenSupport i)
      (essentialOpenSupport_ordConnected i))).obj t)
  exact finiteFamily_finiteDimensional essentialOpenSupport essentialOpenSupport_ordConnected t

theorem essentialOpenBirth_isLeftBounded : essentialOpenBirth.IsLeftBounded := by
  change (AlgebraicFamily.familyModule
    (fun i : Fin 1 => SupportInterval.module (k := ℚ) (essentialOpenSupport i)
      (essentialOpenSupport_ordConnected i))).IsLeftBounded
  exact familyModule_isLeftBounded essentialOpenSupport essentialOpenSupport_ordConnected
    (fun _ _ hx => le_trans (by norm_num) (Set.mem_Ioi.mp hx).le)

noncomputable abbrev essentialOpenBirthDiagram : LocallyFiniteDecoratedDiagram :=
  canonicalLeftBoundedPfdDiagram essentialOpenBirth

private theorem essentialClosed_cut_support (i : Fin 1) :
    essentialClosedSupport i = Cut.support (minusCut 6) infinityCut := by
  ext x
  constructor
  · intro hx
    exact ⟨hx, mem_lower_infinityCut x⟩
  · intro hx
    exact hx.1

private theorem essentialOpen_cut_support (i : Fin 1) :
    essentialOpenSupport i = Cut.support (plusCut 6) infinityCut := by
  ext x
  constructor
  · intro hx
    exact ⟨hx, mem_lower_infinityCut x⟩
  · intro hx
    exact hx.1

private theorem essentialClosed_cut_width :
    ∃ s t : ℝ, s < t ∧ s ∈ Cut.support (minusCut 6) infinityCut ∧
      t ∈ Cut.support (minusCut 6) infinityCut :=
  ⟨6, 7, by norm_num, ⟨by norm_num [minusCut], mem_lower_infinityCut 6⟩,
    ⟨by norm_num [minusCut], mem_lower_infinityCut 7⟩⟩

private theorem essentialOpen_cut_width :
    ∃ s t : ℝ, s < t ∧ s ∈ Cut.support (plusCut 6) infinityCut ∧
      t ∈ Cut.support (plusCut 6) infinityCut :=
  ⟨13 / 2, 7, by norm_num,
    ⟨by norm_num [plusCut], mem_lower_infinityCut _⟩,
    ⟨by norm_num [plusCut], mem_lower_infinityCut 7⟩⟩

private theorem essentialClosed_family_count :
    Nat.card {i : Fin 1 // essentialClosedSupport i =
      Cut.support (minusCut 6) infinityCut ∧
      ∃ s t : ℝ, s < t ∧ s ∈ essentialClosedSupport i ∧ t ∈ essentialClosedSupport i} = 1 := by
  let P (i : Fin 1) := essentialClosedSupport i = Cut.support (minusCut 6) infinityCut ∧
    ∃ s t : ℝ, s < t ∧ s ∈ essentialClosedSupport i ∧ t ∈ essentialClosedSupport i
  have hP (i : Fin 1) : P i := by
    refine ⟨essentialClosed_cut_support i, 6, 7, by norm_num, ?_, ?_⟩
    · norm_num [essentialClosedSupport]
    · norm_num [essentialClosedSupport]
  exact natCard_subtype_fin P hP

private theorem essentialOpen_family_count :
    Nat.card {i : Fin 1 // essentialOpenSupport i =
      Cut.support (plusCut 6) infinityCut ∧
      ∃ s t : ℝ, s < t ∧ s ∈ essentialOpenSupport i ∧ t ∈ essentialOpenSupport i} = 1 := by
  let P (i : Fin 1) := essentialOpenSupport i = Cut.support (plusCut 6) infinityCut ∧
    ∃ s t : ℝ, s < t ∧ s ∈ essentialOpenSupport i ∧ t ∈ essentialOpenSupport i
  have hP (i : Fin 1) : P i := by
    refine ⟨essentialOpen_cut_support i, 13 / 2, 7, by norm_num, ?_, ?_⟩
    · norm_num [essentialOpenSupport]
    · norm_num [essentialOpenSupport]
  exact natCard_subtype_fin P hP

private noncomputable def essentialClosed_tokens :
    essentialClosedBirthDiagram.essentialOccurrences ≃ Fin 1 :=
  essentialOccurrenceEquivOfUniformSupport essentialClosedBirth
    essentialClosedBirth_isLeftBounded essentialClosedSupport
    essentialClosedSupport_ordConnected essentialClosedSupport_nonempty (Iso.refl _)
    (minusCut 6) essentialClosed_cut_support essentialClosed_cut_width

private noncomputable def essentialOpen_tokens :
    essentialOpenBirthDiagram.essentialOccurrences ≃ Fin 1 :=
  essentialOccurrenceEquivOfUniformSupport essentialOpenBirth
    essentialOpenBirth_isLeftBounded essentialOpenSupport essentialOpenSupport_ordConnected
    essentialOpenSupport_nonempty (Iso.refl _) (plusCut 6) essentialOpen_cut_support
    essentialOpen_cut_width

private noncomputable def essentialClosed_finite_empty :
    essentialClosedBirthDiagram.finiteOccurrences ≃ Empty :=
  finiteOccurrenceEquivOfUniformEssentialSupport essentialClosedBirth
    essentialClosedBirth_isLeftBounded essentialClosedSupport
    essentialClosedSupport_ordConnected essentialClosedSupport_nonempty (Iso.refl _)
    (minusCut 6) essentialClosed_cut_support essentialClosed_cut_width

private noncomputable def essentialOpen_finite_empty :
    essentialOpenBirthDiagram.finiteOccurrences ≃ Empty :=
  finiteOccurrenceEquivOfUniformEssentialSupport essentialOpenBirth
    essentialOpenBirth_isLeftBounded essentialOpenSupport essentialOpenSupport_ordConnected
    essentialOpenSupport_nonempty (Iso.refl _) (plusCut 6) essentialOpen_cut_support
    essentialOpen_cut_width

/-- The finite-birth essential intervals have their stated canonical multiplicities. -/
theorem finiteBirthEssential_multiplicity :
    essentialClosedBirthDiagram.multiplicity (minusCut 6, infinityCut) = 1 ∧
    essentialOpenBirthDiagram.multiplicity (plusCut 6, infinityCut) = 1 := by
  constructor
  · change moduleExtendedDiagramMultiplicity essentialClosedBirth
      (PModule.qTame_of_finiteDimensional essentialClosedBirth (fun _ => inferInstance)) _ = 1
    rw [leftBounded_pfd_multiplicity_eq_card_family essentialClosedBirth essentialClosedSupport
      essentialClosedSupport_ordConnected essentialClosedSupport_nonempty (Iso.refl _)
      essentialClosedBirth_isLeftBounded]
    exact essentialClosed_family_count
  · change moduleExtendedDiagramMultiplicity essentialOpenBirth
      (PModule.qTame_of_finiteDimensional essentialOpenBirth (fun _ => inferInstance)) _ = 1
    rw [leftBounded_pfd_multiplicity_eq_card_family essentialOpenBirth essentialOpenSupport
      essentialOpenSupport_ordConnected essentialOpenSupport_nonempty (Iso.refl _)
      essentialOpenBirth_isLeftBounded]
    exact essentialOpen_family_count

/-- The essential matching is the bijection between the two canonical ray occurrences. -/
noncomputable def finiteBirthEssentialOccurrenceMatching :
    OccurrenceMatching essentialClosedBirthDiagram.finiteOccurrences
      essentialOpenBirthDiagram.finiteOccurrences
      essentialClosedBirthDiagram.essentialOccurrences
      essentialOpenBirthDiagram.essentialOccurrences where
  finite := fun i => (essentialClosed_finite_empty i).elim
  finite_injective := by intro i i' j h; exact (essentialClosed_finite_empty i).elim
  essential := essentialClosed_tokens.trans essentialOpen_tokens.symm

private theorem finiteBirthEssential_matchingCost_zero :
    LocallyFiniteDecoratedDiagram.matchingCost finiteBirthEssentialOccurrenceMatching = 0 := by
  have hle : LocallyFiniteDecoratedDiagram.matchingCost
      finiteBirthEssentialOccurrenceMatching ≤ 0 := by
    apply LocallyFiniteDecoratedDiagram.matchingCost_le_of_pointwise_bounds
      finiteBirthEssentialOccurrenceMatching 0
    · intro i
      exact (essentialClosed_finite_empty i).elim
    · intro j
      exact (essentialOpen_finite_empty j).elim
    · intro b
      have hb₁ := essentialOccurrenceEquivOfUniformSupport_preserves_birth
        essentialClosedBirth essentialClosedBirth_isLeftBounded essentialClosedSupport
        essentialClosedSupport_ordConnected essentialClosedSupport_nonempty (Iso.refl _)
        (minusCut 6) essentialClosed_cut_support essentialClosed_cut_width b
      have hb₂ := essentialOccurrenceEquivOfUniformSupport_preserves_birth
        essentialOpenBirth essentialOpenBirth_isLeftBounded essentialOpenSupport
        essentialOpenSupport_ordConnected essentialOpenSupport_nonempty (Iso.refl _)
        (plusCut 6) essentialOpen_cut_support essentialOpen_cut_width
        (finiteBirthEssentialOccurrenceMatching.essential b)
      change ENNReal.ofReal |cutEndpoint b.1.1 -
        cutEndpoint (finiteBirthEssentialOccurrenceMatching.essential b).1.1| ≤ 0
      rw [hb₁, hb₂, cutEndpoint_minusCut, cutEndpoint_plusCut]
      simp
  exact le_antisymm hle bot_le

/-- Every positive radius admits an interleaving from the public occurrence-matching theorem. -/
noncomputable def finiteBirthEssential_interleaving (ε : ℝ≥0) (hε : 0 < ε) :
    RealInterleaving ε essentialClosedBirth essentialOpenBirth := by
  apply realInterleaving_of_occurrenceMatching essentialClosedBirth essentialOpenBirth
    essentialClosedBirth_isLeftBounded essentialOpenBirth_isLeftBounded ε
    finiteBirthEssentialOccurrenceMatching
  rw [finiteBirthEssential_matchingCost_zero]
  exact ENNReal.coe_pos.mpr hε

end TDA.Persistence.LeftBoundedPfdInterleavingAcceptanceExamples
