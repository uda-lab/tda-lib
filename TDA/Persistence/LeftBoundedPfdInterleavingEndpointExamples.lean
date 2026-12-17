import TDA.Persistence.LeftBoundedFamilyMultiplicity
import TDA.Persistence.LeftBoundedPfdInterleaving
import TDA.Persistence.LeftBoundedPfdInterleavingOccurrenceExamples
import TDA.Persistence.FiniteObservation
import TDA.Persistence.LocallyFiniteMatchingCostUpperBound

/-!
# Endpoint-decoration canonical-diagram fixture
-/

set_option autoImplicit false

namespace TDA.Persistence.LeftBoundedPfdInterleavingEndpointExamples

open CategoryTheory RectangleMeasure
open TDA.Persistence.LeftBoundedPfdInterleavingOccurrenceExamples
open scoped NNReal ENNReal

def closedUnitSupport (_ : Fin 1) : Set ℝ := Set.Icc 0 1

theorem closedUnitSupport_ordConnected (i : Fin 1) :
    (closedUnitSupport i).OrdConnected := Set.ordConnected_Icc

private theorem closedUnitSupport_nonempty (i : Fin 1) :
    (closedUnitSupport i).Nonempty := ⟨0, by simp [closedUnitSupport]⟩

def rightOpenUnitSupport (_ : Fin 1) : Set ℝ := Set.Ioc 0 1

theorem rightOpenUnitSupport_ordConnected (i : Fin 1) :
    (rightOpenUnitSupport i).OrdConnected := Set.ordConnected_Ioc

private theorem rightOpenUnitSupport_nonempty (i : Fin 1) :
    (rightOpenUnitSupport i).Nonempty := ⟨1, by simp [rightOpenUnitSupport]⟩

noncomputable def closedUnitInterval : PModule ℚ ℝ :=
  AlgebraicFamily.familyModule (fun i : Fin 1 =>
    SupportInterval.module (k := ℚ) (closedUnitSupport i) (closedUnitSupport_ordConnected i))

noncomputable def rightOpenUnitInterval : PModule ℚ ℝ :=
  AlgebraicFamily.familyModule (fun i : Fin 1 =>
    SupportInterval.module (k := ℚ) (rightOpenUnitSupport i)
      (rightOpenUnitSupport_ordConnected i))

private theorem finiteFamily_finiteDimensional {J : Type} [Fintype J]
    (S : J → Set ℝ) (hS : ∀ j, (S j).OrdConnected) (t : ℝ) :
    FiniteDimensional ℚ ((AlgebraicFamily.familyModule
      (fun j => SupportInterval.module (k := ℚ) (S j) (hS j))).obj t) :=
  FiniteObservation.locallyFinite_family_finiteDimensional S hS
    (fun _ => Set.toFinite _) t

instance closedUnitInterval_finiteDimensional (t : ℝ) :
    FiniteDimensional ℚ (closedUnitInterval.obj t) := by
  change FiniteDimensional ℚ ((AlgebraicFamily.familyModule
    (fun i : Fin 1 => SupportInterval.module (k := ℚ) (closedUnitSupport i)
      (closedUnitSupport_ordConnected i))).obj t)
  exact finiteFamily_finiteDimensional closedUnitSupport closedUnitSupport_ordConnected t

instance rightOpenUnitInterval_finiteDimensional (t : ℝ) :
    FiniteDimensional ℚ (rightOpenUnitInterval.obj t) := by
  change FiniteDimensional ℚ ((AlgebraicFamily.familyModule
    (fun i : Fin 1 => SupportInterval.module (k := ℚ) (rightOpenUnitSupport i)
      (rightOpenUnitSupport_ordConnected i))).obj t)
  exact finiteFamily_finiteDimensional rightOpenUnitSupport rightOpenUnitSupport_ordConnected t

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

private theorem closedUnitInterval_isLeftBounded : closedUnitInterval.IsLeftBounded := by
  change (AlgebraicFamily.familyModule (fun i : Fin 1 =>
    SupportInterval.module (k := ℚ) (closedUnitSupport i)
      (closedUnitSupport_ordConnected i))).IsLeftBounded
  exact familyModule_isLeftBounded closedUnitSupport closedUnitSupport_ordConnected
    (fun _ _ hx => (Set.mem_Icc.mp hx).1)

private theorem rightOpenUnitInterval_isLeftBounded : rightOpenUnitInterval.IsLeftBounded := by
  change (AlgebraicFamily.familyModule (fun i : Fin 1 =>
    SupportInterval.module (k := ℚ) (rightOpenUnitSupport i)
      (rightOpenUnitSupport_ordConnected i))).IsLeftBounded
  exact familyModule_isLeftBounded rightOpenUnitSupport rightOpenUnitSupport_ordConnected
    (fun _ _ hx => le_of_lt (Set.mem_Ioc.mp hx).1)

noncomputable abbrev closedUnitIntervalDiagram : LocallyFiniteDecoratedDiagram :=
  canonicalLeftBoundedPfdDiagram closedUnitInterval

noncomputable abbrev rightOpenUnitIntervalDiagram : LocallyFiniteDecoratedDiagram :=
  canonicalLeftBoundedPfdDiagram rightOpenUnitInterval

private theorem closedUnit_cut_support (i : Fin 1) :
    closedUnitSupport i = Cut.support (minusCut 0) (plusCut 1) := rfl

private theorem rightOpenUnit_cut_support (i : Fin 1) :
    rightOpenUnitSupport i = Cut.support (plusCut 0) (plusCut 1) := rfl

private theorem closedUnit_cut_width :
    ∃ s t : ℝ, s < t ∧ s ∈ Cut.support (minusCut 0) (plusCut 1) ∧
      t ∈ Cut.support (minusCut 0) (plusCut 1) :=
  ⟨0, 1 / 2, by norm_num, by norm_num [Cut.support, minusCut, plusCut],
    by norm_num [Cut.support, minusCut, plusCut]⟩

private theorem rightOpenUnit_cut_width :
    ∃ s t : ℝ, s < t ∧ s ∈ Cut.support (plusCut 0) (plusCut 1) ∧
      t ∈ Cut.support (plusCut 0) (plusCut 1) :=
  ⟨1 / 2, 1, by norm_num, by norm_num [Cut.support, plusCut],
    by norm_num [Cut.support, plusCut]⟩

private theorem endpoint_death_finite : plusCut (1 : ℝ) ≠ infinityCut := by
  intro h
  have hm : plusCut (1 : ℝ) ∈ cutCell 0 2 := by norm_num [cutCell, plusCut]
  exact infinityCut_not_mem_cutCell 0 2 (h ▸ hm)

private noncomputable def closedUnit_finite :
    closedUnitIntervalDiagram.finiteOccurrences ≃ Fin 1 :=
  finiteOccurrenceEquivOfUniformSupport closedUnitInterval closedUnitInterval_isLeftBounded
    closedUnitSupport closedUnitSupport_ordConnected closedUnitSupport_nonempty (Iso.refl _)
    (minusCut 0, plusCut 1) closedUnit_cut_support closedUnit_cut_width endpoint_death_finite

private noncomputable def rightOpenUnit_finite :
    rightOpenUnitIntervalDiagram.finiteOccurrences ≃ Fin 1 :=
  finiteOccurrenceEquivOfUniformSupport rightOpenUnitInterval rightOpenUnitInterval_isLeftBounded
    rightOpenUnitSupport rightOpenUnitSupport_ordConnected rightOpenUnitSupport_nonempty
    (Iso.refl _) (plusCut 0, plusCut 1) rightOpenUnit_cut_support rightOpenUnit_cut_width
    endpoint_death_finite

private noncomputable def closedUnit_essential_empty :
    closedUnitIntervalDiagram.essentialOccurrences ≃ Empty :=
  essentialOccurrenceEquivOfUniformFiniteSupport closedUnitInterval
    closedUnitInterval_isLeftBounded closedUnitSupport closedUnitSupport_ordConnected
    closedUnitSupport_nonempty (Iso.refl _) (minusCut 0, plusCut 1)
    closedUnit_cut_support closedUnit_cut_width endpoint_death_finite

private noncomputable def rightOpenUnit_essential_empty :
    rightOpenUnitIntervalDiagram.essentialOccurrences ≃ Empty :=
  essentialOccurrenceEquivOfUniformFiniteSupport rightOpenUnitInterval
    rightOpenUnitInterval_isLeftBounded rightOpenUnitSupport rightOpenUnitSupport_ordConnected
    rightOpenUnitSupport_nonempty (Iso.refl _) (plusCut 0, plusCut 1)
    rightOpenUnit_cut_support rightOpenUnit_cut_width endpoint_death_finite

noncomputable def endpointDecorationMatching :
    OccurrenceMatching closedUnitIntervalDiagram.finiteOccurrences
      rightOpenUnitIntervalDiagram.finiteOccurrences
      closedUnitIntervalDiagram.essentialOccurrences
      rightOpenUnitIntervalDiagram.essentialOccurrences where
  finite := fun i => some (rightOpenUnit_finite.symm (closedUnit_finite i))
  finite_injective := by
    intro i i' j h h'
    have htokens := (Option.some.inj h).trans (Option.some.inj h').symm
    have hindices := rightOpenUnit_finite.symm.injective htokens
    exact closedUnit_finite.injective hindices
  essential := closedUnit_essential_empty.trans rightOpenUnit_essential_empty.symm

private theorem natCard_subtype_fin {n : ℕ} (P : Fin n → Prop) (hP : ∀ i, P i) :
    Nat.card {i : Fin n // P i} = n := by
  let e : {i : Fin n // P i} ≃ Fin n :=
    (Equiv.subtypeEquivRight fun i => ⟨fun _ => trivial, fun _ => hP i⟩).trans
      (Equiv.subtypeUnivEquiv fun _ : Fin n => trivial)
  exact (Nat.card_congr e).trans (by simp)

/-- Both actual endpoint-decorated bars have canonical multiplicity one. -/
theorem endpointDecoration_multiplicity :
    closedUnitIntervalDiagram.multiplicity (minusCut 0, plusCut 1) = 1 ∧
    rightOpenUnitIntervalDiagram.multiplicity (plusCut 0, plusCut 1) = 1 := by
  constructor
  · change moduleExtendedDiagramMultiplicity closedUnitInterval
      (PModule.qTame_of_finiteDimensional closedUnitInterval (fun _ => inferInstance)) _ = 1
    rw [leftBounded_pfd_multiplicity_eq_card_family closedUnitInterval closedUnitSupport
      closedUnitSupport_ordConnected closedUnitSupport_nonempty (Iso.refl _)
      closedUnitInterval_isLeftBounded]
    apply natCard_subtype_fin
    intro i
    refine ⟨closedUnit_cut_support i, 0, 1 / 2, by norm_num, ?_, ?_⟩
    · norm_num [closedUnitSupport]
    · norm_num [closedUnitSupport]
  · change moduleExtendedDiagramMultiplicity rightOpenUnitInterval
      (PModule.qTame_of_finiteDimensional rightOpenUnitInterval (fun _ => inferInstance)) _ = 1
    rw [leftBounded_pfd_multiplicity_eq_card_family rightOpenUnitInterval rightOpenUnitSupport
      rightOpenUnitSupport_ordConnected rightOpenUnitSupport_nonempty (Iso.refl _)
      rightOpenUnitInterval_isLeftBounded]
    apply natCard_subtype_fin
    intro i
    refine ⟨rightOpenUnit_cut_support i, 1 / 2, 1, by norm_num, ?_, ?_⟩
    · norm_num [rightOpenUnitSupport]
    · norm_num [rightOpenUnitSupport]

private theorem endpointDecoration_matchingCost_le_zero :
    LocallyFiniteDecoratedDiagram.matchingCost endpointDecorationMatching ≤ 0 := by
  apply LocallyFiniteDecoratedDiagram.matchingCost_le_of_pointwise_bounds
    endpointDecorationMatching 0
  · intro i
    let j := rightOpenUnit_finite.symm (closedUnit_finite i)
    have hs := finiteOccurrenceEquivOfUniformSupport_preserves_cut closedUnitInterval
      closedUnitInterval_isLeftBounded closedUnitSupport closedUnitSupport_ordConnected
      closedUnitSupport_nonempty (Iso.refl _) (minusCut 0, plusCut 1)
      closedUnit_cut_support closedUnit_cut_width i
    have ht := finiteOccurrenceEquivOfUniformSupport_preserves_cut rightOpenUnitInterval
      rightOpenUnitInterval_isLeftBounded rightOpenUnitSupport rightOpenUnitSupport_ordConnected
      rightOpenUnitSupport_nonempty (Iso.refl _) (plusCut 0, plusCut 1)
      rightOpenUnit_cut_support rightOpenUnit_cut_width j
    have hsb : cutEndpoint i.1.1.1 = 0 := by
      simpa [cutEndpoint_minusCut] using
        congrArg (fun p : Cut ℝ × Cut ℝ => cutEndpoint p.1) hs
    have hsd : cutEndpoint i.1.1.2 = 1 := by
      simpa [cutEndpoint_plusCut] using
        congrArg (fun p : Cut ℝ × Cut ℝ => cutEndpoint p.2) hs
    have htb : cutEndpoint j.1.1.1 = 0 := by
      simpa [cutEndpoint_plusCut] using
        congrArg (fun p : Cut ℝ × Cut ℝ => cutEndpoint p.1) ht
    have htd : cutEndpoint j.1.1.2 = 1 := by
      simpa [cutEndpoint_plusCut] using
        congrArg (fun p : Cut ℝ × Cut ℝ => cutEndpoint p.2) ht
    rw [endpointDecorationMatching]
    change finitePairCost (closedUnitIntervalDiagram.finitePoint i)
      (rightOpenUnitIntervalDiagram.finitePoint j) ≤ 0
    simp [finitePairCost, LocallyFiniteDecoratedDiagram.finitePoint, hsb, hsd, htb, htd]
  · intro j
    have hmatched : ∃ i, endpointDecorationMatching.finite i = some j := by
      refine ⟨closedUnit_finite.symm (rightOpenUnit_finite j), ?_⟩
      simp [endpointDecorationMatching]
    simp [hmatched]
  · intro b
    exact (closedUnit_essential_empty b).elim

private theorem endpointDecoration_matchingCost_zero :
    LocallyFiniteDecoratedDiagram.matchingCost endpointDecorationMatching = 0 :=
  le_antisymm endpointDecoration_matchingCost_le_zero bot_le

/-- The actual occurrence matching has zero cost. -/
theorem endpointDecorationMatching_cost :
    LocallyFiniteDecoratedDiagram.matchingCost endpointDecorationMatching = 0 :=
  endpointDecoration_matchingCost_zero

/-- The canonical bottleneck distance is zero for these two endpoint decorations. -/
theorem endpointDecoration_bottleneck_zero :
    LocallyFiniteDecoratedDiagram.bottleneck
      closedUnitIntervalDiagram rightOpenUnitIntervalDiagram = 0 := by
  apply le_antisymm
  · change (⨅ μ : OccurrenceMatching closedUnitIntervalDiagram.finiteOccurrences
      rightOpenUnitIntervalDiagram.finiteOccurrences closedUnitIntervalDiagram.essentialOccurrences
      rightOpenUnitIntervalDiagram.essentialOccurrences,
      LocallyFiniteDecoratedDiagram.matchingCost μ) ≤ 0
    exact (iInf_le _ endpointDecorationMatching).trans endpointDecoration_matchingCost_le_zero
  · exact bot_le

/-- Every positive radius admits an interleaving for these same two modules. -/
noncomputable def endpointDecoration_interleaving_at_every_positive_radius
    (ε : ℝ≥0) (hε : 0 < ε) :
    RealInterleaving ε closedUnitInterval rightOpenUnitInterval := by
  apply realInterleaving_of_occurrenceMatching closedUnitInterval rightOpenUnitInterval
    closedUnitInterval_isLeftBounded rightOpenUnitInterval_isLeftBounded ε
    endpointDecorationMatching
  rw [endpointDecoration_matchingCost_zero]
  exact ENNReal.coe_pos.mpr hε

/-- The public left-bounded pfd capstone and the zero bottleneck give distance zero. -/
theorem endpointDecoration_interleaving_distance_zero :
    realInterleavingDistance closedUnitInterval rightOpenUnitInterval = 0 := by
  apply le_antisymm
  · calc
      realInterleavingDistance closedUnitInterval rightOpenUnitInterval ≤
          LocallyFiniteDecoratedDiagram.bottleneck
            closedUnitIntervalDiagram rightOpenUnitIntervalDiagram :=
        realInterleavingDistance_le_bottleneck_of_leftBounded_pfd closedUnitInterval
          rightOpenUnitInterval closedUnitInterval_isLeftBounded rightOpenUnitInterval_isLeftBounded
      _ = 0 := endpointDecoration_bottleneck_zero
  · exact bot_le

private theorem rightOpenUnitInterval_zero_subsingleton :
    Subsingleton (rightOpenUnitInterval.obj 0) := by
  change Subsingleton ((AlgebraicFamily.familyModule (fun i : Fin 1 =>
    SupportInterval.module (k := ℚ) (rightOpenUnitSupport i)
      (rightOpenUnitSupport_ordConnected i))).obj 0)
  refine ⟨fun x y => ?_⟩
  apply DFinsupp.ext
  intro i
  apply Subtype.ext
  have hnot : (0 : ℝ) ∉ rightOpenUnitSupport i := by simp [rightOpenUnitSupport]
  exact (SupportInterval.val_eq_zero (rightOpenUnitSupport i) hnot _).trans
    (SupportInterval.val_eq_zero (rightOpenUnitSupport i) hnot _).symm

private theorem closedUnitInterval_nonzero_at_zero :
    ∃ x : closedUnitInterval.obj 0, x ≠ 0 := by
  let F : Fin 1 → PModule ℚ ℝ := fun i =>
    SupportInterval.module (k := ℚ) (closedUnitSupport i) (closedUnitSupport_ordConnected i)
  let x : (F 0).obj 0 :=
    SupportInterval.one (k := ℚ) (closedUnitSupport 0) (by simp [closedUnitSupport])
  let y : closedUnitInterval.obj 0 := ((AlgebraicFamily.inclusion F 0).app 0).hom x
  refine ⟨y, ?_⟩
  intro hy
  have hx : x ≠ 0 := by
    intro he
    have hv := congrArg (fun z : SupportInterval.fiber (k := ℚ) (closedUnitSupport 0) 0 =>
      (z : ℚ)) he
    simp [x, SupportInterval.one] at hv
  have hc := congrArg (DirectSum.component ℚ (Fin 1) (fun i => (F i).obj 0) 0) hy
  change DirectSum.component ℚ (Fin 1) (fun i => (F i).obj 0) 0
    (((AlgebraicFamily.inclusion F 0).app 0).hom x) = 0 at hc
  rw [AlgebraicFamily.inclusion_apply_self] at hc
  exact hx hc

/-- The fibers at grade zero differ, so these same modules have no zero-interleaving. -/
theorem endpointDecoration_no_zero_interleaving :
    IsEmpty (RealInterleaving 0 closedUnitInterval rightOpenUnitInterval) := by
  refine ⟨fun i => ?_⟩
  obtain ⟨x, hx⟩ := closedUnitInterval_nonzero_at_zero
  let e := RealInterleaving.toIso i
  have hzero : ((e.hom.app 0).hom x) = 0 := by
    exact rightOpenUnitInterval_zero_subsingleton.elim _ _
  have hx0 : x = 0 := by
    have h := congrArg ((e.inv.app 0).hom) hzero
    simpa using h
  exact hx hx0

end TDA.Persistence.LeftBoundedPfdInterleavingEndpointExamples
