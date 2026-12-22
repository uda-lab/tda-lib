import TDA.Persistence.LeftBoundedFamilyMultiplicity
import TDA.Persistence.LeftBoundedPfdInterleaving
import TDA.Persistence.FiniteObservation
import TDA.Persistence.LocallyFiniteDiagramBottleneckLaws

/-!
# Infinite canonical interval-family fixture
-/

set_option autoImplicit false

namespace TDA.Persistence.LeftBoundedPfdInterleavingInfiniteExamples

open CategoryTheory RectangleMeasure
open scoped NNReal ENNReal

def infiniteSupport (i : ℕ × Fin 2) : Set ℝ :=
  Set.Icc ((2 * i.1 : ℕ) : ℝ) ((2 * i.1 + 1 : ℕ) : ℝ)

theorem infiniteSupport_ordConnected (i : ℕ × Fin 2) :
    (infiniteSupport i).OrdConnected := Set.ordConnected_Icc

private theorem infiniteSupport_nonempty (i : ℕ × Fin 2) :
    (infiniteSupport i).Nonempty :=
  ⟨((2 * i.1 : ℕ) : ℝ), by simp [infiniteSupport]⟩

noncomputable def infiniteModule : PModule ℚ ℝ :=
  AlgebraicFamily.familyModule (fun i : ℕ × Fin 2 =>
    SupportInterval.module (k := ℚ) (infiniteSupport i) (infiniteSupport_ordConnected i))

private theorem active_indices_finite (t : ℝ) :
    {i : ℕ × Fin 2 | t ∈ infiniteSupport i}.Finite := by
  obtain ⟨N, hN⟩ := exists_nat_gt t
  have hbounded : {i : ℕ × Fin 2 | i.1 < N}.Finite := by
    rw [show {i : ℕ × Fin 2 | i.1 < N} =
      {n : ℕ | n < N} ×ˢ (Set.univ : Set (Fin 2)) by
        ext i
        simp]
    exact (Set.finite_Iio N).prod Set.finite_univ
  apply hbounded.subset
  intro i hi
  have hmem := Set.mem_Icc.mp hi
  have hcast : ((2 * i.1 : ℕ) : ℝ) < (N : ℝ) := lt_of_le_of_lt hmem.1 hN
  have hnat : 2 * i.1 < N := by exact_mod_cast hcast
  have hi : i.1 ≤ 2 * i.1 := by omega
  exact lt_of_le_of_lt hi hnat

instance infiniteModule_finiteDimensional (t : ℝ) :
    FiniteDimensional ℚ (infiniteModule.obj t) :=
  FiniteObservation.locallyFinite_family_finiteDimensional infiniteSupport
    infiniteSupport_ordConnected active_indices_finite t

private theorem infiniteModule_isLeftBounded : infiniteModule.IsLeftBounded := by
  change (AlgebraicFamily.familyModule (fun i : ℕ × Fin 2 =>
    SupportInterval.module (k := ℚ) (infiniteSupport i)
      (infiniteSupport_ordConnected i))).IsLeftBounded
  refine ⟨0, fun t ht => ?_⟩
  have hnot (i : ℕ × Fin 2) : t ∉ infiniteSupport i := by
    intro hx
    have hnonneg : 0 ≤ t :=
      (Nat.cast_nonneg (2 * i.1 : ℕ)).trans (Set.mem_Icc.mp hx).1
    exact (not_le_of_gt ht) hnonneg
  refine ModuleCat.isZero_iff_subsingleton.mpr ⟨fun x y => ?_⟩
  apply DFinsupp.ext
  intro i
  apply Subtype.ext
  exact (SupportInterval.val_eq_zero (infiniteSupport i) (hnot i) _).trans
    (SupportInterval.val_eq_zero (infiniteSupport i) (hnot i) _).symm

theorem infiniteIndexType : Infinite (ℕ × Fin 2) := inferInstance

private theorem infinite_support_cut_eq (n : ℕ) :
    Set.Icc ((2 * n : ℕ) : ℝ) ((2 * n + 1 : ℕ) : ℝ) =
      Cut.support (minusCut ((2 * n : ℕ) : ℝ)) (plusCut ((2 * n + 1 : ℕ) : ℝ)) := by
  ext x
  simp [Cut.support, minusCut, plusCut]

private theorem infinite_family_count (n : ℕ) :
    Nat.card {i : ℕ × Fin 2 // infiniteSupport i =
      Cut.support (minusCut ((2 * n : ℕ) : ℝ)) (plusCut ((2 * n + 1 : ℕ) : ℝ)) ∧
      ∃ s t : ℝ, s < t ∧ s ∈ infiniteSupport i ∧ t ∈ infiniteSupport i} = 2 := by
  let P (i : ℕ × Fin 2) := infiniteSupport i =
      Cut.support (minusCut ((2 * n : ℕ) : ℝ)) (plusCut ((2 * n + 1 : ℕ) : ℝ)) ∧
      ∃ s t : ℝ, s < t ∧ s ∈ infiniteSupport i ∧ t ∈ infiniteSupport i
  have hP (i : ℕ × Fin 2) : P i ↔ i.1 = n := by
    constructor
    · intro hi
      have hmem : ((2 * i.1 : ℕ) : ℝ) ∈
          Cut.support (minusCut ((2 * n : ℕ) : ℝ)) (plusCut ((2 * n + 1 : ℕ) : ℝ)) := by
        have hmem : ((2 * i.1 : ℕ) : ℝ) ∈ infiniteSupport i := by
          simp [infiniteSupport]
        rw [hi.1] at hmem
        exact hmem
      have hmem' : ((2 * n : ℕ) : ℝ) ≤ ((2 * i.1 : ℕ) : ℝ) ∧
          ((2 * i.1 : ℕ) : ℝ) ≤ ((2 * n + 1 : ℕ) : ℝ) := by
        simpa [Cut.support, minusCut, plusCut] using hmem
      have hleft : 2 * n ≤ 2 * i.1 := by exact_mod_cast hmem'.1
      have hright : 2 * i.1 ≤ 2 * n + 1 := by exact_mod_cast hmem'.2
      omega
    · intro hi
      rcases i with ⟨m, j⟩
      dsimp at hi
      subst m
      constructor
      · simpa [infiniteSupport] using infinite_support_cut_eq n
      · refine ⟨((2 * n : ℕ) : ℝ), ((2 * n + 1 : ℕ) : ℝ), ?_, ?_, ?_⟩
        · exact_mod_cast (show 2 * n < 2 * n + 1 by omega)
        · simp [infiniteSupport]
        · simp [infiniteSupport]
  let e : {i : ℕ × Fin 2 // P i} ≃ Fin 2 :=
    { toFun := fun i => i.val.2
      invFun := fun j => ⟨(n, j), (hP (n, j)).2 rfl⟩
      left_inv := fun i => by
        apply Subtype.ext
        apply Prod.ext
        · exact ((hP i.val).mp i.property).symm
        · rfl
      right_inv := fun j => rfl }
  exact (Nat.card_congr e).trans (by simp)

/-- Each closed decorated bar occurs twice in this infinite-index interval family. -/
theorem infiniteRepeatedBars_multiplicity (n : ℕ) :
    (canonicalLeftBoundedPfdDiagram infiniteModule).multiplicity
      (minusCut ((2 * n : ℕ) : ℝ), plusCut ((2 * n + 1 : ℕ) : ℝ)) = 2 := by
  change moduleExtendedDiagramMultiplicity infiniteModule
    (PModule.qTame_of_finiteDimensional infiniteModule (fun _ => inferInstance)) _ = 2
  rw [leftBounded_pfd_multiplicity_eq_card_family infiniteModule infiniteSupport
    infiniteSupport_ordConnected infiniteSupport_nonempty (Iso.refl _)
    infiniteModule_isLeftBounded]
  exact infinite_family_count n

/-- The public left-bounded pfd capstone applies to the infinite direct sum witness. -/
theorem infiniteFamily_capstone :
    realInterleavingDistance infiniteModule infiniteModule ≤
      LocallyFiniteDecoratedDiagram.bottleneck
        (canonicalLeftBoundedPfdDiagram infiniteModule)
        (canonicalLeftBoundedPfdDiagram infiniteModule) := by
  exact realInterleavingDistance_le_bottleneck_of_leftBounded_pfd infiniteModule
    infiniteModule infiniteModule_isLeftBounded infiniteModule_isLeftBounded

/-- The identity token matching on the infinite canonical diagram. -/
noncomputable def infiniteIdentityOccurrenceMatching :
    OccurrenceMatching
      (canonicalLeftBoundedPfdDiagram infiniteModule).finiteOccurrences
      (canonicalLeftBoundedPfdDiagram infiniteModule).finiteOccurrences
      (canonicalLeftBoundedPfdDiagram infiniteModule).essentialOccurrences
      (canonicalLeftBoundedPfdDiagram infiniteModule).essentialOccurrences where
  finite := fun i => some i
  finite_injective := by
    intro i i' j h h'
    exact (Option.some.inj h).trans (Option.some.inj h').symm
  essential := Equiv.refl _

private theorem infiniteIdentityOccurrenceMatching_cost_le_zero :
    LocallyFiniteDecoratedDiagram.matchingCost infiniteIdentityOccurrenceMatching ≤ 0 := by
  apply LocallyFiniteDecoratedDiagram.matchingCost_le_of_pointwise_bounds
    infiniteIdentityOccurrenceMatching 0
  · intro i
    simp [infiniteIdentityOccurrenceMatching, finitePairCost,
      LocallyFiniteDecoratedDiagram.finitePoint]
  · intro j
    have hmatched : ∃ i, infiniteIdentityOccurrenceMatching.finite i = some j :=
      ⟨j, rfl⟩
    simp [hmatched]
  · intro b
    simp [infiniteIdentityOccurrenceMatching, essentialPairCost,
      LocallyFiniteDecoratedDiagram.essentialBirth]

/-- The public matching theorem constructs a same-radius witness on the infinite family. -/
noncomputable def infiniteFamily_interleaving :
    RealInterleaving 1 infiniteModule infiniteModule := by
  apply realInterleaving_of_occurrenceMatching infiniteModule infiniteModule
    infiniteModule_isLeftBounded infiniteModule_isLeftBounded 1
    infiniteIdentityOccurrenceMatching
  exact infiniteIdentityOccurrenceMatching_cost_le_zero.trans_lt (by norm_num)

end TDA.Persistence.LeftBoundedPfdInterleavingInfiniteExamples
