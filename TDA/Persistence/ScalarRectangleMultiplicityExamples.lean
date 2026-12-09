import TDA.Persistence.ScalarRectangleMultiplicity

/-!
# Scalar rectangle multiplicity fixtures

An explicit locally finite interval family checks the decorated boundary cells,
while infinitely many intervals remain outside each comparison window.
-/

set_option autoImplicit false

namespace TDA.Persistence.ScalarRectangleMultiplicityExamples

open TDA.Persistence.RealIntervalDecomposition
open TDA.Persistence.RectangleMeasure

private def familySupport : Fin 5 ⊕ ℕ → Set ℝ
  | .inl ⟨0, _⟩ => Set.Ico 0 2
  | .inl ⟨1, _⟩ => Set.Ico 0 2
  | .inl ⟨2, _⟩ => Set.Ioc 0 2
  | .inl ⟨3, _⟩ => Set.Ici 0
  | .inl ⟨4, _⟩ => {0}
  | .inr n => Set.Ico ((n : ℝ) + 3) ((n : ℝ) + 4)

private theorem familySupport_ordConnected (j : Fin 5 ⊕ ℕ) :
    (familySupport j).OrdConnected := by
  cases j with
  | inl i => fin_cases i <;> simp only [familySupport] <;> infer_instance
  | inr n => exact Set.ordConnected_Ico

private theorem familyActive_finite (t : ℝ) :
    {j : Fin 5 ⊕ ℕ | t ∈ familySupport j}.Finite := by
  obtain ⟨N, hN⟩ := exists_nat_gt t
  refine ((Set.finite_range (Sum.inl : Fin 5 → Fin 5 ⊕ ℕ)).union
    ((Set.finite_Iio N).image Sum.inr)).subset ?_
  rintro (i | n) hj
  · exact Or.inl ⟨i, rfl⟩
  · refine Or.inr ⟨n, ?_, rfl⟩
    have hn : (n : ℝ) + 3 ≤ t := hj.1
    exact_mod_cast (show (n : ℝ) < N by linarith)

/-- Two copies of `[0,2)`, one `(0,2]`, the ray `[0,∞)`, the singleton `{0}`, and
`[n,n+1)` for each integer `n ≥ 3`. -/
private noncomputable def fixtureModule : PModule ℚ ℝ :=
  AlgebraicFamily.familyModule (fun j =>
    SupportInterval.module (k := ℚ) (familySupport j) (familySupport_ordConnected j))

private local instance fixtureModule_finiteDimensional (t : ℝ) :
    FiniteDimensional ℚ (fixtureModule.obj t) :=
  FiniteObservation.locallyFinite_family_finiteDimensional familySupport
    familySupport_ordConnected familyActive_finite t

private def sample : Fin 5 ↪o ℝ := OrderEmbedding.ofStrictMono (fun i => (i.val : ℝ) - 1)
  fun _ _ h => sub_lt_sub_right (Nat.cast_lt.mpr h) 1

private def visibleIndices : Finset (Fin 5 ⊕ ℕ) :=
  {.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0}

private theorem visible_cover (j : Fin 5 ⊕ ℕ) (h : ∃ i : Fin 5, sample i ∈ familySupport j) :
    j ∈ visibleIndices := by
  obtain ⟨i, hi⟩ := h
  cases j with
  | inl f => fin_cases f <;> decide
  | inr n =>
    have hs : (n : ℝ) + 3 ≤ (i.val : ℝ) - 1 := hi.1
    have hi4 : (i.val : ℝ) ≤ 4 := by exact_mod_cast (show i.val ≤ 4 by omega)
    have hn : n = 0 := by
      have := Nat.cast_nonneg (α := ℝ) n
      exact_mod_cast (show (n : ℝ) = 0 by linarith)
    subst n
    decide

open scoped Classical in
private noncomputable def sampleRank (i j : Fin 5) : ℕ :=
  ∑ x ∈ visibleIndices, if sample i ∈ familySupport x ∧ sample j ∈ familySupport x then 1 else 0

open scoped Classical in
private theorem fixture_rank (i j : Fin 5) (hij : i ≤ j) :
    Module.finrank ℚ (persistenceImage fixtureModule (sample.monotone hij)) = sampleRank i j := by
  let S := familySupport
  let V : Set (Fin 5 ⊕ ℕ) := ↑visibleIndices
  let e := FiniteObservation.visibleFamilyIso (k := ℚ) sample S familySupport_ordConnected V
    visible_cover
  let _ : ∀ i : Fin 5, FiniteDimensional ℚ
      ((reindex sample.toOrderHom (AlgebraicFamily.familyModule (fun x =>
        SupportInterval.module (k := ℚ) (S x) (familySupport_ordConnected x)))).obj i) :=
    fun i => fixtureModule_finiteDimensional (sample i)
  let _ : ∀ i : Fin 5, FiniteDimensional ℚ
      ((reindex sample.toOrderHom (AlgebraicFamily.familyModule (fun x : V =>
        SupportInterval.module (k := ℚ) (S x.val) (familySupport_ordConnected x.val)))).obj i) :=
    fun i => Module.Finite.equiv ((e.app i).toLinearEquiv)
  let _ : ∀ q : Fin 5, FiniteDimensional ℚ ((reindex sample.toOrderHom fixtureModule).obj q) :=
    fun q => fixtureModule_finiteDimensional (sample q)
  calc
    _ = structureMapRank (reindex sample.toOrderHom fixtureModule) i j hij := by
      unfold structureMapRank persistenceImage
      rw [structureMapLinear_reindex]
      rfl
    _ = _ := structureMapRank_eq_of_iso e i j hij
    _ = ∑ x : V, if sample i ∈ S x.val ∧ sample j ∈ S x.val then 1 else 0 :=
      FiniteObservation.finite_family_sampled_rank (k := ℚ) sample
        (fun x : V => S x.val) (fun x : V => familySupport_ordConnected x.val) i j hij
    _ = _ := Finset.sum_coe_sort visibleIndices (fun x =>
      if sample i ∈ S x ∧ sample j ∈ S x then (1 : ℕ) else 0)

private theorem sample_apply (i : Fin 5) : sample i = (i.val : ℝ) - 1 := rfl

private theorem sample_measure (a b c d : Fin 5) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) :
    (persistenceMeasureValue fixtureModule (sample.monotone hab) (sample.monotone hbc)
        (sample.monotone hcd) : ℤ) =
      (sampleRank b c : ℤ) - sampleRank a c - sampleRank b d + sampleRank a d := by
  rw [persistenceMeasureValue_four_rank]
  rw [fixture_rank b c hbc, fixture_rank a c (hab.trans hbc),
    fixture_rank b d (hbc.trans hcd), fixture_rank a d ((hab.trans hbc).trans hcd)]

private theorem first_mass :
    persistenceMeasureValue fixtureModule (a := -1) (b := 0) (c := 1) (d := 2)
      (by norm_num) (by norm_num) (by norm_num) = 2 := by
  have h := sample_measure 0 1 2 3 (by decide) (by decide) (by decide)
  simp (disch := decide) only [sampleRank, visibleIndices, Finset.sum_insert,
    Finset.sum_singleton] at h
  norm_num [sample_apply, familySupport] at h
  exact_mod_cast h

private theorem second_mass :
    persistenceMeasureValue fixtureModule (a := 0) (b := 1) (c := 2) (d := 3)
      (by norm_num) (by norm_num) (by norm_num) = 1 := by
  have h := sample_measure 1 2 3 4 (by decide) (by decide) (by decide)
  simp (disch := decide) only [sampleRank, visibleIndices, Finset.sum_insert,
    Finset.sum_singleton] at h
  norm_num [sample_apply, familySupport] at h
  exact_mod_cast h

example : Nat.card {j : ScalarIndex fixtureModule // j.1.val ∈ rectangleCell (-1) 0 1 2} = 2 :=
  (persistenceMeasureValue_eq_card_scalarRectangle fixtureModule (by norm_num) (by norm_num)
    (by norm_num)).symm.trans first_mass

example : Nat.card {j : ScalarIndex fixtureModule // j.1.val ∈ rectangleCell 0 1 2 3} = 1 :=
  (persistenceMeasureValue_eq_card_scalarRectangle fixtureModule (by norm_num) (by norm_num)
    (by norm_num)).symm.trans second_mass

private theorem minus_pair_in_window :
    (minusCut (0 : ℝ), minusCut (2 : ℝ)) ∈ rectangleCell (-1) 0 1 2 :=
  ⟨⟨by norm_num [minusCut], by norm_num [minusCut]⟩,
    ⟨by norm_num [minusCut], by norm_num [minusCut]⟩⟩

private theorem plus_pair_in_window :
    (plusCut (0 : ℝ), plusCut (2 : ℝ)) ∈ rectangleCell 0 1 2 3 :=
  ⟨⟨by norm_num [plusCut], by norm_num [plusCut]⟩,
    ⟨by norm_num [plusCut], by norm_num [plusCut]⟩⟩

example :
    Cut.support (minusCut (0 : ℝ)) (minusCut 2) = familySupport (.inl 0) ∧
    Cut.support (minusCut (0 : ℝ)) (minusCut 2) = familySupport (.inl 1) ∧
    Cut.support (plusCut (0 : ℝ)) (plusCut 2) = familySupport (.inl 2) := by
  exact ⟨rfl, rfl, rfl⟩

example :
    moduleDiagramMultiplicity fixtureModule
        (PModule.qTame_of_finiteDimensional fixtureModule (fun _ => inferInstance))
        (minusCut 0, minusCut 2) =
      Nat.card (PositiveScalarOccurrence fixtureModule (minusCut 0, minusCut 2)) :=
  moduleDiagramMultiplicity_eq_card_positiveScalarOccurrence fixtureModule (by norm_num)
    (by norm_num) (by norm_num) minus_pair_in_window

example :
    moduleDiagramMultiplicity fixtureModule
        (PModule.qTame_of_finiteDimensional fixtureModule (fun _ => inferInstance))
        (plusCut 0, plusCut 2) =
      Nat.card (PositiveScalarOccurrence fixtureModule (plusCut 0, plusCut 2)) :=
  moduleDiagramMultiplicity_eq_card_positiveScalarOccurrence fixtureModule (by norm_num)
    (by norm_num) (by norm_num) plus_pair_in_window

example {s t : ℝ} (hst : s < t) :
    structureMapLinear (SupportInterval.module (k := ℚ) (familySupport (.inl 4))
      (familySupport_ordConnected (.inl 4))) hst.le = 0 := by
  apply SupportInterval.structureMap_eq_zero_of_not_mem
  rintro ⟨hs, ht⟩
  exact hst.ne ((Set.mem_singleton_iff.mp hs).trans (Set.mem_singleton_iff.mp ht).symm)

example : Set.Infinite {n : ℕ | (familySupport (.inr n)).Nonempty} := by
  have h : {n : ℕ | (familySupport (.inr n)).Nonempty} = Set.univ := by
    ext n
    change (Set.Ico ((n : ℝ) + 3) ((n : ℝ) + 4)).Nonempty ↔ True
    norm_num [Set.nonempty_Ico]
  rw [h]
  exact Set.infinite_univ

end TDA.Persistence.ScalarRectangleMultiplicityExamples
