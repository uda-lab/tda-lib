import TDA.Persistence.IntervalDecompositionUniqueness
import TDA.Persistence.ScalarRectangleMultiplicity

/-!
# Scalar rectangle multiplicity fixtures

Two copies of `[0,2)` and one `(0,2]` have distinct decorated cut pairs. The five sampled grades
give the rectangle masses. Uniqueness of the interval decomposition identifies enough selected
occurrences at each exact cut pair to attain its rectangle mass.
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

/-- A nonempty support determines its birth and death cuts. -/
private theorem cutPair_eq_of_support_eq {p q : Cut ℝ × Cut ℝ}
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

private theorem familySupport_nonempty (j : Fin 5 ⊕ ℕ) : (familySupport j).Nonempty := by
  cases j with
  | inl i => fin_cases i <;> norm_num [familySupport, Set.nonempty_Ico, Set.nonempty_Ioc]
  | inr n => exact ⟨(n : ℝ) + 3, le_rfl, by linarith⟩

private theorem count_copies_le {n : ℕ} (f : Fin n ↪ (Fin 5 ⊕ ℕ)) {p : Cut ℝ × Cut ℝ}
    (hf : ∀ i, familySupport (f i) = Cut.support p.1 p.2)
    (hw : ∃ s t : ℝ, s < t ∧ s ∈ Cut.support p.1 p.2 ∧ t ∈ Cut.support p.1 p.2) :
    n ≤ Nat.card (PositiveScalarOccurrence fixtureModule p) := by
  obtain ⟨s, t, hst, hs, ht⟩ := hw
  obtain ⟨e, he⟩ := AlgebraicFamily.exists_equiv_support_of_iso familySupport
    familySupport_ordConnected familySupport_nonempty (scalarSupport fixtureModule)
    (scalarSupport_ordConnected fixtureModule) (scalarSupport_nonempty fixtureModule)
    (scalarIso fixtureModule).symm
  let _ : Finite (PositiveScalarOccurrence fixtureModule p) :=
    (positiveScalarOccurrence_finite fixtureModule p).to_subtype
  let g (i : Fin n) : PositiveScalarOccurrence fixtureModule p := by
    have h := (he (f i)).trans (hf i)
    exact ⟨e (f i), cutPair_eq_of_support_eq h (h.symm ▸ hs),
      s, t, hst, h.symm ▸ hs, h.symm ▸ ht⟩
  simpa using Nat.card_le_card_of_injective g
    (fun i j hij => f.injective (e.injective (congrArg Subtype.val hij)))

private abbrev fixtureQTame := PModule.qTame_of_finiteDimensional fixtureModule
  (fun _ => inferInstance)

private theorem multiplicity_le_mass {a b c d : ℝ} (hab : a < b) (hbc : b < c) (hcd : c < d)
    {p : Cut ℝ × Cut ℝ} (hp : p ∈ rectangleCell a b c d) :
    moduleDiagramMultiplicity fixtureModule fixtureQTame p ≤
      persistenceMeasureValue fixtureModule hab.le hbc.le hcd.le := by
  rw [← moduleRectangleContent_apply fixtureModule fixtureQTame a b c d hab hbc hcd]
  exact moduleDiagramMultiplicity_le_content fixtureModule fixtureQTame
    (rectangleCell_mem_separatedRectangleCells a b c d hbc) hp

example : moduleDiagramMultiplicity fixtureModule fixtureQTame (minusCut 0, minusCut 2) = 2 := by
  apply le_antisymm
  · exact (multiplicity_le_mass (by norm_num) (by norm_num) (by norm_num)
      minus_pair_in_window).trans_eq first_mass
  · rw [moduleDiagramMultiplicity_eq_card_positiveScalarOccurrence fixtureModule
      (by norm_num) (by norm_num) (by norm_num) minus_pair_in_window]
    let f : Fin 2 ↪ (Fin 5 ⊕ ℕ) := (Fin.castLEEmb (by decide : 2 ≤ 5)).trans Function.Embedding.inl
    apply count_copies_le f
    · intro i
      fin_cases i <;> rfl
    · refine ⟨0, 1, by norm_num, ?_, ?_⟩ <;> norm_num [Cut.support, minusCut]

example : moduleDiagramMultiplicity fixtureModule fixtureQTame (plusCut 0, plusCut 2) = 1 := by
  apply le_antisymm
  · exact (multiplicity_le_mass (by norm_num) (by norm_num) (by norm_num)
      plus_pair_in_window).trans_eq second_mass
  · rw [moduleDiagramMultiplicity_eq_card_positiveScalarOccurrence fixtureModule
      (by norm_num) (by norm_num) (by norm_num) plus_pair_in_window]
    apply count_copies_le (⟨fun _ : Fin 1 => Sum.inl 2, fun _ _ _ => Subsingleton.elim _ _⟩)
    · intro i
      rfl
    · refine ⟨1, 2, by norm_num, ?_, ?_⟩ <;> norm_num [Cut.support, plusCut]

example : moduleDiagramMultiplicity fixtureModule fixtureQTame (minusCut 0, plusCut 0) = 0 := by
  by_contra h
  simpa using moduleDiagramMultiplicity_endpoints_lt fixtureModule fixtureQTame
    (Nat.pos_of_ne_zero h)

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
