import TDA.Persistence.LeftBoundedMultiplicity
import TDA.Persistence.ScalarOccurrencePresentation

/-!
# Essential scalar occurrence fixtures

The module has two copies of `[0,2)`, one `(0,2]`, one `[0,∞)`, the singleton
`{0}`, two copies of `[−2,∞)`, and one `[n,n+1)` for each integer `n ≥ 3`.
Two-point ranks give its tail counts and distinguish the two essential births.
The module is left bounded, and its canonical multiplicity at every decorated cut pair is the
number of source summands with that support and at least two parameters.
-/

set_option autoImplicit false

namespace TDA.Persistence.EssentialBirthStripExamples

open CategoryTheory
open TDA.Persistence.RectangleMeasure

private def finiteSupport (i : Fin 7) : Set ℝ :=
  if i.val < 2 then Set.Ico 0 2
  else if i.val = 2 then Set.Ioc 0 2
  else if i.val = 3 then Set.Ici 0
  else if i.val = 4 then ({0} : Set ℝ)
  else Set.Ici (-2)

private def fixtureSupport : Fin 7 ⊕ ℕ → Set ℝ
  | Sum.inl i => finiteSupport i
  | Sum.inr n => Set.Ico ((n : ℝ) + 3) ((n : ℝ) + 4)

private theorem fixtureSupport_ordConnected (i : Fin 7 ⊕ ℕ) :
    (fixtureSupport i).OrdConnected := by
  cases i with
  | inl i =>
    fin_cases i <;>
      simp [fixtureSupport, finiteSupport, Set.ordConnected_Ico,
        Set.ordConnected_Ioc, Set.ordConnected_Ici, Set.ordConnected_singleton]
  | inr n =>
    exact Set.ordConnected_Ico

private theorem tailSupport_active_finite (t : ℝ) :
    {n : ℕ | t ∈ Set.Ico ((n : ℝ) + 3) ((n : ℝ) + 4)}.Finite := by
  obtain ⟨N, hN⟩ := exists_nat_gt (t - 3)
  refine (Set.finite_Iio N).subset fun n hn => ?_
  have hstart : (n : ℝ) + 3 ≤ t := hn.1
  exact_mod_cast (show (n : ℝ) < N by linarith)

private theorem fixtureSupport_local_finite (t : ℝ) :
    {i : Fin 7 ⊕ ℕ | t ∈ fixtureSupport i}.Finite := by
  classical
  have hfiniteBase : {i : Fin 7 | t ∈ finiteSupport i}.Finite := Set.toFinite _
  have hfiniteTail := tailSupport_active_finite t
  have hsplit : {i : Fin 7 ⊕ ℕ | t ∈ fixtureSupport i} =
      Sum.inl '' {i : Fin 7 | t ∈ finiteSupport i} ∪
        Sum.inr '' {n : ℕ | t ∈ Set.Ico ((n : ℝ) + 3) ((n : ℝ) + 4)} := by
    ext i
    cases i <;> simp [fixtureSupport]
  rw [hsplit]
  exact (hfiniteBase.image Sum.inl).union (hfiniteTail.image Sum.inr)

private noncomputable def fixtureModule : PModule ℚ ℝ :=
  AlgebraicFamily.familyModule (fun i => SupportInterval.module (k := ℚ)
    (fixtureSupport i) (fixtureSupport_ordConnected i))

private instance fixture_finiteDimensional (t : ℝ) :
    FiniteDimensional ℚ (fixtureModule.obj t) := by
  change FiniteDimensional ℚ ((AlgebraicFamily.familyModule
    (fun i => SupportInterval.module (k := ℚ)
      (fixtureSupport i) (fixtureSupport_ordConnected i))).obj t)
  exact FiniteObservation.locallyFinite_family_finiteDimensional fixtureSupport
    fixtureSupport_ordConnected fixtureSupport_local_finite t

private def strictSamples (s t : ℝ) (hst : s < t) : Fin 2 ↪o ℝ :=
  OrderEmbedding.ofStrictMono (fun i => if i = 0 then s else t) (by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all)

private theorem fixture_crossings_finite (s t : ℝ) :
    {i : Fin 7 ⊕ ℕ | s ∈ fixtureSupport i ∧ t ∈ fixtureSupport i}.Finite :=
  (fixtureSupport_local_finite s).subset (fun _ hi => hi.1)

/-- A strict rank of the fixture is the number of source summands containing both
sampled grades. The infinite family enters only through its finite visible subtype. -/
private theorem fixture_strict_rank (s t : ℝ) (hst : s < t) :
    Module.finrank ℚ (persistenceImage fixtureModule hst.le) =
      Nat.card {i : Fin 7 ⊕ ℕ //
        s ∈ fixtureSupport i ∧ t ∈ fixtureSupport i} := by
  classical
  let c := strictSamples s t hst
  have h01 : (0 : Fin 2) ≤ 1 := by decide
  let V : Set (Fin 7 ⊕ ℕ) := {i | ∃ j : Fin 2, c j ∈ fixtureSupport i}
  have hV : V.Finite := by
    exact FiniteObservation.finite_visible_occurrences c fixtureSupport
      (fun j => fixtureSupport_local_finite (c j))
  let : Fintype V := hV.fintype
  let : ∀ i : Fin 2, FiniteDimensional ℚ
      ((reindex c.toOrderHom
        (AlgebraicFamily.familyModule (fun j : V => SupportInterval.module (k := ℚ)
          (fixtureSupport j.val) (fixtureSupport_ordConnected j.val)))).obj i) := by
    intro i
    let : ∀ j : V, FiniteDimensional ℚ
        (SupportInterval.fiber (k := ℚ) (fixtureSupport j.val) (c i)) := by
      intro j
      infer_instance
    change FiniteDimensional ℚ (DirectSum V
      (fun j => SupportInterval.fiber (k := ℚ) (fixtureSupport j.val) (c i)))
    infer_instance
  let C : Type := {i : Fin 7 ⊕ ℕ //
    s ∈ fixtureSupport i ∧ t ∈ fixtureSupport i}
  let : Fintype C := (fixture_crossings_finite s t).fintype
  let : ∀ i : Fin 2, FiniteDimensional ℚ ((reindex c.toOrderHom
      (AlgebraicFamily.familyModule (fun j => SupportInterval.module (k := ℚ)
        (fixtureSupport j) (fixtureSupport_ordConnected j)))).obj i) :=
    fun i => fixture_finiteDimensional (c i)
  let eVisible : reindex c.toOrderHom fixtureModule ≅ _ :=
    FiniteObservation.visibleFamilyIso (k := ℚ) c fixtureSupport fixtureSupport_ordConnected V
      (fun _ h => h)
  have hrank : Module.finrank ℚ (persistenceImage fixtureModule hst.le) =
      ∑ i : V, if s ∈ fixtureSupport i.val ∧ t ∈ fixtureSupport i.val then 1 else 0 := by
    calc
      _ = structureMapRank (reindex c.toOrderHom fixtureModule) 0 1 h01 := by
        unfold structureMapRank persistenceImage
        rw [structureMapLinear_reindex]
        rfl
      _ = structureMapRank (reindex c.toOrderHom
          (AlgebraicFamily.familyModule (fun i : V => SupportInterval.module (k := ℚ)
            (fixtureSupport i.val) (fixtureSupport_ordConnected i.val)))) 0 1 h01 :=
        structureMapRank_eq_of_iso eVisible 0 1 h01
      _ = ∑ i : V,
          if s ∈ fixtureSupport i.val ∧ t ∈ fixtureSupport i.val then 1 else 0 := by
        exact FiniteObservation.finite_family_sampled_rank (k := ℚ) c
          (fun i : V => fixtureSupport i.val)
          (fun i : V => fixtureSupport_ordConnected i.val) 0 1 h01
  rw [hrank]
  let e : {i : V // s ∈ fixtureSupport i.val ∧ t ∈ fixtureSupport i.val} ≃ C :=
    { toFun := fun i => ⟨i.val.val, i.property⟩
      invFun := fun i => ⟨⟨i.val,
        ⟨0, by rw [show c 0 = s by rfl]; exact i.property.1⟩⟩, i.property⟩
      left_inv := by intro i; rfl
      right_inv := by intro i; rfl }
  calc
    (∑ i : V, if s ∈ fixtureSupport i.val ∧ t ∈ fixtureSupport i.val then 1 else 0) =
        Fintype.card {i : V // s ∈ fixtureSupport i.val ∧ t ∈ fixtureSupport i.val} := by
      rw [Fintype.card_subtype]
      exact Finset.sum_boole _ _
    _ = Fintype.card C := Fintype.card_congr e
    _ = Nat.card C := (Nat.card_eq_fintype_card).symm

private noncomputable def fixture_crossings_eq_base (s t : ℝ) (hs : s < 3) :
    {i : Fin 7 ⊕ ℕ // s ∈ fixtureSupport i ∧ t ∈ fixtureSupport i} ≃
      {i : Fin 7 // s ∈ finiteSupport i ∧ t ∈ finiteSupport i} := by
  classical
  refine (Equiv.ofBijective
    (fun i : {i : Fin 7 // s ∈ finiteSupport i ∧ t ∈ finiteSupport i} =>
      (⟨Sum.inl i.val, i.property⟩ :
        {j : Fin 7 ⊕ ℕ // s ∈ fixtureSupport j ∧ t ∈ fixtureSupport j})) ?_).symm
  constructor
  · intro i j h
    exact Subtype.ext (Sum.inl.inj (congrArg Subtype.val h))
  · rintro ⟨i | n, hi⟩
    · exact ⟨⟨i, hi⟩, rfl⟩
    · have hstart : (n : ℝ) + 3 ≤ s := hi.1.1
      have hn : 0 ≤ (n : ℝ) := n.cast_nonneg
      linarith

private theorem fixture_base_strict_rank (s t : ℝ) (hst : s < t) (hs : s < 3) :
    Module.finrank ℚ (persistenceImage fixtureModule hst.le) =
      Nat.card {i : Fin 7 // s ∈ finiteSupport i ∧ t ∈ finiteSupport i} := by
  rw [fixture_strict_rank s t hst]
  exact Nat.card_congr (fixture_crossings_eq_base s t hs)

private theorem card_finiteSupport_crossing (s c : ℝ) :
    Nat.card {i : Fin 7 // s ∈ finiteSupport i ∧ c ∈ finiteSupport i} =
      (if (0 ≤ s ∧ s < 2) ∧ (0 ≤ c ∧ c < 2) then 2 else 0) +
      (if (0 < s ∧ s ≤ 2) ∧ (0 < c ∧ c ≤ 2) then 1 else 0) +
      (if 0 ≤ s ∧ 0 ≤ c then 1 else 0) +
      (if s = 0 ∧ c = 0 then 1 else 0) +
      (if -2 ≤ s ∧ -2 ≤ c then 2 else 0) := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
  simp only [Fin.sum_univ_succ]
  norm_num [finiteSupport, Set.mem_Ico, Set.mem_Ioc, Set.mem_Ici]
  split_ifs <;> omega

private theorem fixture_tail_formula {a b c : ℝ} (hab : a ≤ b) (hbc : b < c) (hb : b < 3) :
    persistenceTailMeasureValue fixtureModule hab hbc.le =
      Nat.card {i : Fin 7 // b ∈ finiteSupport i ∧ c ∈ finiteSupport i} -
      Nat.card {i : Fin 7 // a ∈ finiteSupport i ∧ c ∈ finiteSupport i} := by
  have h := persistenceTailMeasureValue_add_image fixtureModule hab hbc.le
  rw [fixture_base_strict_rank b c hbc hb,
    fixture_base_strict_rank a c (hab.trans_lt hbc) (hab.trans_lt hb)] at h
  omega

example : persistenceTailMeasureValue fixtureModule (by norm_num : (-1 : ℝ) ≤ 0)
    (by norm_num : (0 : ℝ) ≤ 1) = 3 := by
  rw [fixture_tail_formula (by norm_num) (by norm_num) (by norm_num)]
  norm_num [card_finiteSupport_crossing]

example {c : ℝ} (hc : 2 ≤ c) : persistenceTailMeasureValue fixtureModule
    (by norm_num : (-1 : ℝ) ≤ 0) (by linarith : 0 ≤ c) = 1 := by
  rw [fixture_tail_formula (by norm_num) (by linarith) (by norm_num)]
  norm_num [card_finiteSupport_crossing, not_lt.mpr hc, show 0 ≤ c by linarith,
    show -2 ≤ c by linarith, show c ≠ 0 by linarith]

example {c : ℝ} (hc : -2 < c) : persistenceTailMeasureValue fixtureModule
    (by norm_num : (-3 : ℝ) ≤ -2) hc.le = 2 := by
  rw [fixture_tail_formula (by norm_num) hc (by norm_num)]
  norm_num [card_finiteSupport_crossing, hc.le]

private theorem fixture_rank_late {s c : ℝ} (hs : s ≤ 0) (hc : 3 ≤ c) :
    Module.finrank ℚ (persistenceImage fixtureModule (show s ≤ c by linarith)) =
      (if -2 ≤ s then 2 else 0) + (if 0 ≤ s then 1 else 0) := by
  rw [fixture_base_strict_rank s c (by linarith) (by linarith), card_finiteSupport_crossing]
  simp [show 0 ≤ c by linarith, show -2 ≤ c by linarith, show ¬ c < 2 by linarith,
    show ¬ c ≤ 2 by linarith, show c ≠ 0 by linarith, Nat.add_comm]

/-- The stabilization threshold can start from a target below the upper birth edge. -/
example :
    ∃ C ≥ (-4 : ℝ), ∀ c ≥ C,
      {j : RealIntervalDecomposition.ScalarIndex fixtureModule |
        j.1.val ∈ tailRectangleCell (-3) 0 c} =
      {j : RealIntervalDecomposition.ScalarIndex fixtureModule |
        j.1.val.1 ∈ cutCell (-3) 0 ∧ j.1.val.2 = infinityCut} :=
  scalarTail_eventually_eq_infiniteDeaths fixtureModule

example :
    ∃ C ≥ (-4 : ℝ), ∀ c ≥ C,
      {j : RealIntervalDecomposition.ScalarIndex fixtureModule |
        j.1.val ∈ tailRectangleCell 1 0 c} =
      {j : RealIntervalDecomposition.ScalarIndex fixtureModule |
        j.1.val.1 ∈ cutCell 1 0 ∧ j.1.val.2 = infinityCut} :=
  scalarTail_eventually_eq_infiniteDeaths fixtureModule

/-- The strip containing both essential births has three selected occurrences. -/
example :
    {j : RealIntervalDecomposition.ScalarIndex fixtureModule |
      j.1.val.1 ∈ cutCell (-3) 0 ∧ j.1.val.2 = infinityCut}.ncard = 3 := by
  have hab : (-3 : ℝ) ≤ 0 := by norm_num
  let hM := PModule.qTame_of_finiteDimensional fixtureModule (fun _ => inferInstance)
  rw [← essentialMeasureValue_eq_essentialScalarCount fixtureModule hab]
  obtain ⟨c₀, hc₀, htail⟩ :=
    PModule.QTame.essentialMeasureValue_eventually fixtureModule hM hab
  let c := max c₀ 3
  have h₀ : c₀ ≤ c := le_max_left _ _
  have h₃ : 3 ≤ c := le_max_right _ _
  have h := persistenceTailMeasureValue_add_image fixtureModule hab (hc₀.le.trans h₀)
  rw [htail c h₀, fixture_rank_late hab h₃, fixture_rank_late le_rfl h₃] at h
  norm_num at h
  omega

/-- Finite tail intervals have deaths above every proposed finite final-death grade. -/
example (T : ℝ) :
    ∃ n : ℕ, T < (n : ℝ) + 4 ∧
      (n : ℝ) + 3 ∈ fixtureSupport (Sum.inr n) ∧
      (n : ℝ) + 4 ∉ fixtureSupport (Sum.inr n) := by
  obtain ⟨n, hn⟩ := exists_nat_gt (T - 4)
  refine ⟨n, ?_, ?_, ?_⟩
  · linarith
  · norm_num [fixtureSupport, Set.mem_Ico]
  · norm_num [fixtureSupport, Set.mem_Ico]

open scoped Classical

private noncomputable def births : Multiset (Cut ℝ) :=
  minusCut (-2) ::ₘ minusCut (-2) ::ₘ minusCut 0 ::ₘ 0

private theorem births_filter_card (a b : ℝ) :
    (births.filter (· ∈ cutCell a b)).card =
      (if a < -2 ∧ -2 ≤ b then 2 else 0) + (if a < 0 ∧ 0 ≤ b then 1 else 0) := by
  have entries (p : Cut ℝ → Prop) [DecidablePred p] (x y : Cut ℝ) :
      ((x ::ₘ x ::ₘ y ::ₘ 0).filter p).card =
        (if p x then 2 else 0) + (if p y then 1 else 0) := by
    by_cases hx : p x <;> by_cases hy : p y <;> simp [hx, hy, Multiset.filter_singleton]
  simpa only [births, cutCell, Set.mem_ofPred_eq, minusCut, Set.mem_Iio, Set.mem_Ici] using
    entries (fun x : Cut ℝ => x ∈ cutCell a b) (minusCut (-2)) (minusCut 0)

private theorem fixture_multiplicity (birth : Cut ℝ) (hb : birth ∈ cutCell (-3) 0) :
    moduleEssentialMultiplicity fixtureModule
      (PModule.qTame_of_finiteDimensional fixtureModule (fun _ => inferInstance)) birth =
        births.count birth := by
  classical
  let hM := PModule.qTame_of_finiteDimensional fixtureModule (fun _ => inferInstance)
  apply contentMultiplicity_eq_count isSetSemiring_cutCells
    (K := cutCell (-3) 0) _ (essentialCutContent fixtureModule hM)
    (cutCell_mem_cutCells _ _) births _ hb
  · intro y hy
    obtain ⟨a, b, _, _, h₁, h₂⟩ := exists_subcell_separating_cuts hy hb
    exact ⟨cutCell a b, cutCell_mem_cutCells _ _, h₁, h₂⟩
  · rintro _ ⟨a, b, hab, rfl⟩ hsub
    rcases hab.lt_or_eq with hab | rfl
    · have hcut : minusCut b ∈ cutCell a b := ⟨hab, le_refl b⟩
      have hb0 : b ≤ 0 := (hsub hcut).2
      obtain ⟨c₀, hbc₀, htail⟩ :=
        PModule.QTame.essentialMeasureValue_eventually fixtureModule hM hab.le
      let c := max c₀ 3
      have hc₀ : c₀ ≤ c := le_max_left _ _
      have hc : 3 ≤ c := le_max_right _ _
      have h := persistenceTailMeasureValue_add_image fixtureModule hab.le (hbc₀.le.trans hc₀)
      rw [htail c hc₀, fixture_rank_late (hab.le.trans hb0) hc, fixture_rank_late hb0 hc] at h
      rw [essentialCutContent_apply fixtureModule hM hab.le, births_filter_card]
      have jump (x : ℝ) (m : ℕ) : (if x ≤ b then m else 0) =
          (if a < x ∧ x ≤ b then m else 0) + (if x ≤ a then m else 0) := by
        by_cases ha : x ≤ a
        · simp [ha, not_lt.mpr ha, ha.trans hab.le]
        · simp [ha, lt_of_not_ge ha]
      have h₂ := jump (-2) 2
      have h₀ := jump 0 1
      omega
    · simp [cutCell_eq_empty (a := a) le_rfl]

/-- The selected decomposition has one essential occurrence born at zero and two at minus two. -/
example :
    Nat.card (PositiveScalarOccurrence fixtureModule (minusCut 0, infinityCut)) = 1 ∧
      Nat.card (PositiveScalarOccurrence fixtureModule (minusCut (-2), infinityCut)) = 2 := by
  classical
  have hne : minusCut (-2 : ℝ) ≠ minusCut 0 := by
    intro h
    have he := congrArg (fun d : Cut ℝ => (-1 : ℝ) ∈ d.lower) h
    norm_num [minusCut] at he
  have hcount {ℓ : Cut ℝ} (hℓ : ℓ ∈ cutCell (-3) 0) :
      Nat.card (PositiveScalarOccurrence fixtureModule (ℓ, infinityCut)) = births.count ℓ :=
    (moduleEssentialMultiplicity_eq_card_occurrences fixtureModule hℓ).symm.trans
      (fixture_multiplicity ℓ hℓ)
  constructor
  · rw [hcount (by norm_num [cutCell, minusCut] : minusCut 0 ∈ cutCell (-3 : ℝ) 0)]
    simp [births, Ne.symm hne]
  · rw [hcount (by norm_num [cutCell, minusCut] : minusCut (-2) ∈ cutCell (-3 : ℝ) 0)]
    simp [births, hne]

private abbrev fixtureQTame : fixtureModule.QTame :=
  PModule.qTame_of_finiteDimensional fixtureModule (fun _ => inferInstance)

private theorem finiteSupport_of_lt_two {j : Fin 7} (h : j.val < 2) :
    finiteSupport j = Set.Ico 0 2 := by
  simp [finiteSupport, h]

private theorem finiteSupport_two {j : Fin 7} (h : j.val = 2) :
    finiteSupport j = Set.Ioc 0 2 := by
  simp [finiteSupport, h]

private theorem finiteSupport_three {j : Fin 7} (h : j.val = 3) :
    finiteSupport j = Set.Ici 0 := by
  simp [finiteSupport, h]

private theorem finiteSupport_four {j : Fin 7} (h : j.val = 4) :
    finiteSupport j = {0} := by
  simp [finiteSupport, h]

private theorem finiteSupport_ge_five {j : Fin 7} (h : 5 ≤ j.val) :
    finiteSupport j = Set.Ici (-2) := by
  have h1 : ¬ j.val < 2 := by omega
  have h2 : ¬ j.val = 2 := by omega
  have h3 : ¬ j.val = 3 := by omega
  have h4 : ¬ j.val = 4 := by omega
  simp [finiteSupport, h1, h2, h3, h4]

/-- Every finite support contains a parameter below `3`, so it differs from every tail support. -/
private theorem finiteSupport_exists_lt (j : Fin 7) : ∃ x ∈ finiteSupport j, x < 3 := by
  rcases (by omega : j.val < 2 ∨ j.val = 2 ∨ j.val = 3 ∨ j.val = 4 ∨ 5 ≤ j.val) with
    h | h | h | h | h
  · exact ⟨0, by rw [finiteSupport_of_lt_two h]; norm_num, by norm_num⟩
  · exact ⟨1, by rw [finiteSupport_two h]; norm_num, by norm_num⟩
  · exact ⟨0, by rw [finiteSupport_three h]; norm_num, by norm_num⟩
  · exact ⟨0, by rw [finiteSupport_four h]; norm_num, by norm_num⟩
  · exact ⟨0, by rw [finiteSupport_ge_five h]; norm_num, by norm_num⟩

private theorem set_ne_of_mem_iff {A B : Set ℝ} (x : ℝ) (h : ¬(x ∈ A ↔ x ∈ B)) : A ≠ B := by
  rintro rfl
  exact h Iff.rfl

/-- The five finite supports `[0,2)`, `(0,2]`, `[0,∞)`, `{0}` and `[−2,∞)` are pairwise
different. -/
private theorem support_shapes_ne :
    Set.Ico (0 : ℝ) 2 ≠ Set.Ioc 0 2 ∧ Set.Ico (0 : ℝ) 2 ≠ Set.Ici 0 ∧
      Set.Ico (0 : ℝ) 2 ≠ {0} ∧ Set.Ico (0 : ℝ) 2 ≠ Set.Ici (-2) ∧
      Set.Ioc (0 : ℝ) 2 ≠ Set.Ici 0 ∧ Set.Ioc (0 : ℝ) 2 ≠ {0} ∧
      Set.Ioc (0 : ℝ) 2 ≠ Set.Ici (-2) ∧ Set.Ici (0 : ℝ) ≠ {0} ∧
      Set.Ici (0 : ℝ) ≠ Set.Ici (-2) ∧ ({0} : Set ℝ) ≠ Set.Ici (-2) :=
  ⟨set_ne_of_mem_iff 0 (by norm_num), set_ne_of_mem_iff 2 (by norm_num),
    set_ne_of_mem_iff 1 (by norm_num), set_ne_of_mem_iff (-1) (by norm_num),
    set_ne_of_mem_iff 0 (by norm_num), set_ne_of_mem_iff 2 (by norm_num),
    set_ne_of_mem_iff (-1) (by norm_num), set_ne_of_mem_iff 1 (by norm_num),
    set_ne_of_mem_iff (-1) (by norm_num), set_ne_of_mem_iff 1 (by norm_num)⟩

private theorem finiteSupport_eq_Ico_iff (j : Fin 7) :
    finiteSupport j = Set.Ico 0 2 ↔ j.val < 2 := by
  obtain ⟨n12, n13, n14, n15, -⟩ := support_shapes_ne
  refine ⟨fun h => ?_, finiteSupport_of_lt_two⟩
  by_contra hj
  rcases (by omega : j.val = 2 ∨ j.val = 3 ∨ j.val = 4 ∨ 5 ≤ j.val) with h2 | h3 | h4 | h5
  · exact n12 (h.symm.trans (finiteSupport_two h2))
  · exact n13 (h.symm.trans (finiteSupport_three h3))
  · exact n14 (h.symm.trans (finiteSupport_four h4))
  · exact n15 (h.symm.trans (finiteSupport_ge_five h5))

private theorem finiteSupport_eq_Ioc_iff (j : Fin 7) :
    finiteSupport j = Set.Ioc 0 2 ↔ j.val = 2 := by
  obtain ⟨n12, -, -, -, n23, n24, n25, -⟩ := support_shapes_ne
  refine ⟨fun h => ?_, finiteSupport_two⟩
  by_contra hj
  rcases (by omega : j.val < 2 ∨ j.val = 3 ∨ j.val = 4 ∨ 5 ≤ j.val) with h1 | h3 | h4 | h5
  · exact n12 ((finiteSupport_of_lt_two h1).symm.trans h)
  · exact n23 (h.symm.trans (finiteSupport_three h3))
  · exact n24 (h.symm.trans (finiteSupport_four h4))
  · exact n25 (h.symm.trans (finiteSupport_ge_five h5))

private theorem finiteSupport_eq_Ici_zero_iff (j : Fin 7) :
    finiteSupport j = Set.Ici 0 ↔ j.val = 3 := by
  obtain ⟨-, n13, -, -, n23, -, -, n34, n35, -⟩ := support_shapes_ne
  refine ⟨fun h => ?_, finiteSupport_three⟩
  by_contra hj
  rcases (by omega : j.val < 2 ∨ j.val = 2 ∨ j.val = 4 ∨ 5 ≤ j.val) with h1 | h2 | h4 | h5
  · exact n13 ((finiteSupport_of_lt_two h1).symm.trans h)
  · exact n23 ((finiteSupport_two h2).symm.trans h)
  · exact n34 (h.symm.trans (finiteSupport_four h4))
  · exact n35 (h.symm.trans (finiteSupport_ge_five h5))

private theorem finiteSupport_eq_Ici_neg_two_iff (j : Fin 7) :
    finiteSupport j = Set.Ici (-2) ↔ 5 ≤ j.val := by
  obtain ⟨-, -, -, n15, -, -, n25, -, n35, n45⟩ := support_shapes_ne
  refine ⟨fun h => ?_, finiteSupport_ge_five⟩
  by_contra hj
  rcases (by omega : j.val < 2 ∨ j.val = 2 ∨ j.val = 3 ∨ j.val = 4) with h1 | h2 | h3 | h4
  · exact n15 ((finiteSupport_of_lt_two h1).symm.trans h)
  · exact n25 ((finiteSupport_two h2).symm.trans h)
  · exact n35 ((finiteSupport_three h3).symm.trans h)
  · exact n45 ((finiteSupport_four h4).symm.trans h)

/-- A tail support `[n+3,n+4)` differs from every set containing a parameter below `3`. -/
private theorem fixtureSupport_inr_ne {n : ℕ} {A : Set ℝ} {x : ℝ} (hx : x ∈ A) (hlt : x < 3) :
    fixtureSupport (Sum.inr n) ≠ A := by
  intro h
  subst h
  have h3 : (n : ℝ) + 3 ≤ x := hx.1
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  linarith

private theorem fixtureSupport_eq_Ico_iff (i : Fin 7 ⊕ ℕ) :
    fixtureSupport i = Set.Ico 0 2 ↔ i ∈ ({Sum.inl 0, Sum.inl 1} : Set (Fin 7 ⊕ ℕ)) := by
  rcases i with j | n
  · have hj : ∀ j : Fin 7, j.val < 2 ↔ j = 0 ∨ j = 1 := by decide
    exact (finiteSupport_eq_Ico_iff j).trans ((hj j).trans (by simp))
  · exact ⟨fun h => absurd h (fixtureSupport_inr_ne (x := 0) (by norm_num) (by norm_num)),
      fun h => by simp at h⟩

private theorem fixtureSupport_eq_Ioc_iff (i : Fin 7 ⊕ ℕ) :
    fixtureSupport i = Set.Ioc 0 2 ↔ i ∈ ({Sum.inl 2} : Set (Fin 7 ⊕ ℕ)) := by
  rcases i with j | n
  · have hj : ∀ j : Fin 7, j.val = 2 ↔ j = 2 := by decide
    exact (finiteSupport_eq_Ioc_iff j).trans ((hj j).trans (by simp))
  · exact ⟨fun h => absurd h (fixtureSupport_inr_ne (x := 1) (by norm_num) (by norm_num)),
      fun h => by simp at h⟩

private theorem fixtureSupport_eq_Ici_zero_iff (i : Fin 7 ⊕ ℕ) :
    fixtureSupport i = Set.Ici 0 ↔ i ∈ ({Sum.inl 3} : Set (Fin 7 ⊕ ℕ)) := by
  rcases i with j | n
  · have hj : ∀ j : Fin 7, j.val = 3 ↔ j = 3 := by decide
    exact (finiteSupport_eq_Ici_zero_iff j).trans ((hj j).trans (by simp))
  · exact ⟨fun h => absurd h (fixtureSupport_inr_ne (x := 0) (by norm_num) (by norm_num)),
      fun h => by simp at h⟩

private theorem fixtureSupport_eq_Ici_neg_two_iff (i : Fin 7 ⊕ ℕ) :
    fixtureSupport i = Set.Ici (-2) ↔
      i ∈ ({Sum.inl 5, Sum.inl 6} : Set (Fin 7 ⊕ ℕ)) := by
  rcases i with j | n
  · have hj : ∀ j : Fin 7, 5 ≤ j.val ↔ j = 5 ∨ j = 6 := by decide
    exact (finiteSupport_eq_Ici_neg_two_iff j).trans ((hj j).trans (by simp))
  · exact ⟨fun h => absurd h (fixtureSupport_inr_ne (x := 0) (by norm_num) (by norm_num)),
      fun h => by simp at h⟩

private theorem fixtureSupport_eq_tail_iff (m : ℕ) (i : Fin 7 ⊕ ℕ) :
    fixtureSupport i = Set.Ico ((m : ℝ) + 3) ((m : ℝ) + 4) ↔
      i ∈ ({Sum.inr m} : Set (Fin 7 ⊕ ℕ)) := by
  rcases i with j | n
  · refine ⟨fun h => ?_, fun h => by simp at h⟩
    obtain ⟨x, hx, hlt⟩ := finiteSupport_exists_lt j
    have hx' : x ∈ fixtureSupport (Sum.inl j) := hx
    rw [h] at hx'
    have h3 : (m : ℝ) + 3 ≤ x := hx'.1
    have hm : (0 : ℝ) ≤ m := m.cast_nonneg
    linarith
  · refine ⟨fun h => ?_, fun h => ?_⟩
    · have h3 : (n : ℝ) + 3 ∈ fixtureSupport (Sum.inr n) := ⟨le_rfl, by linarith⟩
      have h4 : (m : ℝ) + 3 ∈ fixtureSupport (Sum.inr n) := by
        rw [h]
        exact ⟨le_rfl, by linarith⟩
      rw [h] at h3
      have e1 : (m : ℝ) ≤ n := by linarith [h3.1]
      have e2 : (n : ℝ) ≤ m := by linarith [h4.1]
      have hnm : n = m := le_antisymm (by exact_mod_cast e2) (by exact_mod_cast e1)
      subst hnm
      exact Set.mem_singleton _
    · obtain rfl := Sum.inr.inj (Set.mem_singleton_iff.mp h)
      rfl

/-- Every parameter of a support of the fixture is at least `-2`. -/
private theorem neg_two_le_of_mem_fixtureSupport {i : Fin 7 ⊕ ℕ} {x : ℝ}
    (hx : x ∈ fixtureSupport i) : -2 ≤ x := by
  rcases i with j | n
  · change x ∈ finiteSupport j at hx
    unfold finiteSupport at hx
    split_ifs at hx
    · exact le_trans (by norm_num) (Set.mem_Ico.mp hx).1
    · exact le_trans (by norm_num) (Set.mem_Ioc.mp hx).1.le
    · exact le_trans (by norm_num) (Set.mem_Ici.mp hx)
    · rw [Set.mem_singleton_iff.mp hx]
      norm_num
    · exact Set.mem_Ici.mp hx
  · have hn : (0 : ℝ) ≤ n := n.cast_nonneg
    have h3 : (n : ℝ) + 3 ≤ x := hx.1
    linarith

private theorem fixtureSupport_nonempty (i : Fin 7 ⊕ ℕ) : (fixtureSupport i).Nonempty := by
  cases i with
  | inl j =>
    obtain ⟨x, hx, -⟩ := finiteSupport_exists_lt j
    exact ⟨x, hx⟩
  | inr n => exact ⟨(n : ℝ) + 3, le_rfl, by linarith⟩

/-- The fibres of the fixture vanish below `-2`, since no support contains such a parameter. -/
private theorem fixture_isLeftBounded : fixtureModule.IsLeftBounded := by
  refine ⟨-2, fun t ht => ?_⟩
  have hnot : ∀ i, t ∉ fixtureSupport i := fun i hi =>
    (not_le.mpr ht) (neg_two_le_of_mem_fixtureSupport hi)
  refine ModuleCat.isZero_iff_subsingleton.mpr ⟨fun x y => ?_⟩
  apply DFinsupp.ext
  intro i
  apply Subtype.ext
  exact (SupportInterval.val_eq_zero _ (hnot i) _).trans
    (SupportInterval.val_eq_zero _ (hnot i) _).symm

/-- The canonical multiplicity of the fixture at a decorated cut pair is the number of
summands whose support is the support of the pair and contains two parameters `s < t`. -/
private theorem fixture_multiplicity_eq_card_summands (p : Cut ℝ × Cut ℝ) :
    moduleExtendedDiagramMultiplicity fixtureModule fixtureQTame p =
      Nat.card {i : Fin 7 ⊕ ℕ // fixtureSupport i = Cut.support p.1 p.2 ∧
        ∃ s t : ℝ, s < t ∧ s ∈ fixtureSupport i ∧ t ∈ fixtureSupport i} :=
  (leftBounded_pfd_multiplicity_eq_card fixtureModule fixture_isLeftBounded p).trans
    (positiveScalarOccurrence_card_eq_card_family fixtureModule fixtureSupport
      fixtureSupport_ordConnected fixtureSupport_nonempty (Iso.refl _) p)

/-- The summands with a given support `S` that contains two parameters are indexed by the
set of indices whose support is `S`. -/
private theorem fixture_card_summands {S : Set ℝ} {T : Set (Fin 7 ⊕ ℕ)}
    (hS : ∀ i, fixtureSupport i = S ↔ i ∈ T) (h2 : ∃ s t : ℝ, s < t ∧ s ∈ S ∧ t ∈ S) :
    Nat.card {i : Fin 7 ⊕ ℕ // fixtureSupport i = S ∧
      ∃ s t : ℝ, s < t ∧ s ∈ fixtureSupport i ∧ t ∈ fixtureSupport i} = T.ncard := by
  obtain ⟨s, t, hst, hs, ht⟩ := h2
  rw [← Nat.card_coe_set_eq]
  refine Nat.card_congr (Equiv.subtypeEquivRight fun i => ⟨fun h => (hS i).mp h.1, fun h => ?_⟩)
  have hi := (hS i).mpr h
  exact ⟨hi, s, t, hst, by rw [hi]; exact hs, by rw [hi]; exact ht⟩

private theorem cutSupport_minus_minus (a b : ℝ) :
    Cut.support (minusCut a) (minusCut b) = Set.Ico a b := rfl

private theorem cutSupport_plus_plus (a b : ℝ) :
    Cut.support (plusCut a) (plusCut b) = Set.Ioc a b := rfl

private theorem cutSupport_minus_infinity (a : ℝ) :
    Cut.support (minusCut a) infinityCut = Set.Ici a := by
  ext x
  exact ⟨fun h => h.1, fun h => ⟨h, mem_lower_infinityCut x⟩⟩

private theorem cutSupport_minus_plus (a : ℝ) :
    Cut.support (minusCut a) (plusCut a) = {a} := by
  ext x
  constructor
  · rintro ⟨h1, h2⟩
    exact le_antisymm (show x ≤ a from h2) (show a ≤ x from h1)
  · rintro rfl
    exact ⟨show x ≤ x from le_rfl, show x ≤ x from le_rfl⟩

private theorem fixture_multiplicity_minus_zero_two :
    moduleExtendedDiagramMultiplicity fixtureModule fixtureQTame (minusCut 0, minusCut 2) = 2 := by
  rw [fixture_multiplicity_eq_card_summands, cutSupport_minus_minus]
  exact (fixture_card_summands fixtureSupport_eq_Ico_iff
    ⟨0, 1, by norm_num, by norm_num, by norm_num⟩).trans (Set.ncard_pair (by decide))

/-- The repeated finite interval `[0,2)` has multiplicity two. -/
example : moduleExtendedDiagramMultiplicity fixtureModule fixtureQTame
    (minusCut 0, minusCut 2) = 2 :=
  fixture_multiplicity_minus_zero_two

/-- The interval `(0,2]`, with open birth and closed death, has multiplicity one. -/
example : moduleExtendedDiagramMultiplicity fixtureModule fixtureQTame
    (plusCut 0, plusCut 2) = 1 := by
  rw [fixture_multiplicity_eq_card_summands, cutSupport_plus_plus]
  exact (fixture_card_summands fixtureSupport_eq_Ioc_iff
    ⟨1, 2, by norm_num, by norm_num, by norm_num⟩).trans (Set.ncard_singleton _)

/-- The essential intervals `[-2,∞)` (two copies) and `[0,∞)` have death cut `infinityCut`. -/
example : moduleExtendedDiagramMultiplicity fixtureModule fixtureQTame
      (minusCut (-2), infinityCut) = 2 ∧
    moduleExtendedDiagramMultiplicity fixtureModule fixtureQTame
      (minusCut 0, infinityCut) = 1 := by
  constructor
  · rw [fixture_multiplicity_eq_card_summands, cutSupport_minus_infinity]
    exact (fixture_card_summands fixtureSupport_eq_Ici_neg_two_iff
      ⟨-2, -1, by norm_num, by norm_num, by norm_num⟩).trans (Set.ncard_pair (by decide))
  · rw [fixture_multiplicity_eq_card_summands, cutSupport_minus_infinity]
    exact (fixture_card_summands fixtureSupport_eq_Ici_zero_iff
      ⟨0, 1, by norm_num, by norm_num, by norm_num⟩).trans (Set.ncard_singleton _)

/-- The singleton `{0}` has support `{0}` at the pair `(minusCut 0, plusCut 0)`, but no summand
has two parameters, so the multiplicity is zero. -/
example : moduleExtendedDiagramMultiplicity fixtureModule fixtureQTame
    (minusCut 0, plusCut 0) = 0 := by
  rw [fixture_multiplicity_eq_card_summands, cutSupport_minus_plus]
  refine Nat.card_eq_zero.mpr (Or.inl ⟨fun ⟨i, h, s, t, hst, hs, ht⟩ => ?_⟩)
  rw [h] at hs ht
  exact hst.ne ((Set.mem_singleton_iff.mp hs).trans (Set.mem_singleton_iff.mp ht).symm)

/-- The singleton summand `{0}` is retained in the selected scalar decomposition. -/
example : ∃ j : RealIntervalDecomposition.ScalarIndex fixtureModule,
    RealIntervalDecomposition.scalarSupport fixtureModule j = {0} := by
  obtain ⟨σ, hσ⟩ := AlgebraicFamily.exists_equiv_support_of_iso_of_iso fixtureSupport
    fixtureSupport_ordConnected fixtureSupport_nonempty
    (RealIntervalDecomposition.scalarSupport fixtureModule)
    (RealIntervalDecomposition.scalarSupport_ordConnected fixtureModule)
    (RealIntervalDecomposition.scalarSupport_nonempty fixtureModule)
    (Iso.refl _) (RealIntervalDecomposition.scalarIso fixtureModule).symm
  refine ⟨σ (Sum.inl 4), ?_⟩
  rw [hσ]
  exact finiteSupport_four (j := 4) (by decide)

/-- The tail intervals `[n+3,n+4)` give one occurrence at each of infinitely many pairs, with
unbounded deaths. -/
example (n : ℕ) : moduleExtendedDiagramMultiplicity fixtureModule fixtureQTame
    (minusCut ((n : ℝ) + 3), minusCut ((n : ℝ) + 4)) = 1 := by
  rw [fixture_multiplicity_eq_card_summands, cutSupport_minus_minus]
  exact (fixture_card_summands (fixtureSupport_eq_tail_iff n)
    ⟨(n : ℝ) + 3, (n : ℝ) + 7 / 2, by linarith, ⟨le_rfl, by linarith⟩,
      ⟨by linarith, by linarith⟩⟩).trans (Set.ncard_singleton _)

/-- On the essential strip, the rank-side count of births agrees with the count of source
summands with the corresponding essential support. -/
example {birth : Cut ℝ} (hb : birth ∈ cutCell (-3 : ℝ) 0) :
    births.count birth =
      Nat.card {i : Fin 7 ⊕ ℕ // fixtureSupport i = Cut.support birth infinityCut ∧
        ∃ s t : ℝ, s < t ∧ s ∈ fixtureSupport i ∧ t ∈ fixtureSupport i} :=
  calc births.count birth
      = moduleEssentialMultiplicity fixtureModule fixtureQTame birth :=
        (fixture_multiplicity birth hb).symm
    _ = moduleExtendedDiagramMultiplicity fixtureModule fixtureQTame (birth, infinityCut) :=
        (moduleExtendedDiagramMultiplicity_infinity fixtureModule fixtureQTame birth).symm
    _ = _ := fixture_multiplicity_eq_card_summands (birth, infinityCut)

/-- The four-rank formula gives the rectangle count of the fixture around the pair
`(minusCut 0, minusCut 2)`. -/
private theorem fixture_first_mass :
    persistenceMeasureValue fixtureModule (a := -1) (b := 0) (c := 1) (d := 2)
      (by norm_num) (by norm_num) (by norm_num) = 2 := by
  have h := persistenceMeasureValue_four_rank fixtureModule (a := -1) (b := 0) (c := 1)
    (d := 2) (by norm_num) (by norm_num) (by norm_num)
  have h₁ := fixture_base_strict_rank 0 1 (by norm_num) (by norm_num)
  have h₂ := fixture_base_strict_rank (-1) 1 (by norm_num) (by norm_num)
  have h₃ := fixture_base_strict_rank 0 2 (by norm_num) (by norm_num)
  have h₄ := fixture_base_strict_rank (-1) 2 (by norm_num) (by norm_num)
  rw [card_finiteSupport_crossing] at h₁ h₂ h₃ h₄
  norm_num at h₁ h₂ h₃ h₄
  omega

/-- The canonical multiplicity at a finite-death pair agrees with the rectangle count. -/
example : moduleExtendedDiagramMultiplicity fixtureModule fixtureQTame
    (minusCut 0, minusCut 2) =
      persistenceMeasureValue fixtureModule (a := -1) (b := 0) (c := 1) (d := 2)
        (by norm_num) (by norm_num) (by norm_num) := by
  rw [fixture_first_mass]
  exact fixture_multiplicity_minus_zero_two

section InfiniteSingletons

open RealIntervalDecomposition

private def singletonBars (x : ℝ) : Set ℝ := {x}

private theorem singletonBars_convex (x : ℝ) : (singletonBars x).OrdConnected := by
  dsimp [singletonBars]
  infer_instance

private noncomputable abbrev singletonModule : PModule ℚ ℝ :=
  AlgebraicFamily.familyModule (fun x =>
    SupportInterval.module (singletonBars x) (singletonBars_convex x))

private instance (t : ℝ) : FiniteDimensional ℚ (singletonModule.obj t) :=
  FiniteObservation.locallyFinite_family_finiteDimensional singletonBars singletonBars_convex
    (fun t => (Set.finite_singleton t).subset fun _x hx =>
      Set.mem_singleton_iff.mpr (Set.mem_singleton_iff.mp hx).symm) t

example :
    Nat.card {j : ScalarIndex singletonModule // (fun _ : Set ℝ => True)
      (scalarSupport singletonModule j)} = 0 := by
  have nonemptyBar (x : ℝ) : (singletonBars x).Nonempty := ⟨x, rfl⟩
  rw [scalarIndex_card_eq_card_family singletonModule singletonBars singletonBars_convex
    nonemptyBar (Iso.refl _) (fun _ => True)]
  calc
    Nat.card {_x : ℝ // True} = Nat.card ℝ :=
      Nat.card_congr (Equiv.subtypeUnivEquiv (fun _ : ℝ => trivial))
    _ = 0 := Nat.card_eq_zero_of_infinite

end InfiniteSingletons

end TDA.Persistence.EssentialBirthStripExamples
