import TDA.Persistence.EssentialScalarOccurrences

/-!
# Essential scalar occurrence fixtures

The module has two copies of `[0,2)`, one `(0,2]`, one `[0,∞)`, the singleton
`{0}`, two copies of `[−2,∞)`, and one `[n,n+1)` for each integer `n ≥ 3`.
Two-point ranks give its tail counts and distinguish the two essential births.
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
  let hM := PModule.qTame_of_finiteDimensional fixtureModule (fun _ => inferInstance)
  have hne : minusCut (-2 : ℝ) ≠ minusCut 0 := by
    intro h
    have he := congrArg (fun d : Cut ℝ => (-1 : ℝ) ∈ d.lower) h
    norm_num [minusCut] at he
  have hcount {ℓ : Cut ℝ} (hℓ : ℓ ∈ cutCell (-3) 0) :
      Nat.card (PositiveScalarOccurrence fixtureModule (ℓ, infinityCut)) = births.count ℓ :=
    (moduleEssentialMultiplicity_eq_card_occurrences fixtureModule hM (by norm_num) hℓ).symm.trans
      (fixture_multiplicity ℓ hℓ)
  constructor
  · rw [hcount (by norm_num [cutCell, minusCut] : minusCut 0 ∈ cutCell (-3 : ℝ) 0)]
    simp [births, Ne.symm hne]
  · rw [hcount (by norm_num [cutCell, minusCut] : minusCut (-2) ∈ cutCell (-3 : ℝ) 0)]
    simp [births, hne]

end TDA.Persistence.EssentialBirthStripExamples
