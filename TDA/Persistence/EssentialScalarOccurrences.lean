import TDA.Persistence.PositiveScalarOccurrences
import TDA.Persistence.PersistenceMeasureExtendedDiagram

/-!
# Scalar occurrences in an essential birth strip

A finite-target tail counts the selected scalar occurrences born in the decorated strip
whose death cuts still contain the target in their lower parts.
-/

set_option autoImplicit false

universe u

namespace TDA.Persistence.RectangleMeasure

open RealIntervalDecomposition
open scoped Filter Classical

variable {k : Type u} [Field k] (M : PModule.{u,0,u} k ℝ)

private def scalarCrossings (s t : ℝ) : Set (ScalarIndex M) :=
  {j | s ∈ scalarSupport M j ∧ t ∈ scalarSupport M j}

private theorem scalarCrossing_diff_eq_birthStrip {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    scalarCrossings M b c \ scalarCrossings M a c =
      {j : ScalarIndex M | j.1.val ∈ tailRectangleCell a b c} := by
  ext j
  constructor
  · rintro ⟨⟨hb, hc⟩, hnot⟩
    have ha : a ∈ j.1.val.1.lower := (j.1.val.1.mem_lower_or_upper a).resolve_right
      fun hau => hnot ⟨⟨hau, Cut.lower_of_le hab hb.2⟩, hc⟩
    exact ⟨⟨ha, hb.1⟩, hc.2⟩
  · rintro ⟨⟨ha, hb⟩, hc⟩
    exact ⟨⟨⟨hb, Cut.lower_of_le hbc hc⟩, ⟨Cut.upper_of_le hbc hb, hc⟩⟩,
      fun h => Cut.not_mem_upper ha h.1.1⟩

variable [∀ t, FiniteDimensional k (M.obj t)]

private theorem scalarBirthStrip_crossings_finite {a b c : ℝ} (hab : a ≤ b) (hbc : b < c) :
    Set.Finite {j : ScalarIndex M | j.1.val ∈ tailRectangleCell a b c} := by
  rw [← scalarCrossing_diff_eq_birthStrip M hab hbc.le]
  exact (scalar_crossing_finite M b c).sdiff

/-- The finite-target quotient counts the selected scalar occurrences in the decorated
tail rectangle, retaining each occurrence's basis index. -/
theorem persistenceTailMeasureValue_eq_ncard_scalarBirthStrip {a b c : ℝ}
    (hab : a ≤ b) (hbc : b < c) :
    persistenceTailMeasureValue M hab hbc.le =
      {j : ScalarIndex M | j.1.val ∈ tailRectangleCell a b c}.ncard := by
  have hsub : scalarCrossings M a c ⊆ scalarCrossings M b c := fun j hj =>
    ⟨(scalarSupport_ordConnected M j).out hj.1 hj.2 ⟨hab, hbc.le⟩, hj.2⟩
  have hrank (s : ℝ) (hs : s < c) :
      Module.finrank k (persistenceImage M hs.le) = (scalarCrossings M s c).ncard :=
    (persistenceImage_finrank_eq_scalar_crossing M s c hs).trans
      (Nat.card_coe_set_eq (scalarCrossings M s c))
  have heq := persistenceTailMeasureValue_add_image M hab hbc.le
  rw [hrank b hbc, hrank a (hab.trans_lt hbc)] at heq
  rw [← scalarCrossing_diff_eq_birthStrip M hab hbc.le,
    Set.ncard_sdiff hsub (scalar_crossing_finite M a c)]
  omega

/-- A finite-target tail with equal birth edges has zero mass. -/
theorem persistenceTailMeasureValue_self {a c : ℝ} (hac : a < c) :
    persistenceTailMeasureValue M (le_rfl : a ≤ a) hac.le = 0 := by
  have heq := persistenceTailMeasureValue_add_image M (le_refl a) hac.le
  omega

/-- A real cut other than `infinityCut` has a nonempty upper part. -/
theorem upper_nonempty_of_ne_infinityCut {d : Cut ℝ} (hd : d ≠ infinityCut) :
    d.upper.Nonempty := by
  by_contra h
  apply hd
  apply cut_eq_of_lower_eq
  ext t
  exact iff_of_true ((d.mem_lower_or_upper t).resolve_right fun ht => h ⟨t, ht⟩)
    (mem_lower_infinityCut t)

/-- Beyond a threshold for this birth strip, its surviving selected scalar occurrences
are exactly those with infinite death cut. -/
theorem scalarTail_eventually_eq_infiniteDeaths {a b c₀ : ℝ}
    (hab : a ≤ b) (hbc₀ : b < c₀) :
    ∃ C ≥ c₀, ∀ c ≥ C, {j : ScalarIndex M | j.1.val ∈ tailRectangleCell a b c} =
      {j : ScalarIndex M | j.1.val.1 ∈ cutCell a b ∧ j.1.val.2 = infinityCut} := by
  classical
  let S := {j : ScalarIndex M | j.1.val ∈ tailRectangleCell a b c₀}
  have hS : S.Finite := scalarBirthStrip_crossings_finite M hab hbc₀
  have hlater : ∀ᶠ c in Filter.atTop, ∀ j ∈ S,
      c ∈ j.1.val.2.lower → j.1.val.2 = infinityCut := by
    apply hS.eventually_all.mpr
    intro j _
    by_cases hd : j.1.val.2 = infinityCut
    · exact Filter.Eventually.of_forall fun _ _ => hd
    · obtain ⟨u, hu⟩ := upper_nonempty_of_ne_infinityCut hd
      exact (Filter.eventually_ge_atTop u).mono fun c huc hc =>
        (Cut.not_mem_upper hc (Cut.upper_of_le huc hu)).elim
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp hlater
  refine ⟨max c₀ K, le_max_left _ _, fun c hc => ?_⟩
  ext j
  constructor
  · rintro ⟨hbirth, hdeath⟩
    have hj : j ∈ S := ⟨hbirth, Cut.lower_of_le ((le_max_left _ _).trans hc) hdeath⟩
    exact ⟨hbirth, hK c ((le_max_right _ _).trans hc) j hj hdeath⟩
  · rintro ⟨hbirth, hdeath⟩
    exact ⟨hbirth, hdeath ▸ mem_lower_infinityCut c⟩

private theorem essentialScalarBirthStrip_finite {a b : ℝ} (hab : a ≤ b) :
    Set.Finite {j : ScalarIndex M | j.1.val.1 ∈ cutCell a b ∧ j.1.val.2 = infinityCut} := by
  refine (scalarBirthStrip_crossings_finite M hab (lt_add_one b)).subset fun j hj => ?_
  exact ⟨hj.1, hj.2 ▸ mem_lower_infinityCut (b + 1)⟩

/-- The canonical essential content of a finite birth strip counts its selected scalar
occurrences with death cut equal to `infinityCut`. -/
theorem essentialMeasureValue_eq_essentialScalarCount (hM : M.QTame) {a b : ℝ} (hab : a ≤ b) :
    essentialMeasureValue M hab =
      {j : ScalarIndex M | j.1.val.1 ∈ cutCell a b ∧ j.1.val.2 = infinityCut}.ncard := by
  obtain ⟨c₀, hbc₀, hvalue⟩ := PModule.QTame.essentialMeasureValue_eventually M hM hab
  obtain ⟨C, hC, hsurvive⟩ := scalarTail_eventually_eq_infiniteDeaths M hab hbc₀
  rw [← hvalue C hC,
    persistenceTailMeasureValue_eq_ncard_scalarBirthStrip M hab (hbc₀.trans_le hC),
    hsurvive C le_rfl]

private theorem multiset_filter_map_card_eq_ncard {α β : Type*} (s : Set α)
    (hs : s.Finite) (f : α → β) (P : β → Prop) :
    ((hs.toFinset.val.map f).filter P).card =
      {x : α | x ∈ s ∧ P (f x)}.ncard := by
  classical
  let T : Set α := {x | x ∈ s ∧ P (f x)}
  have hT : T.Finite := hs.subset (by
    intro x hx
    exact hx.1)
  have hTtoFinset : hT.toFinset = hs.toFinset.filter (fun x => P (f x)) := by
    ext x
    simp [T]
  calc
    ((hs.toFinset.val.map f).filter P).card =
        (hs.toFinset.filter (fun x => P (f x))).card := by
      simp only [Multiset.filter_map, Function.comp_apply, Multiset.card_map,
        Finset.card_def, Finset.filter_val]
    _ = T.ncard := by rw [Set.ncard_eq_toFinset_card T hT, hTtoFinset]
    _ = {x : α | x ∈ s ∧ P (f x)}.ncard := rfl

/-- At each decorated birth cut in a finite strip, the canonical essential multiplicity counts
the positive-width occurrences of the selected scalar decomposition with that birth cut and
infinite death cut. -/
theorem moduleEssentialMultiplicity_eq_card_occurrences (hM : M.QTame)
    {a b : ℝ} (hab : a < b) {ℓ : Cut ℝ} (hℓ : ℓ ∈ cutCell a b) :
    moduleEssentialMultiplicity M hM ℓ =
      Nat.card (PositiveScalarOccurrence M (ℓ, infinityCut)) := by
  classical
  let E := {j : ScalarIndex M | j.1.val.1 ∈ cutCell a b ∧ j.1.val.2 = infinityCut}
  have hE : E.Finite := essentialScalarBirthStrip_finite M hab.le
  let birth := fun j : ScalarIndex M => j.1.val.1
  let points := hE.toFinset.val.map birth
  have hRepr : ∀ U ∈ cutCells, U ⊆ cutCell a b →
      essentialCutContent M hM U = (points.filter (· ∈ U)).card := by
    rintro _ ⟨c, d, hcd, rfl⟩ hsub
    rcases hcd.lt_or_eq with hlt | rfl
    · rw [essentialCutContent_apply M hM hlt.le,
        essentialMeasureValue_eq_essentialScalarCount M hM hlt.le]
      rw [multiset_filter_map_card_eq_ncard E hE birth (· ∈ cutCell c d)]
      congr 1
      ext j
      exact ⟨fun h => ⟨⟨hsub h.1, h.2⟩, h.1⟩, fun h => ⟨h.2, h.1.2⟩⟩
    · simp [cutCell_eq_empty (a := c) le_rfl]
  have hpoint := contentMultiplicity_eq_count isSetSemiring_cutCells
    (fun y hne => by
      obtain ⟨c, d, _, _, hx, hy⟩ := exists_subcell_separating_cuts hne hℓ
      exact ⟨cutCell c d, cutCell_mem_cutCells _ _, hx, hy⟩)
    (essentialCutContent M hM) (cutCell_mem_cutCells a b) points hRepr hℓ
  let fibre := {j : ScalarIndex M | j.1.val = (ℓ, infinityCut) ∧ PositiveScalarWidth M j}
  let : Fintype fibre := (positiveScalarOccurrence_finite M (ℓ, infinityCut)).fintype
  have hfibre : {j : ScalarIndex M | j ∈ E ∧ ℓ = birth j} = fibre := by
    ext j
    constructor
    · rintro ⟨⟨hb, hd⟩, heq⟩
      refine ⟨Prod.ext heq.symm hd, b, b + 1, lt_add_one _, ?_, ?_⟩
      · exact ⟨hb.2, hd ▸ mem_lower_infinityCut b⟩
      · exact ⟨Cut.upper_of_le (lt_add_one b).le hb.2, hd ▸ mem_lower_infinityCut (b + 1)⟩
    · rintro ⟨hp, _⟩
      have hb : j.1.val.1 = ℓ := congrArg Prod.fst hp
      exact ⟨⟨hb.symm ▸ hℓ, congrArg Prod.snd hp⟩, hb.symm⟩
  calc
    moduleEssentialMultiplicity M hM ℓ = points.count ℓ := hpoint
    _ = (points.filter (ℓ = ·)).card := Multiset.count_eq_card_filter_eq points ℓ
    _ = {j : ScalarIndex M | j ∈ E ∧ ℓ = birth j}.ncard :=
      multiset_filter_map_card_eq_ncard E hE birth (ℓ = ·)
    _ = fibre.ncard := congrArg Set.ncard hfibre
    _ = Fintype.card fibre := (Set.fintypeCard_eq_ncard fibre).symm
    _ = Nat.card (PositiveScalarOccurrence M (ℓ, infinityCut)) := Nat.card_eq_fintype_card.symm

end TDA.Persistence.RectangleMeasure
