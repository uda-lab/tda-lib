import TDA.Persistence.LabeledOccurrencePresentation
import TDA.Persistence.FiniteObservation

/-!
# Client occurrence labels give an actual interleaving

The left module has summands `[2,7)`, `[20,20.5)` and `[12,∞)`; the right module has
`(2,7]` and `[12,∞)`. The client matches `[2,7)` with `(2,7]`, leaves `[20,20.5)` on the
diagonal and matches the two rays. Its labeled cost is at most `1/4`, so the presentation bridge
gives `RealInterleaving 1` between the modules.
-/

set_option autoImplicit false

namespace TDA.Persistence.LabeledOccurrenceInterleavingExamples

open CategoryTheory RectangleMeasure
open scoped NNReal ENNReal

/-- Left finite labels: `[2,7)` and `[20,20.5)`. -/
noncomputable def leftFiniteCut : Fin 2 → Cut ℝ × Cut ℝ :=
  ![(minusCut 2, minusCut 7), (minusCut 20, minusCut (41 / 2))]

/-- Right finite label: `(2,7]`. -/
noncomputable def rightFiniteCut : Fin 1 → Cut ℝ × Cut ℝ := fun _ => (plusCut 2, plusCut 7)

/-- Both essential labels: `[12,∞)`. -/
noncomputable def rayBirth : Fin 1 → Cut ℝ := fun _ => minusCut 12

/-- Supports of a labeled family with the given finite cuts and essential births. -/
noncomputable def labeledSupport {F E : Type} (c : F → Cut ℝ × Cut ℝ) (b : E → Cut ℝ) :
    F ⊕ E → Set ℝ :=
  Sum.elim (fun i => Cut.support (c i).1 (c i).2) (fun e => Cut.support (b e) infinityCut)

theorem labeledSupport_ordConnected {F E : Type} (c : F → Cut ℝ × Cut ℝ) (b : E → Cut ℝ)
    (j : F ⊕ E) : (labeledSupport c b j).OrdConnected := by
  cases j <;> exact RealIntervalDecomposition.support_ordConnected _ _

noncomputable def leftModule : PModule ℚ ℝ :=
  AlgebraicFamily.familyModule (fun j => SupportInterval.module (k := ℚ)
    (labeledSupport leftFiniteCut rayBirth j) (labeledSupport_ordConnected _ _ j))

noncomputable def rightModule : PModule ℚ ℝ :=
  AlgebraicFamily.familyModule (fun j => SupportInterval.module (k := ℚ)
    (labeledSupport rightFiniteCut rayBirth j) (labeledSupport_ordConnected _ _ j))

instance leftModule_finiteDimensional (t : ℝ) : FiniteDimensional ℚ (leftModule.obj t) :=
  FiniteObservation.locallyFinite_family_finiteDimensional _
    (labeledSupport_ordConnected leftFiniteCut rayBirth) (fun _ => Set.toFinite _) t

instance rightModule_finiteDimensional (t : ℝ) : FiniteDimensional ℚ (rightModule.obj t) :=
  FiniteObservation.locallyFinite_family_finiteDimensional _
    (labeledSupport_ordConnected rightFiniteCut rayBirth) (fun _ => Set.toFinite _) t

theorem leftModule_isLeftBounded : leftModule.IsLeftBounded := by
  refine familyModule_isLeftBounded _ (labeledSupport_ordConnected leftFiniteCut rayBirth) 2
    (fun j x hx => ?_)
  rcases j with i | e
  · fin_cases i <;>
      norm_num [labeledSupport, leftFiniteCut, Cut.support, minusCut] at hx ⊢ <;> linarith
  · norm_num [labeledSupport, rayBirth, Cut.support, minusCut] at hx ⊢; linarith

theorem rightModule_isLeftBounded : rightModule.IsLeftBounded := by
  refine familyModule_isLeftBounded _ (labeledSupport_ordConnected rightFiniteCut rayBirth) 2
    (fun j x hx => ?_)
  rcases j with i | e
  · norm_num [labeledSupport, rightFiniteCut, Cut.support, plusCut] at hx ⊢; linarith
  · norm_num [labeledSupport, rayBirth, Cut.support, minusCut] at hx ⊢; linarith

private theorem cut_ne_infinity (c : Cut ℝ) (a b : ℝ) (h : c ∈ cutCell a b) :
    c ≠ infinityCut := fun he => infinityCut_not_mem_cutCell a b (he ▸ h)

private theorem ray_width (e : Fin 1) : ∃ s t : ℝ, s < t ∧
    s ∈ Cut.support (rayBirth e) infinityCut ∧ t ∈ Cut.support (rayBirth e) infinityCut :=
  ⟨12, 13, by norm_num, by simp [rayBirth, Cut.support, minusCut],
    by norm_num [rayBirth, Cut.support, minusCut]⟩

/-- The left labeled presentation. -/
noncomputable def leftPresentation :
    LabeledSupportIntervalPresentation leftModule (Fin 2) (Fin 1) where
  support := labeledSupport leftFiniteCut rayBirth
  ordConnected := labeledSupport_ordConnected leftFiniteCut rayBirth
  iso := Iso.refl _
  finiteCut := leftFiniteCut
  finite_support _ := rfl
  finite_death_ne i := by
    fin_cases i
    · exact cut_ne_infinity _ 6 8 (by norm_num [cutCell, minusCut, leftFiniteCut])
    · exact cut_ne_infinity _ 20 21 (by norm_num [cutCell, minusCut, leftFiniteCut])
  essentialBirth := rayBirth
  essential_support _ := rfl
  positiveWidth j := by
    rcases j with i | e
    · fin_cases i
      · exact ⟨2, 3, by norm_num, by norm_num [labeledSupport, leftFiniteCut, Cut.support,
          minusCut], by norm_num [labeledSupport, leftFiniteCut, Cut.support, minusCut]⟩
      · exact ⟨20, 20.25, by norm_num, by norm_num [labeledSupport, leftFiniteCut, Cut.support,
          minusCut], by norm_num [labeledSupport, leftFiniteCut, Cut.support, minusCut]⟩
    · exact ray_width e

/-- The right labeled presentation. -/
noncomputable def rightPresentation :
    LabeledSupportIntervalPresentation rightModule (Fin 1) (Fin 1) where
  support := labeledSupport rightFiniteCut rayBirth
  ordConnected := labeledSupport_ordConnected rightFiniteCut rayBirth
  iso := Iso.refl _
  finiteCut := rightFiniteCut
  finite_support _ := rfl
  finite_death_ne _ := cut_ne_infinity _ 6 8 (by norm_num [cutCell, plusCut, rightFiniteCut])
  essentialBirth := rayBirth
  essential_support _ := rfl
  positiveWidth j := by
    rcases j with i | e
    · exact ⟨3, 7, by norm_num, by norm_num [labeledSupport, rightFiniteCut, Cut.support,
        plusCut], by norm_num [labeledSupport, rightFiniteCut, Cut.support, plusCut]⟩
    · exact ray_width e

/-- Match `[2,7)` with `(2,7]`, send `[20,20.5)` to the diagonal and match the rays. -/
def clientMatching : OccurrenceMatching (Fin 2) (Fin 1) (Fin 1) (Fin 1) where
  finite := ![some 0, none]
  finite_injective i i' j h h' := by
    fin_cases i <;> fin_cases i' <;> simp_all
  essential := Equiv.refl _

/-- The finite labeled cost is at most `1/4`, the diagonal cost of `[20,20.5)`. -/
theorem clientMatching_cost_le :
    clientMatching.cost leftPresentation.finitePoint rightPresentation.finitePoint
      leftPresentation.essentialPoint rightPresentation.essentialPoint ≤ ENNReal.ofReal (1 / 4) := by
  classical
  apply OccurrenceMatching.cost_le_of_cases
  · intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [clientMatching]
    norm_num [finitePairCost, LabeledSupportIntervalPresentation.finitePoint, leftPresentation,
      rightPresentation, leftFiniteCut, rightFiniteCut]
  · intro i h
    fin_cases i
    · simp [clientMatching] at h
    show diagonalCost (leftPresentation.finitePoint 1) ≤ _
    have hp : leftPresentation.finitePoint 1 = (20, 41 / 2) := by
      simp [LabeledSupportIntervalPresentation.finitePoint, leftPresentation, leftFiniteCut]
    rw [hp, diagonalCost]
    apply ENNReal.ofReal_le_ofReal
    norm_num [abs_of_pos]
  · intro j
    have hj : ∃ i, clientMatching.finite i = some j := ⟨0, by fin_cases j; rfl⟩
    simp [hj]
  · intro e
    simp [essentialPairCost, LabeledSupportIntervalPresentation.essentialPoint, leftPresentation,
      rightPresentation, clientMatching]

theorem clientMatching_cost_lt_one :
    clientMatching.cost leftPresentation.finitePoint rightPresentation.finitePoint
      leftPresentation.essentialPoint rightPresentation.essentialPoint < ((1 : ℝ≥0) : ℝ≥0∞) :=
  clientMatching_cost_le.trans_lt (by norm_num)

/-- The client matching gives an actual `1`-interleaving of the two modules. -/
noncomputable def clientInterleaving : RealInterleaving 1 leftModule rightModule :=
  leftPresentation.realInterleaving rightPresentation leftModule_isLeftBounded
    rightModule_isLeftBounded 1 clientMatching clientMatching_cost_lt_one

theorem nonempty_realInterleaving_one : Nonempty (RealInterleaving 1 leftModule rightModule) :=
  ⟨clientInterleaving⟩

private theorem natCard_eq_one {α : Type} (p : α → Prop) (a : α) (h : ∀ x, p x ↔ x = a) :
    Nat.card {x // p x} = 1 := by
  rw [Nat.card_congr (Equiv.subtypeEquivRight h)]
  simp

private theorem natCard_eq_zero {α : Type} (p : α → Prop) (h : ∀ x, ¬ p x) :
    Nat.card {x // p x} = 0 := by
  have : IsEmpty {x // p x} := ⟨fun x => h x.1 x.2⟩
  simp

private theorem minusCut_injective : Function.Injective (minusCut : ℝ → Cut ℝ) :=
  fun a b h => by simpa using congrArg cutEndpoint h

private theorem minusCut_ne_plusCut (a b : ℝ) : minusCut a ≠ plusCut b := fun h => by
  have hab : a = b := by simpa using congrArg cutEndpoint h
  have hl := congrArg (fun c : Cut ℝ => a ∈ c.lower) h
  simp [minusCut, plusCut, hab] at hl

/-- The canonical diagrams record `[2,7)` and `(2,7]` at their distinct decorated pairs, the
thin bar `[20,20.5)` once and the ray `[12,∞)` once on each side. -/
theorem canonical_multiplicities :
    (canonicalLeftBoundedPfdDiagram leftModule).multiplicity (minusCut 2, minusCut 7) = 1 ∧
    (canonicalLeftBoundedPfdDiagram leftModule).multiplicity (plusCut 2, plusCut 7) = 0 ∧
    (canonicalLeftBoundedPfdDiagram rightModule).multiplicity (plusCut 2, plusCut 7) = 1 ∧
    (canonicalLeftBoundedPfdDiagram leftModule).multiplicity
      (minusCut 20, minusCut (41 / 2)) = 1 ∧
    (canonicalLeftBoundedPfdDiagram leftModule).multiplicity (minusCut 12, infinityCut) = 1 ∧
    (canonicalLeftBoundedPfdDiagram rightModule).multiplicity (minusCut 12, infinityCut) = 1 := by
  have h7 : minusCut (7 : ℝ) ≠ infinityCut := leftPresentation.finite_death_ne 0
  have hp7 : plusCut (7 : ℝ) ≠ infinityCut := rightPresentation.finite_death_ne 0
  have h20 : minusCut (41 / 2 : ℝ) ≠ infinityCut := leftPresentation.finite_death_ne 1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [leftPresentation.multiplicity_eq_card_finite leftModule_isLeftBounded _ h7]
    refine natCard_eq_one _ 0 fun i => ?_
    fin_cases i
    · simp [leftPresentation, leftFiniteCut]
    · simp [leftPresentation, leftFiniteCut, minusCut_injective.eq_iff]
  · rw [leftPresentation.multiplicity_eq_card_finite leftModule_isLeftBounded _ hp7]
    refine natCard_eq_zero _ fun i => ?_
    fin_cases i <;> simp [leftPresentation, leftFiniteCut, minusCut_ne_plusCut]
  · rw [rightPresentation.multiplicity_eq_card_finite rightModule_isLeftBounded _ hp7]
    exact natCard_eq_one _ 0 fun i => by simp [rightPresentation, rightFiniteCut, Fin.fin_one_eq_zero]
  · rw [leftPresentation.multiplicity_eq_card_finite leftModule_isLeftBounded _ h20]
    refine natCard_eq_one _ 1 fun i => ?_
    fin_cases i
    · simp [leftPresentation, leftFiniteCut, minusCut_injective.eq_iff]
    · simp [leftPresentation, leftFiniteCut]
  · rw [leftPresentation.multiplicity_eq_card_essential leftModule_isLeftBounded]
    exact natCard_eq_one _ 0 fun e => by simp [leftPresentation, rayBirth, Fin.fin_one_eq_zero]
  · rw [rightPresentation.multiplicity_eq_card_essential rightModule_isLeftBounded]
    exact natCard_eq_one _ 0 fun e => by simp [rightPresentation, rayBirth, Fin.fin_one_eq_zero]

end TDA.Persistence.LabeledOccurrenceInterleavingExamples
