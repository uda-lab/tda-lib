import TDA.Persistence.TokenDiagramBottleneck
import TDA.Persistence.FiniteCostSelection
import Mathlib.Data.Fintype.Lattice

set_option autoImplicit false

open scoped ENNReal

namespace TDA.Persistence

variable {P F₁ E₁ F₂ E₂ : Type*}
  [DecidableEq F₁] [DecidableEq E₁] [DecidableEq F₂] [DecidableEq E₂]

namespace TokenDiagramData

/-- Suppose both token diagrams have strict finite-token heights on the parameter set, their
essential occurrence counts agree, the weight is positive there, and weighted token-cost
comparisons are constant. Then one occurrence matching attains the bottleneck throughout the
set, and the value is zero or one fixed unweighted token cost selected by that matching. In the
fixed-term case the weighted bottleneck is the selected term's weighted value. -/
theorem exists_fixed_cost_and_matching_on
    (A : TokenDiagramData P F₁ E₁) (B : TokenDiagramData P F₂ E₂) (C : Set P)
    (w : P → NNReal)
    (hA : ∀ p ∈ C, A.strictAt p) (hB : ∀ p ∈ C, B.strictAt p)
    (hw : ∀ p ∈ C, 0 < w p)
    (hcard : A.essentialTokens.card = B.essentialTokens.card)
    (hcmp : ∀ t u p q, p ∈ C → q ∈ C →
      (TokenCostTerm.weightedValue A B w t p ≤ TokenCostTerm.weightedValue A B w u p ↔
       TokenCostTerm.weightedValue A B w t q ≤ TokenCostTerm.weightedValue A B w u q)) :
    ∃ M : OccurrenceMatching A.finiteTokens B.finiteTokens
      A.essentialTokens B.essentialTokens,
      (∀ p (hp : p ∈ C), M.cost (A.finiteCoordinates p) (B.finiteCoordinates p)
        (A.essentialCoordinates p) (B.essentialCoordinates p) =
        bottleneck (A.toDiagram p (hA p hp)) (B.toDiagram p (hB p hp))) ∧
      ((∀ p (hp : p ∈ C), bottleneck (A.toDiagram p (hA p hp))
        (B.toDiagram p (hB p hp)) = 0) ∨
       ∃ t : TokenCostTerm A B, TokenCostTerm.selected M t ∧
         (∀ p (hp : p ∈ C),
           bottleneck (A.toDiagram p (hA p hp)) (B.toDiagram p (hB p hp)) =
             TokenCostTerm.baseValue A B (some t) p) ∧
         ∀ p (hp : p ∈ C),
           (w p : ℝ≥0∞) * bottleneck (A.toDiagram p (hA p hp))
             (B.toDiagram p (hB p hp)) = TokenCostTerm.weightedValue A B w (some t) p) := by
  classical
  have hcard' : Fintype.card A.essentialTokens = Fintype.card B.essentialTokens := by
    simpa only [Multiset.card_coe] using hcard
  have hmatches : Nonempty
      (OccurrenceMatching A.finiteTokens B.finiteTokens A.essentialTokens B.essentialTokens) :=
    occurrenceMatching_nonempty_iff.mpr hcard'
  have hs : (Finset.univ : Finset
      (OccurrenceMatching A.finiteTokens B.finiteTokens
        A.essentialTokens B.essentialTokens)).Nonempty := by
    rcases hmatches with ⟨M⟩
    exact ⟨M, Finset.mem_univ _⟩
  have ht : (Finset.univ : Finset (Option (TokenCostTerm A B))).Nonempty :=
    ⟨none, Finset.mem_univ _⟩
  have hcancel (t u : Option (TokenCostTerm A B)) (p : P) (hp : p ∈ C) :
      TokenCostTerm.weightedValue A B w t p ≤ TokenCostTerm.weightedValue A B w u p ↔
        TokenCostTerm.baseValue A B t p ≤ TokenCostTerm.baseValue A B u p := by
    rw [TokenCostTerm.weightedValue, TokenCostTerm.weightedValue]
    exact ENNReal.mul_le_mul_iff_right
      (ENNReal.coe_pos.mpr (hw p hp)).ne' ENNReal.coe_ne_top
  have hrawCmp (t u : Option (TokenCostTerm A B)) (p q : P)
      (hp : p ∈ C) (hq : q ∈ C) :
      (TokenCostTerm.baseValue A B t p ≤ TokenCostTerm.baseValue A B u p ↔
       TokenCostTerm.baseValue A B t q ≤ TokenCostTerm.baseValue A B u q) := by
    constructor
    · intro hpq
      apply (hcancel t u q hq).mp
      exact (hcmp t u p q hp hq).mp ((hcancel t u p hp).mpr hpq)
    · intro hqp
      apply (hcancel t u p hp).mp
      exact (hcmp t u p q hp hq).mpr ((hcancel t u q hq).mpr hqp)
  have hvalueCmp
      (M N : OccurrenceMatching A.finiteTokens B.finiteTokens
        A.essentialTokens B.essentialTokens)
      (t u : Option (TokenCostTerm A B)) (p q : P)
      (hp : p ∈ C) (hq : q ∈ C) :
      (TokenCostTerm.matchingValue A B M p t ≤ TokenCostTerm.matchingValue A B N p u ↔
       TokenCostTerm.matchingValue A B M q t ≤ TokenCostTerm.matchingValue A B N q u) := by
    cases t with
    | none => simp [TokenCostTerm.matchingValue]
    | some t =>
      cases u with
      | none =>
        by_cases hselected : TokenCostTerm.selected M t
        · simpa [TokenCostTerm.matchingValue, hselected, TokenCostTerm.baseValue] using
            hrawCmp (some t) none p q hp hq
        · simp [TokenCostTerm.matchingValue, hselected]
      | some u =>
        by_cases hselectedLeft : TokenCostTerm.selected M t
        <;> by_cases hselectedRight : TokenCostTerm.selected N u
        · simpa [TokenCostTerm.matchingValue, hselectedLeft, hselectedRight] using
            hrawCmp (some t) (some u) p q hp hq
        · simpa [TokenCostTerm.matchingValue, hselectedLeft, hselectedRight,
            TokenCostTerm.baseValue] using hrawCmp (some t) none p q hp hq
        · simp [TokenCostTerm.matchingValue, hselectedLeft, hselectedRight]
        · simp [TokenCostTerm.matchingValue, hselectedLeft, hselectedRight]
  obtain ⟨M, -, t, -, hrow, hmin⟩ :=
    FiniteCostSelection.exists_inf_sup_eq_of_constant_le
      (C := C)
      (s := (Finset.univ : Finset
        (OccurrenceMatching A.finiteTokens B.finiteTokens
          A.essentialTokens B.essentialTokens)))
      (t := (Finset.univ : Finset (Option (TokenCostTerm A B))))
      (c := fun M t p => TokenCostTerm.matchingValue A B M p t)
      (fun M _ N _ t _ u _ p q hp hq => hvalueCmp M N t u p q hp hq)
      hs ht
  have hrowSup (p : P) (hp : p ∈ C) :
      TokenCostTerm.matchingSup A B M p = TokenCostTerm.matchingValue A B M p t := by
    change (⨆ u : Option (TokenCostTerm A B),
      TokenCostTerm.matchingValue A B M p u) = _
    calc
      (⨆ u : Option (TokenCostTerm A B), TokenCostTerm.matchingValue A B M p u) =
          (Finset.univ : Finset (Option (TokenCostTerm A B))).sup
            (fun u => TokenCostTerm.matchingValue A B M p u) := by
        symm
        exact Finset.sup_univ_eq_iSup _
      _ = TokenCostTerm.matchingValue A B M p t := hrow p hp
  have hminsup (p : P) (hp : p ∈ C) :
      (⨅ N : OccurrenceMatching A.finiteTokens B.finiteTokens
        A.essentialTokens B.essentialTokens, TokenCostTerm.matchingSup A B N p) =
        TokenCostTerm.matchingValue A B M p t := by
    change (⨅ N : OccurrenceMatching A.finiteTokens B.finiteTokens
        A.essentialTokens B.essentialTokens,
        ⨆ u : Option (TokenCostTerm A B), TokenCostTerm.matchingValue A B N p u) = _
    calc
      (⨅ N : OccurrenceMatching A.finiteTokens B.finiteTokens
          A.essentialTokens B.essentialTokens,
          ⨆ u : Option (TokenCostTerm A B), TokenCostTerm.matchingValue A B N p u) =
          (Finset.univ : Finset
            (OccurrenceMatching A.finiteTokens B.finiteTokens
              A.essentialTokens B.essentialTokens)).inf
            (fun N => (Finset.univ : Finset (Option (TokenCostTerm A B))).sup
              (fun u => TokenCostTerm.matchingValue A B N p u)) := by
        symm
        calc
          (Finset.univ : Finset
            (OccurrenceMatching A.finiteTokens B.finiteTokens
              A.essentialTokens B.essentialTokens)).inf
              (fun N => (Finset.univ : Finset (Option (TokenCostTerm A B))).sup
                (fun u => TokenCostTerm.matchingValue A B N p u)) =
            ⨅ N : OccurrenceMatching A.finiteTokens B.finiteTokens
              A.essentialTokens B.essentialTokens,
              (Finset.univ : Finset (Option (TokenCostTerm A B))).sup
                (fun u => TokenCostTerm.matchingValue A B N p u) :=
            Finset.inf_univ_eq_iInf _
          _ = ⨅ N : OccurrenceMatching A.finiteTokens B.finiteTokens
              A.essentialTokens B.essentialTokens,
              ⨆ u : Option (TokenCostTerm A B), TokenCostTerm.matchingValue A B N p u := by
            apply iInf_congr
            intro N
            exact Finset.sup_univ_eq_iSup _
      _ = TokenCostTerm.matchingValue A B M p t := hmin p hp
  have hbottleneck (p : P) (hp : p ∈ C) :
      bottleneck (A.toDiagram p (hA p hp)) (B.toDiagram p (hB p hp)) =
        TokenCostTerm.matchingValue A B M p t := by
    calc
      bottleneck (A.toDiagram p (hA p hp)) (B.toDiagram p (hB p hp)) =
          ⨅ N : OccurrenceMatching A.finiteTokens B.finiteTokens
            A.essentialTokens B.essentialTokens, TokenCostTerm.matchingSup A B N p :=
        TokenDiagramData.bottleneck_eq_iInf_iSup_tokenCostTerms
          A B p (hA p hp) (hB p hp)
      _ = TokenCostTerm.matchingValue A B M p t := hminsup p hp
  have hmatching (p : P) (hp : p ∈ C) :
      M.cost (A.finiteCoordinates p) (B.finiteCoordinates p)
        (A.essentialCoordinates p) (B.essentialCoordinates p) =
      bottleneck (A.toDiagram p (hA p hp)) (B.toDiagram p (hB p hp)) := by
    calc
      M.cost (A.finiteCoordinates p) (B.finiteCoordinates p)
          (A.essentialCoordinates p) (B.essentialCoordinates p) =
          TokenCostTerm.matchingSup A B M p :=
        (OccurrenceMatching.cost_eq_iSup_tokenCostTerms A B p M)
      _ = TokenCostTerm.matchingValue A B M p t := hrowSup p hp
      _ = bottleneck (A.toDiagram p (hA p hp)) (B.toDiagram p (hB p hp)) :=
        (hbottleneck p hp).symm
  refine ⟨M, ?_, ?_⟩
  · intro p hp
    exact hmatching p hp
  · cases t with
    | none =>
      left
      intro p hp
      simpa [TokenCostTerm.matchingValue] using hbottleneck p hp
    | some t =>
      by_cases hselected : TokenCostTerm.selected M t
      · right
        refine ⟨t, hselected, ?_, ?_⟩
        · intro p hp
          simpa [TokenCostTerm.matchingValue, hselected] using hbottleneck p hp
        · intro p hp
          have hfixed : bottleneck (A.toDiagram p (hA p hp))
              (B.toDiagram p (hB p hp)) = TokenCostTerm.baseValue A B (some t) p := by
            simpa [TokenCostTerm.matchingValue, hselected] using hbottleneck p hp
          calc
            (w p : ℝ≥0∞) * bottleneck (A.toDiagram p (hA p hp))
                (B.toDiagram p (hB p hp)) =
                (w p : ℝ≥0∞) * TokenCostTerm.baseValue A B (some t) p := by
              rw [hfixed]
            _ = TokenCostTerm.weightedValue A B w (some t) p := rfl
      · left
        intro p hp
        simpa [TokenCostTerm.matchingValue, hselected] using hbottleneck p hp

end TokenDiagramData

end TDA.Persistence
