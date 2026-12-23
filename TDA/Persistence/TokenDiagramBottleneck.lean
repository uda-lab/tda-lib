import TDA.Persistence.TokenDiagram
import TDA.Persistence.DiagramBottleneckLaws

set_option autoImplicit false

open scoped ENNReal

namespace TDA.Persistence

variable {P F₁ E₁ F₂ E₂ : Type*}
  [DecidableEq F₁] [DecidableEq E₁] [DecidableEq F₂] [DecidableEq E₂]

/-- One endpoint or deletion cost that can occur in a matching of two token diagrams. -/
inductive TokenCostTerm (A : TokenDiagramData P F₁ E₁) (B : TokenDiagramData P F₂ E₂)
  | finiteBirth (i : A.finiteTokens) (j : B.finiteTokens)
  | finiteDeath (i : A.finiteTokens) (j : B.finiteTokens)
  | deleteLeft (i : A.finiteTokens)
  | deleteRight (j : B.finiteTokens)
  | essentialBirth (i : A.essentialTokens) (j : B.essentialTokens)

namespace TokenCostTerm

variable (A : TokenDiagramData P F₁ E₁) (B : TokenDiagramData P F₂ E₂)

/-- Token cost terms have classical decidable equality. -/
noncomputable instance instDecidableEq : DecidableEq (TokenCostTerm A B) :=
  Classical.decEq _

/-- Token cost terms form a finite type from the finite occurrence carriers. -/
noncomputable instance instFintype : Fintype (TokenCostTerm A B) :=
  by
  classical
  let Source := (A.finiteTokens × B.finiteTokens) ⊕
    ((A.finiteTokens × B.finiteTokens) ⊕
      (A.finiteTokens ⊕ (B.finiteTokens ⊕
        (A.essentialTokens × B.essentialTokens))))
  let encode : Source → TokenCostTerm A B := fun x =>
    match x with
    | Sum.inl ij => TokenCostTerm.finiteBirth ij.1 ij.2
    | Sum.inr (Sum.inl ij) => TokenCostTerm.finiteDeath ij.1 ij.2
    | Sum.inr (Sum.inr (Sum.inl i)) => TokenCostTerm.deleteLeft i
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl j))) => TokenCostTerm.deleteRight j
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr ij))) =>
        TokenCostTerm.essentialBirth ij.1 ij.2
  exact Fintype.ofSurjective encode (by
    intro t
    cases t with
    | finiteBirth i j => exact ⟨Sum.inl (i, j), rfl⟩
    | finiteDeath i j => exact ⟨Sum.inr (Sum.inl (i, j)), rfl⟩
    | deleteLeft i => exact ⟨Sum.inr (Sum.inr (Sum.inl i)), rfl⟩
    | deleteRight j => exact ⟨Sum.inr (Sum.inr (Sum.inr (Sum.inl j))), rfl⟩
    | essentialBirth i j =>
        exact ⟨Sum.inr (Sum.inr (Sum.inr (Sum.inr (i, j)))), rfl⟩)

/-- Evaluate a possible endpoint or deletion cost. `none` denotes the empty maximum's zero. -/
noncomputable def baseValue (t : Option (TokenCostTerm A B)) (p : P) : ℝ≥0∞ :=
  match t with
  | none => 0
  | some (.finiteBirth i j) =>
      ENNReal.ofReal |(A.finiteCoordinates p i).1 - (B.finiteCoordinates p j).1|
  | some (.finiteDeath i j) =>
      ENNReal.ofReal |(A.finiteCoordinates p i).2 - (B.finiteCoordinates p j).2|
  | some (.deleteLeft i) => diagonalCost (A.finiteCoordinates p i)
  | some (.deleteRight j) => diagonalCost (B.finiteCoordinates p j)
  | some (.essentialBirth i j) =>
      essentialPairCost (A.essentialCoordinates p i) (B.essentialCoordinates p j)

/-- Apply a nonnegative parameter-dependent weight to a token cost term. -/
noncomputable def weightedValue (w : P → NNReal) (t : Option (TokenCostTerm A B))
    (p : P) : ℝ≥0∞ :=
  (w p : ℝ≥0∞) * baseValue A B t p

/-- A candidate token cost is selected when its finite occurrence is matched or deleted,
or when its essential occurrences correspond under the essential bijection. -/
def selected {A : TokenDiagramData P F₁ E₁} {B : TokenDiagramData P F₂ E₂}
    (M : OccurrenceMatching
    A.finiteTokens B.finiteTokens A.essentialTokens B.essentialTokens)
    (t : TokenCostTerm A B) : Prop := by
  cases t with
  | finiteBirth i j => exact M.finite i = some j
  | finiteDeath i j => exact M.finite i = some j
  | deleteLeft i => exact M.finite i = none
  | deleteRight j => exact ¬ ∃ i, M.finite i = some j
  | essentialBirth i j => exact M.essential i = j

/-- A matching uses a term exactly when it pairs those occurrences, or deletes the listed one. -/
noncomputable def matchingValue
    (M : OccurrenceMatching A.finiteTokens B.finiteTokens
      A.essentialTokens B.essentialTokens) (p : P)
    (t : Option (TokenCostTerm A B)) : ℝ≥0∞ := by
  classical
  exact match t with
    | none => 0
    | some t => if selected M t then baseValue A B (some t) p else 0

/-- The finite maximum of the endpoint and deletion terms used by one occurrence matching. -/
noncomputable def matchingSup
    (M : OccurrenceMatching A.finiteTokens B.finiteTokens
      A.essentialTokens B.essentialTokens) (p : P) : ℝ≥0∞ :=
  ⨆ t, matchingValue A B M p t

private theorem finitePairCost_eq_max (x y : ℝ × ℝ) :
    finitePairCost x y =
      max (ENNReal.ofReal |x.1 - y.1|) (ENNReal.ofReal |x.2 - y.2|) := by
  simp [finitePairCost, ENNReal.ofReal_max]

end TokenCostTerm

namespace OccurrenceMatching

/-- The matching API's maximum cost is the finite supremum of its endpoint and deletion
terms. Repeated token values are indexed by their multiset occurrences. -/
theorem cost_eq_iSup_tokenCostTerms
    (A : TokenDiagramData P F₁ E₁) (B : TokenDiagramData P F₂ E₂) (p : P)
    (M : OccurrenceMatching A.finiteTokens B.finiteTokens
      A.essentialTokens B.essentialTokens) :
    M.cost (A.finiteCoordinates p) (B.finiteCoordinates p)
      (A.essentialCoordinates p) (B.essentialCoordinates p) =
      TokenCostTerm.matchingSup A B M p := by
  classical
  apply le_antisymm
  · apply M.cost_le_of_cases
    · intro i j hij
      rw [TokenCostTerm.finitePairCost_eq_max]
      apply max_le
      · exact le_iSup_of_le (some (TokenCostTerm.finiteBirth i j)) (by
          simp [TokenCostTerm.matchingValue, TokenCostTerm.selected, hij,
            TokenCostTerm.baseValue])
      · exact le_iSup_of_le (some (TokenCostTerm.finiteDeath i j)) (by
          simp [TokenCostTerm.matchingValue, TokenCostTerm.selected, hij,
            TokenCostTerm.baseValue])
    · intro i hnone
      exact le_iSup_of_le (some (TokenCostTerm.deleteLeft i)) (by
        simp [TokenCostTerm.matchingValue, TokenCostTerm.selected, hnone,
          TokenCostTerm.baseValue])
    · intro j
      by_cases hmatched : ∃ i, M.finite i = some j
      · simp [hmatched]
      · exact le_iSup_of_le (some (TokenCostTerm.deleteRight j)) (by
          simp [TokenCostTerm.matchingValue, TokenCostTerm.selected, hmatched,
            TokenCostTerm.baseValue])
    · intro k
      exact le_iSup_of_le (some (TokenCostTerm.essentialBirth k (M.essential k))) (by
        simp [TokenCostTerm.matchingValue, TokenCostTerm.selected,
          TokenCostTerm.baseValue])
  · apply iSup_le
    intro t
    cases t with
    | none => simp only [TokenCostTerm.matchingValue]; exact zero_le
    | some t =>
        cases t with
        | finiteBirth i j =>
            by_cases hmatch : M.finite i = some j
            · have hcost := M.source_le_cost (A.finiteCoordinates p)
                (B.finiteCoordinates p) (A.essentialCoordinates p)
                (B.essentialCoordinates p) i
              have hpair : finitePairCost (A.finiteCoordinates p i)
                  (B.finiteCoordinates p j) ≤
                    M.cost (A.finiteCoordinates p) (B.finiteCoordinates p)
                      (A.essentialCoordinates p) (B.essentialCoordinates p) := by
                simpa only [hmatch] using hcost
              have hval : TokenCostTerm.matchingValue A B M p
                  (some (TokenCostTerm.finiteBirth i j)) =
                    ENNReal.ofReal |(A.finiteCoordinates p i).1 -
                      (B.finiteCoordinates p j).1| := by
                simp [TokenCostTerm.matchingValue, TokenCostTerm.selected, hmatch,
                  TokenCostTerm.baseValue]
              rw [hval]
              have hbirth : ENNReal.ofReal |(A.finiteCoordinates p i).1 -
                  (B.finiteCoordinates p j).1| ≤
                    finitePairCost (A.finiteCoordinates p i) (B.finiteCoordinates p j) := by
                rw [TokenCostTerm.finitePairCost_eq_max]
                exact le_max_left _ _
              exact hbirth.trans hpair
            · simp [TokenCostTerm.matchingValue, TokenCostTerm.selected, hmatch]
        | finiteDeath i j =>
            by_cases hmatch : M.finite i = some j
            · have hcost := M.source_le_cost (A.finiteCoordinates p)
                (B.finiteCoordinates p) (A.essentialCoordinates p)
                (B.essentialCoordinates p) i
              have hpair : finitePairCost (A.finiteCoordinates p i)
                  (B.finiteCoordinates p j) ≤
                    M.cost (A.finiteCoordinates p) (B.finiteCoordinates p)
                      (A.essentialCoordinates p) (B.essentialCoordinates p) := by
                simpa only [hmatch] using hcost
              have hval : TokenCostTerm.matchingValue A B M p
                  (some (TokenCostTerm.finiteDeath i j)) =
                    ENNReal.ofReal |(A.finiteCoordinates p i).2 -
                      (B.finiteCoordinates p j).2| := by
                simp [TokenCostTerm.matchingValue, TokenCostTerm.selected, hmatch,
                  TokenCostTerm.baseValue]
              rw [hval]
              have hdeath : ENNReal.ofReal |(A.finiteCoordinates p i).2 -
                  (B.finiteCoordinates p j).2| ≤
                    finitePairCost (A.finiteCoordinates p i) (B.finiteCoordinates p j) := by
                rw [TokenCostTerm.finitePairCost_eq_max]
                exact le_max_right _ _
              exact hdeath.trans hpair
            · simp [TokenCostTerm.matchingValue, TokenCostTerm.selected, hmatch]
        | deleteLeft i =>
            by_cases hdelete : M.finite i = none
            · have hcost := M.source_le_cost (A.finiteCoordinates p)
                (B.finiteCoordinates p) (A.essentialCoordinates p)
                (B.essentialCoordinates p) i
              have hdiag : diagonalCost (A.finiteCoordinates p i) ≤
                  M.cost (A.finiteCoordinates p) (B.finiteCoordinates p)
                    (A.essentialCoordinates p) (B.essentialCoordinates p) := by
                simpa only [hdelete] using hcost
              have hval : TokenCostTerm.matchingValue A B M p
                  (some (TokenCostTerm.deleteLeft i)) =
                    diagonalCost (A.finiteCoordinates p i) := by
                simp [TokenCostTerm.matchingValue, TokenCostTerm.selected, hdelete,
                  TokenCostTerm.baseValue]
              rw [hval]
              exact hdiag
            · simp [TokenCostTerm.matchingValue, TokenCostTerm.selected, hdelete]
        | deleteRight j =>
            by_cases hmatched : ∃ i, M.finite i = some j
            · simp [TokenCostTerm.matchingValue, TokenCostTerm.selected, hmatched]
            · have hcost := M.target_le_cost_decidable (A.finiteCoordinates p)
                (B.finiteCoordinates p) (A.essentialCoordinates p)
                (B.essentialCoordinates p) j
              have hdiag : diagonalCost (B.finiteCoordinates p j) ≤
                  M.cost (A.finiteCoordinates p) (B.finiteCoordinates p)
                    (A.essentialCoordinates p) (B.essentialCoordinates p) := by
                simpa [hmatched] using hcost
              have hval : TokenCostTerm.matchingValue A B M p
                  (some (TokenCostTerm.deleteRight j)) =
                    diagonalCost (B.finiteCoordinates p j) := by
                simp [TokenCostTerm.matchingValue, TokenCostTerm.selected, hmatched,
                  TokenCostTerm.baseValue]
              rw [hval]
              exact hdiag
        | essentialBirth i j =>
            by_cases he : M.essential i = j
            · subst j
              have hcost := M.essential_le_cost (A.finiteCoordinates p)
                (B.finiteCoordinates p) (A.essentialCoordinates p)
                (B.essentialCoordinates p) i
              have hval : TokenCostTerm.matchingValue A B M p
                  (some (TokenCostTerm.essentialBirth i (M.essential i))) =
                    essentialPairCost (A.essentialCoordinates p i)
                      (B.essentialCoordinates p (M.essential i)) := by
                simp [TokenCostTerm.matchingValue, TokenCostTerm.selected,
                  TokenCostTerm.baseValue]
              rw [hval]
              exact hcost
            · simp [TokenCostTerm.matchingValue, TokenCostTerm.selected, he]

end OccurrenceMatching

namespace TokenDiagramData

private theorem bottleneck_eq_presentation_of_tokens
    (A : TokenDiagramData P F₁ E₁) (B : TokenDiagramData P F₂ E₂) (p : P)
    (hA : A.strictAt p) (hB : B.strictAt p) :
    bottleneck (A.toDiagram p hA) (B.toDiagram p hB) =
      presentationBottleneck (A.finiteCoordinates p) (B.finiteCoordinates p)
        (A.essentialCoordinates p) (B.essentialCoordinates p) := by
  classical
  have hx :
      (Finset.univ : Finset A.finiteTokens).val.map (A.finiteCoordinates p) =
        finitePart (A.toDiagram p hA).points := by
    calc
      (Finset.univ : Finset A.finiteTokens).val.map (A.finiteCoordinates p) =
          A.finiteTokens.map (fun x => (A.birth p x, A.death p x)) := by
        have hcoords : A.finiteCoordinates p =
            (fun x : F₁ => (A.birth p x, A.death p x)) ∘
              (fun i : A.finiteTokens => (i : F₁)) := by
          funext i
          rfl
        rw [hcoords]
        exact Multiset.map_univ_comp_coe A.finiteTokens
          (fun x => (A.birth p x, A.death p x))
      _ = finitePart (A.toDiagram p hA).points :=
        (finitePart_toDiagram A p hA).symm
  have hy :
      (Finset.univ : Finset B.finiteTokens).val.map (B.finiteCoordinates p) =
        finitePart (B.toDiagram p hB).points := by
    calc
      (Finset.univ : Finset B.finiteTokens).val.map (B.finiteCoordinates p) =
          B.finiteTokens.map (fun x => (B.birth p x, B.death p x)) := by
        have hcoords : B.finiteCoordinates p =
            (fun x : F₂ => (B.birth p x, B.death p x)) ∘
              (fun i : B.finiteTokens => (i : F₂)) := by
          funext i
          rfl
        rw [hcoords]
        exact Multiset.map_univ_comp_coe B.finiteTokens
          (fun x => (B.birth p x, B.death p x))
      _ = finitePart (B.toDiagram p hB).points :=
        (finitePart_toDiagram B p hB).symm
  have hb :
      (Finset.univ : Finset A.essentialTokens).val.map (A.essentialCoordinates p) =
        essentialPart (A.toDiagram p hA).points := by
    calc
      (Finset.univ : Finset A.essentialTokens).val.map (A.essentialCoordinates p) =
          A.essentialTokens.map (A.essentialBirth p) := by
        have hcoords : A.essentialCoordinates p =
            (A.essentialBirth p) ∘ (fun i : A.essentialTokens => (i : E₁)) := by
          funext i
          rfl
        rw [hcoords]
        exact Multiset.map_univ_comp_coe A.essentialTokens (A.essentialBirth p)
      _ = essentialPart (A.toDiagram p hA).points :=
        (essentialPart_toDiagram A p hA).symm
  have hc :
      (Finset.univ : Finset B.essentialTokens).val.map (B.essentialCoordinates p) =
        essentialPart (B.toDiagram p hB).points := by
    calc
      (Finset.univ : Finset B.essentialTokens).val.map (B.essentialCoordinates p) =
          B.essentialTokens.map (B.essentialBirth p) := by
        have hcoords : B.essentialCoordinates p =
            (B.essentialBirth p) ∘ (fun i : B.essentialTokens => (i : E₂)) := by
          funext i
          rfl
        rw [hcoords]
        exact Multiset.map_univ_comp_coe B.essentialTokens (B.essentialBirth p)
      _ = essentialPart (B.toDiagram p hB).points :=
        (essentialPart_toDiagram B p hB).symm
  exact TDA.Persistence.bottleneck_eq_presentation
    (A.toDiagram p hA) (B.toDiagram p hB)
    (A.finiteCoordinates p) (B.finiteCoordinates p)
    (A.essentialCoordinates p) (B.essentialCoordinates p) hx hy hb hc

/-- The bottleneck distance between two token diagrams is the finite min--max over
occurrence matchings of their selected endpoint and deletion costs. -/
theorem bottleneck_eq_iInf_iSup_tokenCostTerms
    (A : TokenDiagramData P F₁ E₁) (B : TokenDiagramData P F₂ E₂) (p : P)
    (hA : A.strictAt p) (hB : B.strictAt p) :
    bottleneck (A.toDiagram p hA) (B.toDiagram p hB) =
      ⨅ M : OccurrenceMatching A.finiteTokens B.finiteTokens
        A.essentialTokens B.essentialTokens,
        TokenCostTerm.matchingSup A B M p := by
  classical
  rw [bottleneck_eq_presentation_of_tokens A B p hA hB]
  unfold presentationBottleneck
  apply iInf_congr
  intro M
  exact OccurrenceMatching.cost_eq_iSup_tokenCostTerms A B p M

/-- Token diagrams have infinite bottleneck distance exactly when their essential
occurrence counts differ. -/
theorem bottleneck_eq_top_iff_essential_card_ne
    (A : TokenDiagramData P F₁ E₁) (B : TokenDiagramData P F₂ E₂) (p : P)
    (hA : A.strictAt p) (hB : B.strictAt p) :
    bottleneck (A.toDiagram p hA) (B.toDiagram p hB) = ⊤ ↔
      A.essentialTokens.card ≠ B.essentialTokens.card := by
  simpa only [TokenDiagramData.essentialPart_toDiagram, Multiset.card_map] using
    (TDA.Persistence.bottleneck_eq_top_iff
      (A.toDiagram p hA) (B.toDiagram p hB))

/-- A token matching attains the token-diagram bottleneck exactly when the essential
occurrence counts agree. -/
theorem exists_attaining_token_matching_iff
    (A : TokenDiagramData P F₁ E₁) (B : TokenDiagramData P F₂ E₂) (p : P)
    (hA : A.strictAt p) (hB : B.strictAt p) :
    (∃ M : OccurrenceMatching A.finiteTokens B.finiteTokens
      A.essentialTokens B.essentialTokens,
      M.cost (A.finiteCoordinates p) (B.finiteCoordinates p)
        (A.essentialCoordinates p) (B.essentialCoordinates p) =
        bottleneck (A.toDiagram p hA) (B.toDiagram p hB)) ↔
      A.essentialTokens.card = B.essentialTokens.card := by
  rw [bottleneck_eq_presentation_of_tokens A B p hA hB]
  simpa only [Multiset.card_coe] using
    (presentationBottleneck_optimal_iff
      (A.finiteCoordinates p) (B.finiteCoordinates p)
      (A.essentialCoordinates p) (B.essentialCoordinates p))

end TokenDiagramData

end TDA.Persistence
