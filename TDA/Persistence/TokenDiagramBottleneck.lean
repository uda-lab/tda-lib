import TDA.Persistence.TokenDiagram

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

noncomputable instance instDecidableEq : DecidableEq (TokenCostTerm A B) :=
  Classical.decEq _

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

private def selected {A : TokenDiagramData P F₁ E₁} {B : TokenDiagramData P F₂ E₂}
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
theorem cost_eq_finset_sup_tokenCostTerms
    (A : TokenDiagramData P F₁ E₁) (B : TokenDiagramData P F₂ E₂) (p : P)
    (M : OccurrenceMatching A.finiteTokens B.finiteTokens
      A.essentialTokens B.essentialTokens) :
    M.cost (A.finiteCoordinates p) (B.finiteCoordinates p)
      (A.essentialCoordinates p) (B.essentialCoordinates p) =
      TokenCostTerm.matchingSup A B M p := by
  classical
  unfold OccurrenceMatching.cost TokenCostTerm.matchingSup
  simp only [Finset.sup_univ_eq_ciSup]
  let leftCost : ℝ≥0∞ := ⨆ i : A.finiteTokens,
    match M.finite i with
    | some j => finitePairCost (A.finiteCoordinates p i) (B.finiteCoordinates p j)
    | none => diagonalCost (A.finiteCoordinates p i)
  let rightCost : ℝ≥0∞ := ⨆ j : B.finiteTokens,
    if ∃ i, M.finite i = some j then 0 else diagonalCost (B.finiteCoordinates p j)
  let essentialCost : ℝ≥0∞ := ⨆ i : A.essentialTokens,
    essentialPairCost (A.essentialCoordinates p i) (B.essentialCoordinates p (M.essential i))
  have hleft_eq : leftCost = ⨆ i : A.finiteTokens,
      match M.finite i with
      | some j => finitePairCost (A.finiteCoordinates p i) (B.finiteCoordinates p j)
      | none => diagonalCost (A.finiteCoordinates p i) := rfl
  have hright_eq : rightCost = ⨆ j : B.finiteTokens,
      if ∃ i, M.finite i = some j then 0 else diagonalCost (B.finiteCoordinates p j) := rfl
  have hessential_eq : essentialCost =
      ⨆ i : A.essentialTokens,
        essentialPairCost (A.essentialCoordinates p i) (B.essentialCoordinates p (M.essential i)) := rfl
  have hleft_total : leftCost ≤
      max (⨆ i : A.finiteTokens, match M.finite i with
        | some j => finitePairCost (A.finiteCoordinates p i) (B.finiteCoordinates p j)
        | none => diagonalCost (A.finiteCoordinates p i))
        (max (⨆ j : B.finiteTokens,
          if ∃ i, M.finite i = some j then 0 else diagonalCost (B.finiteCoordinates p j))
          (⨆ k : A.essentialTokens,
            essentialPairCost (A.essentialCoordinates p k)
              (B.essentialCoordinates p (M.essential k)))) := by
    rw [← hleft_eq, ← hright_eq, ← hessential_eq]
    exact le_max_left _ _
  have hright_total : rightCost ≤
      max (⨆ i : A.finiteTokens, match M.finite i with
        | some j => finitePairCost (A.finiteCoordinates p i) (B.finiteCoordinates p j)
        | none => diagonalCost (A.finiteCoordinates p i))
        (max (⨆ j : B.finiteTokens,
          if ∃ i, M.finite i = some j then 0 else diagonalCost (B.finiteCoordinates p j))
          (⨆ k : A.essentialTokens,
            essentialPairCost (A.essentialCoordinates p k)
              (B.essentialCoordinates p (M.essential k)))) := by
    rw [← hleft_eq, ← hright_eq, ← hessential_eq]
    exact (le_max_left _ _).trans (le_max_right _ _)
  have hessential_total : essentialCost ≤
      max (⨆ i : A.finiteTokens, match M.finite i with
        | some j => finitePairCost (A.finiteCoordinates p i) (B.finiteCoordinates p j)
        | none => diagonalCost (A.finiteCoordinates p i))
        (max (⨆ j : B.finiteTokens,
          if ∃ i, M.finite i = some j then 0 else diagonalCost (B.finiteCoordinates p j))
          (⨆ k : A.essentialTokens,
            essentialPairCost (A.essentialCoordinates p k)
              (B.essentialCoordinates p (M.essential k)))) := by
    rw [← hleft_eq, ← hright_eq, ← hessential_eq]
    exact (le_max_right _ _).trans (le_max_right _ _)
  have hterm (t : Option (TokenCostTerm A B)) :
      TokenCostTerm.matchingValue A B M p t ≤ ⨆ t, TokenCostTerm.matchingValue A B M p t :=
    le_iSup (TokenCostTerm.matchingValue A B M p) t
  have hleft (i : A.finiteTokens) :
      (match M.finite i with
        | some j => finitePairCost (A.finiteCoordinates p i) (B.finiteCoordinates p j)
        | none => diagonalCost (A.finiteCoordinates p i)) ≤ leftCost :=
    le_iSup (fun i => match M.finite i with
      | some j => finitePairCost (A.finiteCoordinates p i) (B.finiteCoordinates p j)
      | none => diagonalCost (A.finiteCoordinates p i)) i
  have hright (j : B.finiteTokens) :
      (if ∃ i, M.finite i = some j then 0 else diagonalCost (B.finiteCoordinates p j)) ≤
        rightCost := le_iSup (fun j => if ∃ i, M.finite i = some j then 0 else
          diagonalCost (B.finiteCoordinates p j)) j
  have hessential (i : A.essentialTokens) :
      essentialPairCost (A.essentialCoordinates p i) (B.essentialCoordinates p (M.essential i)) ≤
        essentialCost := le_iSup (fun i => essentialPairCost (A.essentialCoordinates p i)
          (B.essentialCoordinates p (M.essential i))) i
  apply le_antisymm
  · apply max_le
    · apply iSup_le
      intro i
      cases hm : M.finite i with
      | none =>
          have hval : TokenCostTerm.matchingValue A B M p
              (some (TokenCostTerm.deleteLeft i)) =
                diagonalCost (A.finiteCoordinates p i) := by
            simp [TokenCostTerm.matchingValue, TokenCostTerm.selected, hm,
              TokenCostTerm.baseValue]
          rw [← hval]
          exact hterm (some (TokenCostTerm.deleteLeft i))
      | some j =>
          simp only [hm]
          rw [TokenCostTerm.finitePairCost_eq_max]
          apply max_le
          · have hval : TokenCostTerm.matchingValue A B M p
                (some (TokenCostTerm.finiteBirth i j)) =
                  ENNReal.ofReal |(A.finiteCoordinates p i).1 -
                    (B.finiteCoordinates p j).1| := by
              simp [TokenCostTerm.matchingValue, TokenCostTerm.selected, hm,
                TokenCostTerm.baseValue]
            rw [← hval]
            exact hterm (some (TokenCostTerm.finiteBirth i j))
          · have hval : TokenCostTerm.matchingValue A B M p
                (some (TokenCostTerm.finiteDeath i j)) =
                  ENNReal.ofReal |(A.finiteCoordinates p i).2 -
                    (B.finiteCoordinates p j).2| := by
              simp [TokenCostTerm.matchingValue, TokenCostTerm.selected, hm,
                TokenCostTerm.baseValue]
            rw [← hval]
            exact hterm (some (TokenCostTerm.finiteDeath i j))
    · apply max_le
      · apply iSup_le
        intro j
        by_cases hm : ∃ i, M.finite i = some j
        · simp [hm]
        · have hval : TokenCostTerm.matchingValue A B M p
              (some (TokenCostTerm.deleteRight j)) =
                diagonalCost (B.finiteCoordinates p j) := by
            simp [TokenCostTerm.matchingValue, TokenCostTerm.selected, hm,
              TokenCostTerm.baseValue]
          rw [← hval]
          simpa [hm] using hterm (some (TokenCostTerm.deleteRight j))
      · apply iSup_le
        intro i
        have hval : TokenCostTerm.matchingValue A B M p
            (some (TokenCostTerm.essentialBirth i (M.essential i))) =
              essentialPairCost (A.essentialCoordinates p i)
                (B.essentialCoordinates p (M.essential i)) := by
          simp [TokenCostTerm.matchingValue, TokenCostTerm.selected,
            TokenCostTerm.baseValue]
        rw [← hval]
        exact hterm (some (TokenCostTerm.essentialBirth i (M.essential i)))
  · apply iSup_le
    intro t
    cases t with
    | none => simp [TokenCostTerm.matchingValue]
    | some t =>
        cases t with
        | finiteBirth i j =>
            by_cases hm : M.finite i = some j
            · have hpair : finitePairCost (A.finiteCoordinates p i)
                  (B.finiteCoordinates p j) ≤ leftCost := by
                simpa [leftCost, hm] using hleft i
              have hval : TokenCostTerm.matchingValue A B M p
                  (some (TokenCostTerm.finiteBirth i j)) =
                    ENNReal.ofReal |(A.finiteCoordinates p i).1 -
                      (B.finiteCoordinates p j).1| := by
                simp [TokenCostTerm.matchingValue, TokenCostTerm.selected, hm,
                  TokenCostTerm.baseValue]
              rw [hval]
              have hbirth : ENNReal.ofReal |(A.finiteCoordinates p i).1 -
                  (B.finiteCoordinates p j).1| ≤
                    finitePairCost (A.finiteCoordinates p i) (B.finiteCoordinates p j) := by
                rw [TokenCostTerm.finitePairCost_eq_max]
                exact le_max_left _ _
              exact hbirth.trans (hpair.trans hleft_total)
            · simp [TokenCostTerm.matchingValue, TokenCostTerm.selected, hm]
        | finiteDeath i j =>
            by_cases hm : M.finite i = some j
            · have hpair : finitePairCost (A.finiteCoordinates p i)
                  (B.finiteCoordinates p j) ≤ leftCost := by
                simpa [leftCost, hm] using hleft i
              have hval : TokenCostTerm.matchingValue A B M p
                  (some (TokenCostTerm.finiteDeath i j)) =
                    ENNReal.ofReal |(A.finiteCoordinates p i).2 -
                      (B.finiteCoordinates p j).2| := by
                simp [TokenCostTerm.matchingValue, TokenCostTerm.selected, hm,
                  TokenCostTerm.baseValue]
              rw [hval]
              have hdeath : ENNReal.ofReal |(A.finiteCoordinates p i).2 -
                  (B.finiteCoordinates p j).2| ≤
                    finitePairCost (A.finiteCoordinates p i) (B.finiteCoordinates p j) := by
                rw [TokenCostTerm.finitePairCost_eq_max]
                exact le_max_right _ _
              exact hdeath.trans (hpair.trans hleft_total)
            · simp [TokenCostTerm.matchingValue, TokenCostTerm.selected, hm]
        | deleteLeft i =>
            by_cases hm : M.finite i = none
            · have hdiag : diagonalCost (A.finiteCoordinates p i) ≤ leftCost := by
                simpa [leftCost, hm] using hleft i
              have hval : TokenCostTerm.matchingValue A B M p
                  (some (TokenCostTerm.deleteLeft i)) =
                    diagonalCost (A.finiteCoordinates p i) := by
                simp [TokenCostTerm.matchingValue, TokenCostTerm.selected, hm,
                  TokenCostTerm.baseValue]
              rw [hval]
              exact hdiag.trans hleft_total
            · simp [TokenCostTerm.matchingValue, TokenCostTerm.selected, hm]
        | deleteRight j =>
            by_cases hm : ∃ i, M.finite i = some j
            · simp [TokenCostTerm.matchingValue, TokenCostTerm.selected, hm]
            · have hdiag : diagonalCost (B.finiteCoordinates p j) ≤ rightCost := by
                simpa [rightCost, hm] using hright j
              have hval : TokenCostTerm.matchingValue A B M p
                  (some (TokenCostTerm.deleteRight j)) =
                    diagonalCost (B.finiteCoordinates p j) := by
                simp [TokenCostTerm.matchingValue, TokenCostTerm.selected, hm,
                  TokenCostTerm.baseValue]
              rw [hval]
              exact hdiag.trans hright_total
        | essentialBirth i j =>
            by_cases hm : M.essential i = j
            · subst j
              have hval : TokenCostTerm.matchingValue A B M p
                  (some (TokenCostTerm.essentialBirth i (M.essential i))) =
                    essentialPairCost (A.essentialCoordinates p i)
                      (B.essentialCoordinates p (M.essential i)) := by
                simp [TokenCostTerm.matchingValue, TokenCostTerm.selected,
                  TokenCostTerm.baseValue]
              rw [hval]
              exact (hessential i).trans hessential_total
            · simp [TokenCostTerm.matchingValue, TokenCostTerm.selected, hm]

end OccurrenceMatching

end TDA.Persistence
