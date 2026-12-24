import TDA.Persistence.InterleavingComplexity.Corner

set_option autoImplicit false

namespace TDA.Persistence.InterleavingComplexity.Examples

open scoped Matrix

example {d : ℕ} : 0 < dim 0 d 0 := by
  simp [dim]

example {d : ℕ} (T : OneTest 0 d 0) : InverseOK (corner T) := by
  apply (corner_iff T).2
  refine ⟨0, 0, ?_, ?_, ?_⟩
  · intro i k _
    exact i.elim0
  · intro k j _
    exact j.elim0
  · intro i j _
    exact i.elim0

private def requiredEmptyData : OneTest 1 0 1 where
  allowA _ k := k.elim0
  allowB k _ := k.elim0
  must _ _ := true

private def freeEmptyData : OneTest 1 0 1 where
  allowA _ k := k.elim0
  allowB k _ := k.elim0
  must _ _ := false

example : ¬ Feasible requiredEmptyData := by
  rintro ⟨A, B, _, _, h⟩
  have hp := h 0 0 rfl
  simp [Matrix.mul_apply] at hp

example : ¬ InverseOK (corner requiredEmptyData) :=
  fun h => (show ¬ Feasible requiredEmptyData from by
    rintro ⟨A, B, _, _, hp⟩
    have h00 := hp 0 0 rfl
    simp [Matrix.mul_apply] at h00) ((corner_iff requiredEmptyData).mp h)

example : Feasible freeEmptyData := by
  refine ⟨0, 0, ?_, ?_, ?_⟩
  · intro i k _
    exact k.elim0
  · intro k j _
    exact k.elim0
  · intro i j h
    simp [freeEmptyData] at h

example : InverseOK (corner freeEmptyData) :=
  (corner_iff freeEmptyData).2 (by
    refine ⟨0, 0, ?_, ?_, ?_⟩
    · intro i k _
      exact k.elim0
    · intro k j _
      exact k.elim0
    · intro i j h
      simp [freeEmptyData] at h)

private def partialTwoByTwo : OneTest 2 1 2 where
  allowA _ _ := true
  allowB _ _ := true
  must i j := decide (i = 0 ∧ j = 0)

example : Feasible partialTwoByTwo := by
  refine ⟨(fun i _ => if i = 0 then 1 else 0), (fun _ _ => 1), ?_, ?_, ?_⟩
  · intro i k h
    simp [partialTwoByTwo] at h
  · intro k j h
    simp [partialTwoByTwo] at h
  · intro i j h
    simp [partialTwoByTwo] at h
    rcases h with ⟨rfl, rfl⟩
    decide

example : InverseOK (corner partialTwoByTwo) :=
  (corner_iff partialTwoByTwo).2 (by
    refine ⟨(fun i _ => if i = 0 then 1 else 0), (fun _ _ => 1), ?_, ?_, ?_⟩
    · intro i k h
      simp [partialTwoByTwo] at h
    · intro k j h
      simp [partialTwoByTwo] at h
    · intro i j h
      simp [partialTwoByTwo] at h
      rcases h with ⟨rfl, rfl⟩
      decide)

private def repeatedTwoByTwo : OneTest 2 1 2 where
  allowA _ _ := true
  allowB _ _ := true
  must _ _ := true

example : Feasible repeatedTwoByTwo := by
  refine ⟨(fun _ _ => 1), (fun _ _ => 1), ?_, ?_, ?_⟩
  · intro i k h
    simp [repeatedTwoByTwo] at h
  · intro k j h
    simp [repeatedTwoByTwo] at h
  · intro i j _
    fin_cases i <;> fin_cases j <;> decide

example : InverseOK (corner repeatedTwoByTwo) :=
  (corner_iff repeatedTwoByTwo).2 (by
    refine ⟨(fun _ _ => 1), (fun _ _ => 1), ?_, ?_, ?_⟩
    · intro i k h
      simp [repeatedTwoByTwo] at h
    · intro k j h
      simp [repeatedTwoByTwo] at h
    · intro i j _
      fin_cases i <;> fin_cases j <;> decide)

private def bugCoreIndex :
    Fin 1 ⊕ (Fin 0 ⊕ (Fin 2 × Fin 2)) ≃ Fin 5 :=
  let inner : Fin 0 ⊕ (Fin 2 × Fin 2) ≃ Fin 4 :=
    ((Equiv.refl (Fin 0)).sumCongr finProdFinEquiv).trans
      (finSumFinEquiv.trans (finCongr (by norm_num : 0 + 2 * 2 = 4)))
  ((Equiv.refl (Fin 1)).sumCongr inner).trans
    (finSumFinEquiv.trans (finCongr (by norm_num : 1 + 4 = 5)) )

private def bugCoordinateIndex :
    (Fin 1 ⊕ (Fin 0 ⊕ (Fin 2 × Fin 2))) ⊕ Fin 2 ≃ Fin 7 :=
  (bugCoreIndex.sumCongr (Equiv.refl (Fin 2))).trans
    (finSumFinEquiv.trans (finCongr (by norm_num : 5 + 2 = 7)))

private def bugAnchor : Fin 7 := 0
private def bugSlack00 : Fin 7 := 1
private def bugSlack01 : Fin 7 := 2
private def bugSlack10 : Fin 7 := 3

example :
    bugCoordinateIndex (.inl (.inl 0)) = bugAnchor ∧
      bugCoordinateIndex (.inl (.inr (.inr (0, 0)))) = bugSlack00 ∧
      bugCoordinateIndex (.inl (.inr (.inr (0, 1)))) = bugSlack01 ∧
      bugCoordinateIndex (.inl (.inr (.inr (1, 0)))) = bugSlack10 := by
  decide

example : bugSlack01 ≠ bugSlack10 := by decide

private def bugL : Matrix (Fin 2) (Fin (2 + 5)) F := fun i k =>
  if i = 0 then if k = bugAnchor ∨ k = bugSlack01 then 1 else 0
  else if i = 1 then if k = bugAnchor ∨ k = bugSlack10 then 1 else 0
  else 0

private def bugR : Matrix (Fin (2 + 5)) (Fin 2) F := fun k j =>
  if k = bugAnchor then 1
  else if k = bugSlack01 then if j = 1 then 1 else 0
  else if k = bugSlack10 then if j = 0 then 1 else 0
  else 0

private def dimEquiv : Fin 7 ≃ Fin (dim 1 0 1) :=
  finCongr (by norm_num [dim] : 7 = dim 1 0 1)

private def brokenRequiredCorner : Mask 7 where
  banF i j :=
    if i = 0 then decide (j ≠ bugAnchor ∧ j ≠ bugSlack01)
    else if i = 1 then decide (j ≠ bugAnchor ∧ j ≠ bugSlack10)
    else false
  banG i j :=
    if j = 0 then decide (i ≠ bugAnchor ∧ i ≠ bugSlack10)
    else if j = 1 then decide (i ≠ bugAnchor ∧ i ≠ bugSlack01)
    else false

private theorem bugL_supported :
    ∀ i k, brokenRequiredCorner.banF (Fin.castAdd 5 i) k = true → bugL i k = 0 := by
  intro i k h
  fin_cases i <;> fin_cases k <;>
    simp_all [brokenRequiredCorner, bugL, bugAnchor, bugSlack01, bugSlack10]

private theorem bugR_supported :
    ∀ k j, brokenRequiredCorner.banG k (Fin.castAdd 5 j) = true → bugR k j = 0 := by
  intro k j h
  fin_cases k <;> fin_cases j <;>
    simp_all [brokenRequiredCorner, bugR, bugAnchor, bugSlack01, bugSlack10]

example :
    (∀ i j, brokenRequiredCorner.banF i j =
      (if i = 0 ∧ j = bugSlack01 then false
       else (corner requiredEmptyData).banF (dimEquiv i) (dimEquiv j))) ∧
    (∀ i j, brokenRequiredCorner.banG i j =
      (if i = bugSlack01 ∧ j = 1 then false
       else (corner requiredEmptyData).banG (dimEquiv i) (dimEquiv j))) := by
  constructor
  · intro i j
    fin_cases i <;> fin_cases j <;> decide
  · intro i j
    fin_cases i <;> fin_cases j <;> decide

example :
    (corner requiredEmptyData).banF (dimEquiv 0) (dimEquiv bugSlack01) = true ∧
      (corner requiredEmptyData).banG (dimEquiv bugSlack01) (dimEquiv 1) = true := by
  decide

example :
    brokenRequiredCorner.banF 0 bugSlack01 = false ∧
      brokenRequiredCorner.banG bugSlack01 1 = false := by
  decide

example : InverseOK brokenRequiredCorner ∧ ¬ Feasible requiredEmptyData := by
  let L : Matrix (Fin 2) (Fin (2 + 5)) F := bugL
  let R : Matrix (Fin (2 + 5)) (Fin 2) F := bugR
  have hLR : L * R = 1 := by decide
  obtain ⟨A, B, hBA, hAB, hA, hB⟩ := complete_corner L R hLR
  refine ⟨⟨A, B, hBA, hAB, ?_, ?_⟩, ?_⟩
  · intro j i hban
    by_cases hj0 : j = 0
    · rw [hj0] at hban ⊢
      have hrow : A 0 i = L 0 i := by simpa using hA 0 i
      exact hrow.trans (bugL_supported 0 i hban)
    · by_cases hj1 : j = 1
      · rw [hj1] at hban ⊢
        have hrow : A 1 i = L 1 i := by simpa using hA 1 i
        exact hrow.trans (bugL_supported 1 i hban)
      · have hfalse : brokenRequiredCorner.banF j i = false := by
          simp [brokenRequiredCorner, hj0, hj1]
        rw [hfalse] at hban
        contradiction
  · intro i j hban
    by_cases hj0 : j = 0
    · rw [hj0] at hban ⊢
      have hcol : B i 0 = R i 0 := by simpa using hB i 0
      exact hcol.trans (bugR_supported i 0 hban)
    · by_cases hj1 : j = 1
      · rw [hj1] at hban ⊢
        have hcol : B i 1 = R i 1 := by simpa using hB i 1
        exact hcol.trans (bugR_supported i 1 hban)
      · have hfalse : brokenRequiredCorner.banG i j = false := by
          simp [brokenRequiredCorner, hj0, hj1]
        rw [hfalse] at hban
        contradiction
  · exact (show ¬ Feasible requiredEmptyData from by
      rintro ⟨A, B, _, _, hp⟩
      have h00 := hp 0 0 rfl
      simp [Matrix.mul_apply] at h00)

end TDA.Persistence.InterleavingComplexity.Examples
