import TDA.Reeb.Complexity.BucketCoordinates

open CategoryTheory
open scoped NNReal

namespace TDA.Reeb.Complexity

variable {A B : Buckets}

/-- A radius-one interleaving of the strict trees of `early A` and `late B` gives a bijection of
atom positions and a map of group positions commuting with the group assignments. -/
theorem fits_of_treeAt (h : TreeAt levels0345 (early A) (late B) .strict 1) : Fits A B := by
  obtain ⟨i⟩ := h
  -- The times `1`, `2 = 1 + 1`, `3 = 1 + 1 + 1`, `7 / 2` and `9 / 2 = 7 / 2 + 1`.
  have e₁ : (0 : ℝ) < 1 := one_pos
  have e₁' : (1 : ℝ) ≤ 3 := by norm_num
  have e₂ : (0 : ℝ) < 1 + ((1 : ℝ≥0) : ℝ) := by norm_num
  have e₂' : 1 + ((1 : ℝ≥0) : ℝ) ≤ 3 := by norm_num
  have e₃ : (0 : ℝ) < 1 + ((1 : ℝ≥0) : ℝ) + ((1 : ℝ≥0) : ℝ) := by norm_num
  have e₃' : 1 + ((1 : ℝ≥0) : ℝ) + ((1 : ℝ≥0) : ℝ) ≤ 3 := by norm_num
  have l₁ : (1 : ℝ) ≤ 4 := by norm_num
  have l₂ : 1 + ((1 : ℝ≥0) : ℝ) ≤ 4 := by norm_num
  have l₃ : 1 + ((1 : ℝ≥0) : ℝ) + ((1 : ℝ≥0) : ℝ) ≤ 4 := by norm_num
  have h12 : (1 : ℝ) ≤ 1 + ((1 : ℝ≥0) : ℝ) := by norm_num
  have hqp : ∀ x : (tree levels0345 (early A) .strict).obj 1,
      earlyAtoms A e₂ e₂' (i.invFun 1 ((lateAtoms B e₁ l₁).symm
        (lateAtoms B e₂ l₂ (i.toFun 1 x)))) = earlyAtoms A e₁ e₁' x := by
    intro x
    have hw : (tree levels0345 (late B) .strict).map (homOfLE h12)
        ((lateAtoms B e₁ l₁).symm (lateAtoms B e₂ l₂ (i.toFun 1 x))) = i.toFun 1 x := by
      apply (lateAtoms B e₂ l₂).injective
      rw [lateAtoms_map B h12 e₁ l₁ e₂ l₂, Equiv.apply_symm_apply]
    have key := congrArg (earlyAtoms A e₃ e₃')
      ((i.invFun_naturality h12 _).symm.trans ((congrArg (i.invFun _) hw).trans
        (i.invFun_toFun 1 x)))
    rwa [earlyAtoms_map A _ e₂ e₂' e₃ e₃', earlyAtoms_map A _ e₁ e₁' e₃ e₃'] at key
  have hpq : ∀ y : (tree levels0345 (late B) .strict).obj 1,
      lateAtoms B e₂ l₂ (i.toFun 1 ((earlyAtoms A e₁ e₁').symm
        (earlyAtoms A e₂ e₂' (i.invFun 1 y)))) = lateAtoms B e₁ l₁ y := by
    intro y
    have hw : (tree levels0345 (early A) .strict).map (homOfLE h12)
        ((earlyAtoms A e₁ e₁').symm (earlyAtoms A e₂ e₂' (i.invFun 1 y))) =
        i.invFun 1 y := by
      apply (earlyAtoms A e₂ e₂').injective
      rw [earlyAtoms_map A h12 e₁ e₁' e₂ e₂', Equiv.apply_symm_apply]
    have key := congrArg (lateAtoms B e₃ l₃)
      ((i.toFun_naturality h12 _).symm.trans ((congrArg (i.toFun _) hw).trans
        (i.toFun_invFun 1 y)))
    rwa [lateAtoms_map B _ e₂ l₂ e₃ l₃, lateAtoms_map B _ e₁ l₁ e₃ l₃] at key
  let p : Fin A.atoms ≃ Fin B.atoms :=
    { toFun := fun a => lateAtoms B e₂ l₂ (i.toFun 1 ((earlyAtoms A e₁ e₁').symm a))
      invFun := fun c => earlyAtoms A e₂ e₂' (i.invFun 1 ((lateAtoms B e₁ l₁).symm c))
      left_inv := fun a => (hqp _).trans (Equiv.apply_symm_apply _ _)
      right_inv := fun c => (hpq _).trans (Equiv.apply_symm_apply _ _) }
  -- The map of group positions at time `7 / 2`.
  have g₃ : (3 : ℝ) < 7 / 2 := by norm_num
  have g₅ : (7 / 2 : ℝ) ≤ 5 := by norm_num
  have k₄ : (4 : ℝ) < 7 / 2 + ((1 : ℝ≥0) : ℝ) := by norm_num
  have k₅ : 7 / 2 + ((1 : ℝ≥0) : ℝ) ≤ 5 := by norm_num
  have h17 : (1 : ℝ) ≤ 7 / 2 := by norm_num
  refine ⟨p, fun c =>
    lateGroups B k₄ k₅ (i.toFun (7 / 2) ((earlyGroups A g₃ g₅).symm c)), fun a => ?_⟩
  have hx : (earlyGroups A g₃ g₅).symm (A.group a) =
      (tree levels0345 (early A) .strict).map (homOfLE h17) ((earlyAtoms A e₁ e₁').symm a) := by
    rw [Equiv.symm_apply_eq, earlyGroups_map_earlyAtoms A h17 e₁ e₁' g₃ g₅,
      Equiv.apply_symm_apply]
  show _ = lateGroups B k₄ k₅ (i.toFun (7 / 2) ((earlyGroups A g₃ g₅).symm (A.group a)))
  rw [hx, i.toFun_naturality h17, lateGroups_map_lateAtoms B _ e₂ l₂ k₄ k₅]
  rfl

end TDA.Reeb.Complexity
