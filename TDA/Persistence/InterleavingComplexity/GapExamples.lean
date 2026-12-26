import TDA.Persistence.CoordinateInterleaving
import TDA.Persistence.CoordinateInterleavingDistance
import TDA.Persistence.InterleavingComplexity.Corner
import TDA.Persistence.InterleavingComplexity.Gap
import TDA.Persistence.InterleavingComplexity.Slots
import TDA.Persistence.InterleavingComplexity.Staircase

set_option autoImplicit false

namespace TDA.Persistence.InterleavingComplexity

open TDA.Persistence
open scoped NNReal ENNReal

private def noBans : Mask 1 where
  banF := fun _ _ => false
  banG := fun _ _ => false

private def forwardBanned : Mask 1 where
  banF := fun _ _ => true
  banG := fun _ _ => false

private theorem noBans_inverseOK : InverseOK noBans := by
  refine ⟨1, 1, ?_, ?_, ?_, ?_⟩
  · simp
  · simp
  · intro j i h
    simp [noBans] at h
  · intro i j h
    simp [noBans] at h

private theorem forwardBanned_not_inverseOK : ¬ InverseOK forwardBanned := by
  rintro ⟨A, B, hBA, _hAB, hbanF, _hbanG⟩
  have hA0 : A (0 : Fin 1) 0 = 0 := hbanF 0 0 (by rfl)
  have hdiag := congrFun (congrFun hBA (0 : Fin 1)) (0 : Fin 1)
  have hprod : (B * A) 0 0 = 0 := by
    rw [Matrix.mul_apply]
    simp [hA0]
  have hone : (1 : Matrix (Fin 1) (Fin 1) F) 0 0 = 1 := by simp
  rw [hprod, hone] at hdiag
  exact zero_ne_one hdiag

private theorem noBans_distance : dist noBans = 1 :=
  (gap noBans (by norm_num)).1 noBans_inverseOK

private theorem forwardBanned_distance : dist forwardBanned = 3 :=
  (gap forwardBanned (by norm_num)).2 forwardBanned_not_inverseOK

example : ¬ AtRadius noBans 0 := by
  intro h
  rcases (atRadius_iff noBans (by norm_num) 0).1 h with ⟨hone, _⟩ | hthree
  · norm_num at hone
  · norm_num at hthree

example : AtRadius noBans 1 := by
  apply (atRadius_iff noBans (by norm_num) 1).2
  exact Or.inl ⟨by norm_num, noBans_inverseOK⟩

example : AtRadius noBans 2 := by
  apply (atRadius_iff noBans (by norm_num) 2).2
  exact Or.inl ⟨by norm_num, noBans_inverseOK⟩

example : AtRadius noBans 3 := by
  apply (atRadius_iff noBans (by norm_num) 3).2
  exact Or.inr (by norm_num)

example : dist noBans = 1 := noBans_distance

example : ¬ AtRadius forwardBanned 0 := by
  intro h
  rcases (atRadius_iff forwardBanned (by norm_num) 0).1 h with ⟨hone, _⟩ | hthree
  · norm_num at hone
  · norm_num at hthree

example : ¬ AtRadius forwardBanned 1 := by
  intro h
  rcases (atRadius_iff forwardBanned (by norm_num) 1).1 h with ⟨_, hinv⟩ | hthree
  · exact forwardBanned_not_inverseOK hinv
  · norm_num at hthree

example : ¬ AtRadius forwardBanned 2 := by
  intro h
  rcases (atRadius_iff forwardBanned (by norm_num) 2).1 h with ⟨_, hinv⟩ | hthree
  · exact forwardBanned_not_inverseOK hinv
  · norm_num at hthree

example : AtRadius forwardBanned 3 := by
  apply (atRadius_iff forwardBanned (by norm_num) 3).2
  exact Or.inr (by norm_num)

example : dist forwardBanned = 3 := forwardBanned_distance

example : dist noBans ≤ 3 ∧ 3 ≤ (3 : ℝ≥0∞) * dist noBans := by
  rw [noBans_distance]
  norm_num

example : dist forwardBanned ≤ 3 ∧ 3 ≤ (3 : ℝ≥0∞) * dist forwardBanned := by
  rw [forwardBanned_distance]
  norm_num

private def emptyMask : Mask 0 where
  banF := fun _ _ => false
  banG := fun _ _ => false

private theorem emptyFamilies_eq : left emptyMask = right emptyMask := by
  funext i
  exact Fin.elim0 i

example : AtRadius emptyMask 0 := by
  unfold AtRadius
  rw [emptyFamilies_eq]
  exact ⟨CoordinateInterleaving.refl 0
    (presentation (right emptyMask)).presentedModule⟩

example : dist emptyMask = 0 := by
  unfold dist
  rw [emptyFamilies_eq]
  exact coordinateInterleavingDistance_self _

end TDA.Persistence.InterleavingComplexity
