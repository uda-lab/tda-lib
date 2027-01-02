import ComparatorChallenge.ReferencePersistenceBasic
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Basic.Real.Basic

set_option autoImplicit false

universe u w

namespace TDA.Persistence.FiniteConstructible

open CategoryTheory CategoryTheory.Limits
open scoped ZeroObject

variable {n : ℕ}

noncomputable def cellIndex (c : Fin n ↪o ℝ) : ℝ →o Fin (n + 1) where
  toFun t := ⟨(Finset.univ.filter fun i => c i ≤ t).card,
    Nat.lt_succ_of_le (by simpa using
      (Finset.card_filter_le Finset.univ (fun i : Fin n => c i ≤ t)))⟩
  monotone' s t h := Finset.card_le_card (by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact hi.trans h)

variable {R : Type u} [Ring R]

structure IsConstructible (c : Fin n ↪o ℝ) (M : PModule.{u,0,w} R ℝ) : Prop where
  zero_left : ∀ t, (∀ i, t < c i) → IsZero (M.obj t)
  isIso_map : ∀ (s t : ℝ) (h : s ≤ t), cellIndex c s = cellIndex c t →
    IsIso (structureMap M h)

end TDA.Persistence.FiniteConstructible
