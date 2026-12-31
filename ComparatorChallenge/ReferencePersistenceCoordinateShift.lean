import ComparatorChallenge.ReferencePersistenceRealCoordinates
import ComparatorChallenge.ReferencePersistenceReindex
import Mathlib.Basic.NNReal.Basic

set_option autoImplicit false

universe u w

namespace TDA.Persistence

open CategoryTheory
open scoped TDA.Persistence NNReal

namespace CoordinateShift

variable {R : Type u} [Ring R] {n : ℕ}

def translation (ε : ℝ≥0) : (Fin n → ℝ) →o (Fin n → ℝ) where
  toFun a := fun i => a i + (ε : ℝ)
  monotone' a b h i := by
    change a i + (ε : ℝ) ≤ b i + (ε : ℝ)
    exact add_le_add (h i) le_rfl

@[simp] theorem translation_apply (ε : ℝ≥0) (a : Fin n → ℝ) (i : Fin n) :
    translation ε a i = a i + (ε : ℝ) := rfl

def shift (ε : ℝ≥0) :
    PModule.{u,0,w} R (Fin n → ℝ) ⥤ PModule.{u,0,w} R (Fin n → ℝ) where
  obj M := reindex (translation ε) M
  map f := reindexNatTrans (translation ε) f

def reindexIso {a b : (Fin n → ℝ) →o (Fin n → ℝ)}
    (h : ∀ p, a p = b p) (M : PModule.{u,0,w} R (Fin n → ℝ)) :
    reindex a M ≅ reindex b M :=
  Functor.isoWhiskerRight
    (NatIso.ofComponents (fun p => eqToIso (h p)) (by intros; apply Subsingleton.elim)) M

def compIso (ε δ : ℝ≥0) (M : PModule.{u,0,w} R (Fin n → ℝ)) :
    (shift ε).obj ((shift δ).obj M) ≅ (shift (ε + δ)).obj M :=
  reindexIso (a := (translation δ).comp (translation ε))
    (b := translation (ε + δ)) (fun p => by
      funext i
      simp [add_assoc]) M

def transition (ε : ℝ≥0) (M : PModule.{u,0,w} R (Fin n → ℝ)) :
    M ⟶ (shift ε).obj M where
  app a := structureMap M (show a ≤ translation ε a from fun i => by
    change a i ≤ a i + (ε : ℝ)
    exact le_add_of_nonneg_right ε.coe_nonneg)
  naturality _ _ f := by
    change M.map f ≫ M.map _ = M.map _ ≫ M.map _
    rw [← M.map_comp, ← M.map_comp]
    congr 1

end CoordinateShift
end TDA.Persistence
