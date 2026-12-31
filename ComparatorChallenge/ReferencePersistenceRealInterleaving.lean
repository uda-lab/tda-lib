import ComparatorChallenge.ReferencePersistenceBasic
import ComparatorChallenge.ReferencePersistenceReindex
import Mathlib.Basic.NNReal.Basic
import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic

set_option autoImplicit false

universe u w

namespace TDA.Persistence

open CategoryTheory CategoryTheory.Limits
open scoped ZeroObject NNReal

namespace RealShift

variable {R : Type u} [Ring R]

def translation (ε : ℝ≥0) : ℝ →o ℝ :=
  ⟨fun t => t + (ε : ℝ), fun _ _ h => add_le_add h le_rfl⟩

def shift (ε : ℝ≥0) : PModule.{u,0,w} R ℝ ⥤ PModule.{u,0,w} R ℝ where
  obj M := reindex (translation ε) M
  map f := reindexNatTrans (translation ε) f

def reindexIso {a b : ℝ →o ℝ} (h : ∀ t, a t = b t)
    (M : PModule.{u,0,w} R ℝ) : reindex a M ≅ reindex b M :=
  Functor.isoWhiskerRight
    (NatIso.ofComponents (fun t => eqToIso (h t)) (by intros; apply Subsingleton.elim)) M

def compIso (ε δ : ℝ≥0) (M : PModule.{u,0,w} R ℝ) :
    (shift ε).obj ((shift δ).obj M) ≅ (shift (ε + δ)).obj M :=
  reindexIso (a := (translation δ).comp (translation ε))
    (b := translation (ε + δ)) (fun t => by
      change (t + (ε : ℝ)) + (δ : ℝ) = t + ((ε : ℝ) + (δ : ℝ))
      exact add_assoc _ _ _) M

def transition (ε : ℝ≥0) (M : PModule.{u,0,w} R ℝ) : M ⟶ (shift ε).obj M where
  app t := structureMap M (le_add_of_nonneg_right ε.coe_nonneg)
  naturality s t f := by
    change M.map f ≫ M.map _ = M.map _ ≫ M.map _
    rw [← M.map_comp, ← M.map_comp]
    congr 1

end RealShift

open RealShift

variable {R : Type u} [Ring R]

structure RealInterleaving (ε : ℝ≥0) (M N : PModule.{u,0,w} R ℝ) where
  φ : M ⟶ (shift ε).obj N
  ψ : N ⟶ (shift ε).obj M
  φ_ψ : φ ≫ (shift ε).map ψ ≫ (compIso ε ε M).hom = transition (ε + ε) M
  ψ_φ : ψ ≫ (shift ε).map φ ≫ (compIso ε ε N).hom = transition (ε + ε) N

end TDA.Persistence
