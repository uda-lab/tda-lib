import ComparatorChallenge.ReferencePersistenceFiniteRankProjectiveResolution
import ComparatorChallenge.ReferencePersistenceCoordinateInterleavingDistance
import Mathlib.LinearAlgebra.Dimension.LinearMap

set_option autoImplicit false

universe u

namespace TDA.Persistence

open CoordinateShift
open scoped TDA.Persistence NNReal ENNReal

variable {k : Type u} [Field k] {n : ℕ}

def erosionLower (ε : ℝ≥0) (a : Fin n → ℝ) : Fin n → ℝ :=
  fun i => a i - (ε : ℝ)

def erosionUpper (ε : ℝ≥0) (a : Fin n → ℝ) : Fin n → ℝ :=
  fun i => a i + (ε : ℝ)

theorem erosionLower_le (ε : ℝ≥0) (a : Fin n → ℝ) : erosionLower ε a ≤ a := by
  intro i
  change a i - (ε : ℝ) ≤ a i
  exact sub_le_self _ ε.coe_nonneg

theorem le_erosionUpper (ε : ℝ≥0) (a : Fin n → ℝ) : a ≤ erosionUpper ε a := by
  intro i
  change a i ≤ a i + (ε : ℝ)
  exact le_add_of_nonneg_right ε.coe_nonneg

theorem erosionWide_le (ε : ℝ≥0) {a b : Fin n → ℝ} (hab : a ≤ b) :
    erosionLower ε a ≤ erosionUpper ε b :=
  (erosionLower_le ε a).trans (hab.trans (le_erosionUpper ε b))

def RankErosion (ε : ℝ≥0) (M N : PModule.{u,0,u} k (Fin n → ℝ)) : Prop :=
  (∀ (a b : Fin n → ℝ) (hab : a ≤ b),
    rankOfStructureMap M (erosionWide_le ε hab) ≤ rankOfStructureMap N hab) ∧
  (∀ (a b : Fin n → ℝ) (hab : a ≤ b),
    rankOfStructureMap N (erosionWide_le ε hab) ≤ rankOfStructureMap M hab)

noncomputable def rankErosionDistance
    (M N : PModule.{u,0,u} k (Fin n → ℝ)) : ℝ≥0∞ :=
  ⨅ (ε : ℝ≥0) (_ : RankErosion ε M N), (ε : ℝ≥0∞)

end TDA.Persistence
