import ComparatorChallenge.ReferencePersistenceInterval
import ComparatorChallenge.ReferencePersistence
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic

universe u
namespace TDA.Persistence
open CategoryTheory
variable {N : ℕ} {k : Type u} [Field k]
variable (M : PModule.{u,0,u} k (Fin N))
variable [∀ i : Fin N, FiniteDimensional k (M.obj i)]

noncomputable def moduleRankInteger (i j : ℤ) : ℤ := by
  classical
  exact if h : 0 ≤ i ∧ i ≤ j ∧ j < (N : ℤ) then
    let hi : (i.toNat : ℤ) = i := Int.toNat_of_nonneg h.1
    let hj : (j.toNat : ℤ) = j := Int.toNat_of_nonneg (h.1.trans h.2.1)
    let fi : Fin N := ⟨i.toNat, by
      have hlt : i < (N : ℤ) := h.2.1.trans_lt h.2.2
      have hlt' : (i.toNat : ℤ) < (N : ℤ) := by rw [hi]; exact hlt
      exact_mod_cast hlt'⟩
    let fj : Fin N := ⟨j.toNat, by
      have hlt' : (j.toNat : ℤ) < (N : ℤ) := by rw [hj]; exact h.2.2
      exact_mod_cast hlt'⟩
    let hFin : fi ≤ fj := Fin.le_iff_val_le_val.mpr (by
      have hle : (i.toNat : ℤ) ≤ (j.toNat : ℤ) := by rw [hi, hj]; exact h.2.1
      exact_mod_cast hle)
    (structureMapRank M fi fj hFin : ℤ)
  else 0

noncomputable def moduleMultiplicityInteger (b d : ℕ) : ℤ :=
  moduleRankInteger M (b : ℤ) ((d : ℤ) - 1) -
  moduleRankInteger M ((b : ℤ) - 1) ((d : ℤ) - 1) -
  moduleRankInteger M (b : ℤ) (d : ℤ) +
  moduleRankInteger M ((b : ℤ) - 1) (d : ℤ)

end TDA.Persistence
