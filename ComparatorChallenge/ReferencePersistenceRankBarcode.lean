import ComparatorChallenge.ReferencePersistenceRankInvariant
import ComparatorChallenge.ReferencePersistenceFiniteBarcode
import Mathlib.Algebra.BigOperators.Intervals

universe u
namespace TDA.Persistence
open scoped BigOperators
variable {N : ℕ} {k : Type u} [Field k]
variable (M : PModule.{u,0,u} k (Fin N))
variable [∀ i : Fin N, FiniteDimensional k (M.obj i)]

noncomputable def rankBarcode : Multiset (FiniteInterval N) := by
  classical
  exact ∑ b : Fin N, ∑ d : Fin (N + 1),
    if h : b.val < d.val then
      Multiset.replicate (moduleMultiplicityInteger M b.val d.val).toNat
        ⟨b.val, d.val, h, by omega⟩
    else 0

end TDA.Persistence
