import ComparatorChallenge.ReferencePersistenceFiniteBarcode

universe u

namespace TDA.Persistence

open CategoryTheory

variable {N : ℕ} {k : Type u} [Field k]

theorem exists_barcode_decomposition (M : PModule.{u,0,u} k (Fin N))
    [∀ i : Fin N, FiniteDimensional k (M.obj i)] :
    ∃ B : Multiset (FiniteInterval N), Nonempty (M ≅ barcodeModule (k := k) B) := by
  sorry

end TDA.Persistence
