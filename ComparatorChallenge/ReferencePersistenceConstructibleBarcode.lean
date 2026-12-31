import ComparatorChallenge.ReferencePersistenceIndexDiagram
import ComparatorChallenge.ReferencePersistenceConstructible
import ComparatorChallenge.ReferencePersistenceRankBarcode
import ComparatorChallenge.ReferencePersistenceReindex

set_option autoImplicit false

universe u

namespace TDA.Persistence.FiniteConstructible

open CategoryTheory CategoryTheory.Limits
open scoped ZeroObject

variable {n : ℕ} {k : Type u} [Field k]

noncomputable def moduleDiagram (c : Fin n ↪o ℝ) (M : PModule.{u,0,u} k ℝ)
    (hfd : ∀ i, FiniteDimensional k (M.obj (c i))) : Diagram ℝ := by
  letI : ∀ i, FiniteDimensional k ((reindex c.toOrderHom M).obj i) := hfd
  exact ofIndexBars c c.strictMono (rankBarcode (reindex c.toOrderHom M))

end TDA.Persistence.FiniteConstructible
