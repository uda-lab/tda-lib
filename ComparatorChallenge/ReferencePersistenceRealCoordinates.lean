import ComparatorChallenge.ReferencePersistenceBasic
import Mathlib.Basic.Real.Basic

namespace TDA.Persistence

scoped instance (priority := 10000) realCoordinatePreorderCategory (n : ℕ) :
    CategoryTheory.SmallCategory (Fin n → ℝ) := Preorder.smallCategory _

end TDA.Persistence
