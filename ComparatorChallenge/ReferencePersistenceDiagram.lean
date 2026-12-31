import Mathlib.Order.WithBot
import Mathlib.Data.List.FinRange
import Mathlib.Data.Multiset.Filter
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Finset.Card
import Mathlib.Basic.Real.Basic

universe u
namespace TDA.Persistence

structure Diagram (α : Type u) [LinearOrder α] where
  points : Multiset (α × WithTop α)
  offDiagonal : ∀ p ∈ points, (p.1 : WithTop α) ≠ p.2

end TDA.Persistence
