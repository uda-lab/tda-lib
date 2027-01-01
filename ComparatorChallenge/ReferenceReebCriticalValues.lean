import Mathlib.Basic.Real.Basic
import Mathlib.Order.Fin.Basic

namespace TDA.Reeb

structure CriticalValues (n : ℕ) where
  value : Fin (n + 1) → ℝ
  strictMono : StrictMono value

end TDA.Reeb
